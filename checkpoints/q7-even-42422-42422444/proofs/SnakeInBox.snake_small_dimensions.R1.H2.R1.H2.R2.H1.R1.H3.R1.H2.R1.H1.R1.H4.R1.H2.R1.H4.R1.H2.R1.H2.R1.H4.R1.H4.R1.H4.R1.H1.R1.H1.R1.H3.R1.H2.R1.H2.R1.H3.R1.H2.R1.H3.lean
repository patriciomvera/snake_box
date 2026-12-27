import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s39068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1044936279760633894) (lf 57349)) (node (lf 2080595991) (lf 8043618171436002656284) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 8043735284817523802176) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040021) (lf 1103509462390210586) (lf 2040021) (lf 2040021))) (node (node (lf 1400971) (lf 3408201) (lf 1400971) (lf 1400971)) (node (lf 11611185315) (lf 13423181896) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933327044768) (lf 1035947774753685594) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321437) (lf 1103489672254357546) (lf 15101321437) (lf 15101321437))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 981896881033134132) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712329) (lf 136354072559706) (lf 1712329) (lf 1712329)) (node (lf 13503584176538181550126) (lf 1103512766159634536) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1319061) (lf 963880277192015879) (lf 1319061) (lf 1319061)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 134702523580428) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924200) (lf 1044936278015803404) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1204363) (lf 3277089) (lf 999906881764573252) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1035940074951065628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058205) (lf 8486511185782886891584) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1130514567882424352) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1368103) (lf 125358956707930) (lf 1368103) (lf 1368103)) (node (lf 46734143692867) (lf 1026938377012428884) (lf 46734143692867) (lf 46734143692867)) (node (lf 1594330349826490402) (lf 1103496269726875696) (lf 1594330349826490402) (lf 1594330349826490402))) (node (node (lf 46731190509573) (lf 105564659515403) (lf 46731190509573) (lf 46731190509573)) (node (lf 846773498580123788) (lf 981883683269722164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175256455500754599946) (lf 1867902) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047094321) (lf 7010456377123196321800) (lf 7047094321) (lf 7047094321))) (node (node (lf 85231410240267290920763402) (lf 14362001419) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857884217955877012) (lf 1026926280639512634) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1103473178103300116) (lf 14430150867) (lf 14430150867)) (node (lf 1153058959936684220) (lf 8191291198819703324692) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 8781695136252470034526) (lf 4630683653)) (node (lf 123708011454623) (lf 8486484144393913319452) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 1117004871196672072) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 1130507971080994852) (lf 14832738461) (lf 14832738461))) (node (node (lf 1433745) (lf 3375457) (lf 1433745) (lf 1433745)) (node (lf 12416508069) (lf 8043600170231632674868) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 9150621005030519259220) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012188368994) (lf 138003608961118) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 14295408773) (lf 981883684142137396) (lf 14295408773) (lf 14295408773)) (node (lf 12819243183) (lf 8264979114614571089974) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301325) (lf 1103473177297993736) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 8781442887394336833544) (lf 2023603) (lf 2023603))) (node (node (lf 8043618171440365453450) (lf 15436177510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 100617327796375) (lf 9150539925943575281722) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295802005) (lf 1103472078725873686) (lf 14295802005) (lf 14295802005)) (node (lf 3260675) (lf 828752501724708890) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188959098322862084) (lf 3522875) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3422871587) (lf 12081004596) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028256) (lf 15302459464) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195735) (lf 1130507971215212582) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5435957257) (lf 3391859) (lf 5435957257) (lf 5435957257)) (node (lf 15637881009) (lf 8043645206227906461748) (lf 15637881009) (lf 15637881009)) (node (lf 126458200178888) (lf 126458199326806) (lf 126458200178888) (lf 126458200178888)) (node (lf 8121032777) (lf 1103509465208782916) (lf 8121032777) (lf 8121032777))) (node (node (lf 14429708439) (lf 125356808290315) (lf 14429708439) (lf 14429708439)) (node (lf 12953460909) (lf 13691699254) (lf 12953460909) (lf 12953460909)) (node (lf 14966989007) (lf 1130525561388253192) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223348365) (lf 8264952078723155656732) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622839) (lf 136351925076026) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 1103509462121775126) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548869) (lf 3195163) (lf 8781695105466144456742) (lf 548869)) (node (lf 6375596055) (lf 837755301054070812) (lf 6375596055) (lf 6375596055)) (node (lf 9224227824150620029098) (lf 9150539929242110165056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867253227720) (lf 1130493677161185312) (lf 1117015867253227720) (lf 1117015867253227720))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 125906229436579) (lf 1671340) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 125359359623264) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 1103503965905731626) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403094675) (lf 94568469200907) (lf 10403094675) (lf 10403094675)) (node (lf 837764100167843978) (lf 112162266660916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646729) (lf 15302656096) (lf 1646729) (lf 1646729)) (node (lf 16040706222) (lf 7231754255613330292744) (lf 16040706222) (lf 16040706222))) (node (node (lf 12416458889) (lf 119860458373131) (lf 12416458889) (lf 12416458889)) (node (lf 6863008549520194945170) (lf 1117018064128245814) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322191048) (lf 1130514566540247052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445854497302812360888) (lf 828750302298767380) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1044946176573243466) (lf 1597587)) (node (lf 53330676293661) (lf 8043735265026314502172) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956091) (lf 15302393920) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029609626) (lf 1130525562998865952) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 253969) (lf 3490135) (lf 253969) (lf 253969)) (node (lf 10847144912192639614982) (lf 1035951071141085280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342723) (lf 8486484175180238897236) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 1103509463866605616) (lf 15504007363) (lf 15504007363))) (node (node (lf 10182981046450943836164) (lf 123156845821963) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3288719403) (lf 1035953270701211700) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 1103458883646619656) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 6272613635771236352008) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 14630871130) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 109963645616186) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 134702523645972) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 828747003898052630) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893777) (lf 123155772080156) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372703) (lf 954873080621727816) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 1130517866685792292) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1695883) (lf 3514795) (lf 1695883) (lf 1695883)) (node (lf 11879637129) (lf 9150404814656219037748) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 8265123247394833252438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 138004682702958) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 837769594705231926) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989769868) (lf 1103478674856214536) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859763) (lf 1044936277747367944) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 963864888726962204) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925142) (lf 8265123232001670463546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540295950055694418) (lf 1130496975025029142) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3449251) (lf 936849887898239002) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989885118226438) (lf 3350935) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12013838499) (lf 981884785868357686) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 136352864600136) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973774) (lf 1130517866820010022) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432230564) (lf 105565196386356) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 1117010363788755030) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 1103509465611436106) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805764245) (lf 102263910547514) (lf 10805764245) (lf 10805764245)) (node (lf 864788446912544912) (lf 954863185017077814) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 1103463281961631756) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572181645) (lf 810733703289798684) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 7822320312737077985344) (lf 16711622837) (lf 16711622837)) (node (lf 1761493) (lf 1130493676758532122) (lf 1761493) (lf 1761493)) (node (lf 3326221) (lf 936849888569327652) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 1071957878195994672) (lf 286739)) (node (lf 12819112095) (lf 105563585773596) (lf 12819112095) (lf 12819112095)) (node (lf 12953559227) (lf 117660629778496) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224275482) (lf 1103478676466827296) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148056197) (lf 1035944474071318612) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 1867980) (lf 14161584323) (lf 14161584323)) (node (lf 17248821457) (lf 1130534359763107882) (lf 17248821457) (lf 17248821457))) (node (node (lf 12013723795) (lf 963856087935844363) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077641) (lf 9150621011627589025888) (lf 15638077641) (lf 15638077641)) (node (lf 909393) (lf 6051207670890045292552) (lf 909393) (lf 909393))) (node (node (lf 828750302433935496) (lf 1671179) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 169328347856916) (lf 136351656640566) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322158224) (lf 1130525561656688652) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 7674638249566820237332) (lf 2056413) (lf 2056413)))) (node (node (node (lf 872488965) (lf 3227943) (lf 1071971072872398928) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956063) (lf 136352327729216) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 1103473179177041956) (lf 14832853205) (lf 14832853205))) (node (node (lf 385031) (lf 3490139) (lf 385031) (lf 385031)) (node (lf 15503515811) (lf 136354744074360) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 123159530176596) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 134702926594110) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295408787) (lf 1409163) (lf 14295408787) (lf 14295408787)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (node (lf 981897982089117834) (lf 1103464381204840456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 6125057697579801018376) (lf 2023669) (lf 2023669))) (node (node (lf 120407060603027) (lf 15033171979) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512780695877238806) (lf 981896881435787322) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 828753600967917590) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 15101075617) (lf 125354795581468) (lf 15101075617) (lf 15101075617)) (node (lf 864796144299327662) (lf 963880279876485192) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825498701855) (lf 1103512761596231716) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 927837191354318986) (lf 3424615) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 15637733513) (lf 8043618184630142189620) (lf 15637733513) (lf 15637733513)) (node (lf 15503909065) (lf 981902374967394390) (lf 15503909065) (lf 15503909065)) (node (lf 16577847527) (lf 1130517868430622782) (lf 16577847527) (lf 16577847527))) (node (node (lf 10256632915856606773254) (lf 1008906378532012043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8781505959783715651750) (lf 8265006136212335362102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465227) (lf 1103486371437723656) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 8781559980984648679432) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635340) (lf 11544002588) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288719541) (lf 123157785346106) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761491) (lf 138001058545686) (lf 1761491) (lf 1761491)) (node (lf 3383707) (lf 7674593220167616217120) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646729) (lf 3506497) (lf 1646729) (lf 1646729)) (node (lf 15235080355) (lf 981886984891613242) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744817) (lf 14228750420) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926440472734) (lf 1130531060959739942) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 10805715081) (lf 3473785) (lf 10805715081) (lf 10805715081)) (node (lf 1044936280432214152) (lf 7896107282434980642868) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1477224663142137864) (lf 1008926171754922074) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16712016073) (lf 1130525566220091472) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805764233) (lf 981890277923356683) (lf 10805764233) (lf 10805764233)) (node (lf 3557187619) (lf 963870384271835190) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 1130491476795719692) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939724) (lf 8264961085922410414108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 16711868617) (lf 134702523695130) (lf 16711868617) (lf 16711868617)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 999903583229689918) (lf 1138821)) (node (lf 14966579355) (lf 8265042150715703230492) (lf 14966579355) (lf 14966579355)) (node (lf 12953559221) (lf 119859653066816) (lf 12953559221) (lf 12953559221)) (node (lf 122610379350171) (lf 1103486373048336416) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 112711552835717) (lf 3375445) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229502117) (lf 981902378054402134) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 16644669560) (lf 1859779) (lf 1859779)) (node (lf 9445746397716005126304) (lf 1130507971886301232) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7748434236364146507923) (lf 125354795687964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511117) (lf 1026940573888233524) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 15436906598) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 6051225685288554807304) (lf 7449747505) (lf 7449747505))) (node (node (lf 50029725442067) (lf 14227767307) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716973625493) (lf 7822284280641524072506) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 999900282278887444) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 8781695118660283990078) (lf 1409392645)) (node (lf 106113677910173) (lf 1026938373254332444) (lf 106113677910173) (lf 106113677910173)) (node (lf 96111964126363120197550110) (lf 981896882375311432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 1130500274499485732) (lf 15101305037) (lf 15101305037))) (node (node (lf 647215) (lf 3244383) (lf 647215) (lf 647215)) (node (lf 127005875298467) (lf 1409150) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 15302557780) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 138002266783818) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10537312389) (lf 954862082686615563) (lf 10537312389) (lf 10537312389)) (node (lf 7449468967) (lf 7084387493895012302902) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1103469878763061256) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 8781388844198808289288) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868947) (lf 1867787) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 8043735281518988918842) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647172) (lf 1130534358286712852) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195139) (lf 1044936278686892054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 1116978477951549468) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 123158724870216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418639) (lf 1130500274633703462) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 12416491657) (lf 9150422829054728552500) (lf 12416491657) (lf 12416491657)) (node (lf 15503909071) (lf 1008923972731666518) (lf 15503909071) (lf 15503909071)) (node (lf 1908841) (lf 1130534361105285182) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279781031942) (lf 954865381221548043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1369129474381430800) (lf 864791192469504054) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914654638235) (lf 7084360458003596869660) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526455) (lf 15302344762) (lf 12953526455) (lf 12953526455)) (node (lf 2023639) (lf 1130514567211335702) (lf 2023639) (lf 2023639)) (node (lf 3260681) (lf 936849888300892192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 352267) (lf 3195205) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 12886310976) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 125358688534614) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 193520556818512) (lf 1130500274902138922) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 1342104577880973322) (lf 8486403092794760036404) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027399365) (lf 125358956331098) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1130534362313244752) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237129) (lf 12885426187) (lf 1237129) (lf 1237129)) (node (lf 12550840499) (lf 119858981978166) (lf 12550840499) (lf 12550840499)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 7453232280287582666764) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 819740902544556060) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 1008918479602712640) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711950549) (lf 1130514567479771162) (lf 16711950549) (lf 16711950549)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3293463) (lf 1071957877524906022) (lf 90117)) (node (lf 4228112411) (lf 1026922980091314204) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 8265096213702441074752) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843401) (lf 1130531060154433562) (lf 1843401) (lf 1843401))) (node (node (lf 1663115) (lf 3457353) (lf 1663115) (lf 1663115)) (node (lf 12148056227) (lf 1117002670294368328) (lf 12148056227) (lf 12148056227)) (node (lf 9445602263833815416992) (lf 14631403610) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321425) (lf 1130511270018580522) (lf 15101321425) (lf 15101321425))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 6862972516324592599178) (lf 125358017249332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 14630764634) (lf 15638077641) (lf 15638077641)) (node (lf 16040902862) (lf 1130534363923857512) (lf 16040902862) (lf 16040902862))) (node (node (lf 12416360585) (lf 13422362635) (lf 12416360585) (lf 12416360585)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 138001058463756) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130793) (lf 1071957875780075532) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335435) (lf 3326241) (lf 1044942878038360132) (lf 1335435)) (node (lf 1318945) (lf 13691486236) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1103496268653133856) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56628540203047) (lf 1035947772606201946) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868501719538221060) (lf 117661971955796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023779) (lf 1130517867491098672) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801187861) (lf 109962706092043) (lf 46732801187861) (lf 46732801187861)) (node (lf 846771849111306380) (lf 123157382692916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813212455107) (lf 136354877866086) (lf 113813212455107) (lf 113813212455107)) (node (lf 1657385142991847472) (lf 7674539163777948139528) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 85232590831888008332066826) (lf 117656200593419) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424645268) (lf 105565599039546) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698586323) (lf 1130494775867523092) (lf 14698586323) (lf 14698586323)) (node (lf 69826975227999) (lf 8560226080294565445652) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 10805813393) (lf 119857237147676) (lf 10805813393) (lf 10805813393)) (node (lf 106115691405487) (lf 8043735289215570313288) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911))) (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 8264961099116549947444) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 136353669906516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400238713586335782) (lf 134705745166440) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14295670933) (lf 1008905281906409524) (lf 14295670933) (lf 14295670933)) (node (lf 16040468655) (lf 1026922981836144694) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 882806691161735176) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 16643981323) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642742935) (lf 954865384040333370) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 1130493676490096662) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 828753601236353050) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 3162431) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6644129827) (lf 1116991675178090548) (lf 6644129827) (lf 6644129827)) (node (lf 175926222913568) (lf 1117018065336205384) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 1103489671985922086) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 3288604689) (lf 3473779) (lf 3288604689) (lf 3288604689)) (node (lf 15637815433) (lf 8265006135112823734324) (lf 15637815433) (lf 15637815433)) (node (lf 126458200178882) (lf 1035945570495938646) (lf 126458200178882) (lf 126458200178882)) (node (lf 136904835916005) (lf 1130534361507938372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429905047) (lf 12482723847) (lf 14429905047) (lf 14429905047)) (node (lf 11879686289) (lf 8265096208204882935862) (lf 11879686289) (lf 11879686289)) (node (lf 16040730831) (lf 1103509461182251016) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 828743704692031500) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914654638221) (lf 1026919681556381724) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 12483280954) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 1130531059885998102) (lf 15101255893) (lf 15101255893)) (node (lf 3244301) (lf 8781397866791225835556) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3244315) (lf 1044936280029069354) (lf 286727)) (node (lf 6375858207) (lf 918839887569354780) (lf 6375858207) (lf 6375858207)) (node (lf 9224227824150620029082) (lf 954868682575216704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1103473178908606496) (lf 1794139) (lf 1794139))) (node (node (lf 1206973497100812292) (lf 3260747) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148121765) (lf 963886880033259604) (lf 12148121765) (lf 12148121765)) (node (lf 6644342851) (lf 15034056800) (lf 6644342851) (lf 6644342851)) (node (lf 141302345490593) (lf 1130525563669954602) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 12013707411) (lf 94568470110236) (lf 12013707411) (lf 12013707411)) (node (lf 837765199679471754) (lf 8043735278220454035508) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027399365) (lf 1117018066946818144) (lf 14027399365) (lf 14027399365)) (node (lf 131407076245678) (lf 828743704423596040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1319049) (lf 119860458774618) (lf 1319049) (lf 1319049)) (node (lf 1482805) (lf 125356540411958) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1103496267310956556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 828753600833699860) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3309861) (lf 1071967774337515594) (lf 1597603)) (node (lf 53330676293649) (lf 8265096193911231774748) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356211759) (lf 1117018064799334464) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224362949183415074970) (lf 1103509462792863776) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 10847144912193109417990) (lf 15033794656) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 119860995244116) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1130531061630828592) (lf 15504007331) (lf 15504007331))) (node (node (lf 10182981059645083369476) (lf 15302230155) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3288719399) (lf 15302295604) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 1130480481410842632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 828750301493461000) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 119855223881739) (lf 102815008792731) (lf 102815008792731)) (node (lf 65425170161687) (lf 9150485882748046737466) (lf 65425170161687) (lf 65425170161687)) (node (lf 14430134467) (lf 138001058529300) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 8781343815899115896854) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938193) (lf 1008892086894460956) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309487) (lf 8043744296414825070664) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034719) (lf 1103503965503078436) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1433759) (lf 3539297) (lf 1433759) (lf 1433759)) (node (lf 15637815463) (lf 819754096684089396) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167501956) (lf 1026940576169934934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257831) (lf 1103489673596534846) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283269) (lf 12080021515) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 7379562420672666271798) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 1130500272620437512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 1071957875511640072) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 981879287236476956) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076626847213796245654) (lf 119859250413626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1103478675795738646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 1044936278955327514) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 15235063971) (lf 12215222326) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 13422805064) (lf 106115691389089) (lf 106115691389089)) (node (lf 8265145767599913156766) (lf 1103503965637296166) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 1044931881714614408) (lf 9150449850652492824628) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 1026943874973302874) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1130531063375659082) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659209) (lf 900825483422728203) (lf 10134659209) (lf 10134659209)) (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 1130484879725854732) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 7674512144379207122956) (lf 16712130791) (lf 16712130791))) (node (node (lf 6936696433977169445004) (lf 6863008536317934354460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 8043681241621995257920) (lf 16711622837) (lf 16711622837)) (node (lf 15101255881) (lf 1130494776270176282) (lf 15101255881) (lf 15101255881)) (node (lf 3162383) (lf 1044936279626416164) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 8781695110963702595632) (lf 548883)) (node (lf 14966595743) (lf 9150449837458353291292) (lf 14966595743) (lf 14966595743)) (node (lf 12685107381) (lf 8265123235300205346880) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224209946) (lf 1130500274231050272) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369412773) (lf 14228488276) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 136354744336504) (lf 15235326147) (lf 15235326147)) (node (lf 15101206689) (lf 134702523875376) (lf 15101206689) (lf 15101206689))) (node (node (lf 14161207443) (lf 981870486713761799) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 8265105214304626065460) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 136354475212896) (lf 14027399305) (lf 14027399305)) (node (lf 909361) (lf 828744803935240200) (lf 909361) (lf 909361))) (node (node (lf 1269787) (lf 963886874261880843) (lf 1269787) (lf 1269787)) (node (lf 1387137825643986964) (lf 12214845494) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229187940496) (lf 1103509461450686476) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056381) (lf 8781442893991406600212) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1071978769453793374) (lf 1409359877)) (node (lf 10625756967207516225552) (lf 954848891365916700) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148527) (lf 12885934144) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 1130494776941264932) (lf 14832853197) (lf 14832853197))) (node (node (lf 647175) (lf 3539291) (lf 647175) (lf 647175)) (node (lf 12282355879) (lf 15302230142) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 9150593983432754987092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099005867797004484) (lf 138001461477438) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 99516339626131) (lf 864790088797028363) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 136351522422836) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 1130485978969063432) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 828752500516749320) (lf 2056437) (lf 2056437))) (node (node (lf 120409073885339) (lf 1117015860944044043) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957927) (lf 125358017298490) (lf 101717107957927) (lf 101717107957927)) (node (lf 8043744303020015894674) (lf 1103496267847827476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303889002688) (lf 882806692101259286) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (node (lf 864796144299327646) (lf 8265123239698251857992) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909938767) (lf 1130534359360454692) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (node (lf 12416589989) (lf 8264979113515059462196) (lf 12416589989) (lf 12416589989)) (node (lf 14430101699) (lf 1026943874704867414) (lf 14430101699) (lf 14430101699)) (node (lf 16040911015) (lf 1130525565012131902) (lf 16040911015) (lf 16040911015))) (node (node (lf 10256777031044682629126) (lf 12214255627) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450033) (lf 1026926280371077174) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1130507969201946632) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 8781695088973470040072) (lf 2007253) (lf 2007253))) (node (node (lf 1279038238836817932) (lf 1116987276057837596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639157) (lf 9150593969139103825978) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 1103486372377247766) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 828755800662294560) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 125356809224250) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744801) (lf 1117009269511618644) (lf 141300197744801) (lf 141300197744801)) (node (lf 1004422578034032798) (lf 1103512761730449446) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 11879456905) (lf 3506553) (lf 11879456905) (lf 11879456905)) (node (lf 1400875) (lf 8043681235024925491252) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 1035953273251348570) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1117020816129425608) (lf 1103509466014089296) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12416458903) (lf 1008911876090232839) (lf 12416458903) (lf 12416458903)) (node (lf 3959873587) (lf 8265123229802647207990) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 1103472078054785036) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 1026920781068025884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2039993) (lf 9150485886046581620800) (lf 2039993) (lf 2039993)) (node (lf 1761481) (lf 138001058578458) (lf 1761481) (lf 1761481)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1044939579503476798) (lf 1204357)) (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 9150566950839874437184) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 1130507970812559392) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905692565637) (lf 125358688272470) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 1671294) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 10469212167) (lf 1220629) (lf 1220629)) (node (lf 103915460010125) (lf 8486484157588052852788) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175256455500754599946) (lf 1117019166726881382) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 860241) (lf 6125012661583527231496) (lf 860241) (lf 860241))) (node (node (lf 50031738724379) (lf 116556688949259) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424759972) (lf 7896071256936496496698) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 1130488178797658132) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 1044936278552674324) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 8781695121958818873412) (lf 2483134469)) (node (lf 123705863954589) (lf 963856090620674076) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608856825886) (lf 1008918480139583560) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101304989) (lf 134702523777060) (lf 15101304989) (lf 15101304989))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875364007) (lf 6863008549512073887796) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 1117018066141511764) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867796758692) (lf 134704134553680) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12147990677) (lf 954862086377865268) (lf 12147990677) (lf 12147990677)) (node (lf 7449600047) (lf 7379535399074901999670) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 1130491476527284232) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 6862900449933387776138) (lf 1867915) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802102669479) (lf 8265096210403906191418) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647124) (lf 1130488178931875862) (lf 186922681647124) (lf 186922681647124)) (node (lf 3219847) (lf 1071957876451164182) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 900818893063913524) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 134702523793446) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 15637880997) (lf 837768495193604148) (lf 15637880997) (lf 15637880997)) (node (lf 117661570236610) (lf 1035953272982913110) (lf 117661570236610) (lf 117661570236610)) (node (lf 8121032807) (lf 1103492972534120516) (lf 8121032807) (lf 8121032807))) (node (node (lf 12282159251) (lf 963872580610506763) (lf 12282159251) (lf 12282159251)) (node (lf 11879702701) (lf 109963377180726) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 1103496267042521096) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 7379508363183486566428) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184567) (lf 1117018064396681274) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761431) (lf 1103496267982045206) (lf 1761431) (lf 1761431)) (node (lf 3293449) (lf 1071957877122252832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 614411) (lf 3227973) (lf 614411) (lf 614411)) (node (lf 1315079680977813508) (lf 1116998272247857216) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 9445602264933595545776) (lf 14362968150) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556818464) (lf 134702523826218) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 10994520702000933650442) (lf 109963242962996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1646789) (lf 126458467762266) (lf 1646789) (lf 1646789)) (node (lf 7449927727) (lf 1103509466953613406) (lf 7449927727) (lf 7449927727))) (node (node (lf 1515671) (lf 12886040640) (lf 1515671) (lf 1515671)) (node (lf 12148170915) (lf 981884782781349942) (lf 12148170915) (lf 12148170915)) (node (lf 5436416017) (lf 1130496974353940492) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161192) (lf 7674638245168773726220) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214846487) (lf 7084387479601361141788) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 125358017347648) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843413) (lf 1130517866014703642) (lf 1843413) (lf 1843413)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 8781532975879558823974) (lf 155653)) (node (lf 6375596059) (lf 102265050841116) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1026937276158607424) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040033) (lf 1130534358689366042) (lf 2040033) (lf 2040033))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 15369281699) (lf 119860459044954) (lf 15369281699) (lf 15369281699)) (node (lf 1597507) (lf 1117012568046501978) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 1130514568553513002) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 783720904639398026) (lf 13691682868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 1117012562812010586) (lf 14027399305) (lf 14027399305)) (node (lf 16040902830) (lf 5460866824533992112136) (lf 16040902830) (lf 16040902830))) (node (node (lf 1220745) (lf 116561923440651) (lf 1220745) (lf 1220745)) (node (lf 12550824099) (lf 1035953270835429430) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 1130507969470382092) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018089) (lf 828744804740546580) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1597579) (lf 3178789) (lf 1071964475802632260) (lf 1597579)) (node (lf 53330676293663) (lf 1117004868243882012) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 1130517866417356832) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 139275) (lf 3359063) (lf 139275) (lf 139275)) (node (lf 10846928735012479320070) (lf 14631141466) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1459205866317692932) (lf 8265123246295321624660) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15369789635) (lf 1103503966308384816) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801122309) (lf 13691617419) (lf 46732801122309) (lf 46732801122309)) (node (lf 846773498580074636) (lf 9150593965840568942644) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 1117019159881777254) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 6051252706886319079432) (lf 974931) (lf 974931))) (node (node (lf 85232590957989897477251082) (lf 1008926169741606923) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1499191) (lf 9150449853951027707962) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1130496974890811412) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 8781587009179482718228) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (node (lf 12953329821) (lf 981870489130188828) (lf 12953329821) (lf 12953329821)) (node (lf 106115691405471) (lf 116561655005256) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 1130514568150859812) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1302667) (lf 3440993) (lf 1302667) (lf 1302667)) (node (lf 15637733541) (lf 1026920782678638644) (lf 15637733541) (lf 15637733541)) (node (lf 7822338331541218279556) (lf 14228111444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257891) (lf 138004280049768) (lf 15638257891) (lf 15638257891))) (node (node (lf 99516339626117) (lf 125356405587979) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 102266795671606) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769924) (lf 1103475376321282056) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056371) (lf 936849886690279432) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 8043744288718243676218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1103473178237517846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 7674593216869081333786) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205138888510980100) (lf 3244351) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532131) (lf 112162401255478) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421873) (lf 126457259802696) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245099727) (lf 1130514568285077542) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5436088337) (lf 3506547) (lf 5436088337) (lf 5436088337)) (node (lf 15637880969) (lf 1026926280236859444) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 136353804124246) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 1130517869235929162) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 118209782145171) (lf 12482723851) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766673) (lf 1026937275487518774) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695947) (lf 1103512759717183496) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 7010429357724455305228) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506840682637) (lf 98966515908636) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 1116994970625966138) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 1130534358420930582) (lf 14430150857) (lf 14430150857)) (node (lf 3260685) (lf 8781442902787499622436) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3277083) (lf 8781505956480817807402) (lf 155659)) (node (lf 10805829787) (lf 8043645193033766928412) (lf 10805829787) (lf 10805829787)) (node (lf 9224227824150619963546) (lf 8043744292016778559552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 1130494776672829472) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1206980094371930122) (lf 3342667) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11611185285) (lf 981901278542774356) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 1117015866581385312) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 1103509463463952426) (lf 15101305041) (lf 15101305041))) (node (node (lf 14161191059) (lf 810733704162213916) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 1026937275353301044) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 125359358984288) (lf 15638012101) (lf 15638012101)) (node (lf 131407076245678) (lf 7674512142180183867400) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1515681) (lf 15302492167) (lf 1515681) (lf 1515681)) (node (lf 29140480991253) (lf 126456051843126) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 1130517865075179532) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 8191120062033862934548) (lf 2056379) (lf 2056379)))) (node (node (node (lf 873787397950750852) (lf 3162407) (lf 999913478834339920) (lf 873787397950750852)) (node (lf 10625612834976808796176) (lf 1026937273742688284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956087) (lf 125357211500608) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956382669815962) (lf 1130531060557086752) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 88859811120685952352403462) (lf 126459139424358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 9150566961834990714964) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 1103512762401538096) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10537312403) (lf 1409031) (lf 10537312403) (lf 10537312403)) (node (lf 4228259887) (lf 1117018063994028084) (lf 4228259887) (lf 4228259887)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 7010483398720960593928) (lf 679987) (lf 679987))) (node (node (lf 120407194837147) (lf 119856096591962) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578662) (lf 900822188511789114) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 1103486372243030036) (lf 14430134419) (lf 14430134419)) (node (lf 17249018081) (lf 828750302432985110) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454621) (lf 15302098972) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309471) (lf 8265105225299742343240) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701911) (lf 1130525563267301412) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1695903) (lf 3309923) (lf 1695903) (lf 1695903)) (node (lf 12416508041) (lf 7084387492795500675124) (lf 12416508041) (lf 12416508041)) (node (lf 15503794371) (lf 119861129461846) (lf 15503794371) (lf 15503794371)) (node (lf 16040911075) (lf 1130511271360757822) (lf 16040911075) (lf 16040911075))) (node (node (lf 7822230220957683957892) (lf 12080734260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989720716) (lf 134702523547656) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9224480056518695862450) (lf 7674701293364533772296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888187405) (lf 125355869569052) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651826838) (lf 9150566947541339553850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540295949585891350) (lf 1130500273559961622) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3514795) (lf 828752502127362080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 11476983971) (lf 100067101884470) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744825) (lf 1117002667207360584) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708973726) (lf 1130525563401519142) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 1044936279761125512) (lf 864790092957876276) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 123159932829786) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 1103512764146368586) (lf 16712016101) (lf 16712016101))) (node (node (lf 12416376981) (lf 900825487919087680) (lf 12416376981) (lf 12416376981)) (node (lf 3691421747) (lf 1026938374999162934) (lf 3691421747) (lf 3691421747)) (node (lf 1958095) (lf 1130485979237498892) (lf 1958095) (lf 1958095)) (node (lf 16712130775) (lf 8191020978444014092300) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117288054694580748428) (lf 7084369465202851627036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581241) (lf 8265042170506912530496) (lf 1581241) (lf 1581241)) (node (lf 16711950551) (lf 1130496975293464602) (lf 16711950551) (lf 16711950551)) (node (lf 3211535) (lf 1071957877390688292) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3440925) (lf 882809992917844030) (lf 548899)) (node (lf 10671579287) (lf 864776898818342940) (lf 10671579287) (lf 10671579287)) (node (lf 12685107373) (lf 1026940574693539904) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 134702523744288) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 95118293049477) (lf 3260753) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369281669) (lf 1117009267364134996) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 15302492286) (lf 1663171) (lf 1663171)) (node (lf 17248821409) (lf 138001058758704) (lf 17248821409) (lf 17248821409))) (node (node (lf 12013756563) (lf 981870486713761803) (lf 12013756563) (lf 12013756563)) (node (lf 103915460059277) (lf 1026938374864945204) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035209) (lf 15033417824) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944145) (lf 7674521149379438624776) (lf 7449944145) (lf 7449944145))) (node (node (lf 32437673631771) (lf 981901273039798283) (lf 32437673631771) (lf 32437673631771)) (node (lf 169328347742228) (lf 1116992771602710582) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728595) (lf 1103512759985618956) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 882806691967041556) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1071984267011932264) (lf 2483101701)) (node (lf 10625756967207516209168) (lf 8043744272225569259548) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823216705591) (lf 1116998269160849472) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1130496975964553252) (lf 14832853149) (lf 14832853149))) (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (node (lf 15503581351) (lf 15436447846) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 1008922873220038740) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099005867797004452) (lf 134703329247300) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 117108525670547) (lf 900818890849321012) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 12080627764) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 1103466580228128776) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 7010501413119470108680) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820755) (lf 123153758814219) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091751) (lf 13691732026) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1103509461987557396) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 936849887629803542) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 136349911810076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 864796144299262110) (lf 119860189937736) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 1130496976098770982) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 11879620745) (lf 1026922981701926964) (lf 11879620745) (lf 11879620745)) (node (lf 15503843523) (lf 123159664394326) (lf 15503843523) (lf 15503843523)) (node (lf 16577781927) (lf 1103509464806129726) (lf 16577781927) (lf 16577781927))) (node (node (lf 10256777044238822162438) (lf 12214951990) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362477615) (lf 105565330604086) (lf 4362477615) (lf 4362477615)) (node (lf 7449747535) (lf 1103489669972656136) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397525) (lf 6715425576528734748700) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416639157) (lf 1008908579568877626) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 1130507970141470742) (lf 16577716439) (lf 16577716439)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106507) (lf 3547567) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 12483657786) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 116561923784788) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297))) (node (node (lf 14026940553) (lf 3539321) (lf 14026940553) (lf 14026940553)) (node (lf 10994520702000933650442) (lf 8265042163909842763828) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1477237857751474184) (lf 15302606938) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1957999) (lf 1130531063778312272) (lf 1957999) (lf 1957999))) (node (node (lf 1319063) (lf 1008911876090232843) (lf 1319063) (lf 1319063)) (node (lf 3959840787) (lf 1026940574022451254) (lf 3959840787) (lf 3959840787)) (node (lf 6510223439) (lf 1130493675819008012) (lf 6510223439) (lf 6510223439)) (node (lf 16577650871) (lf 828750301761896460) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414157133615890572) (lf 100066027552796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 900825487046672448) (lf 1531963) (lf 1531963)) (node (lf 2040023) (lf 1130507970409906202) (lf 2040023) (lf 2040023)) (node (lf 3326223) (lf 8781442903887011250214) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1071961177267748926) (lf 1335429)) (node (lf 14966579351) (lf 9150485866255372320796) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 981890280339488832) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 1103489671583268896) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 14362706006) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 136353133084792) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1130511270421233712) (lf 6913024067) (lf 6913024067))) (node (node (lf 46731190509587) (lf 10469212171) (lf 46731190509587) (lf 46731190509587)) (node (lf 846773498580123812) (lf 119858847760436) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486230763019452426) (lf 126459139047526) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 860209) (lf 6272586614173472079880) (lf 860209) (lf 860209))) (node (node (lf 50031738740763) (lf 981902372551442443) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759956) (lf 8043645209526441345082) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 1071957876316946452) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 8191291228506517274698) (lf 4630618117)) (node (lf 12953329823) (lf 8265123215508996046876) (lf 12953329823) (lf 12953329823)) (node (lf 96114251527134608588390430) (lf 1035940077903855688) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832804045) (lf 138001058660388) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187979) (lf 3318163) (lf 1187979) (lf 1187979)) (node (lf 1035927981531652258) (lf 7084369478396991160372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 125358553677908) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 138002669437008) (lf 1892455) (lf 1892455))) (node (node (lf 14295474325) (lf 963869282075574283) (lf 14295474325) (lf 14295474325)) (node (lf 11879702699) (lf 7822257256844736544822) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 1103472077786349576) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 7674593206973476683784) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 15301853191) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 1026937275755954234) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531270608053633044) (lf 1103469879702585366) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 828750302701420570) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 6644080675) (lf 981883686356729908) (lf 6644080675) (lf 6644080675)) (node (lf 35738356162593) (lf 1008916276150272072) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 138001058676774) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 2214731785) (lf 3482023) (lf 2214731785) (lf 2214731785)) (node (lf 15637717129) (lf 7379562419573154644020) (lf 15637717129) (lf 15637717129)) (node (lf 126457663258818) (lf 15302574166) (lf 126457663258818) (lf 126457663258818)) (node (lf 7047274569) (lf 1103496271069052996) (lf 7047274569) (lf 7047274569))) (node (node (lf 14429642899) (lf 981886979388424203) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783085) (lf 900819989488533558) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 1130517864806744072) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186389) (lf 7822230220953321111580) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515703) (lf 125356808847418) (lf 1515703) (lf 1515703)) (node (lf 14967038163) (lf 1130517865746268182) (lf 14967038163) (lf 14967038163)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155211) (lf 3342661) (lf 1155211) (lf 1155211)) (node (lf 160531180961796) (lf 954873083708735560) (lf 160531180961796) (lf 160531180961796)) (node (lf 9445602264933595545760) (lf 1008926176989413466) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457250336) (lf 138001058709546) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816082665643) (lf 9150485879449511854132) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638012101) (lf 9150621008329054142554) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1130531064717836382) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805747849) (lf 1116998268757737479) (lf 10805747849) (lf 10805747849)) (node (lf 12148170899) (lf 1026943872557383734) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502259728) (lf 1103478675124649996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 882806691430170636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228128799) (lf 918836589034422300) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 13691781184) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711852233) (lf 1103503964831989786) (lf 16711852233) (lf 16711852233)) (node (lf 3211543) (lf 936849888703545382) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 8781559997477323096102) (lf 286725)) (node (lf 4228112407) (lf 9150422815860589019164) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 116561118134336) (lf 102816351084699) (lf 102816351084699)) (node (lf 2040009) (lf 1103472079396962336) (lf 2040009) (lf 2040009))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 125905692565667) (lf 15302492332) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 119860458668122) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 1130517867088445482) (lf 15101321377) (lf 15101321377))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654346) (lf 1117004869854494772) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1908937) (lf 1035953273654001760) (lf 1908937) (lf 1908937)) (node (lf 131407076245678) (lf 828739306377019400) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1515669) (lf 117661435084811) (lf 1515669) (lf 1515669)) (node (lf 12550824083) (lf 15302311990) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1103489670241091596) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712016057) (lf 828747003763834900) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335443) (lf 3195173) (lf 936859785516154954) (lf 1335443)) (node (lf 53328528777233) (lf 112160656048156) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 1035953271506518080) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 1103503965234642976) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 139271) (lf 3424599) (lf 139271) (lf 139271)) (node (lf 10847144907794593103878) (lf 1117012565899018330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1459212463588810756) (lf 1026940576035717204) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15369789603) (lf 1130525564072607792) (lf 15369789603) (lf 15369789603))) (node (node (lf 10182836931262867980292) (lf 119858311290970) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1433647) (lf 1008905281033994292) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 16644030584) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 6125039683181291503624) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 14630469643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307680279) (lf 864793391492759610) (lf 34638307680279) (lf 34638307680279)) (node (lf 14295916691) (lf 1103478675661520916) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 8781695095570539806740) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 15100813469) (lf 1026943870812553244) (lf 15100813469) (lf 15100813469)) (node (lf 106115691372719) (lf 9150539933640156676168) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034767) (lf 1103496268921569316) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1433739) (lf 3490145) (lf 1433739) (lf 1433739)) (node (lf 12416589991) (lf 100067638165556) (lf 12416589991) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 1117009264277127252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 134706147819630) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 125356406300724) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 9150422830154240180278) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 1130496974085505032) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 999900281473581064) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1032203) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925158) (lf 1026938375267598394) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1130494776001740822) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 828755800259641370) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989884648439812) (lf 3277119) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11476967587) (lf 963870387358842934) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421857) (lf 1035937873914544200) (lf 106115691421857) (lf 106115691421857)) (node (lf 122610245099679) (lf 1103496269055787046) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 828759099600830600) (lf 8486367063997741006900) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 14362329174) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 1130525565817438282) (lf 15638257893) (lf 15638257893))) (node (node (lf 963870386419851410) (lf 12483387450) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953460881) (lf 116560447045686) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 1130534357481406472) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386137229) (lf 9150395794262824747036) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515701) (lf 918844288031850560) (lf 1515701) (lf 1515701)) (node (lf 16711868629) (lf 1130491477735243802) (lf 16711868629) (lf 16711868629)) (node (lf 3293453) (lf 882806693040783396) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286731) (lf 3326235) (lf 936849889374634032) (lf 286731)) (node (lf 10805829783) (lf 8265006121918684200988) (lf 10805829783) (lf 10805829783)) (node (lf 9224218816401005428890) (lf 1026938375670251584) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558297154224275530) (lf 1130496975696117792) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369347237) (lf 125358554054740) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 126459139686502) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1130531061228175402) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403111059) (lf 112160655245323) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511147) (lf 116560312827956) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490495625) (lf 126458870415456) (lf 13490495625) (lf 13490495625)) (node (lf 909417) (lf 8559955857719852957704) (lf 909417) (lf 909417))) (node (node (lf 1515657) (lf 15302492171) (lf 1515657) (lf 1515657)) (node (lf 169328347856932) (lf 1035927978309894198) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322190992) (lf 1103503963892465676) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 828759098391920660) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1044949475108126800) (lf 1089541)) (node (lf 10625756950164884652048) (lf 116558702215196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956079) (lf 126456722931776) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305051) (lf 1130534359092019232) (lf 15101305051) (lf 15101305051))) (node (node (lf 253963) (lf 3440987) (lf 253963) (lf 253963)) (node (lf 12282290339) (lf 1867948) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311491) (lf 981901275455766612) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425509) (lf 1130534360165761072) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 12147925139) (lf 1409035) (lf 12147925139) (lf 12147925139)) (node (lf 7449485359) (lf 125356406194228) (lf 7449485359) (lf 7449485359)) (node (lf 981897982156300426) (lf 1130484879457419272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1666396739890462770) (lf 7674566185375712411656) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102814874558611) (lf 125359358738439) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437512784544503578646) (lf 954875283671515194) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 8781370837496880168982) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 12953329809) (lf 1117018062383415324) (lf 12953329809) (lf 12953329809)) (node (lf 7084410014100092207262) (lf 117661166649416) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701903) (lf 1103509463061299236) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1695919) (lf 3359079) (lf 1695919) (lf 1695919)) (node (lf 15637880999) (lf 918836590645035060) (lf 15637880999) (lf 15637880999)) (node (lf 15503843529) (lf 9150566962934502342742) (lf 15503843529) (lf 15503843529)) (node (lf 15504007335) (lf 1130514569895690302) (lf 15504007335) (lf 15504007335))) (node (node (lf 1237015) (lf 981884780365135883) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 8043645207327418089526) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 138001058430984) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 8781532959386884407304) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635348) (lf 1035922482765021212) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653868811560468630) (lf 981886981804605498) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038163) (lf 134702523662358) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 3440961) (lf 13490069641) (lf 13490069641)) (node (lf 12013854883) (lf 864793394579767354) (lf 12013854883) (lf 12013854883)) (node (lf 106115691323553) (lf 125358554316884) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 1103509463195516966) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 1044936280432230536) (lf 918844287226544180) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1477237857751474244) (lf 9150593986731289870426) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 15638241481) (lf 1130534361910591562) (lf 15638241481) (lf 15638241481))) (node (node (lf 1237141) (lf 954868679756480523) (lf 1237141) (lf 1237141)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1130488178260787212) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939732) (lf 7822239228152575868956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 8486403099391829803072) (lf 16711688377) (lf 16711688377)) (node (lf 1843415) (lf 1130500273828397082) (lf 1843415) (lf 1843415)) (node (lf 3244303) (lf 8781532974780047196196) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 936853188446388286) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 918844285615931420) (lf 12819095707) (lf 12819095707)) (node (lf 12685107357) (lf 8486484164185122619456) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287405265141786) (lf 138001058627616) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 112710479093893) (lf 3342673) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517413499013) (lf 116559776301140) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 15436709990) (lf 1728707) (lf 1728707)) (node (lf 141302345375905) (lf 1103486374122078256) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14161240211) (lf 125354794778635) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 117659824472116) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 1117015861346893920) (lf 15638012041) (lf 15638012041)) (node (lf 7449944113) (lf 5903651732698609958920) (lf 7449944113) (lf 7449944113))) (node (node (lf 32437539397651) (lf 14227767303) (lf 32437539397651) (lf 32437539397651)) (node (lf 99517816152213) (lf 7379562422871689527354) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 936849887495585812) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 8781587032269226901566) (lf 4630585349)) (node (lf 10805829789) (lf 8265105201110486532124) (lf 10805829789) (lf 10805829789)) (node (lf 69823216672815) (lf 954875284611039304) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 1103478676735262756) (lf 15101305045) (lf 15101305045))) (node (node (lf 647199) (lf 3211615) (lf 647199) (lf 647199)) (node (lf 15503646887) (lf 16644407416) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 1035953272848695380) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003056068993060733092) (lf 134703731900490) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 117110136283283) (lf 112162266054667) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 1116991672091082804) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849541) (lf 1130488177992351752) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 7231862342004387381256) (lf 2007251) (lf 2007251))) (node (node (lf 120409073901723) (lf 1867783) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 1117004870257147962) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 1130531059751780372) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 999900282413105174) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1335331) (lf 10470015004) (lf 1335331) (lf 1335331)) (node (lf 864796144030826654) (lf 981894678385999944) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451407) (lf 1103478676869480486) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 15637815461) (lf 102266661453876) (lf 15637815461) (lf 15637815461)) (node (lf 15503909059) (lf 9150593984532266614870) (lf 15503909059) (lf 15503909059)) (node (lf 9076870068535266394278) (lf 1130531062570352702) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10256777044239291965446) (lf 112162668757003) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362477585) (lf 9150449851752004452406) (lf 4362477585) (lf 4362477585)) (node (lf 6375989323) (lf 1103492968507588616) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 6862999529118679597084) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 1035953271103864890) (lf 12953526455) (lf 12953526455)) (node (lf 14967038103) (lf 1103489670912180246) (lf 14967038103) (lf 14967038103)) (node (lf 3227913) (lf 882806692772347936) (lf 3227913) (lf 3227913)))) (node (node (node (lf 221195) (lf 3178821) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 981890283426496576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197630113) (lf 981902380201885782) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 1103478677137915946) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 1342097980609806346) (lf 1026930678283436084) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12101532530700077006856) (lf 1117018066544164954) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8523735143) (lf 1103512764549021776) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416376969) (lf 1008911878976176192) (lf 12416376969) (lf 12416376969)) (node (lf 12282405043) (lf 8486484158687564480566) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1103473177566429196) (lf 6510223433) (lf 6510223433)) (node (lf 1117028512710705334) (lf 828753600296828940) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302559) (lf 9150404801462079504412) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 954875284074168384) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239497) (lf 1103489671180615706) (lf 15101239497) (lf 15101239497)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 936856486981271620) (lf 1597573)) (node (lf 14966841503) (lf 900805695837372444) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 1026943873228472384) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1130511269347491872) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7526974222789667537028) (lf 3473749) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8412526040113556504708) (lf 1008926174841929818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8043744303011894837332) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 1130514568956166192) (lf 6913024035) (lf 6913024035))) (node (node (lf 46732801122323) (lf 102266124582923) (lf 46732801122323) (lf 46732801122323)) (node (lf 792728653582860428) (lf 9150566944242804670516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1486237360290619402) (lf 16644866168) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 663601) (lf 828747002958528520) (lf 663601) (lf 663601))) (node (node (lf 50031738707987) (lf 1008923970718318603) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002839869819446395028) (lf 8265006138411358617658) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151123) (lf 1130493676355878932) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 7674728321559367811092) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 8781695128555888640080) (lf 2483200005)) (node (lf 15100813471) (lf 1026940572277620764) (lf 15100813471) (lf 15100813471)) (node (lf 96114251522628260181950494) (lf 13691846728) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1103486373316771876) (lf 14832803997) (lf 14832803997))) (node (node (lf 1302673) (lf 3342687) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 7822239241346715402292) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 126458065109076) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 134705074077790) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12147925125) (lf 981883680853491723) (lf 12147925125) (lf 12147925125)) (node (lf 11879702695) (lf 8043618185729653817398) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539944263818) (lf 15435874315) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681532436) (lf 1130491477466808342) (lf 186922681532436) (lf 186922681532436)) (node (lf 3252619) (lf 8781370839695903424538) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 2886000675) (lf 125356406571060) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 1035953272043389000) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658223678075989245982) (lf 1103486373450989606) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (node (lf 12416589961) (lf 918839889179967540) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129730) (lf 125358687895638) (lf 126458200129730) (lf 126458200129730)) (node (lf 66527500755017) (lf 1103503967650562116) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12282224791) (lf 981886982677020730) (lf 12282224791) (lf 12282224791)) (node (lf 12953460911) (lf 981896881167351862) (lf 12953460911) (lf 12953460911)) (node (lf 1712335) (lf 1103503963624030216) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 8043591149838238384156) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622839) (lf 126456320278586) (lf 16711622839) (lf 16711622839)) (node (lf 14430134423) (lf 1130525562327777302) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 8781587015776552484896) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1269899) (lf 3375433) (lf 1269899) (lf 1269899)) (node (lf 160532187619332) (lf 125357748748360) (lf 160532187619332) (lf 160532187619332)) (node (lf 9445602264933595480224) (lf 125358956970074) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 193520556703776) (lf 1130507971483648042) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 900818889976905780) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490495625) (lf 1035947769519194202) (lf 13490495625) (lf 13490495625)) (node (lf 8523735087) (lf 1130534363252768862) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458901) (lf 105561572507659) (lf 12416458901) (lf 12416458901)) (node (lf 12550856883) (lf 8486511180285328752694) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1130500272888872972) (lf 114912858317001) (lf 114912858317001)) (node (lf 25233924214) (lf 936849886958714892) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375612447) (lf 7822257242551085383708) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 1117004870659801152) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1745097) (lf 1130525562596212762) (lf 1745097) (lf 1745097)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p39068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b43db87d301be44d48a7800500c1453e02e8151054a453640088d5106545260a88061228b1fec89ec8f70fa51fde47c87f6832b1e2c55284531d22065455c513b88d63b22485c4691d911f0e2af80d088a71e34040913a832b114c22d913d228a06543c5807922923bfc48580c1018e033c193834b068239d4757805d0f85242e03c845b0f1a11641d283b7078639d402e825f06620a9441688310f6e1efc41f87ef12163abc8a68358921706541b3846f1c5e242c068854f0ac202ec0728ef8921738bc3c9879100fa01fc6cb81f11c0a0724485514980f2114c22d913d228a06543c69121229211641d283b7078639d402e825f06620a9441887bf0fde02ec069914d08de38bc06b80e51b2e3be403e912d01a238142ae860d1ddd45363c9878f1d5e120c06f81711acd4526890878b018e033c193834b068244b473a8eaf1c0a0174895860d224e03648a48eeea29714d4297445388a644f28a4c52f1df214d46cb513da28a06543c6878b1bca44f477f914b08aa033c1a386731d22171c8a4911981fe041488c514ba27a3bfc6f2805b228a06543c5845b2296030406380cf064e0d041a38eaf1d2201e43e1c7c3224e38bc8348ef8a29745143c6914ca10b020c842513d9bca016c8a281950f1a1e2c8908655223e01ec3068e0500fe070c89e80ff1d22452422d914b229b11641eb8ec8a29701fc3c5878d037e065406080cf064e0d0475787c3225638bc06c81d71b2d452602d878d08a211541d283270696056473a880304be0a948a3c7c71069447e3c5911ea28b1e2c10f82171dfe38148a1c60d223d4506072822ca27f20d405d87c70fe5114e3c6845308a144b63c6878b225944f63c6913b868e0c1a89cd0691dfd065689a8e2f032a38141008de51d9244de3c683b708d611420cad1351c5e07dc05780a90f1a1e2c03f81bf03aa07140eb8db91b2e00e404387e10f76210489a8e2f03ee02d4054878d032a115422d846f06b23aba89ac1f70f1a1e2c0fc81fb1c0a3794899c07f225944be12f82a4832b07dc3c6878b018e033c1a58341068e44bc73a8eaf1d223bfc12f866f032a11448998e050386043c6f281fb0d0e38ba899c2012263114c6f2419583ee02d405780a90f16116c89883591c0a20fc0fc87b71c5e20dc12682f5033a06544e551318f1a1e2c0df81c3049a043c71781fb1bc944be3c6878b041208146f28e05225b043c0e1512b86b202ec41f912991ee1faa893c78b01ce0d6441f87b70fd602ec2a8911e8f871e343c580e306b220fc42287b70f861fac41080bb22423bfc33786750462071489281bf1c0944960e281c7039236e46cb912380960272890c78b0aae447e84f8eeea23b1e3405f88db818211623e5c7cb11b5446e2418454a0ab41543bd5119a22a381288bc293213944563c6878b222701fc0e150598eb24162888c3b51d91114e1db8ec888a3114c0658450a21f1e341a7870d215b033422a48578aee1b8485647cf8f9e215a867c391219e2162138c26f04e21d3285bc41d0c8242da886c5bb221722843bf87cd8f9a23ca884c75921fa43d687a88fca20f0fec3968610a20b058c1e5510381221532880c19b039d43fe450836f0f9a213c1c850fd8eb21eaa87dc39121f323ac425c8fb109543de475877ea1df1d5487747c991da1f24437845e914b229487ac7d111d21dfa879c5970b7543c63b385c8a1df0ddc1ce50ed82360e42875c8fd0fa221241c850e98e5a0e42873c7590efd4396114867aa1c71f4443550e18cf6165c46290df913a16ea86ec5990c21436e3b287aaa1b3105c09d90d690a723fc42950d78e9e0de41f5839ca1ab226c47d88c2a1a71674308484d909a11843e4886ea1a323f4867c8ff109143361b68390913b23bc44e48ab915623fc40850cb822e04543a648b19162232442f50c99132431e47f88aaa18b1f2442a83aea187172444c90c191fe229285fc78d081610341c28304a17b205485dc8ef109942e63208091049607c285bc249012207c285ac41d0f4142ce1a38302a1630d1418250af8c7a12ec2a250ad8ef642ae33c859391da23bc46245898b12030c2c946b38ea21aca854c765085a0eb2853c5970b71429600d80290989428e20590990102099c1a38304a143125434b509f8106159424a8530a13b1d541f184190735323e64986db191d426e41688f7107d103e3c68415081d42663c6840ea12f15ac10e85e10cd5218e47b8862a12b106c3d0509389ba1dc426d509191aa2002847c4dd211b1b14364874ca117104c1bc839aa1130324016426b84d209ac3a650878aca136a842c5670a61420e2b780d0a10318e42a4507f842619aa45ac8f7116941f631c854c94f729ec20a8ba4a0f71a2483cc5610b2141de0658254a0eb1e345f1507381ee0da2838c3430e151a5e04185650a551a3e34b868f0f4141be6ac860d1ac141b62af84f90cdb123426e46698cda0334334506b8abe0a72834c2130d12158433750678abe141426e50658abe141426d429d8a0a1642144c29d051200b2831c64108461e82830c6410f41417e31c87a08caf195c30b85590f4d41763699046a0b7043408b81eea0b31df482bc7a920ab23a4829c8ff11f941463ae877ea09f045c0de504d8ebe1dfa825c5a50b4e00b2824c373084e0fe2823c26d068a0af2822c6450b3a183a821c5771919) (ReplayFast.packedGroup 6 0x36401d808706b21f8447c8840908f020c2ae80d0814f029c16080a7069601f40cb81950f261e3c3c6884703ee087c10d82170422120c22883a5058637448c88e94a327463405d5191a30e45b28c4d1890175463e47387fea31b1ffc8c5c8e70fdd45b66a7805b065e037c6f9916d020a46263f89139a1220542423c34b2236029c03e8197032a1e4c3c7878d08aa1164068845b09060f0c8bb91388f8f1f1c4235139a27215ac8c2d1851bfe08246dd5185840208146ef51399d2a461c2a7800b0abe0b0c8c2400b865e0d64895883f0016016c3db91391b91461e03b80791bd9461607380df1ab9029e1a5807d032e06543c9878f0f1a029c22a845908b60ed41e1911b090603448bb8e7d1ba23a546f98335040201dc2a7805b2256039c8c1c55f1d7946066f782011b9945fe03e81e12245367e47b87fa814f1e4c1a5807d032e0c740ca80bf03ee087c10d8217042244f403c8335014e38e46e18de91c123934071855b22ae01f40e281c7013a012c6cf40a7832a0d2c03e8197227a0cd403c82110436087c0fb80a71c263734753855b22f645fc6a5515780b6455a8bfc2cd1d2945ee02d803501ba45ce030914f817644a689487d2814f06541a5807d032e44f412d833500f2084410b821b043e07dc0668793063a1e34053914f076a114422d8359107e1edc89cc83705ed029e03e878b014e038c07391391c4a452c710516d9ba23b0402d855b0175453e03e878b0e32374475e805b2272452c75c513d9cf239f4167913b8e2e3a3a406c8d5101944e619a80790f16156455282f710721eec3f680bb01c6379c3068e28a2371e4c3c7878d017e03ac88d5135866a01e474f8e211dce038c898c55b2255065e3c69134832b1e4c3c6819522e601f40cb80b5069644c418e913584da0c2a898c0b51b723b22893c25b00f214fc29a8ee31dde010c24380169b731e34234890b876a114205ac1971ca639d412c805d032a1e4c3c6890b015202d40fb91351c5e45a4757831d068e116422a83a508b6426a485c1971ca639d412c805d22e601f48b681950f1a36e4757834106223a4403c8331224e242c22c83a5054a20c447387ef01a2153c05d490b832a45cc1888e91066201e402e878d043e3bfc89080bb0fde1efc418912f074a242a893c1951b723abc8b48e2f0f1a03746b39127043644c4485c90b08a144c63a2873b05be0f2a893c3410f1a0d8422a4db9832e394c73a825922e601f40ca87930f1a0d4c18e83470616009c8a98e0500ee449c6dc80e31c5e45647645127868e45cc03e916d0a9e4484068821f1dfd36e6195805d0f1a02ec89587ef08b61efc2288831074a0a920cbd173032a1e3418983171d223abc03c8329032e07dc10f821b04223bfc6f28e2f2242016c07180bb0fde1efc4188db91cea44ac897911188b60e942284db9832e07dc8b9819506263a4403c83171d5e0ca410f8eff2242086c6f2805b042238bc07180bb0fd61edc41f83590f1a116c8888450832f45cc0ca83171d5e0c4c748832900f21e4c3c7878d1b7207148b18e05032e0d2c22c8455076a0f0c22d84831bca0b0c02d82011ace037c88c41979d92065c0c68e2e832f45cc0ca83171d5e45ec6b380df06263a4473a825f00ba36e40e291631c0a01348b6807d013e0ca403c878d226a44c4228845b06b2449c41f8ef90f6e14fc29a87b5106e3b8c77782f5006e121c0cb8016905b44f441651198f16449c8958ef9224244e26dcd173229e38bc8bb8e0522760e948bd8d6700b2065418b8eaf06263a441948db90f6e1fec416912f1cea0f0c6f2911922a308040a84db9a27645cc0ca83171d5e45ec6b380df00b2453c71783131d220ca43c687450e761f4c41f806122a20d64019845b1b7211540bf917d86960f2a8bbc1d722c544ee8a78e2f0f1a44ec228515180b205a403080331b71453e8a7917b1acd453e8b9819506263a448bb834b1cea097c18b8eaf065201e43c6913108a2116c8a85131a2e6065418b8eaf06263a4412f8329074a453c898517b85b23b2284dc35921360a928bcc8f7105945de1119173032a0c5c3c9878f0f1a116422a83d7090545ce8b980c522ed45ce6cb819522e245a471780d700ea1e4c8b98e91064645dc10f821b042e3bfc6f28e050392016c890913522aa02ec19882bf1ce945de0ca917106821e344858454a2eb23e440451739b2e06548b891691c5e035c89a834100ea1e343c5830d0616394c013802b0076454c70281c9010e1f7c3db880722e61154066821f043614c477f8de51dde041430681a2a2e7065448591718f261e34190832501020d1c8b7516d832a1e4c3c680bd017e030422a836522da0c84192916f84ce0c2a8b6c1950f1a02fc060845506ca3abc22d911d018602f43c9878f0f16024c07780eb01d214bc77c8e2f0906359c7779135076a016403d8e750656449a8b5c8f90fd945a6108878d0682459e2378454a2cb206c1175155820a016c8aa51638f1a1e2c8b0c07f037d449689281c900fa365a8afc7930f1e1e34228915d88b20d04241515b8f6e1f4c03051598f1a08442358454a2af041405d91558fd61fb43f787b70f761efc40d88090ffe08bc0d1864502a5454e10b9114a2a3038c89a805d045a206c40f87b70f7e1fac41687d701760a9c03480610d7a15cc01b8ef920da3b8a8a7c05d054a)) (q (ReplayFast.packedGroup 6 0x11628f2d18b1be544561848307004e032c88a51e389d600dc03251e184f20fbc1f18d27166a0e3c428887511ea41328efc85110ea23d43bf4841842a21028eec34f068202928edc6f70329471e10b88410e8a1cec3c68353014a0d3c8d68459238e0f2a8ecc373086a0fea8bfc0eb22fd475e1a791d58ac61c2247ec8ff11fa43f2837d06f1a6d474e2b78708a3a30d3c8e7c56d0e1147362b180d0a3970ca41958e54a3931af438251c7856e1c12887c78d08a20adc88751c58aae46021dbc78d04360edc22c512381d23a726cec10922a5366e05f80c5224535be6ce8d9b1ad6071c6b74d9b839a07246cd4d9d9b3a379c0e58d70a387033438451ad8f1a46b28ced19d1b7607e46df51c185ee02ec8b58838a37f23dc41b51bd806201828ddc78b213e3a128dcc8e7106146de40f91b591ce1f5a8b8c78d00e601dc03c8deb1caa085c8b851b38f1615648c051b180b602ec8c68158a35703fc08291aaa35f23fc42c4ef58e321c5c77a51ad88aa0f5c22c51aba2a637aa8d4c0cd08b1469e3c5909ea34b038c06f8d3aa34730bc8d0c6f71865462e3c683ed2315467e87c877c9c5b0b9438b8e2ca33b07ec1008de6a3371c6475e519197261bdc5c650fba1f61df28c5c3dd08a146163c687450e7608448ac83cb08b1460684f8e64a2db23e43f040a5832a1c4c05247d18fa223f43d55163802a14828afc04d013944d603c805d04be44d4059514b91f220e289ed18b106144e602e80b2a25b15ac89651378fd623dc3ef4e9d80fa011404e4bdf8f1a2f7a6fdc7930f2205c40b581ee8f7f1e4c3c88045008e07ca3ddc55d1bf51ede3f780ba84a7095c18540b384be0a9a052c00b032a39640598253014a1edc10d91911cf21eec3df825f00fa0ce474e9135a30a20ba74ec21b067244f41d2817122bd1eee72c821b232239e412f80a500fa0ce402e878d1a9603740708e131d4644dc177916d0f7620bc89e82a7074a1af422c80cf0a06176c2704dfb80fa1e2c8a547b784a602a405981950016396419c805d1b9a1edc8c88e7904be3a746a580dd1c2645dc6fd8def054a446e082913910653a7600581951d2a1efe72c87430e761ccc17282d90dae3aac35a86bf1a311ede6e6825301a602a405280b3032a3b140058e5906721d0c39d80cb042e08446f78e13020a039406e8ea31a961efc89a82d90dae3aac35f87b68f7f1e4c3c7878d0e8a1cec1e5848308a11ede022807d00ba1e4c3c68e3904b20a9c41787bb0f72419c01584850616005c18e8043014214fc74e4253816601f40ca8ec50016396419c805d0f1a094c06581f70436085c1088def00ee02ec3f787bf10623a5489a8eab0d7e0a9c12b825f061639e2129c0b300fa002c72c81952302464473c911b019e094c3db916284a7097c19c805d0f1621046f78253054e427c74f912d1d4e18348ccc6f71a0544b63c5919684a721046f78ec50672017441887bf0fde02ec89682051c26094c753511b801639640ca80b3232239e412f807d23023b1419c805d0f1a1d1439d845508b20f5c1d2911b07960a940688841106237bc3df87ef017608142b58ea6a32301f43c9878f0f1a1d1439d8347060e0c4c22a845907ae0f2c241817105cd46063c6807700f237bc73c9171a22a0d1c013830aa2c73b1419c805d0f1a02ec3f787bf106244f41d28dfb08b23a541a38e7904be0a9c35f8eab226b0b6c1729134a27b01743c682a5225e095c73c8347061537ee3c683a51bf611423dbc07d225a46048bb8e1281670654762800b1cb20ce402e878d0f1645c46bf845300ea39e40598451227a46443db80bb08b2031c067912d1c2646646e691810412458c753824d0cdd44b60fc81fb1bde44b46e651998f1621046f782051d4e465e2f08672a323097c03a83390fda46163dd916d90720bda89ec0b30f1a11446bf80d71c2637ee2358e948167002c72c917108a639e412f8d7f032a3b1419c805d074a0a9441887bf0fde02cc3dbc07503ee084405d80d71c2502ce3db8ea31cb245c42298e7904be0ce402e83a5054a20c43df87ef1afe01d476287450e7602cc05d80d71c2637ec0534ec58f16156484f8e9e9bf735fc03a878b20d23a9c2ad80bb01aa05c46a540b38f1602cc4208def040a07e475390691c251ede72c917108a639e412f833900ba0e9415288310f7e1fbc6bf807501b6155405d81f7016621046f7820503f23a9c3db8e12908301fc89647b780ba01d42aa833910621efc3f780db017607dc2b582538f161a1c33740b38e8a1cec053c3dd0795002e0ca878d0696029c89e800b03ee115422c83d707863a543c787930906116c0fb80a9066a01e43c58d8306b220fc42087b70f7620dc3f080b320d246148b181c5010e001c17b40b383ee1c6438b8ddd1dea08041628dfb1c92458c0e291908017065489e80a722e2114c1a5878d016608448ac845508b20f0c74a8d8308b61e2c005854f0aaa156c49880d101f2094c3378ef081670d2c3c9878f0f1a02cc241845108aa0e941e1821f042e3a5403c8dd10e2e45b41688ec481670cd403c917108a60d2c3c682c1076a0b34228845908b6087c10d80b3226a002c6b88d6d1aea45ec69551359c2638e46a5917b1b99002e03c80d9001502ce3c580b30ab2427c89a513d814e45c4229913d032937e684f8df8a32b01840028150a323) (q (ReplayFast.packedGroup 6 0xaa491686bd0e1a3a42932c0dd248607dc065914906560cc46f7922d1bd9498e92181c5029e07dc02c878b1bd601dc08292190ffe239c40581a323021d1439d860d1cda087c1e792011cc1498602c9172a4bf0ccc1948e98a4b7496c92ed09f1dcd496e06680cb0ab2494c77f51e380b2478a8e2c78b2389496619d8e90a4af45ec71a5255819a032c929c6d30e19494619b914884a7032c062878d225e0a941298e0ea29301648ca88bd106a0a9400880072291465602c87db10064652927c55b224144f689e82aaa49b1c24717524b8f161e345bd8429167d492684f8e20a48f02ec21e87f110cf235443352459c1e488470452438326065a920c7091bc9456e8ad87eaa47f48b46b6523d8f16155c84f8dd8a477155c05d52399d320ea46e65237820a080403c83f70752068490c9235a31e202a919d201174545ae00b80bb22d61ee28b7c21b078d38e63c68e391cf202048b7522fa45e3812910c267244148c60678590a45f0fdc748487b91ce21ea916c07d0f1a0c44183522b8a9e46cc73a922986861c2289bd1370175489e3f680ba92171e344855225810244a2911d1c708c5360e0e281c922be360a910c78d01020c34184521fa36e08b290ec05901aa021c031921ba36a1f8a90cc10502a1485e2ce86450c21485610b921386821152908c07905e9483e214845ea41b0cf418551298f1a44a242dc8fb10b5482e02c80dd03f608b40a89207a31e207a902c89710d21fa28f4c8bd0fcd476e3ac864910ad457e03e80ed062e457a8e3c84110dd44a61368345061520f641e8017117a1f12887c0bb2252018a0b6c7930f1e05b40b4847c8f9b1f3445045938b2619ea5c9c78d08d21142476c7590ef922b6480889b91f622b2420c8ef11d91f863f980ba88a722a44648904838723ec44d41bf86de0e420cbc78b0f1a114c88791db238e21045c98e991baa016c3f08e1b03f606fc06580cd04323b4c0e18e7f0616065c01582671cc214c4720832b1d9e01ec2ab917b1d66354c38482e51db2478638b8ed68387070c41bc7091db1070e2ad91e8837f21045c98dd50fc2386c0fd805b1d32476c3c987910f161e340e181bf004e00a408481f5106e39fc8f091cf1db247a42a785590a623b3a8f4c32900f2038c05d87ed1d661c5c47c8ed710720b3c17b825f1cc1478674c8e7f0652033c8f0834d1cc247dc89a51e19d323b641a891779d661c5c1678ed6906f21046ea81fb0f161e3488a830b0626026c0678327069239042978ed91d9e01ec2ac917b1d661c5c6a982e51dad1f868ed8b931082375402d8e990f161e3410681c3037e45dc0138029021207146c28daf00ea036401c80870fc21f7c47c88f70fda20dc8f0830b019e0c9c1a485311db23b3c38c85591da202ec83482091da547866c280751d3239fc19482f704be096c7308e4105823aca871c30b1cfd2e4e42087930f1e438c90291e923fa11ec23f83e3041a45dc192828f240e482c59a8b9306de4782905d207086a2e1a903c78d17b148168ed87930e8a1cec1e783c90566065c16083d7063a4812871d1db0f261d1439d845b240a48041e783c90566065c871520188b61e3490051c7a21e1e346fa91c72416116c900d207240241d2905c78f0f26114c8878df5238e47948fec78d23f948163c68a75157210a453c51fda40e2e8a8f4c78d241629d28f2c3ed08f5476e3c9808100fa0c8449851c787ba37ca8d6c3dd078d468e02e878d225e0a941298deca21f114c8e350e385820c72229c7450e761e3487191dd234602d442091e9042e46b422a83cb06c20adc38291db156902d6871878d016a11442348df2816b468c87191dd0e661cec3c7910f06c211a42298ded016a0b2c15b87891c062ad436d8ab6816b37ac19891350d7a1bdc38280b4a21f438c8ee87450e761e3422a821b221e462c1e5510f8f1a477422a821f1bfe086c6dd81f7018a45a46f382bf0592443c0cb8de91a6e06546f691870ab60cd48bd51a3a1c6477439987450e861cec3c68ab906c2114422a821b241a468c1e550e3a3ca1ccc3a287430e7647f46fa920506c2481c8718429241a0f1c8d1c2bf0596468a906c7330e860b4c17091a38d6a3482871d1e523fa37d49028361240e0d6c3a2873b23460adc87183c6a3471c148d18e04a40b47f46fa91e50e661d143a1873b157210a421a8a7914d60f5c1e382bf05961ad455751fda3ca1d1439d884123fa0b1c1e79205240e0d84905cab9241310d45355207a40e109c21a8c32a40f2e4c2148b54a40b1d0c39991fd05a60b8435a88410e8a1cec16383cf21c62e1c8f2835306e621641fd50e38e861ccc16982e10d6a480c614485988be438c42c520386c22aba8fec84123ca1d1439d83c923fa0d8455c920314d547f63a2873b079247948fe8b551866480e21a8eb2a3fb1d1439d83c923ca3acc2148427172547963a2873b0f1a41d453a836106b62e8c8f292051082480c1e491fca4071e3439987432405481639987430f1a37cc901c2d305c21ad45ec51e58f1a115410b91e4a40310b45a251ffa1f20e3a8fecb45085a3aca8fdc2fb1076239c41891f9816647de35e8702a38f471c8f251f584360f2a8e3d1dd042e471c8d68e94a3e71d8c32687aaa3e30dbc1c751ef8aae47b68d38ecea3d73b3c2ac8ed8a22b01fc3c69114a3d31e348ee91e7842e) (ReplayFast.packedGroup 6 0x7dc02c84752472037c19591ab22623b628d5c0cd2237032c3844e338196053c0349243230a379c71980cd0196385c234924d0dea02926c1c069029e490c0658d83223637d48c28de6a317084c10f8e1aa23701a46c1845b1c66446a8b8c4dd22ab1394032511b9c3639060c68eb291c323ec470872e906f438c082807703ee01643c58837054a20d445e87f31006056484f8ecf0aae183405d8b7b01c21934768869316e520de06680cb067220da719c2a900d2053c06680cb0f1a461422883a51b5e0ce49264daf80b207dc88d82529b473b4c8c28e289b07053c3a2873b084a0f3c9004d7984ce0c92043c077066e032c06280590f1a0fdc0cd8e8b061648b412b8d91054a0354018808723d220d25c9cdff0426379a5a7c693169314042c84b418f1a2d24324823f16810aa6034814f2486032c3c587450e7637ac706918504260f3c7308e6d05521fec30691808ff71e2c3c6924b084e10b45e742a9819603341548d8287331e2c3c68b4f183a10d45ce42a980d238341098e6d0196053c8c28e61248637ac3c687a5055239541fb823d174d0aa60348e0d042639b4065814f230a39843d2833b238a490c6f5807703ee033406280590f161e34185802b0a6239943068c1d1cba11d472c80df225501a6034839905521fec6bc83a5172639726bcc7fb00d20e64154821f1cda47148d59171248637ac06e81f7019a032c02c9219241620040e488d51af21fc491680bb1caa0cd46c1c7091ce91fee1cc80cd01961c2405242a98f1e1e3415483a508a21e4c11187fb2316120a3fdc2a9074a087c06e924303ee033402c8b931be63b0403b81051b0638f401a825908721f4c3eb88f711ce1ed43fd881f002e054c11984850b8e19dc75e8d9b8a02136a6c1d2431be601dc06e81f700b248846c18e7d22aa0cc405d8557234e3ae221cc05923950e6603480dd248607dc02c8399087249c46cd8df51d32041490c920b0ff607140e488f724ea36143e9806322be00d47204d9b83ee0e6421c80dd24a110e61cc924300d203740fb80cb00b237ac73081052432499490587ff1af207140e388e71b4621946cd8e331caa0ccc1d5c3f708710e66111814f24860884321806901ba032c02c8daf1bd639841d583a724ca35e493681c5038e368c6cd8e33237a490c6f58e611caa0fdc1998da31cba01dc0fb80590f261e3c3c68e5908fe0c741cc8acd0722214443a89070f1a2e9c89591b30f4d38ce02c922d06263964719832d006a0d6403091b5108549b69328d79248637ac03480dd03ee032c02c822d1bd2208421983f711aa3954422922d06b23962932d2431bd601dc03480dd03ee0724116882111aa1f940188086a37b01dc0fb80cd019648b48af8e551c660ccc1fb825b05ea1c2441c8e7511f246cc9134de9820a01dc93281a09b5f088c92180dd03ee033402c87930f1e0ea46fa8eb321c601dc0828daf038a49b4116847f103e239c3de87d70ffe054c2e38de900c6005c272848509b537a601a82d31c8136be92183a91bea01dc87180dd029e07dc05f80c500b249d46d78ed124f200bc0188035006e36147208ecd013e457c29c92391d9e0cac2a8912a80d303740a7924303ee02fc06280590f1a116c6f483a508a246f41d48df500ee49b493a90e31b5e3b4493c802f006200d401b8d851c823b3404f915f0a7248e4767832b0aa2453c0345279a48637d4082807701ba07dc06680c500b21e2c03187d311ee1ed43fd801702a612142e385311d9e121c766927789f6136a6d7d275248637d408280770446053c11080dd03ee033406280590f1649dc03187d311ee1ed43fd801702a612142e385310cd23b3c33a8daea4ef02fc062802f006200dc6c292791d9936be9218df500ee03740fb805900c61f4c3eb88f711ce1ed440f8017045e121c6d78ecca1c7032c062878d04ae097c87152758446053c92182210f1649d476885d324ed49d62e992749b5f02fc06281c7039236bc6c2804b24f314fc04f52778d0619a2936d2430f1a0e9422883a91bea0414111814f044203740fb80590f160714936822f103e239c3eb87ff24d2054c2e3866924ea1a0c768527589ca03342748ecd24e7123426d526d8446490c3c683a508a2053c110878b0cea174c334526981ba499e02c8068a4cb1e2c405880911ce23e43ff881d02a6498e11785c70cea19a28dec45b0f1a37a41d284510446490c3c987911cc2109c2168e5d237a48ae0c381eea37b490c6f5878d1412071c0c38da29bd3037492181f700b2498c1548deb00ee48643fd880111ee23543e987f11bd202ec8de8e33239700d403051bd81ba02fc062805900c200bc0188d7922be027472c831323954656018926c9bd34714736821f1cc211749158e588553037492181f724e246f46f782a91bd248849338dec8553037492181f7019a032c02c82592292465419c88bd1c0a20d415451bd83ee49c493280dd00b248643fd88f70fa649a48de8d7ea4e303741959148a4d301640fb92191002235441987fb11ee1f4c06e80cd019649a48a480610672001c01a926b05530aa4937c6bd0e1949b60e48086a4d73a449108e52a4d307dc06e926786624522931d2630f261e44111924303e2499602c81f724ca48643fd88f70fa6200446a883301ba07dc06680cb00b24524030832b06620ce400380351c72)))) (q (q (ReplayFast.packedGroup 6 0x41489080bb0fda23e44049143034d368e02c924300d22e4c00592250cb2368c6194dbb8f1649726d7c78b1672156c6d74da3a30e1e2c0cb8da31c1e084c74587a51a0618348dd4da383ee1e2c1fb90750f4a368c17c883911f21fb405d8b391b5f084c92e4da38ab235d605d87ed11f220e417c4c33a44a461c0fb918b1bea39fc76991ef01761fb447c8839110e47b43068521002a0bda5c9c069019a032c384800b172611748bb8ed8972701a406680cb0e12002c3c78793044611fc912865924861e346198b93245e2e8a5c9d24300d248948c381f700b22e4a619d24300d248948c381f700b23b645c9d12b0dfa30ca5a0ced3043a3752537c7eb0175209622e83f714dd196692f832d1cfd01a606680cb0e1201a2043c3f7179101a6034821b010e0eae1d58339067639821d5ce75066e3b62043c3ab00d2086c043924303ee032c06280590f1a196473a8e051db23bfc890807701761fac47b882516823a44185825704ce394c01a827c9683490c702807703ee016489087e781761fb447c8839048119661d580690436021c921878b0cb239b47698dff0fce3a2c1fb8b4116b3156492e4b418fce3a2c12f92431bfe01dc0fb8059017620de3f688f910720bea3f3d2431bfe01dc0fb80cd0196031402c878b0f1a0c2c015825704ce14c47268ee7006a15645a04659875601a4107821b0f261e2c3c7883708fe19645ac87e7172638347308e651cb21e946ba4d8388ba30725c9cb930f1e1e4c10d820f08fe032c062878b0f1a095c12c90e3061638e43d28e0f1d0a35d622e860d18392e4e2ad81f700b201dc05d87f111aa22ec3f788e710621e3c3c9821b041e11fc15482a5074a360c3d28b931aea388430687fa9b071af42ad81f7019a032c062878d1d9e39fc306830b0056138c2e386f70cbd2e4e3d28d7508ba2e4c3fd4d7580ee156c3c58c1d23422e4e3068e9e96b31e3c3c980690436083c23f855b248607dc06580c50f1a37ac6fa8de71bde37b43d2845d061625fc12b91a08cb31e3c3c980690436083c41b847f0ab6490c0fb80790cb237ac6fa8de71bde097c22e91a0906f20dc0cb4b418176219615487eb0d7a23dc3e99170906f156c1d58069041e07dc02c807701761fac47b87d30cb220dc21c9244906f156c1d581f700b201dc05d86590fce1fc446a88bb0fd623dc3e987df00d2086c06588650f4a20dc3068e85245a46546c4486580ee032c73f922d232a361241bc3ab00d2083c0fb80cd017e197433a8677106e2d247434837a486032c3c987910f1648b491081f1148a072421c8d748fcf033406580c50f161e3428c853100560c2c8dd46598ab60eac0fb805900ee02ec3f688f9107201a410d8077087a398487182f6887b1e343d283f717c5094e3c5878d04a6386a1d5c069041e086c043924301961e2c3c680dd01be03540708de71c3638a47098d711c4a48b43dd8e0f04a738841fb860d179501a60438069248607dc06580c500b21e346dd8dc71bbe01dc1d5923d04a63724185802b2356379419c843d0552037c06a923f1b9910f606686bd0d7e378c28384dc855344fc153425380d20334065924100d2371c19880871bbe48f41d592431b7601dc0fb80cb00b21e2c8d38dd90c1a340c3d28dd5230a36fc06e91c0810f01a410e821f1baa1d1439d83cf240201a410e8dc70756490c6dd8077043e375419b82131b7e03743a2873b079e07dc06680cb00b21e2c12982a70d7a0aa43868dcd1bca427c6ec855901761fac3f688f711f21f7c41c808704723722154cdd50f261e3c1a982a88757032c062878d04ae097c1858dc884a701a410e821f1baa084c3a2873b079e1e4c3c78253055311fc8fe4253843a01a49218dbb00ee371c10f8dd5066e20d445e883111ce20ec3f380871b92090612f823987ee0bea043d243043a36ec03b82131b7e0374065922d232a35b2034c1f7019601643a2873b029e01a41548d83106e109419b83a9079e2e4c6d7865901aa021c1098e3d04a635c4418922d11ce383c43283aa810f0ea4212814f24860884043810507520cdc06680cb018a01643c68b4107ee090415582a50d7a095c12c870d061638e471a8e911af61e948af823916b109060fb878b106a20c445e88e7100621940ac843d0c9a19541cc824116e519661d48b93020a01dc19b8425029e490c0fb80591c6608840438da304b20a9441a8831117a239c3f9880310ca02ec0ac8659087938ce0fb83a9066e2e4c03b80cd019601641098253106a22f43f980bb249a2ce63c585592491021e21292430f1a08847608ea708ea0e640438b389b5f01a41548d83106e0ea40a787450e7610941e78b9300b20d4c06f91ab1b5e38f47198efe9c7b0ea421287930f1e084c23f8b549c6701dc19b878d1c663a2c1fb8b449c6707dc06680cb018a1e2c3c6830b005614c489585591dcd36be02c83370752037c8d58b9300ee07dc6d791190f4a156c9234b93866e490c0fb80cd019603145c991a31062239c432843d0f4a1c247024da381962d041fb8e391b4611d41cc8b59033619244f6823b16a1368e73e92211c792d063c5878d16822cfa41bd2431c6637d40348e1b0552053c3a2873b079e032c8c58da31b0620dc7599131248637d43c591a71d9e183460c51a18672016406f80bb0fde239c41891a1054d44c69218df500ee) (q (ReplayFast.packedGroup 6 0xc2c015878b0ad214c245cc0591dca39942b680e10aa60cdc386883d8d7a0aa20ccc56302db0d243844069832e30cc3c5878d1796066410880cd02da038403483f7107a3b42034c0cb019a01a40b680e10e1230cc0cc8213042248943c58e7f1d163a4474387a51172140462b84db09c212343658e8309d63a3a45cc0cb019a01a40b68709244a3a440cc82111cfe084c74587a5041e37240828c33015a07dc02c85c70cbe22e447387ff02a530ce0cc80cd02da03848d38c33107a3b92619c1990c1a05b407082131de22d3e066883d817e2d3a3ddc6930b21094e7458d7b1d0e18343dd8e84833305b406f80dd00d2384c0cc8db91c2d06660b680dd01aa35c40708e250f76388403492251c1e1e3470d819907ee121c70f853f176906660b680dd01aa35c40708e250f7601a49128e0f01be384c0559243230e386c12983f71c5208746df810503320afc704419980b200d412d883d05f505b60cb924300d248948c381f7019a032c02c819902da083c10882131ada38cc05d87ed11f2202441c888724a61e2c84f8c3320ea04140d383f71be906966f281a51db130ce3c58e7f1d163a445c9c7a51a05069608283f7034d05b60cc924300d248948c381f7019a032c02c878b0f1a05b410f821d1ada46ac5c9909f1866069440488f90fda446405d41a58346069408283f71ba930ce06580cd00d2087c6b69243244a461c0fb80591bda30cc05d4b93a35605b410f81990f161e340e28b932222427c88ccde923d544460e28b9301960334034816d043e35b410e8199248648948c381f700b21e2c05d87eb0fda23dc47c87d3101220e4443909f20ea04140d383f71c363b3c93a852121c7002403150759baa37646f3cda30a412e4e8d580cb019a01a40b6821f1ada08749128ded1bcd05b6034922502da46ac06580cd1ada065419a8b931b7239f20b6d1ab00d22e4c7198199248648948c381f700b202ec0b68db90436490c0349225230e07dc02c80bb0fda23e444381990f16427c83a8013020a14846ec50758f16427c9218069244a461c0fb805901761fbc47387ff0fda23e444387eb11ee1f4c0cc8dd11bd6171c83a85211d7141d60668059090a00248aa84da82db1fc446a88bb0fda23e44438809230e07dc3c5822102da06940d1801320ea0fdc84f85211d9d41d63f688f9110e393628d91ba82db07dc3c5816d1c7b37bc71cd09f1beb147c7674def8f161e346f4c3f71795378e1fb8e39034d05b63c58e7f1c1e36947458e910f4a1974114816d18391fd63fa80ba8333490c0349225230e07dc06680cb00b2066410882131c0a35b46ff8e331b8f02ec3f688f9107235d61fb82f89683377c3068dd885eb3bfc306911e833301a40fb80cd01961e2c6ba821f043a06646b68b411b8e427c92991eb07ee37a46f182f49bd337942ac8dd89bc701646f44dc7a44a494c6f64d6d9ada0ccc19a92531db135b69128e7f24a6371a5a0c1991aea490c0349225230e07dc02c80bb0fda23e44048839186638f46ba819918661fbc47387ff0fd623dc40d821f0c8607dc3c5819f07ee2d0470d4c338fde239c3ff87eb11ee206c10f8069244a39fc6f18e0e833335d410e8d6d2356066417acc331c5d066603492251bda02e40cc819b038a2e4c921918703ee033405f8059039237bc2ac91a71bb236248af8e45006a096c17a883b11ce1ef43eb87ff002e018c6f5848509ca171c26d4def839202e40cc819b0f1a447c8928d970aa20c5c77c8bb505f2394c893883b11ce1ef26f6d1bb0ab23a426b6cd75043e01a49128e4d1ada370e6e38df49adb35d410f821d1c9a07149218069244a461c0fb80590f1602ec3f587ed0fde23dc47c88e70fa6206c41c88870ffe379c84f8d6d231638846d1851c9adb06640cd81c5043a087c5c9924300d248948c381f700b21e2c0e48d6d1bd648642e383a50cd219d4119924300d248948c3805905f64804003927500c535b66b6915f1b85379e9218069244a461c0fb805901761fbc47387ff0fd623dc40d8b931cfe46ec7078dc91d22379c8af92569aeb490c0349225230e07dc02c878d1bfe38cc6ba82211c9a065419a80bb0fd61fbc47b88e710361ffc6f690751bbe37bc71450759bda01a49128dff248635d41108e4d032a0cd4719918703ee1e2c306909f1c42455c6ec4ded8336490c0349225230e38cc0fb80591bfe35d41108e4d032a0cd405d87ed11f220e46f64e4da4aa01a26bac0691c6635d271ec1a11c73004417a4e33819a032c3c58709249e496a6bac069244a37fc10d8e0506660fdc9218d749c0b1e2c769909f0c1a3b3a6ffd1bb0c1a3a2a6face7f066a3b625a0cb4124c637aa6f7c22d222248626f6d24300d248948c382f89b4b383c0e38da49b8737246e1825b05e937ae02c81529bc7490c03492251bda07dc02c8de29bcf01a49128e0f248637b40fb80590f261e446bd81f1039237347458de3843a372490c8de9084e08b26e6c78b0f4a18345224dc7866649626d7d1b511252e4e03480cd01962e4c6d78e9924a6002a6d7cb93019a032c6d78ec50e123aba6d7c069244a2e4c73c8333248637bc1fb8d75a30e07dc02c8d749b470ccc1fb801505f52e4e06680cb0e122e4a619c5591b5d2e4e0349225001619645c99243230e07dc02c878b1866368c7028e2f245e083c1098de51dfe) (ReplayFast.packedGroup 6 0x1e2c84f80770406016405d87ed11f2221c0cf878d076e39346ef83f7179e472c1018077033e1fb447c8809010e05d40d24ddf8fda23e4443819f00ee377c76c4e4d89ca01dc1018059090a005441ec83d09b90ede3f688f910121fac47b87d30406067c03b8059239239341fb83b7034d472e29091ca9c9b1e2c84f87ed11f2221c101819f00ee3b64726833d0a3621928f4c05901761fac47b87d300ca001c1544da5833e01dc02c878b0a9e36947698205213e15b476783ab01761fac3f688f711f21f7c41c88870a36002400a91e905ee39fa8f4cd89011636126d2c54f033e01dc02c878b0f1a080c2b683ab01761fb447c8887213e368c6d28ddf07ee14845e791cb8f4a3b9a6efc5710f221e2c8e587a50a36321c8dd8d890a91369602c819f0ada153c03b8203075602ec6d180690fda23e440487f111aa22ec8fd91ed09ca1fbc4738831090a00546d285c709be1af41534da58406153c11c865f1bbe176c0ba8da49b471fb447c883900ee3b646d191e8a3f71e2c7368b931ce947b63c5909f0fda23e4443819f239247a45c9854f033e01dc8e551e98fda23e4443854f033e01dc28d911ea3971484773465f8f4a197a8e4c7eb11ee1f4c87151c582e60f1a043c5710f1e1e4434c819f0f161e3477f8e2f1db219dc04351bd9b0a362473f4da58e8a1cec6d2816702f60f1a6d2c203019e032403b878d004e03fc083830b034e068c1fb8da4a367158406851a7820a37aa8c6c0bb231a054a8d1c78b1da241a470d519d83261e340fc919d1c360f0c22c51a18f1641a48b48ed0a32b1e2c298c0830a612f8e3c68bdf97be1bdc5f1518b87522d128c2c33f01a145de3c58e1320d23a8a6b8c78b22e241a47078d891ae145c66c68d891d0d456e7488d891b2d0be641c82f8a2b315548abce83223d4556274857ca287020c3c58531091e14bc19f8c3301a203b483e4ba388ba2e8a89fc33f0e1144c602c883c8473080c03b8238a1c7016487142f987ee0ccc03b82f8a24f15bc741419f833e449603491218f1644662b58e08a2230cec03b820300d21e2c72a912d0ad6372433981050752171c8d850758d0619ba76cc7eb11ee1f4c21c926a9d070d343844e458f1601a470fc56f1c13174c33942fb87524522120c32d066e396211cc105075246c20cfc78b213e067c11c807700d2090406980dd01be03540708e291d4e3644778916900fa3b4c6c48e8b07ee0bec19f87c285f71e345f180df1d4e03546c88d891d1602ac77f8e6d04be0bec41d88e710621bdc05580590165362619e922c848308e477382411da6067c11c80a51aeb01a43c6834120ea1152120c19f04723bfc2ac807700b2080c19d80bb0fda23e441c8241244a35d47454241833e08e477f855900ee080c02c833b01761fb447c88391cda36241208e8a9b1308e40cf8eff0ab201dc1018059067602ec6c487131d4d36263f588f70fbe08e403b833d245a22e46c84c338106157407d80d084731e2c84f823892d3065476c48b98062022a11cc60d0472448430688b91d0a067c70f48b9833e08e4306833d1d3e1c4c77742399c8a067c3068eef249e081403b806900b21e346c48e85066a382445c8ecf08b20e944b480bb0fda1fbc47c88e710721ffc4188e83047125a606e80df1866388245cce850f1a0fdc3d2896901a203ec45c4e098abe39126c4c19f0c1a3bbc927820500ee362470488649b13037c06a8e9f245a3622722c19f0c1a44647228e85222244868ee8ece9c8b3b94777833d1c8944663068ee501c2067c777924f040a01dc03480590f1a44844328e85066a02ec3f687ef11f2239c41c87ff106208e488c8ecf08b20e9474151199dca3bbc3c683f70f4a25a40688bd501ee391638c8e9e97ab3b943c8878f0f1a1a64710867717a908e619a80690f1a399411c8ecf08b20e9488c42399cca097c19a80770471219602c878d010244a41858e650056095c13383391c8a02ec01a8864a243183477280e1033e3bbc927820500ee01a402c878d1c123a1419a80bb0fde239c41891111c0a11641d291191cca0ed475c511980b244ba888c60d1c3f10f47774e098192067c3068eef249e081403b80590f1a44a41858e6504ce0ce472280bb006a456a0cfc78b213e387c0cf807700b244442b19119064e0d341a48e6d1c123a2a6dfc0591b7d44668ea91119c3e3b9c03b80591de203842a891cf019e0c9c1a6834f069239b47698e8b04be080c6df507588d23b02741c3c324322d0270fd1cf0c1a067c03b878b213e387a719c0df01aa35fa70fc349069a0c9c06780591d0a3994704c25f23f536fe8fb82a8986745a474f48b99d3e3a1421287930f1e1e3407c80ef1c4211fc1908824876f0014031419f833a066c0cf83b7117236fc1a78c331da536fe6ef80690f1a30cc769845908aa0e9422d920b1c52456476048b9917236fc1a78e049b7f382445c860d076e067c0cd80690f1a2d04767834f08b211541d2845b241638848ac8eb8876f06746df8c331da60d3c1db8ec0986701dc3c683f71d160204894834918660c2c7368ee704ae0cdc70f91d51de1387e02c80e10aa247241544dbf917238141a7860d1b7e38262b487089b7f3b3c1a78dbe9beb0d3c3844dbf876e3ae245cc60d033a01dc3c683f71bfe020489483490616095c61991d5117130ce3c680810692))) (q (ReplayFast.packedGroup 6 0x370c4d48e609b8701dc02c80bb0fda23e441c8809033e378a6dfc56d1b7e05b473f4dbf834a36e42b683b7065a05b48dd8e5500ee016405d87ed11f2221c2b6819f0e06458c8984db9840607e48d18d74967f095c8ab43b7810e0edc05283b7034a021c8eb8ea2876f06940438ea31b7e157c74c8eaf033e450c89e8ea6834b06942a785550aa2447c8ac8df50aaa154488f83b70a9e067c034878b0e8a1cec3c68709069246ec84f912d1d9e39941e78dd9107b0fdc1d48b3e834b021c0d280a5107a1c640d28db9244a370c03b8059033e20f48b4820301761fb447c88871072379a6dcce3900d21e2c6dc81a5107a45a441e8719034a0eac03b805901761fac47b87d31c72447c73a800900ca13942748ee3091a136c11cc5c70bb608e46f2400980ee016405d87ed11f2221c0cf80090a3538e641e81a51c7248946e19169040601dc02c80bb0fda23e44438839244a06940cf856b1ada44f46f34e398ad635d40d2883d075638e48b4c71912d138e60d280cf01921e3471c830b04ae455c38c8e74a2af01dc02c80bb0fde239c418819f22560a941d287fa9c7301dc02c80bb0fda23e44438839034a067c38c8de7a23e379c748483d810e06943c58e991d5e427c74f8e39228620f4753514380d244fe3c58e08907b080c03b8059067602ec3f888d511761fb447c88870fd623dc3e9819f0f4a19742bb883c9c73021c0cf878b0ad637765c98ea6834b47440d28dd18ada3a0a0d2c0690f1615b40d28db9840608046dc41a59b7e15b403b81a51cc205b419589a91cfd069603b80591b7e0cb405d87ed11f2221c404856d033e1e2c38181a507ee069c00980112262146c8c041a58ada1c0c3848349034a1b1c2768e8e9b7f021c03b8e99040615b40b68e831cf2396412089a984be36fa3ffc7d324cd069603b8e5523ee47a20cace99179e3aba043c19f00d21e2c0d29225067e021c2a781950e12493c6e889690ab226a43ff4dd1a49e38e23ffc78b1de23b948a1866e832b153c2aa855122ad021e0d2833f00d2021c0ca8203233a45a48d08d74832b021c0d2833f244a067c03b806900b21e2c3c68dd122d2115422c845b074a0f0c89f8709032a460c19a80bb0fde239c3ff89a91bb9460e0348e871c1e372407d810501a2482c03e81c91af544fe03b80592306465c19a80bb0fde239c3ff855f1bbb016490c8ddc9ba3021c0d2833f244a067c03491eb0e1247ec89f8dd123d947ee76880fb1c9a03426e8c78b0f1a37428f6c78b1d2239fc74387a501f626b406851eb8ad6460c8cb8b591ada2f3e3c5878d07ee1e945e751978ada157c77c51838abe3a1a6e8c3f7179e257c3d280d101f63be26d1c56f0ac63bc2043c1a5067e01a43c58da3010e080c100919d22d236e66ba91971ba9021e04381a500d20cfc3c6845907860e946dc84251b4648946e89182810f06940348087227e4484769513fa44a38e60cf91251adb1e2c3c68de91d15021e03b80591b46069419f8d6d01761fb447c8887033e1e2c89f8e391b46069419f9225033e064c034878b0f1a021c07b80d112be26b43d2922e810f1fc446a88bb0c860694912819f0f161e3404387a5179e19741fb86771c1d44fe6d1913f0349368e0d2833f244a01a43c68da3084a45a422c8db9233a0e941e1856d032a374603b80591cfa0cd405d87ef11ce1ffc90c8dd0a34f340c676864d1999368e6d1856b1ae9368e0d292250ada370c0cf807700b21e2c05d87ed11f2221c71c81a5244a15b46e1807700b202ec0cf878b0f1a368c89e8de90ad63a2a89ec78b172535d610182051da506960d2819f227a35d43c6834100d21154234878b1d7a26a607d89a901a1460e3848968a27b35d40d2878d068201a422a8469230535d60d280692242385c2b891690f221e3c34c913d1ae9385e03483410f1a115423491691c2d44f60cf878b21c719dc6764865a27a02ea0d2c78b10ca06942a792291c93427c8f541a5834a2194768807700d201643c58e491da6468c2b081f9245219cc1d585c701761fbc89688e71baa1ffc8d34e49834a219476880fb1cc2067c03b806900b208147249229075602ec3f688f910723934068833d1cfe097c17b4e4d8f1626a2724c1a510ca2d662af8ed090cb01a43c588650a9e38243c58e49249e2d6477f4e498a9e48a2432d125040601dc02c81a51c9248a41d580bb0fe2235445d87ed11f2221c3f588f70fa6067c3c5878d1c9a37a43c5909f040601dc03491cb21c646ec19e8864a3973bc474591c981f6377a871c203033e01a43c587a5135a197433a90e301a20cf474391c909ca16428e4c19f00ee20f2871c1930f261e4407d80ed01ee45c471281f11db307246e64e4d840601dc02c80bb0fda23e44438839033e3b646f3911e9c93080c0d2819f00ee01643c5878d0ada0eac05d87eb11ee1f4c2af8ef11df21e945e783f71d0e488421c8e489b4b23e444341a5834a01a43c58da51c11377e040833d01a114be041852e9b4b15ac0d2483da1c6146a0d2c19f00ee01643c58da5076e06947698e61040a427c7679229075602ec3f587ed11ee23e43e988870a36121400a90e309ca20f21dbc78b0aa6154492e41a5840636940cf807700d201643c5878d24520eac05d87f111aa22ec0d28e6d1cea1e945e789ad0cba0fdc33b8e551c1a0cf407b80d0834b) (q (ReplayFast.packedGroup 6 0x26a40ca8081067a00244aa8d5312d203cc06882e316b21c5476b495580ee26a40ca8081067a362491087450e76080c8908bb117aa2d141e7895505c60bd63c8854913160bd48c883a91cd21c5473842f59cea0ea417a49558e861cec4aa42f58f160bd45af4bd5801210f46ac4bb181f61f0a5a2c195224236243c987910e8a1cec3c782df078e05ac0b881f308fa35bc4048b40887b00246b385591a86017421e4b418f1a27e44f5842913d92ce607d91b2935306542b6833d0e11262e3c885490f161e345a08bb1190e10d45af443d8012350c6ae8d3f1a560cdc01d80db033f44dc0454195832a065c10182011aea44b46ea4195a30e00240ca843d032e067c41c87450e760f3c3c683f7131639948c58dd893170fdc3a2873b079e1e2c3c6898b13522f2c4c5878b1c122ce24d4c7450e760f3c2b589a908eb2ce46b68351179e11d47644b398c1a2d041d48e6c93170fdc4b3c78d168920e641c8d52900300243c68d43231634ca0cfc43d032e1d1439d8195079e067c004878b1a8e39fc72a8dc91d22017408283a9110e15ac33985c702b2200446a883305aa38d412c82a492ab0b8c36b48878f163a2c6ff883d8f4a2dea21ec197032a10f42b6912100d20d0c3c8878b106a03cc068807d0a9220f4702898a907b1e341fb896690730b7c75948358e8a1cec1e780090f161e346a18d331aa641bc41e443d86861d1439d83cf0012351c73f8e551b9203cc1d4856d12aa03420cac839032e221c0b88839032a065c59c912d110e03cc0cf878b087a386c7028e4d01a237ec41a8a43039236124afced31c361e443c5878f0d32438c768443da25a065c8c3895f17aa10f46dd4bd587ee44b4079878b0f1a15644b18bcb12ce183417c80d11c5223e43f680bb01ae20d46c8495f87ee44b4079878b0f1a38bc17a895f01a237ec41a8a010392365a45dceff0f221e3c45d4b3f86be034245dc69911763be259cc839110e05c441c8195230e44b44d4c55f13523b3c7738eef07ee1e945ea49a98f1e1e4434c854f033e26a47698e6d1c523bc402e80e51b8d26a63c5860d23d622ec8718e1a91771e2c3c683f7179e2f2433b8e2e910f00243c5878d1aa60fdc5e5912d20dd20fe16f83c6907300246a382df1cf920d60798dfb06b63a720cfc19f06660cc4730419f833e39fa404c3a500120d4483782df1d720ede3068ec08733117411641a586c60342004c009032d067e19b8e54832b0d0c8e740698ac648a2004c0690012034c06f80e1032a067c7198ea300fa02941a791cc833f065400480dd1c2d065600480e101be03740cf81a5076e0e648bb81951d4d0e66034819f0012037c06a80e10732034c3c588091b0a01f42af80d106b62a92404c3b7033e37ba1dbc19f0012037c07081a501ba1e2c1db91771d32377475747fb8a061eea1dbc00901aa46f400480d501ba03846b881a522b601a40cf878b076e2e4c8e547f385c21b5a1dbc19f0012037c06a80e10abe0e663c5878d1d463b446f49170834b06942b192290012037c0cf8e990f261e3c1db8069034a158c914800901be034c719807d01a20d3406e8e130e8a1cec8e283ce834b002407080d501be034c0348ea31b1a0d0c03e80878ada0342004c087034a02940d280090a9e37d20d2c19f0f161e340d28de90731196622e8b9c873300241cc878b1c910e660048399069a153c38443998012153c034878b073247bc7048ed28733067c04387930f1e0e641dbd1e506a10e663a2873b23590d463fd8398834b00242a78087033e01a43c9878b0e8a1cec3c78351249e0edc0d286590ab237b404091291b7641a423f8b39213e44b41e78ecf0cbf11741cc465980d21e2c83a8efe834b00240d2878b1df2156484f8ee4876f3b147574351801202cc8dd85571c8a3a2a059c54f02d900260438009014a00241a781a5016647546e88e6881670edc059832900d200243c6834f08b20e940d2807700b244bc41a88bd0fe602ec1028da30e1102ce1db81a500120d3c8eb80690f1a11641d2845508b60164743808122520c2c73482570656426a004c3b7034a021c0cf807700b21e2c6dc8009244a196405d87ed11f2221c71e80b3034a36e403b8059076e021c00492250cb202ec3f888d51176067c7488e7f1d0e47ac1a8913b0a43140c36584e086a33a440cf85c70ba6197c6b640b3834a36e403b8059076e021c00492250cb202ec3f688f9107220241a8852101663b42290c19f00ee378a1a8d2251d0e02ce2b18e82801306946dc819f00ee01643c589a9075602ec3f587ed0fde23dc47c88e70fa62024443883100120d447688e61213e3b3c05985210d7a121c8368ecc86a306946dc8077033e0fdc0d38239800a019602c8060801306946dc807700b226a41d580bb0fda23e4443819f0f1600247688e61213e3b3c032906d1d9a121c28d406581761fb447c88870d7a458c15440099352067c0048e75224a44f47364009834a36e403b805913520eac1db819f0f1636fc1a88b3f107e033c35e919900ee016405d87eb11ee1f4c88f800900ca139411c84e086a326a41db81a5010e067c03487930f161e3c1a88e9123d644446b687a5135a034407c847f1b06383a6dfc78b1df2466441fc0bb0fd623dc41f8865074a1fec1ac4b3f81020edc3c68b3f061526a60d28db9010e01dc2b68dbf24be) (ReplayFast.packedGroup 6 0x1fbc47388311cfe0cac02e91f883073b4c306895e816702cc05a878b03060654834818905f2466c05a80b303061e2c0ca906906a20622120d06904810be617c8e9487571e341fb923283130624764435185f209041728ef485f3088c0048d4b22ee0b9438a8eaa8483002438c8d5c832b02cc05a8009032a356421e8eef04823a7a0cac195030602cc05a80090756196417c8d610fce0b9476042f98e8a1cec30682f906a205cc1e7465f8012351c8378bcf1ac10eae0048d6707563bfa0cac0b3016a00243c9878f08f606546ac8e9f1dde0b94120c7171dd506563c780b50f2611ec0c180b30312065432f82e504821f9e38b8efc8cbf0f5c0b9883c84831e2c3068b92831300240c48d66832b00240c48d4a830702cc05a82410f261d1439d878f08fe06540c18e651d3e388402e845d01c61f9c773821d079e47f20c1c1950f1e1e4c05a847f0e8a1cec0c1821d079e48048fe41838f1e1e4c05a847f0012060c4008d4a832b1e3c3c980b508fe02cc120820300ee1e2c32f8e651d3e388402e845d01c61f9c7738e090a9e06523f3ce211dde080c03b878b0f1a493c3d280bb183a2e9c3f5819b11ee206c116465f816a1f9c8908182832b017489541838f1e1e4c05a847f0166060c3f687f10cbe065473647f19c5e38a43068e2d05f1197e074878f0f2611fc32f820300ee038c02e82410ab202ec3f588f710361e3c3c9847f032a11743f882330cea41aa3f8c7191de1197e071805d0482080c03b8eff249e183405d82f90cbe1fbc1d288e710620b6415282591ca51fb6004878b1ace34ec8378d6108ba1e9460e41838f1e1e4c23f879103e21fb43f887930f2207c43f68e2f1c5218346e682f9030635ba3f8c45d032a36440e48a108fdb00246b38d3b0fda35823f3c78f0f2611fc004878b1a96065488c8ea6854f017415341958e8a1cec3f3417780121e346a382531a7502ce05a87930f1a05dc0408349060e0c2c1338325016603ac0ca8086887b0b9475c419582ee0d248e140b382ee02d4120820300ee06547328e9f1c42017422e80e3016644aa0cac0b502ee0d248e1879301020d243c683070616099c1928241040601dc00480b3032a15bc06880e9087a352a0cac78f0f2611fc120820300ee065421e80e9010d10f60048d431a76469402e845d2255065600487910f161e3c3c68d4b1c263a9c074860d01a2158c34c8ea30cee304c5e4842919e105de8d580b502ee06540048d5903123ae20cace8507ee3a7c3c9878b0f1e11fc710845d1c3e1e2c3c68b9d174e3b9c32a8649173617bc5cf4177816a06540bb843d03161e2c83480b5001220d4837817305f11966004818b1a9510f63c59069001210f46a3425387ee2e8a0bbc1950ac61e2c83a817684431fc405d41778f1e1e4c05a847f0f1a088432c825307ee20040bb860d174638a20bbc78f0f2611fc3a2873b02ed20063a2873b1d4e1f9e306817785f205dc1a84253810a1e3c3c9847f0ae21d1439d8e791c1e094c32f82f902ef05dc1e746598f261e443c6832103e219641fb87e7100218344128e2890031e2c3c68a708fcf1e2c3c68e131afe3a9c0e4860d140119663c58e791af6383c74581c908ba1834506422180121e2c3c68d471a9634ec83783f70cb1065605a81950316088472a83f7016a39643c9878b0f1e1e3423f8e0d08ba2e743068e1f1cd9088605a81950316088221ece8b075718340c482f98f261d1439d878f078e11ec1a84221816a09043c9878b0f1e11fc70f805d040601dc11083f704be20dc17c8ea31c4a3bc4071923a85f3154405d80e701ca384a110c78f0f221a643c58e791c1e3a2c743845d0c1a19dc60941958482080c03b80091a8635746a38d4b00ba039c2a887e6816b065c40080b50012356416f8eb8816b2d0405a80cb018a1e4c3c887450e861cec3c682f9079e088410981951b120c2c0f8802b075620fc0048d431a6634ec69583a9039227d21d5c78d016a032c0628195061600ac6c492210e762d0403b81f7019a1d0c21e82e30dae142426e42f5991e3c0a0cac0b504421d1439d82f9079e2d041d580cd0e86065417a850505c61b5c2e984e088eb017491b42f5832a1d0c39d878d05c61b5c17a83f717be39d46f283a912cd0bd67488e5513161afc74742218e8a1cec17c83cf168202d40fb80cb018a1d0c3c6822108ea48846c4830b00560bd441e883f85c61b5c833483d80121e2c6a18d331ace41bc6b083a910790bd603b87430e7610f417186d705e911d641f83f708ea259a41fce911caa37241d4888685f32d0405a820f043a0be44048505019a1d0c39d816105c61b5c270480980121e4c3c88d6720de358469d8bcf1a8e36240f887ed9db234aa17cc0b5043a083c5a083ab03ee1e4c3c8878f168a20fc17c8d8903e20b7c23e880913510be603b878d12aa0fdc45d8eff1c523bc42ac82f901ca23e43f68963017522ee3068bcf117520fe3a2873b107d2d163c787910d3200243c58d6720de35846ae8d3b0f4a19dc6784b41a35602d24d4c35112ce066c5a0498b842601dc0fb8e871c1e39546e4855101ca01741d4886492ab1e3c3c886990f161e347438e0f1bfe3a2c33b8b7319e210d45e448398f1e1e4434c80090f161e348378d611aba34ec33b8bc89003002441c43b7876e0d420cac0091a8e0fdc40040b5816a))))) (q (q (q (ReplayFast.packedGroup 6 0x2826bac34106d135c624c84970e9935be210839a9adb18e42a2482d905a0a9a1a8c3a906a24534152427b84f620844014493892613126b3c55f09b9358628084e09abb19141174d5984b210e441682a49aa71cf43c44d4f86ee0e6a6a5c4fd09b9351e2a988749a87086c0684d3f806213a469dc0631a6f486c0444d3386860da2697cd9f22c9307622a8457082e30724d4c0d5135134ae30581a699e318f43d04c8781da0c5c1b44c1d86fe42625f1c44501a12f7e1a0821f16712e6e10f8b9a9053096c17b882904f92f5602a84c4979f08bc5e4c08922da20725d3c031039201825d1c56f11f12e6e1a79082972745341554b599b5e15f25a2d1b7045d2d062b584da94e30dbc1fc4a6f874a113a4d4c03100c9262e2af84da92d30e3c425886d08bd1f060a990910f81259e2af858a92c70c6c3d0495f81de07a42a0809e92ab174c26d48ff891a131247dc87522c923e61a7870a91ef054c91a81a291df123427148e78b8e1af427148e5a36a018a471c56d0cd9237e24684fd0991237601f827c8e5f172441f872e91af0fd422d844e91ab022445c87e291a746d493348d1800e22e2467c1f9038e00cc03048cd891a1322464d14500c9231e43484608927124c248874c917f081443a48bd80ca45143f748bb869e115a45cd1b500c920a6414883a879b210c33c43c5878a1d041e6419f80ea067a154c05d0551219602e8864915307ec8bd48a781c24552450c0752439225e3c690a282ef07ec0bb488d83f637aa443c1fb24e1221603a88b891070cc489a406780b2019a031c05900c5068603b81a0854b0174152408b80ea022a17bc07905ed068e03b81a2834f01dc0d3451d80f61472156c05d05590aae02e82aa82b3016c0ac415380b6054a0aac05b02a9055e02d815682a3016c0a8451b80f6146a28fc07b0a3d022603a8088811b01d4046487d91de234243cc8ef114d21564778854902723ec40947bd91ce1ef2414c8e710511fe647387f890eb23dc53747b591ee1ed2439c8f7110921a643a887290c321d4430485190ea214240cc8751031210e46488c6907f2324454483d9192228240bc8c9102d20e646e88d2906f237444147c591fe1f1241ac8ff119d20c643488be905721a444b482790d221f2350c8bd0d41209645e88d6904322f4415480991aa20823dcc8f90f71201e47c8878900323e4413472f91ca1cba3f8c8e30e5d1f1646f872e8d43233435040178f8a005a3e0c7c1002d1ef63de80168f731ee400b47b58f6a005a030c0dd00b201823f7c10500b64542290c55f0a411fb620990d68fd7020485847e7810242ca3ebc0f520d51efe07c907a8a57020c29540a380fa028a050c07d01411ad63a886b4873f1d541cf43a18eaa0e82296c0830a590c2e040830a86070204181430581020c12183c081060d0c26040830888171e3420546278f16189a314c78b0c5118ae3c5862a8c4b1e2c312409f80fa027a04ec07d01391aee3a886ba8d6f1d4435b46b98ea21ae22e2c7530b890e763aa839c87471d541d1439b8eaa0e6a3c4c74f0f1110363c6840c88131e34204470d80fe413a0dec07f037906ee03f81ba838301fc0e0462d8f1618b205ac0810169197e3aa908a8cb312548434505801234ba240c0091a6d11e640f822c80c3487c030443d8f661e820f6c7d711ce210c1ac41eb83da1e7c0f543b7883e0c721d5c32d01c611741ac420384060d44903822c86a3080c02e83a924310be633786710b5218aa17ac0f90b19094e3cb879f08f50906240879908f10666434888c830723dc40341778202054205dc07f04322ce205ac78d241902ce0048d4e80d3490c00480b300d234dc1668df280d302cc00480b500d202cc91287930e8a1cec3c780bb02ee060c16682c308f60c7475c819905ea084c896419987ee1e2c3c68ec10c1a29c20c1c17707ee02ec03480b3244a00240c1819904820b046a742418f261e2c3c6831d14e10666004912720dd060e0048d4b0f16359c120865e82ef02cc91280091a8e0b3473e40bb81660b2400482c71a9d01a603480b3001202d66a982cd1d6501a63c7879300d211fc05992250f1a02d474f8e2104a63a1205ac78f0f2601a423f80b3244a1d1439d80b5017605dc07a81830a0a157c16682c3063a16340cc8e9d1bf60bd61e483aa83331e442a583ab056e41b20cac15b0231060e9128e791d220b4489d4177817602cc034878f0f2611fc05a92250e661d0c0c183f702ee0b44161831d0d6a065407487930f2201f40508e9d0a8a07bc27f848d027a13220cac79301664894034878f08fe02d41618733059a1cec16887890176060c1fb8195056e0eaa0cac7430e661ad43c8854917c60bd20c1ce791d221c6474341778f1a011c02287bf1ade281205dc0b3069a01a43c7879308fe02d4741856f0e0a0adc16683b6816b489400481771a9501a60598009016a01a405982c90012359c00492251a8e0fdc3c9878f17c60b1c15b847d075501a6059833f23a602cc0048069016b0b246a940698166002403482c91ab101a6059806905922022034c0b3244a01a416480091a8e0fdc41c40b3832e02cc72080b3016a3b3c05d81831d6600241728d52830725a48f08e98817739840c180ba83130d2438641838ade446c89f40bb9c3607e403b8ed30aae060c0cc85631d32038c02e832b0176) (ReplayFast.packedGroup 6 0x4a5e3a385c4a52b1a443d052938752221a5a2cb4500c94a463e98064a51f1a8c359509ba1361c8a402c65b10622012946c25905494a2e37b86c0a5131bdc216911e8f9b1f342dc423981be0cac43a8f7b0fa608e2943c25f055144e6198913885f7081c17d48fd91fa23b2942c75f2507467c866528183660dfc20551dfa3be06fa93fc8eb1096433293ec8eb038616fa93dc6e7099149e63e6877aa4ef1a8c35a5275866e0bea938c03122e549b645c8888a4d71f348534d838a86360a932c7590f4d3bbe1d483371ddd498e04d854ca4bf096491d525d8b261e02898c2012261465e8cb8780a48f105c923525b806e018c25288070fa949662cb90f0a4af1dbc1ed91c292d30db44b45255884a0f3a928c2ad229a0562927c7ab249b0f34482524b88be492643489069db3108c76c52478c6a06cc0f7524590960e42920c6350f4148fe14c923d9d1e0e6a460c6792182230291dc32b055148e63a3874b04ed48de1bf9233882a102a917c63503e948b612c8339054d23962be88e51125489684484dca44315b426e470b81860304385483b8206072c0d147bd80760cd412d87bd10760bda830c41720c1487630681a68fc3016c10487e0a43312743a6520d8c424282905c3310559481e19f831104da0c12900c1130bbe059a8fec20702b136e631985251b7123de1008105038e23da70bce170f0147ee1eb847c9dc7104477151f98c2222ae45581d0a3ef1e3420887a0a3df1d6c3bd51ed8eea1d3284ac7b1212947ae2f991e4a3031c943939180a3cf18ec34c4eeb87aa3baa8f2c5a91d3e18928f0c21120d5475e1f791c2a3471a8c8d14e918d6a1acc02a8e90a3ab0df409b83a0a3a7192430751d18846026c19051cf895612e401651cb885a11828e2c76b23871ebc3c451bba37624c28dec07d01020a6419151bb80fa02041b0828b063d46ce14583a2905b20b403151a5a182172a8d1c6e50d65468620c839aa33b020c03f86350c512e9e0fc8ba6a2c7032405e808300fa458a8cdc2510905466632085489f0f3e247c381c91ec5465e475884b037d464e8ef8390a317107403e807f2315464621a9058a31b23ac42591f0a31718ec12681f0a30f16642dd5171810601fc3189170a307213c41e90f2a30316ec8bdc39122ef214445151718b4618aa8b4c07d01020c8a862c41f218945961b08320a18b0a2c19146a18d42005a1d7c75f075d1f3e8628902875f0ebc3bf87cf11e9458e2c88548a2b7192430851598b5218aa8abc03100c6486c442515580fa01fc31d824703e145463e685ba9d9b106c7665143a3c645140a8513f809e028289ec27304ea1d3289dc89b118619ea74ace950846027a89ac6870ce1352e2468d4aa26304147bd512f8a5a14c43198eb2a25b01ec2ab8874a2530cdc10587b6a24f04fc1d1512581da0c440505121842e10140dd511f8ec21ea288dc0f722330844068511181ee438e10980d0a1af15b427050b38abe1632858c33d061a099c18148fd91fa23a2851c5a91c79426e3e588f0a117385c8265087915a1842841c0f901d63daa83dc60d0a3541d636982bca0df1eb43d041a1840204140d0506b81020d1c0685069820204147ab5067822a444a827c03300c93dee02d918c9e071aa477ec7730e993be610a810f02cd3bd62e98ef18ad6138274fc5651d3d3bbe0fd919302ad3bae1bb842107393b9e10b8405068e113a3f3c4050fcd17ae2f185eb09893b9607680a090df42ec4374ee388820dfc2044ed98c82026c0fa43eb87d60e726f7c4251bdd3b5e3268ed3a3e63b4633d8ecf90862412766c36109053b2609d839c9d8b0a2c1cd4ec182860f941ce4eb98f5e1e82759c5a90c4d3abe3a386b29d570d1c22b4ea781de163a751c6ed0d653a7e24a84dc9d3b1e2c3d04e9981360c92265c6ed0d69130e261801f09953a5607780a09d23123c2624e8f8e921ae2745c6490cf53a1e1bc90988c2f195430b4e858b461712741c42907f939fe14c83a09cfb0f941d14e798eea0f2273ac64d0cf539c620c8293074539b61b6842d075d39a63a386b50d66015424884c49ccb0ddc1cf4e6189761ae272cc85d217606fa72ac77502c60f22729c6430c4d3936126847c9c9310942054e458c6a38f2720c8c30cf138f60d986269c731a9c01646138c92184a71ac5991c67437c4574e2f896a1532716c34708a938a635386a5005938962dd85b90236127c0fa854d044615c433f4e218b46189270fc7510f41386e20a87a09c2f471c2304e138246074a707c36f07fd38361b0847a9c1301dc03a8e05845207426ffd2171bf737b44574def844611f26f6c8410efd37ae2cc86149bd30d1c20291e69bcf01ec2ac88749bcb01f407580d09bc7190485b841d01a201f40f84ddd8f3e15126ecc6330c55375624692768fe320e43f84dd1809e027a30fc52f0a62123c83e45dd81c2035406f8f7a849715ac10685dd0e1a187c125866a9b9b084c07c91b29b8f00e402d80d71b8e05dc6e4cd9f0fbd371e0e680889b8700dc06f84eb00c5067e01e819e9b7f18ec0fa4dbb808a027a383c5630e0d36e633285a90c49368e10a810f03751c3630f870c9b2f030c06087089b2311740fe80609b1b081c1d48150968312342f08b4083c7078c3d04d898052042c08684e31b0b1b34368874c9b070c643d04d7f8c7e1e826bdc1ef0c82)) (q (ReplayFast.packedGroup 6 0x4e663249398a7cf10b48f953e5809603b404e4cd78caa192466b53e38fd610229f0d09908160d1c182533584524cd29efc65519a5164e2c9877ea7bb1a9c14286b4a7b7038c92f50fd8452472a724d0fd03263922997d32f06094f6685588eca7af10b44b452fd86a64bf2881c64122054cbe353932e9bf714646fd50618f1a41829eac055099143de1b688e121ed4ef615b93bca6ab08a49aa534f954a4d3c55553d381d602728bdd17b0b7d4f4632687a6a79f1dbc1ed83c6a7974f2c3bf53cd906a23a29e5c8f110721b0271cc6bb0d6a12fc71c53c9907e1d8c2cb864d0b914f0620b86330a4a06cc29486270e8e1d2c44b840b0d7214e40f893c123c14f1e3a48896a78b0dfc9e1c77307954d762cb935d21994ea69d4904ca783024412181f0a5ff1fac1eb92eca5fb088c23152f987be1e2290cc2b7235914be1b6838e8a5318d420b92f88613126c90c427388223ae20bfd2fd25fe14bc3f580830612105c0d981f1019e033429490890c4e07cc85f82730e7e05a40bf82450796115a9dfc41106fe110420553bd8ee64bb29ddc11b26bd4bf6013802925f94ee6091935ea76f013404f53b586a60c729afd18126bd4d562169354a7671cf435953b18b6206e431353af824643a687485bca1c319348705361a6c22cd29d6c4950aca14b28ffd1ff11d9231e4638906a7570a3c18e53a986da47fa70dc78d1c354e9e2ae8590a65b106c99653a5826a00b29d1c71308bd4e865998b3526d22cc287cd0f90f014e7e298855d0a994e760988194a737033422b53998c9a332a9cbc85d272b1d646f6539388363ae29c8c5770cfd4e3e114938d885a422a9c5c5c502364c529b9c0cb019a4dca9c4c347270f085c22a5385913639029c1c1931c1d4e0604d84231c4a1e029bfc4b524c516162c280d0a0df1d3c837537d8b5600b2911d2230efd4dee3b2842d0f514de611b80d0a6ef12742984e258c8223ac47981c310863892458c8b11bd54dd60df90f911d909d613a82670d694dce185802b0a6137ee3ac8dfb23a54c9636d934b264a240a9b8c6db23dd4dbe25a931aa6db1b843bd536b896a468a9b4c6f70db641629b3c3c926cb08549b1c10f03794d862168ac6a6bf1dfc985c8eb1096070c985535da2ee16ea9adc49f0d71432686490f2a6b303e42c85357a3fe1e029aac84d21994d4e37386b2a6a31bb498d534f9c6a474a947c6e3251d4c5e1b09316a69b19248e988ad26971d8437b87a6a69311341e44c2f8dee30ba9a3c6f7197d4d1638f87131f494d0e11e83f108f9474e2cc91d2a673048c99c5341805a0e1c99fc5ad0e994cf62cc8deb219216e299dc86908bd4cde99b8d12a67308a4866886f08c54cde3248d00a66b118c8e3877ca657165c995510d8b2e4432999c36506493ae63a78eb8a66321e42e4532f84ce1ae2769c64d085208a4769532d86c20c92995c12322194ca637386b4a21b1d74886527fa4fe4132993c4bf05361ae2992c84111d9447e37b911ea64708340685321897e153298fc28f0d714c761ec83c4a6370a3c35d5319851e1ad298bc28f06493e667cb8f890cee3e6298ac229039d0d16136834506154c4e084814ca623083412a530f851a0c92986c36306494c2e87485ba91cb038447247bd80ea1ef25e7c0d7179d4a6e06b929aa5171d84945512980ba44a21a8c33706a136262b68d88a61300ec045529f80ba4a7a90ec20524394c1e06d8088a60b03ec859511b8682446a89ac2132269185e2ce86169a7f036c69f53038062228297dc63525f54bbe31892eea5a7154496952cb84324b2a980c21925713b262108ec8a58f03b4963529d80724a72931c64124c53b0620c8ec0a0eb0d3483a52f5885a436a45dc21f11753a560778e94a14718d48514e7187c639c20bbc05b02ed221606a88849bf301dc3c5807b1bf146f63c5878d038200a48b080cd0a62085c0344eeb883e46f271ec13b1dd51c3610c870c92bf012c4af452fa5ea4bfc05043098a5e14b4015849b1c7a0c2297fc01d003e4bf618280cf0a594bee0d98628a5f306cc313874b21314bde03b80791c1d4bd606080c3060a00ac29652f38ad6174c6ea52f1849a479a977c1b325b14bb61bf83c6a137426c3bd52eb8e960f2a974d14500c54b9e2b48188a5cb15bc10f866ea417097c90552e380a205325ebc6db17ad4b8636d8d189a4b1d9c3ae87631a494b7e3ba877309bd346e36e86e11a35318e63586f718c9317e63186db18bd4b768a68156a5b7096419b82a49b7703a46dd52d98b46189a96bc6ab005941563ac90550f4d4b56246898aa5a7121c28d52d188b2115c2089098a59f1b1c91047eb84da1faa966c04309ce1292965c5670c4219ba91fc41f247d4b2610d84568e0b099415e47038e06033c3825235a46a069a963c311258b013c04e52c38c8207d2960c32b22e54afe31e85c4a57b16642dc50f5a1ea1e9a94dc03925354aee41782a68f931f243c052b98c4206f295bc1fb01c63dea95ad2950b214ace1d28ee6a5631d4484a4f7980ea01ec7bc52af8c16146a956c7810b321f32955c4630cfe210c43852a9904209f2953c20902a10bee19580df05f54a961039274a54710a447e48a58eba22942e452a183f62d1606e8b44a52b1a3494a48b99172207a94ec1cd25394a7e03c825f0f714a7606b8088a53707345e752998d66) (q (ReplayFast.packedGroup 6 0xdfc44b4385a8420e14734532f8dda06aa85fc641082e4cbc25a84bf22c642faa01c33d08114fe62b3852ca69b06cc31a934d0c514f062d493fc9cd33a44734862a870b225c9978385070e473a9d0c3dd220921de13394088f6b1ed443b84a4a69f1a8c35b527d87b23952885c75f22164af2855d0ab0efd456e00e802b0989225ea1088970d693bf63a886a31df906ae0d58a88a1db16648ad50b7852a1aea222c4af08891f361b593568ac312bc35c44458dce43b435a41ab882e06aca108445096a500a222d3f7035642dc320856122c6111485185a91b72199c31585910a4e37ec9e0844301a1111632093f722c606ac9df934f0292105c2d990bf0db21b9c3e68445093e12bc9e0847303de046c55b8b8f24fa1dea222c64122c616cc85f90b7082e508435c889705b60b5ca0a844526430914120444588861114068852328611f363e68ab6a17f105ca1086b30d6a12bca0a88968f9b1b6437387cc9bf7190404b932096ef1d943d441ab80fe06cc2d9942d03561ad435984af21d916ce320801f012e12fc9cf41ab8db206cc9fb8561029250b40d585b3093e1b9c6fd8ab70f9a2e3c3bd88eb03864af455247cd971e1dec474905319624fe455c45b380fe190435c86ef05b60b5c14282412836075c85f85b2835750b436c807f27ee05242128405080606ac24f84af0d621b9ca1a82a12742110421281b328662adc5c7877b11d2214c3e6942f0b322ddaa1ac277283550ce6618b8f0ef623a482981b319624fe466247cd8f9a1e02a17c36d0ebe0eb20d5d3f7088650b436c81ab00fe1ae413c86e7050a506ca1794310a6a190420b934f27ee11cc0fa811b084a4e849f58ab6a86350bc320854b01221f0aa17c6412206151429180d0a85b01fca15c6a70d4a506a5bbcb7726d22deaa10c7490d4e4f829e0c417081650441c2941a8b43046c11192c28ac3105c2d081b302924f049c286410ce250842b05385818a4e122b0c5610a4a15129e0d3c125f550a62b386708b4305242d09421896a1822a08c07f283d5006a0a8408a7ef1ecc9a752ef80fe008c9f050ed850a506a85fc0f9220516ce85f942d0a9916869a781490b421ecc8768641273e4daca0087770b6543b635294028b6719049cf85b300fa025c876941aa17f190420b854b0a8a075c2c880cf217d2e3e3ac875f0eb62e3a757c6a7050a1ae22d9c4170e8e1d2c2d986b9035e225a2d0c60902934fdc0a4417fa69e2a220a4c63f082e05242d1917125de06cc2e2862b270a051c2b386710baa43b454493e10a4e50520a4c149151218fc9a78eaf028e1e14a0886b282932a2431f94210b4217142f2934f0f6650bca1586b31cc205fc0a486e7285150be8bf82490a9615349cf942d8a461642a15c63f0b4217140a39410a8530b5c16d8241084a4e82a10d4211511509e23e82d308fd509610881eea8471b8457d5421a69e1ecc31f8417027a09142e292c303de1d1c73086b305ba500477c82db032150061ec9400a83f102c20680812829507603f80810819506e20b9415283300b40d793e0a82f030c3355415870a0e1c016541380fe01f40f954118c7e1a949e3807d273d503e09e85c4a73f4e7c2a5540d8aba14c2a05c0ef0b21502619e8304a80f0a5435b54038dde1aca0bfcab902fe168c31f81b30c564bbc2b394070b8a105c8b893850ce21754876811b0bce2adc9f0836b2805501e25d9405891e14b2a01c759232543b63a8878d070a1a9c3a6417f82fe2ae2751c6e10f010c06392861482ff4fdc0bf8ab70c7e1d4420b878d0f423abc0a38931278e3a8a0bfcaab02fe18fc20b87510f1a1de43d087b321da2a2431f83010a954fb6326924d24c947fe3b982b70d461b9c36b4301812e01f418093c723fe2de2876c63f082e19243ac877f11d623a4425889b20a61eac21290ed0c22064c205874b0e924fb2876c5950e5a43b290cc7732431492e92587a8a78f18fc3a386a70d4a4e942e2532f8d664f1c35d430180fa18fc9df8ee303b64cbc2e2830120953abe2e287851d5d50069df8ee30882075c997833d04814ffe3519352a7fb1b5c965c56d09b505fe20b808302fe159c965866f270b032c10f90be82ff0e2c0bf534f8ea2418297fc64d20a9474e25b91a2a1db43b42e250e18a2216427d0c1930c2937ee2208ee30eea4bfa2fec6e90f1114de37491c482ff2abc544817f1bf6123c3a885fd0f1a020c28c8537096a14cc25f8aab15262ae487093b1029a2744540802d024615dc1c286a71f42193454e85a90e9a1db49af8ab682ff37ec24785fd0a3205fc25a93c1155643865498ab915022a942bb8649270a474a0bfc6970c6a05fc2944dfb95122aac9a78dfb0bfa1e343198a9315724fec55b928f04e627440918a79045243848f58a9ca7f72a4c9dc89d0a69f37ec2fe851915722a4c4e88123269d37ee6fd934d8c6a14a49e0817e9bf717f46fd8a891556105c3a8878d0c821e84549934d0f5e2ada9a6cab90f664a3c28c8aa5269a2ad29fcccab27e632fa6fdc5fd15562a4c5528dfb157117f655785fd27ef12ec54445fda7ee2adc2fe928f1d3d4fde5558ab90eb217fc54085e910ae193454e53f5891e1a5a9f9c64926954fc62e48879115d4fbe3708c60a7db171435c86b3023609e436c93eba1f20e529f4c04b013947fe1b684bb1cc21acc13c86d923fd) (ReplayFast.packedGroup 6 0x540e3a486b4aa03517c016812f073953fe20983a0a9fb190c312449d8e8e189c315849d27f122de32d81a322ea22da8c8c6f70db646423f8c7f10d8153ee20c94faa64314dc1f786ed24ae411c17450ef87b24c821e8c3d121dd53ee1e88d4ea9f30154a3d54558f321e5c09e85e928a93a9e29a8ea6a4d749ac87354f78c1a3f0a3e7c7650f9e436a0f2c20d0375078e0f281e2a2cf08448b3510f80b2443aa4fc0330206071c06e81a3293e018a239c10303f2068a233c47308ce1e82a6fd4df10d94b6631892d8a9eb070c44054f3a30606faa78c0df00c553be3ae91dea9db03740bb803325d153ae3ec8062a9d3216c436946ea9cf4924a3754e5884e5362a71c3dd0789167e080859f0b95538620b840aa9bf216ca6c54dd8336485aa6dc123219953661b783faa9af165c2e451b781ba08b48db8062a9ab064c8ec54d3824616faa68c7490e7a0f2a3e2c36f0f89533e31887a0a2a345443bd5449a52e1ae298bc41b262d4d0e3d79342a87b026ca1e530988425122978c7b125e1036606c9308a99b140c982548d8c5e5232a3fc41328fd454e3c691529ddf0174777518980b64622a65c1fb28f15326274803700c5531e41987d900ca001c153513180ee44c21b2c36506ba0342354c6a909b53b1620f8ec4a98b1acc9ee91cea987048c0df54c1883e1e82a5fc053098942f685e81bea2230d0c888486f90de51baa03c38307021a8c26691cf280e5162a5ec32506460d7418554bb8c92436a999c08f266552e6027805303d552de03e80830a9552d603f80830c5552ce74f8d670a8952c60b283caa8c35164a3054af82b60f2aa08c4291099307620b807f010203140638c1d2821523ea0a802d025a06bc2d6948ea95b1dcc15b93fca95703a405054a98d4a12c435954a78d761ad435284c4a94b0b1c1e754a38e921cf41e454a187960f241598454a93f45d43ea549d883a09346df549b830e06141775499843e1152a34d41528d1525e31f813d282551a631f904b28d200b2a4ac6a7050e1ad213ac275061542e62cb90b8a92708348894cd7836204b40f94ccf99ae333c6775473a8e630d2a48c21103d5523e0ae81189a4b0dfca2745ab8eea16aa671cd2519c552363308eb2a91712c42d285c4a67f1dc499f548980fe020484c54878f3207d2a3dc08328f5520e3c59482a90b10a41fd5483a8b247b29e0c73f278147b62d491ec85f30be43145481867a0c0a734c0bf1cd14c1e01e9306a8ff0de41ce547d83e207d403f915302123674029806928f7123c01646978d2e1a9424786b8a8f304040a95477868e0c2a8a9c02b004e1e2c8899153019a46568ca80688a57126c295484d909a0e3a331c0bf0cc550a6a14862aa8eb15ac26e41a9835207bc10781189cdb1d94736547397ca109c5ca5471a22607baa37c42908c151b62938544a11318d42d881b1211250ee9fc862aa11318d4a1d86270a5a06c4844546b835a189aa34c135082e519e0d7811902ea07baa22c77328b21d325d2d4451749519619f86d6967710a459d5463891a517a089c3cb02261d322e7c0c1017e1152135c5cf0baa09aaa30c775267d04ce099802ca8bf0dec1be802ca8b30e04a2c545da8ba06440b09112a8bb05740c8545b8b5250eaa2cc3830059415e3ac9056a1eb1d6487a423980ba08e25d2cba5086a2d5a667c64d199d515633494550ce1515e8ea83a106f600b2a2ac1ad046e07baa29d1cf28a31dd42d683830e99513e3ba9104a89b026c8cc544b82c60f12a24c13b0745511e5cc8435169951162168429168d510e31d906ea883042c086874ca6f3090c9bc543f84221152a1ec6410a9550ee31a8624a873463447650858852447a671c75b19c52f8e211809b051e0c8a30fc44317c5148e2a4861f0a464212a1bc7710dad50d677c81eea867030405f8456a863123426f5421971e1dea8fdc7b1049a105c22091faa5f74fdc1cd52ef885a117a85cc76328421e9a843d2490f51161e225844d0b0d19ce3b186550b3a421c3d34663818619ca2c3c41725de05240d990b901a2149433192fa8b03161c2c080d08fa3190c3e8542f885a4d32a16c7710e9a4b5e35492d69c931954724542b895a1712a10c4530b95506e2cc8e4991d623a444d90531c9218429cad1f3272a240a8d2d1a511d14fde141829100594e863ba93a0a7c748142be53e190e61f7a87bc75f21ed4e161bf93e325d94d363b1859d0caa421c3d552c3812e4b0a997c19303dd3b4676887aaa22f0e1c9f0453787de14da0a4c149155d21be43783908b0b159c335457f8afe16120bfc17f21b94366322867aa17f030c3385057a0ae1dfa6ffc75d1bfd39a6066858a915b0f9476441ab85261ada0a4c14903560de488b88ac8b5716ac3a64b8d8a321512456c14927ee2a220a4c14921b229820bfc8af113a4af20a4c38b035605243d7817e888b19349a54385809e07ca0a4c149082e4cbc222863503664d349c290bf115a3aac3a5862b01060e12456c1b3082e39a244bc3f30f1111169978aab112e2a2435186410b664dac35991630889225e44b8a89029242fc0c98a9315722a9432490ed115a2e3244bca89082e0dfc44b81930b664bbc0a48a9315722a9487688af28562274359849f25793aae84c8eab08152e365c6876525ea30bc3d34b8da6962e328ebc6ed23ad48ae0c6922a9cd3)))) (q (q (ReplayFast.packedGroup 6 0x156c19d805b03ee45cc06f95f5abf23d828f0d5e3043e3db42ad82171eae07dc0668f0501ba4784afa55fdabf257f2affc7ef1ead57f67b095fb9e0a3d9422e832d01ba56a4a988f5aabf30b1c7b155f780ee07dcaf3d5e724c1478606680bf066a0cec1978f5f1eca3d848f0821b058e0642afac077226249842e380371baa3d9aaf9c05906721afc948c2a910ea001c94855f1938203441a095ef8e2e3d82af6c0e1221d57ae36985c7005615b427155e98436059aaf3c0352b9957962a884870a39578e1668f62abc33d84aefc2e11ec52e4e5c98156abbb0d3c967856d004a0342aedc7191ee157662e98f6c855b081c02d83a924a21edc8d891b900220ab2928c00d001e4942aebc07904be48eaaeacf71018215542ad85591ed63db47b484d1213e198483c55d397463dc2ae8c4691175235e194953111ae4842ae7c5011ed557367b182c11eb5572e00882a6ab9303cc06855c783fa0cb443a55c580f20ccc3db417382e63d8aae1c0ad016e15442a985551ed23db47b880832a1a15bc3448f60ab830cac1988f6123923d7aadfc1751ea956f600882a4ab77038403155b985be3d8aadbc18b1e0956d62b3849aab670ed47b155b181860d1c1868368a50f01e494355af9ebe3b9c7ab55ad831e3d8aa02c533280944d6310909e9b9b1afc416958a8fff0b647b145e19ed61af4195882d1382017c1a98d6b1ad247a42aa85531ee23db43448f5901fa2e6c7b292931eaa08742f087ff0cb120b6001800f10591a2635e82130ad61b4c3638f5d1ede0cac4e086891b9a03447b580f11e0a13b49008f69226a54e2900c07b0aa247a23ffc4d10d7a48041d2952922f21ffa89ac4d10ad644d2344c6c71ede1b4c7ae832b0d7a0d247af807904be0aa434487bf1ed61544a9c8f688d13084c2b584d10ce21a243908f6aa403059c90081111b0956aead28f54ab530b047b155a7859e3d8aad2c17b1ec5568e1728f629cb33964a6c55a189fa4b3aacfc423011e07d27c3cf731f0d5676602842917792e865c58c2d084e2f725a9d59d16a610d45d0559d885a10a45a1559b8bb217443a655998e0a0bc2a39cba528e5565e06e822c881f10542074c099812284c0918aeaab2b516473c546b8c6a51aaac9c6410a8956467b98f88a2af03548ab558f80960532ac6c0530299562e19c91e89abb0804848880d1012054c6ae81a286a309641a85589809e5502207c40f042e1022719c5991c66183aac3c66f05f20342ac2c11503752cee2168b3a96d32da45e18427181544061149100938326ec4e08930aaf7105cabd5583856e0bbaabdd1550291270614792bb2af61b6c4e055818276504aabfc2932575431603e8081218955f631e84bb296d3dd67ba92f4aaf755ec4e242f98f160324062808300fe0be2abdc0c9004a181c2fa84daaaf301f40408799064555de1f6807d00fe107412281f10f2e120c1b0893090df0dbc4375575818e03143cc948908a955ce8b184b5296d55c61bf9488aadf020403f837f081d55b606380bd06d155ae28786baaad30724117516580fa0204498841b22c9383620d8e0c881b020403f84150819559e208840c9d0f1a0c83c4413810201fc2098e868de31bc497c55159d3e359c2a4529785164c226ecc63d09764a5c7304d79805216bc6ec95150c4906c6211809b036206b401695671af24742a0fc415283e0bfca00541f805a06e4a0f556786ba0d94292862516721522ab2c32301da027aab1c6a7050e3982843c429210e51baab0c42929be51baaafc1ff00c155761688190a4370c448914885a4362212aaac4e92aa9556e3a8874f056e1bca578c57715e15566080820902a541fe310907eaaaf038406f8ea0a30b461436b426184b209841c7519f8ebe467c297551d8a6a03bca8e55559dc20154aa0555386720cac756555184b2553e19582a6aa9b0b6c6a6554b8a7e3742aa4d16d0111551e3a8874f0eaa2cb40918a4eaa8b081ca3c536381c25322755d3631d55550e02488ccaa831d443a988ccaa7f0f5c1e3553da0023ee41d4901aaa770fbc70653b5884e412422f82f3276935fe3a984231afd54e62e986588937126c30e8530aa6f5104016546181be10e2051c04b01454446a30802c8adf15bc88852f98ede4be2797c0df01c6039c79742318cee08c2a9ac05901be54ce1948220aa6307b421c539d8b460dfc0dc939ca99f1d4c3c594cea4cb1924932552b8c5e18ec0de43218f3e0c82a55c0452955430e8538597218554962b78df49ee754aca928f72aa5f04240868626aa5b18fc2e24d4f87a6353aa95c1cd1ee554a619b82aaaa4f035403152498abe138242cd049084e21628e5c2b705d13dd692491ca9ee73dd40e38f72aa4b072c7de484590122112a91c10502a522e620e81f0860744f41814235917208d2a90c45b00c1547e0fd91b6aa3b15742c64481a37a1202a8dc4f925a9546605f80cd0b1950162ae9404aa2f0dcc1fd5515843206eaa82c055005a12c4a825513a2ea207294fc331253d544635e8259054d209e299858c8fd3209c3f4550f8d461b8c35a550d8aca125427153298db61b0a95dc6a326511c062ad87008763016c02e83b0a53f4a7c95d550b8dfa193c3d3461f8822189c3158567091e187ca0f550982860e8aa83c4d728b2513aa82c055053d354e1f482932a060e6c3cc8d530d69) (q (ReplayFast.packedGroup 6 0x239c19f8c3324a5568e2848f05241642443ec8803228e139438495b92b463d8405688e6ab47139438495a300c556e6a7895a3800e0a92905d5a51eaa00a41098d6b1ad2482c7b295a3016e08240fd82011eda3d647ab8115022e174c27195b91b0a3dac8418f710a0657c47b755b991ce3d840148d6b1ad2138c6c295daab4756947aa80ff02a1482ead28f5501fe081c0a848e7ab4a3d5402d870901fe00a4ad1833f06820cf47ae8f651ebe081c03c88e70f6e0ee47b5850109b613742e386bd23fa453490555a3ab4a3d5438480ff005200841098d6b1ad203445d895c901a603dc7b58f051eb207ec0a89189212201dc00187d91eae018c08a811709ca13b48478f6eab1757e47ae5253a4a63dc2473d18f23720564473920aa80b370c7b752e987520a9290ec3f524394b9e36786d50e99473601080f50f851c2638491cd1ee20cbcafa51cd8ada1c2419392528e130c9c7ae83391ee2473438451e18b8e37528e6cf5d067215b47b8513d86723dc410985632b813bbe281898a9b9b0a9c6acd1790fa610e2619c5550ab23dac6198f689873155419d87b68bd70d0c8e642a387524b74a944213969e0a8c27285eb1ed60ee41098f5d019a13a42768f671ede352c6ea92f30d7a1b1c2e385db1eda3dc47aa90b106720ab48988f65042e3d5a151c5eb1ed60ee415185531eda30e4afe8f04987317ac7b582a30aa23da42a98f6d0a1254e2151c2a3169f56b478242a38bd63dac1dc82131eba0a8c03b8003001a3d5c10a82171eaa3d949748d8c854717ac7b582a310b31c6c7b742a390b23d642f58f6b0772084c7ae80cd169e3dc43638d4b1ece0a8c19b8f65043e3db4a64867716b10a8e2f58f6b07720a8c1098f5d03ee47a25a7c5eb1ed60ee415182131eba07dcac548598bd63dac1dc82a304263d740fb818b041a08447828f571eca01dc19b91e88773038407283b885471af41518f050a12062c7ac85eb04263d7406684dd09c23a7c24684970b8e3da42a3807b02c23d547778f65042e087c7ab862d1eda183461c42a38d7a07dc06682a31ab2137474f848d1ed23d9c03d8b4e8547084c7ae833705463d9442c96009ab31af41098f5d03ee141c27d8f6f1ece373401b8f71221e01e403d8f5f25ce3da25a7c037221d1ffe2f785908bd71ffc7b085eb2b723c123ffc2130bd63c145a787ff06a6063c1744b4f8bd6568c78245eb84263d7402e81f70bd63dbc6ac8f650422086c10b821f1eb23d547ab90691eda037403b850321622d3c848888d1ec6171c17092d51ec23d9c19590e1806e45ca5a7c5eb1ede35647b2821f1eda085c1088f5901ba140c8588f5700ee084c7ae805d03ee1f6421c8f5b169e0882858c55b0aae3dc48588f68969f084c7ae832b169d35662f58f6f1ab25782858c495259d35666ac8f55041e3d6406e85eb1ede07dc06680bf08ba42c4119867521c142c66ac8f55041e3d6406e82151eae01dc10e8f6d04263d7419b805d03ee206c4048875298e1af48f04e698f763d626acc2131eba0ea419b85eb1ede42c4aff8f5901ba4a4c6ac8e68a163200c8a382131eba0ea42f58f6f03ee49d496d80df1cd33d6c5a7c2d71ec117ae2f580dd169e3d6242cd14524cd17ae2808e691ed201ec1098f5d2bfa3db42f581f7019a03146b58d692be63dc442c91e3087201947b38f5b005e001c6ea848d20da1dc42e886bd0d9a1d34154923b282a0cc47b090b11ebd216603d82131eba01740fb80cd017e1f4c3ec91b51b3e060c896880922520cc41958f650422086c10b96011eb23d547ab859120d2183433a81a710b208ca734c5011cd1373619c8dcc9cd312541098f5d2bfa03340658d6b1ad23a7c32c90930d7a50147b3803709d6018c3e9917922723d7c84f912f0b5206dc695d13d061517ae06680bf015a57f47b685571ed217ac27284eb104e3d9a2f5c0ad2bfa3db469587d30aae3da424a8063005e00dc2808f670cb214cc2f58e68abfb084c7ae81f7043a087c7aa95b7a4ea3d92695d1790306367c05c82131eba56dc35e9139054e0aac7af8257002234ac7aa83a91eca084410f8f591eda22342ab85c71ed257ae28086589a5707dc06680cb042a08747ab8f6d0aae3da424a830b0a620fd469555b79b3e02b41098f5d03ee56dc7b291e11eda087493a8f54ab6f084410d8217043e3d647aa90691eda22342ab85c72a1a3da28f0c5571ed21c162808e9e842757d4109865381c6037c1dcd5b71eb1084e7b182cd07723d941968f050e0a1f6c3e382131eda46d402c96030306367cafe8f590ca60d621dcd6031b3e0ee40fb821b042e3d5483491e102a63dc4af590748ca707dc107820d042257fc7aa8f5720d23d94215842702a601dc0d386530f6d580e3e996050e0b1c147b782cb058a3d84a308f5a8e0b57d41dc80cd0196037c6e184391ece3d6c38286d31baa3dc42ed91e11ea90ee6ad48f5b077257d2affc20f041a57fa1dcd5e31e0a00d41d280df00ca1f4c6cf96011ec60ee47aa88bd2c05580610d82172bff57fc7aa4213843e084cb005609859e3d72b03c6370b8957de2ad85550ab23db47b58f690a0254e28f0d5f7042247847ac5605abc63c12afbd5e32bee01dcb01cf57041a5806afe8f58abef3c147b2833b2bfa3d6410682131eae3db42ad9601006a3d6c15f95f701be3d82b00c2131eda) (ReplayFast.packedGroup 6 0x138c054832b02b244e4417914b1b4a48441fa851f0c1606744434689855a3da403d868901520d347ae832b0ca60ab47b4807b2b5a3c1402c84e30d7a41b48708f668d13138c054834d1eba0cacad68f050ca6016494845e19eca082c0fe8f6d0f7e3d62156c7050d7a14041a680a91ee217847b284e31eba0cac32986590b8e0ab42ed8f548bc312542af84e301520d347ae8653042641acaf88f5f1ede140c7778e9f0d7a575c2ed95391eaa08247b644e3ab4a3d542a780a92b5a3c1410995f71ee217847b685530aae3dac7b48501108e138c73445e1abee3dc4ad28f55016e02a432995ad25e6174c7b385e11ed61404056868921ad1786ad68f05006e02dc054834d1eba154427495bb1ed21f4c2f0950ca0d3081cad5482d8e323daa1a6c82d069a3dc405495a71b9b1c5c7b74d9b891a00b2416c82d1ed6084c2af80d1004a27047b786cb0a06359a416c0a902e70d4cad3882d1edd02a67b080a902e52d3e27484872b761f4c439851c9043096401a95bb04fa20843ed46bf81a2009426e40a9ab1602a44e082130d7e021c7b840a9969e3dc44e095ad1e0a084c6cd8f5d1b9a377c0688f5f01520d0403c91391eca46e48bc87d324ce56b478284eb1ece4bccafb91291ed9366e5a78f71067e27041098d9a9b9b270410980cf1b372ec438a8f6a969f270410980878686021a5a2c32f0f6d2ce60ff82092b7e3d624aacef50a0e3dbcafc882d8e423d82137c26f07820af22f0c5710656194c02c86bd240220b47b488750bc2155430ccf6f0d8e3dc21dccf6f02e63d847b183b9059e3d7416d80f51e0a3d6c060856324de1862473c6c71a964b3c37987fb89321ae230cc2590656194c6e643b99ec63dbcb048f6f02e63d847b182e505b63c147ad803506560ee47ac856302b214442c886750d063db430c81ff02f63d5494988a9168a3d9403c8077038a3d7c8908f56877303e42b187fa85471234ad04173abbe3dba054cf0501ba3d640b98f550ca63d8419f8f5d06823d941d483431ee21afc19e8f5f227245e43e9883321220ee47b580a9054605442e3800500ce139427592d51ecd221e8898f568e1307fc89646d188ba08ca30cc503216117ae07d85ea88db49d47ae40ad88da084c0568343167111b60ac8023003200944e08f6f0d8e140c91240ad9eb23c147b080ad1eba57ec7ac8f05015a3d742a786d311f102b627180ad016e02e4109888725263d8c1d28f651176116422d846d07ea18648348f570da219d41198ba310121af4a6346d1816e153c33892e50b8e182c91a888c8c3335ac6b484030da24b9430c91f68da352745d1870d1b09138e1a6834f1eba4a4c7b2449b8ace41fa0acc4e302b23d7436986cb1ee23dbcafc95ee88d7045408b92e682b31b4478284e30d7a05641d295a51eaa00a41d4849b1eca3d8c054820903f608047b68f591eae15ac2358ee71ebe44e48bc87d324ce13944aa449b8052008400d95a51eaa05641d48f650e12138c35e849b0da23c1447383a504263d8c5a78f6108d2113ca0a8bb11ed60ee49438f5f1dce3d5c08c80770b5a0aa48f4825909ca3d6cad884da969f56947aa86d11e0a126c27186bd0e1203fc0148653169e15b4a63909102a6171c26d84e5105a47a25a7c7090ca6126c27186bd250e3d7cad28f5502b20ea47b288e71ee21c5c7b784e30d921b147b88029003600840138d6b1ad21c647b58eef26820c2a473c341068e3d847af8653250d1b460ac95a51eaa2d3c473821309c6126cad28f5503163d640fd8d9b239a3dac1dc86bd1ad635a47b182df05b20b947b08f5b1ede497c38b80771ee23d5c36886cd2195366e35e8341056a0d1c7b08f5d1ebe194caeb4b4f9eca0ea4473d5e31eb9126e5a7849b015a02dc2a784e30d7a56947aa870901fe00a493384e509b6171c0a99091298e3d7436995f71ee1126e02f80b70a9e05641d295a51eaa03fc3e98d9f22f2054c2e38d9b1ed615442aa85532b863da47b88f6d09363d741d488e71eca3d8cae880fc9b3700a42a780ff016e56947aa87d31b3e054c2e38d9a91cf138c35e81592b4a3d5410983a922723d948358f5e89c700a447384dd09c6573a5c9d0910fb2019a271c02911ce138c5c995d8a2631c64ae94b93877200a447384dd2b4a3d541048553172614247824b938052239c26e84e509c6171cad28f550e1203fc0a98f7b2122000ca7548e7ab4a3d5438480ff0a9e15ac2b2855f1eda3da47b5820900f60ee47bd855f1ed60ee4ad28f5500b6153c2b58f6d04121c242b28f6900f621d43e980290b8e137c27d85091ece5324782415982b215ac7b695a51eaa153c104855f1ed60ee407f87090aca3da403d918882b356947aa87090052084c90584db09ba171c35e91b11ed60564782818b239a3d640fd82b517263d720acc8e71ec200a490584db0b5a171c26e95a51eaa03fc2e98f6d0412056484886530d7a56947aa87091ad635a4a638f5d25ce1b4c08a8f711eae156c89848e7a3623dac014920b09ba136c010821311ce03ec5d885eb2ba946c6014920b09b657641dc80292416137435e84db0b5a171cad28f550e1203fc6b58d690412154c8d8807724a23d5c7ae811525cd482e90590910fb2142478295a31eba494c7b084fb0a0e50147b3449bab4a009c2aa85531ee23db483a8383226a126c08c52538426))) (q (ReplayFast.packedGroup 6 0xe825bdcba517292c4e324913b0c212bc65788b12969f333c68b4b459a36317a59cc0710dd60bc2537c3e7261126b671486b692ab11049df810f07ae0f22477d4c527ba38a48e790b691af14bc868937a910f057c1bf934890c7107ca2f83a090b3106473e43d1883253ec02883d087ab0ddc1ea813f073d211e1bb83d51ca920b61ee944a8fcf108c0f7470586ee0f54a2746898eb21d7c5bd83dd0eb233e43ac875b19fe1d7c5bd82b7135a1d7466886a30dce135c3449459052a0bb402486b68d131d643ae8cd10ebe2dec3ab91048ca7107c73f461b883e0a2c6a746198106159c8714585843216122f0c73f0e960f222e1c7b1083a3932290c7af24ae4f3c165847a89c71b6c598449b8ba615ac125446d824643fc2df4469896213042e1945688cf1d54a60443b8f1a477422a43b98b3a3922155c63f281d0a5e6bd81ea84db50d40c8424b843e19c2124c29702960e8211cc7970a8a152c109c0ef013907b63a4873d078d05de14792ba82e7154c105887482b30d3c88c41578a724fd20a8c0e3168903f61d48177229a54a205bc41d08fd02be3cb9486815b085ca4840a981ca351a007c04f28f500369038002800b14e489f400380063d74afc80051ec1000e7b18003227a3dac1958f6105c22162002c003065a3d941948f5f065e3dc41958f5d2b664172001c0a90006001484195c30aa65762002c0032b5a003c05480fd001a3da47ac95a51eaa3c140568f5d000a1f4c6cf91790a02196474f85c70d7a572c446400dab4a3d54ad685590aae0032002cf59015a3d74ad28f552b5a3c1400780a901fa034c03281730a0200147b3906d25aa1af42e394c721222232056d5cd2b5a3c140078f61015a02a406980c1042610e43e987db237e1f1c05b8f5f075602bc7b240b7801e3d84056904720ba1b2c6e68f70801f02b400180b72b4a3d5405480d3018256b4782821301f630cc7b58f710aa6003c7b68f5d1ec65744adb40ad800602dcad28f550152034cad68f05074a02b48a48f5c815b0e9405b95a51eaa02a406995ad1e0a56a47ad800f1ed610e43e98d9f02ae171c2908f6f015a3dc4369850121ad02b6054800f1ed603ecaf7400f8aa615547b68f710da62552006cf71015a3db2003c37929fd000ead28f55001a1784006800f000e3d7400183bd0152420cad28f5504123db41008f571ad635a44aa824b25cd000e054800d04721f4c8df95a51eaa08047ab800f000e3d7400182ab1ec2034c06095ad1e0a056410981511ebe02bcae64151a242092477340af84b6235a006c00f000e3d7400180a901a656b4af38f04800756947aa80a901a60304ad68f0502b2084c6b58d6900f201ec03b80af000600347af8f691eae0194136840522421f4c3f391131b3e186c0a8959f08ce29ba003c0a901a60ee47b0843b08b607b405480d32b5a3c1403282390006001a21dc3b91ec2003c21d8007015256947aa81fb1eb2420c1048f6d001e1c8438c8619226108e605495a51eaa07ec7ac908304123db406995ad1e0a53249798f66800f0ee47b095a51eaa02a406980c32b5a3c1402c88750f6e45cc11c87d32372001c2e39267054e139435e84e0887756947aa80a901a656b4782807900ee02bc7af8f57256645221dcc00f2b4a3d5405480d32b5a3c1407b8f5903f645247b183a508d20aac03c80772b5d0aaead28f55015203dc7ac81fb01a6030cad68f0500b245cc00280371ef647847b3400fab4a3d5405480d32b5a3c147b2820708da57d405480d32b5a3c14ad28f551eca081c23695a51eaa3d9410395ad1e0a016405480d3001e21d43e981731ece0aac01780351eb6099405480bd02b2366a155d5a51eaa3d9410395ad1e0a016405480d3001e45ca0b9d5ad1e0a00dc155400f9eca56947aa8003001e05cc7ad82ab0fa645e497495a91eb90aae05480d32b5a0194782417380f63da400683532b4a3d547b282070152034cad68f0504f20ee47ac908302e63d741d492db055620cc1758f67212214348fe85c70cb105ce0548f6507723d640b99082877356b478280771eae01ec7b4800d000656947aa82070152034c0ac821308ba364421c81c50fa61f640dd930110c6367c40483f51eda2234119864d08750d36343849a855b05448a28438855700dc9b184e9221e1f4c007819da2f20a92054c2ad015215ac59c8f6c815302a415682ab1eaa081c7b282011eae01fc1048f6d17363dc40ce882c85570ee40ce8f6b09c602a41a68f5d065656b478281590426059c1d286530fa645e415282ab000e1af4a8688ef1ed22d3c7b34653877206747b595ad1e0a02a4329936324ce3d9c272927287730ab42ed8f55041257621a4c4e50cb10ab61568f5f010206747b580a904260ee406883492bb50ee6054819d1ed615b4aed42ad833a3dac27180a9069a3d7419595ad1e0a194c02c8079250e1edc35e91b526c63d9c24682ad2442576a156d5ad1e0a06747b591b526c613ec7b3419d89c602a41a68f5d065656b4782865300b2084c2af819d0772270406883491ebe01e415687b7250e46d435e8dc320da3d9a156c19d0abe084c1dc89c101a20d3c8348f64833b56b478280a90ca6067435e906d1ece00dc93685010abe067435e84dd090a0ab47b484e30a3917860fd8f58833b0ab47b4855f0426140434485e120d63d7c1a68f5d04be) (q (ReplayFast.packedGroup 6 0x2c5a259c59316661d743bd88eb102623cc42184b30f462792259c35d1646065c574822921ca19fc86c86430aee2c7496c8b0515f6168c318819309664e2a3d1c35d16461e8c2bb87b48f472c142c98b330eba1dec47888370f4613bc3dac5ff15f51e8e2c98b330eba0d74591877b14c223ac44d849f287a14648228b1d0b460aaa2c9cb2b14c2164c59a835d164605dc59887030dba1bdc3b085f5162e19347b186ed20810f36326924e832f0d745918197162e2cd432683cd16662c148b990550ee31c449ec43cd832e2c5c59a835d164619341e6912086cb1a7c3da4197960a1dc45999173032d06c6475885b2a2d065e5308771166646fc0cb89e5083a2c1459a88ed11d6070c44d88f310861e8c58e85a928d6516c29386410c4e36e44a6809b06ca4c3c0d847a38eb219041ae8b230c9219ec42b822315f644b43fa45938b262bea3b8c5f1114a1ebc3a7819713ca2c14320841d0b8e0d745918afb0bce2c3c3b8849f16561e84947878b16621c0c59a8b1d0dee19244778efe8ee30d7459185770f5e1d3c320841d0ee2220427b80091d711dc60e192bd1d3a2c720cbcb351cfa1bdc5988771160a472458e85a90c662b1c89e91c11d66189459987a30f4a064c29391490ef623ac530885b038a065c4a68b2b0ea21a8c3a6932706d650541fd8ad6958f39f437b8b310c862b1a8e4c35d164619248e04ac7a37e3d8c5998765158e441c59551c186ba2c8c89e8b330eb2215c2f98afaa27b472473ec5f516662c143ac91bf06ba2c8c4a6913d11d2414c93287a914c22c7421285a90c6636e475986250a4e2cac73e8ad7086a2b1c8f586a31eb139f673e941e914b47042f88afa8b97141c967459f961e2c5c2cb88a48b272cac3778a6126de2c1223cc5970eba1dfc2c988eb11d223cc0e190c1108643cc85385cb0b3e19e402081fb024e03943fc8478a37f190c59a87591ec5469638c8462a2934524a11513da6da4dc457d914916613d8e4778f6315f644f4599905111d243042ff94d7161d44f67b191218c0e2bea7b1c35d11de2c8c59a885716660f347b18905279218045874f6395d2171c59a835d164611148f98f63166210949b083e127790f361ae8b230aee0fc41e68905088a2cc48e286e316550f361ae83cd16453dd61148f7491df174c58b42b9857209da3fac5e5161d0d761ae913c8a471bbc477442fa34a1dea1aecb35226210bc32188fd084a1fd456b842915d21ec48df824d016e1074126863b085e44845308b050f160d7404d8523017607c2896c599230e184481fc11b265d1fd63c69121085e190c82a86f7166223f437a8ae926c247fc595457b8d463982217c42f160915ce25a851d8dde4c6a217d12d1656298481f828f085e10c63778f56885f2cac530817716621c6c3888b350f5a2ccc3ac87b115d219d44a4894b15f647dc2b9857b161e4db49b4905511d623c4212843126c210a421781c3113620e456b92270fea0dfc6d288312466064c8ee865b257a37ac250851ca3bb429c24f91e8a07f2cac8968b350f5a2ccc8ee936b0b062cc438184e30dee1bbc81f51dda25a47dc8ee8b0ea3ef1eb4599942314c22cac59a875902ee0a3c5988e610dee1a6c9e551e982ee0a3c59886b90d364a2a8eecafb225a1eb45998b350eb24db447581c30f2e1a442f78b17214e127c8e6c6590a89470636e91c0a3931bdc8e0c537166146fe0cb912196561d445309121212944c689884e2a3631d4482f518d8c72386a896d12d0bde2c5a896d18d0c0a44b4599518d960a18145999173a846138c8a4d36b165544b68c6912d15d24d845638b3522e6416447a871310d24bba896cb350ec64484301860515f62ccc9b688e920a60fb459a87632292170c21287ab0caa2c743c5912ca31b2c14890894d231a2ba412883d90d3246c42e19148a36311242238580a31b2cd489087630c0a2ccc8b988e920a623d44348a61231a10a456b8e1b0ea22caa8c6cb3527461ea28b9cb350ec6180c9b68afaa2a3091c8f35149832e44b289ec605166544ee5989131965605dc530512d96564ac453041598ac60562890c639160926b614289ac832f27943c6878b032e2b5c0cd8b1ca233106c1b093aaa20f1b8c92b5105a0d2411c20441cf8246073a87fc57709dd438e37b8d22a1c318cc29384af0a95434603a805901aa49c2865c5630b21302e417916d01b128566058123142942de03c91c0a1631e2c920508386de0e4a83fc6ed24ad41ee173906986960af282ec25f253d3dc63c287a09edf11041bf8e549edb093c7af4f6b86e623823f4c03d09461fa40444f6999ca3d9e2f48cc28f9f1f3c48089071096216c43481bf28de23dca424f65a31a439a7b1cb1715d22b5c7b0c42923e53d7e1b384829ebb165c3ae91509eb707ec1174e7d897e0a6c04c8e7d082a06dc19191c906493d663a8932729053d5e25a86ba9eab240442d889b220d3cde0dd81c104321892782c031007600f479b4eef9ae2136a747c0270056456c71c84c89cff1ba497c4e7d8a9a18cc29885469cd31ec48fb4e4d884e10d45fa4e498aae41ea6e6c1f1009607ba6e1c0592581366e05e80c504a93646157944e9af704349be4d6b87ba0acc223944a9ad31acc352939e9a8f38a414c86b89a3704240de4cff81d6317e025809e986735c426f446985321e7c2348b959d1e) (ReplayFast.packedGroup 6 0x1f3e9cb8ce68cf706c421185e9083e0f7c74e40a78362108c20a879f1d66368c3ba841b270e085c1a59585014d06c62f48423083e105420d8a0513da2b240d88427085227e45b4812326be2dec236849f26a22d4a0d8c5ef0cf627b420d8415083e108c2f48a0503621f3c42a8b63142a17d46594855884617a44f6867b03621f3c20d8415083e281411489ef0bea285451847cf996a08a451941b18cf62b244f6841b082a107c21185e9140a182c2e387cf0bea06c4091822926be345a0d8c36f14b227e49af83af209a23dc0d847cf8cf62b244f6841b082a107c21185e9140a16a430585c70f3e215411489f129b2064c31386430f9e17d488489f693e3108c4f6885d108227c42fa90e713ed27c642d886d10c2241c9d1937a90ab0dbc30585c713e21f3c32181ff1d66064ca72885d10c242ec42a8907072239b49bd855b0f9527c64f8812326be17d45c1467b8836105420f84230bd22814564836f13da16a430585c70f3e118443688711096216c421839129b2064ca4686270c8619ec593812314961f3c4f84b27996a1f3c5b14ac993da106c20a841f084617a45028b27159627542f78ac3045217d40cb8ac8968f16a498882550cce189a593c9ed0836105420f84230bd228142138b47211628544f482290bde2c9a5a3c41f168e17d459b4b4793da106c20a841f084617a450283730f3e17d42f78b2513ce08a47ba86431d66064ca74948493db106c20f89ed168e17d45754b47883e106c4f68abd15da105421185e9140a28563b284350f3e44243bf864311d63acc42d94d4940f42f40e749ed8836105420f84230bd228141b785f513da30d45ab8c09174a281c3218bbc940f106c2f48423083e30245ab836f0f3e3acc0c990cf2a2d27b620d8415083e108c2f48a050f3e16a450389ed27722d32503c75f0efe477c47588e9142a216c829843523b2394c86d4a05940a2e6456689fb024617d49af8a7a940b17bc5028adb13ae2b4c55d842d0452422c2fa8ad8940b17d45a38a0526be2f4c5038be4968f422459e4a07968e0db43b293552326281a5a3cb3d26be2d1a844cbc3178227fc9c78bbaa0d7281400847cf884e0dcc3e792f4940b28140918bbe977b43ac86d4a03977a536c501505597b230a49078d209c5b38b41a283c4a0830cdc1998ff086c70d6c1b195869ed30ca44144f63838e51ba77fc49f08d90e4e8bb83929d4f10a48844ba18bae368c7594b5396a62e8274eca4d0022347c9dc8cb89ca7064c7294ce78852536266acad5177a280c9dc8bda99a31d0439c87450e9634aa088c1112bd1316679b862a838304540e045c98b3a19542e44c558ebe1d645b84b05960a17a42ff86010bf6334462c8c5519a9316632c898b0eba16746738c591a2a19542e4883f11e64db2673c59d0eba19142e4883f10f223cc48288c50ef619e46738d21215e326a673c7151af133462da8f6918d2344c693859d0c8a1d8c2e48879118a15dc33c4c55989e476c6734b058bd217fc26d86590ad633445828c5499a317a42ff84db0cb215ac2fd8cd1160a33b2668c5e90c0217fc74e865909b615ac5828d010cb2136c2b58b0519a2215a74ec5e90bfe136c32c856b160a17ec8d34cd18eba1d646684d05999e341273ec131028200b237cc1f90df1056607c815892ab0e0c4aa4e2183f2527a6c6c33725d135e63b193d09aa7149c6bc4cff883654ea671c1fb2b2d314e03c95349897037c933494d804e253260ec41d2665252e3a3894a92931e344a4435d8e6a0d7259ac0fb2195092620f8248966718f4a154b3187ce4a5a591c7af2ae92c760189526962f0d048b34b0f8aba3a9a239c1c708e523be01288ee900b1de44024b058c62388257dc1e119fd2ba610a913295af1bb46a94ac78ada1e2c84f8df500d12796077954a82270e0c0894967883652f24a6c01b2111252e2d793c092931e4ca3e48ef80323072452c63328d9209e3c591ec900b1d6467147f59896315c3268c528f972014a3c47b58cb24b542a44729ab320bba37dc0eb1ba1188627c89668b0b18842c246f981ae55a22cfc2012a45166e8c791b92b7a36322c9c41708465202263c04f091e14e426344e38aba209a238c21720d5119623284710f4112ce39f92ea86bb1cf43a487431865065ea3791c721cd004689d819715d20d7459187f509660894271822b0021138e1ae8b23032e2ba42c98b3309c61fd4582822913ca47bc47887cb06aa1bec3918b2b0ae215dc530937f15f512ce1ae8b23032e2ba42c98b3309662c3c27187f5160a08a44f291ef11e220e43ad86f914c2108c04d86c10e5238921bac5971c4900464a4894b0f6e1fe42c98b3309c60d74591819715d212cc58791ef11e6210c478883711d6070c0088afb0aee19fc11483750b7e16e427b80330b36049a1bac4e30b262ccc1ae8b23032e2ba48f78afb0aee298447988430cfe08a44f286bd093e2c1474f943c802325244a5922722ea1edc3fc85931666138c1ae8b23032e2ba42598b0f23de23ac0e1885b0be62c5c2cf90f3214e191408d8041163a1fd411487b508e6049c56b801106ea42dc1ff47f586ba2c8c0cb8ae90b262ccc27191ef11e6210c33f875b0e3e488a3dac19715d20d7459182230452491c4f247a384524aaa271c59322622cca259c593166612cc271942323a62caa259c4b30bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30843ad836f0db643ea115c12103620dbc08e80a704560bdc0cd827e85ef048408e81b1037e213c41e81d10bde029c2118a19147a179451585990b7a127c28e422b824204740d881bf109246bc2f7842319ce0bdc1158a4a85ef048408e81b106de029c13fc689232509ee0b1825f87ba39e2115c121023a06c40df8849235e339c427881703a217bc0e9808518ba048408e81b1037e21248d7836f19ce431c05384230bca1f343cf84b51ad2152c36c8519060243ea0e8c121036204742f780a70846106c60f8a4719d6066c0df8849235e339c68641b1882a17bc5e881d10bd204740908423082a4d7c0d889fe83a317a420a8121023a106c33241b1845206c4231922310da1c9c92241b18e3a08a43c088f31086055638f867e82572cec5d64121883e004208ec5e90bde029c20f84230362106c12f879f023a27044a18941127624340cd82f6823b08ac0b1841f036217cc053842304be04742e3841508360f741fc81210446062c13d827f075e066c7d48f1f03a204040aa8033102a1ff4848889d0fee1f64095806709d64af21d7caf30dbe2c640bb8b1a84ff1e04475881303a2066c1d78ae083a33ea478f81d10202055401980d5119109ee0d8841f0bde029c211825f083627644f089df076227a2090c4150846029c11583dd07f2058c0d8841f0be617a408e811b0b8e0644035812104f627744ed89df0dc2278c3c0828f11d6070c95e849f13ae1ae213dcf73038e0c5418d8fa91f8e3f040808155007e096c13d41218456058c08d83dd0322105421180a707f2107c2f481b104be04742e38fad1f7a04040aa87fd0fee20041fb84250c9e066c7b98b0b0636048413f8fcc8c9f06c420f841b084627644ed86e11c2d0fde7d681011f7a046c7ea83c507ee0b0c7e98fcd062a00fcac8812687f307048b082171ca90ebe0cb8b2085ef1e0447588130386226c95e8deb21da127c28c8aed16123814042854a845706c408e841f084627542f48abf014e2b0420d85ef157a2b0c114825f033616645898aca836317a420d81b1180e106c21181b1024628420d8c5f303610896372879d0f2652548d186a328a506c612f836f014e108c2f482f7075e048c08f81b10852065c75390e70c9e1f3c1d88225045623ac47a80770346244c42d8869101a0fe4a99920e93af27e471446618d461ae21d7c2f70bd2097c0538423075e28a451983b18c923a9a1d7c2f7014e17a412f8229032e32bc12f82f70452065c05384230bd2107c0cd83af0dc228521d7c22906de1e049ab88eb11ea09e4409885b10d238141ff8463010a198217bc5e904be17bc053842305ee0ebc652819b14550ebe2f78423075b048c52442f78bde108c12f87cf05ee048c52542f784be17bc2f487cf1969098ea6f846084bf17a420f8415084641aa08ec2f70b6a106c20a841f0846047412f85ef075a048c1318ad2875b16d4053841508461de420f8a0113ae442c2cc93a9093e43dc13c8cd506cb1a6c35c42f7882a108c08e82f70bd227fa17bc41b082a107c211811d04be17bc2f48bbb04c708a49c689ec84bf27ec56681230bd22e6208ec75f014e107c20d837304be0bdc13184e50efe23ac47481c310a60eb41d8811d02460484570893315ca2b7c2cc92bd26d63dac245836515cd098e20d841f0bde097c17b80a706e61d7c3bf88eb11d223cc42d81c310a6210c1d883ad023a048c0908ae315c224cc56e819b0b324af442b85772a2e0ffc7b5848b0c8e192c33f843304c6089c8b543ad8846106c50842f78836097c2f48c0684bf0dcc3af85c7084e413484583af11d623a4a65885b10a61ff482483ad22960cc412f82f6942b312450f8aff13de315a505c07d063d28261a78454940f11848e388ec8cc30bcc3304a058052007c0a649fda68a3e443888f9293f31d243a389f782ca04624f8c9ed072927be0cd8123140d1e1e06394590f0d27ae55d89eb02462cf24f6cadb1412048c5e148df80aa1ac446f48f785020a34016485581c60d6442282328f0f1dd48be95948cf71b146a54665a6be2e62330c353063d11b6213951686c708a4a3740a78be6029a0d8ca5727723312053c46d0f3e10542118ba1014e199c332866103621dd42d494b508360f74a5083631922106c20a84230f3e354ca2c8e2d01320a3418f446d83620f7423644cb8452421a236c5e9014e132c3cf841508462e84333864303621dd42d494b5083e106ca5087492b0a0e041c191590cf6127c247958d29f251ec7ac86b500921b640c882230f0e21545db8a2508da31ca42ac85511ee2ebc9dc89fc90ab21545fb48f7832e1f3651393b918e919ee3a480a70cc2190c20a8423036216a43cf94b5083e106c3ce87930f321ae413c89630536516435990e10db219ec3c3cadf159e2c249518b068cf70dac3e68c9d191a2edc5128bff04525042265c79f082a108c2f485a9099600a43528d5318b21bb474844cb8846029c3cf84151742199c0d887750b5252d420d84cb28b20f7ca5044cb8f3e10542118ba1014e199c0d887750b52106c00d829b18b2132c3a494a127f21e1c25f86ba814f029c3cf81b10cf6141c0bb91e490ab4ee4505467b8b521e7c3128495296a1e4c33d8efd24ee0a6ca2c467b8b521e7c3128565092a137427d931a814f17cc33d81b1084610543cf8eb31b46029c1e282b723c9) (ReplayFast.packedGroup 6 0xd6c0d24a15818241da509c2791401283e29790cd04f2283608d8a019db24bf441a49dd88462772136c2dd04d927fe10b942493f70d9c59f49f986f20f9c76248c5a1b223143ae8dec93df048ca7949ed88be0bcc1a991d093d304ec76c49e78846026ca1e81f30a323e824f0c41b06c21a240c0848293bb026c19149db8836120a4ecc3e70cbd275e20b924093ab0fb412045298a52391417f85ae855b037c156497d880a4582099c145026525de01382ff292525ce1f2841904a31ec4128847c92870a64192494187da0b9a496cf2b1e8e19dc7a249138c623a12471c417250122068bc87d329e120d62118e988dab109c230438580a60e12181c74d080e0c0a367cec110b246ec1be93f71d821d2c5998c908ccf0fb47b64493868e3342235c3e50d110b3625d863d25310ad639e86b684cb0e0c13d41b58d4e099435a406d947a28dc32a8a4a808f124c0da806d0cb2136c832856b008e1d4c3a787950f3615146dd91510c11011e03684db0ad61b4c16486591102419403582b1036a01f401682cd0d9e1b5424982d1008e11ac15a866703162c1430495930f1252ac3cb87e68ccf196436a906509260b446dd85450f2e18f43c48608856b0ad418fcd6d1b750ad612391e70c7606a63cc81ee80db01ac15881b500fa00b415a82c900da1b3c36a86d30926136447180d1063e199c0d493410ffe20d41619593068a52ac053831c906b0b0c6dd91231bba0fde1a2831c835316b43ce87390f3617bc0d483f68ccf01f4023812d0f3617bc1fbcdbb0fae151218fc06b056213640da807d00da0ad4068802d213e16b41fb866728d618cc6dd41b585620ad4164806d00d60b0c48984db106a00b4068831f213e06d4333912e863f0b0c164891309b60c7c27987ea863f0b3403582c305a21b4c164891309b617d441a82b109264d3c18f87bda7de347a18fc31f005a03fc8118f81201640a47f59035125a121c3de4835810220d249dc07f2645244e24982d10586157c2b2934f0a8e3242486c7950f3a120a471c00b23292206005806890ff15542ad85592079124e166817909fe012424682d10586124c43f943109ba032406782bd0bd23a3a43fc4ff0092123416882c3160a13c241ac31f126113ce053832489e349dc2644493809213fc1579541091a0adc9128383004250c4aca82c911c6029441e869b09ba4b7c24f82a100be17a42fa85ef092636e4489883509e2220441b81c311e213cc7518cc089e74af467e85b90e4a4db2278c4f309e21b842bb8d10906b243436e84f3110221fc0e188350d861c942dc8cc292273194634890d8eb64dc49e693288727534c09183928a5718742b3852a918f03142098454917f1054204485d8eba3152427c5510afa481404545c5a096171241ec5ab222116c63c5874d0b5f16c42d7480d848e18ec3f345af8b5e00b23e7d2e32b1a1ae23e6c6ed25f10eee1dd874c8c9f096432746e58dca3ebc0fc8faa8dcb08040fd8fbe8dbf018c58e803300051a2620f91b28ad315a42964665837216c408c464f840e0ea496e8d8c8c9701dc45f4647842e100cac24611817e03342c845bda7be3432254c6490c8a31421fdc75319e1011e023953687ef06d43338eb2878704b40f543b1878641a2180c30103d507060e086331aa6517a1d7c4a911490cce01980dd00c90c069178ae885ef368c7e4427f80f20ca43db426381f61642115d0e31a4d0746463911e839f1d043a486d6836315249628544833f026c9cf41218326098a08ec3830329029e08e85f5084629542f7811d014e17d40d881d1082a073c5e9812119de066c09194c31092213c8d78817033d073e0e7811d0bea029c68041cf839e06c4114811d0bea10540cd822b0386230c13f9391175509fe2fa811d082a2edc2fa811d082a15cc5ed422b845607440919186839f07441158123036208a408e80a70bea10540e78815217622748c394c3179908ae0d88229023a029c2fa84150bd232b45e0819b082a04742fa81b117820744ab08cc68363074408e85ef014e108c20a841b0f3e06c45cf8c13141e30940cd85e71806530c09185991092213c8638817107a37ac70985bd0a32021424f854b17f106c6053841b036230540d880a708361054211811d1836179c6008b9d141a074477f93508363106c08e8c310362106c2f38c068363074408e8423083e106c0d885f514f6066c50941b18bea16642da8a7b142625f460481b1230e5364707889911460ccc863881910a218440e790830c8e192c113825b216d08968bb918683a317d42f780a7083e108c08e841508361e7c0e88ad913ce2c7c0cd8aeb164a08a411288c30cfa15c42bb8afd160e1794588859923f202147178b2c844b2b644f38b1f0336226c86e85e91621074620f85ef023a029c58f8b250c922cda0d8c85d113a461a0cfcce7262a345a090c5e9196504760cf8121036204740df885111ea3a8a0cfc5e9024204740d881d1037e213c40b819f014e108c1159101044908ae08e812108464d7c5174225a6be06fc425886d14520d8c65741d18836048408e85e926be301a0cfc12103620dbc08e85ef014e108c20d81d104562fb46098a0f12e617940cd8c030b3208945a881bf13de212442790c7235e205c41e8deb0c220fec0e985bd0aae082c21980d7033d089620d85ef036225dc090811d044a)) (q (ReplayFast.packedGroup 6 0x1ebc67f479180522532249c791129110063528ae0877f10042494111877e0442599c5a5166502d63c98325016a0c8a290c3db0a41187ea5a861e972f037c6e148e78ada239a45bc1051ab908d606e8234840b081445b4b83803a3a3a5bdc0e32b8d02a60ff80a896c713b4aaa4b5d81be54c2118c1ff046111a6775846896af3bac6a3440d881a507a594d41d28011b3e1f18b290d9d231e4638b57076f0f9c762868913f20a2c1b083b7068a124c173817d04812d5e46389f90c3605dc3d487590ebe2e2a3d4c3ff0ef623d443488e920a61ea25a8c09326192d2e26b945e964b0c944f3832295cf277441a89e786b60c2a3d4d0550e262d4c3d48d20936f0d6c17448c7aafe2aba063c0c7118d2166148805307451a861f3945f10b116863d994ce8843127c4f343ff964a1b6436d8ae707fe0f0c5c343ff969610841ff86a10ebe1dfc479871b19222abc5958d09108619fc211809b0b4249fa350cb250bee10845a58cb916961b6c5928b2b137226dc1b693a924fe1a842f98cdc88432d445a5842096a34b845a5c6db164a1b64573cae726d649dc1478a8895cf2b9c64b4af786c22a2242cd501004e4bea1fbc419155e27e4145836107ed06ae14981ab07ce0e7c097852283571d241bd837d239e06aa387c3171dc910862108b248bcb0a4409f885888430f9c4e08aaf1d8a1a241bd837d027e133401643ff87fe180c59243ff88421b6c57b8b250bca0ffc5a58c968bcb0ffc59291d308410ffe59284210bca342438d870f19ba4fb4690437386e60ffa210c0110db62d5c5a88b2526d610825a8c6db16a2325a5abccbf2772294a5a8cc91169b05dc5444b4b8bca4daca8690ae967f046c4894af796962c945a6936b167e2bda5a6cb3f15112d2e59f8aae9497106c1b08a4a967f2cfc5928b4b0a3a279498b4b4b8cca17fc5924b3f964a2cfc2fb8b25169615cc2b8871d1a1230a43d18a4c96972d2c59fcb25167e15cc3324b4b964a324425b851c967f2c94648850b0a3919963bc8e9c87ef0fdc175442199724ee452643878372445a0a2c3870cc904ce0a28291050604ca0a2c4211ade0e8c0a2945e82671084099945f07392cee028802c96730fb459c4b378846519a592c6e10db62c9463245a7824645ea144c5a7051129be1498a6e96530a4ca844b2799f2191466f4b25a7de05dc3708a80964346ac22c4b1f8246460a589d09128f12c4696b86d6961b06040c3847c9613108c70f4b07a6f207d2576c6a3091a4ff21dac2f1076a0baa563c51d15110f0e56386db192e2bb436d83c315cf15cc55a4ac787862b1c8ff86d90ee60adc2b68df51382501c8d64ac787861b643518ac715ce52b257fc63b0f6242d257ec2931a9d2bde36d8ab4958f17cc1e18ac715db1b6c3708c64958f1d4435191ff09ae2b1ca288aec95e70a54142802c95db270436c92bb27ba0a5401641378d4a1a9c09b423f847e0642575c07107ba0bc2574ce290d652b9e24686b29413085c5044ae393821b6435d86b5098238a2570c4af0d652b7e4e086d915b71aec2578e38859b270436c94a909760b3435986a71cf92b666b3854695a7030c0668254951f18bc3d04a5f94be4ee454745bd8b7a33aa567c16907892b3605f90be95971d4c8259444889b112c22680d08297029c1914137829604da564c48d259519c633882190c551aa636b856b0d512b0e9bc813903212aee10f80d094f717cc5a24a0186fe11049b393be91c3059492a4137826e00b237ac383295d11e676c8c9087871b841e1860318c10f0e6848a7b1c7a0f0c5618a7b0db61de423c8b451a3a2afc2f98cda88f309141ec845b11c21b840e286f515ee2cbc58a864d08f22b22470c2b71382058ca83813900d6064237ac2b70db21bd413c82ed00e2318237ac6f519be3d945e346f5856e1dcc82888eb109647c45ee93951576109437a81cf23591a8601f905111d6070c3ae8597023e429c470848b04ba1a821e1cac30db629ec1e18bd71652309c3bc8b450db617cc66d87790db64144a7788eb11ea046c425886923e209e45568a01191d173e09a85c487870f7415b877315860f0c8d683c528961b8463086d9056e073c37a814f1382133403885ff28b20bb414685cf1566415c55d8429178d173e2e78c2c87871b8453d8c61056e270436c84cd00e2560c1e182ec959317fc58645cf981e301432690b88787173c1a08b17242a0da464383c311ed2b0e53d8ac30882238c36d8ac11a3a33cc3ac864921ea1c548554ac387ba29ec36d8ac3184e1b6c565842515923472565c37f11c6538472a8cf3032637fc66d4ac9a1ce23d443490570e2e117a561c6e118c24ef421282b71a4a1dcc1bf83cb02b6270436c84cd00e20bb447b8ab3272a2a6a560c44107ae4ef22a6c0990a9929ee52692e10dc231846848ac109a21c3c53d4ac18dc2318436c83d700e2480cac14abf8e361c3c9f644498892034255ec29107a92aee32690f494f71c6c38e87a3185a4fb46074a599af604bca164a4b87da289251bd0cd002128ce21a94bb0c92066c7aa4a318fea192432a8c4c9457108c514c09b0c8207c205bc7b1049a02da513c12321f528963d8919a88cf18e423349e78c82279a095c12b169604ac7268b96825704ac2138b3b16b90f3e9b283ce943f35c484748ab9156185250cc3ed1c191b3e0a186ce834b) (q (ReplayFast.packedGroup 6 0xc3443b4a0f8abe098a4a1c3a3027e197c3aa829912860c7404f80c11a551fd61a78b20895328c43fa84a918b9000e0198031000527a6177906908f5278606e823293b341ec23d49d788320b74462c1850745214e2b5927288bf117c42984ed09ce3d0a429cf4909d2408a406d17f1ebe02723f6c2591816553a3d4c6e3238911b623686088dfb046c3f646d584c64d642414689819e46a232bc21f0496033c22c44278022109c297c3e508da14bc329cab705323262297cd1f08db2b5c1f287af13c22aba22fd02f1e8a13ac80f4427884e30c21f4c76b07d217f2213cad718510e863c586351c3d0d5eabe84bb278d0a266ec957d097618f4a45939f009a1714ab1809d018603bc29890ae82ab168c5db848f0c55001e0038b61051205541ab8a6a8513001c12489f5051200442fd93b916cd0d966738f63037d0a26003836502aa109c1448b6707fe1e0447581c314d6107c32983a0884f05541b2800716aa09244fa8b8104520ffc00893b916ce17a425d813116de09e446293eb167e2de2124c00704920d9421389d914d5109e00382490bf62d9c1b28247002229ac9dd8ed886cb001c5b04249800e29ac0aa800704922dbc5b080a717da001c5b08b8104922dbc2f48b6716aa0ffc008878127024d7c47a872d023621a450993568493001c5c083ff0eba1dec5b0815514d6108c04d824906ea2d9a1abc3e7053104c6abe8dd91cc204c40a08e288533107c1d08eeb053248fc1cd813f1779092625d863d027a50f4931948b122650320aacb87000f001c0aa824908be14bc1b2835705121d7c1ff877d11ea21a447581c310b62744549841314ea109c23684610326066c0e38aa521e6523454e435786ae117e0aa80070ebe0ffc008836d08be0d948cf90fb04f2046c6ec89d102462a4a22fc011000e09240aa83ff06ca29e422f8a750ebe0ffc3be88f510d223a4429905311d6226c1b690fb0236467c13c8dd90c76091cabd8417248e07bc9618193035e38a435c8aa515722a4c24f85991bd610b49bd8e6d25de49ac32b811f00f6118419792b686cb001c5444249800e0d9412481550a5e104c555875f07fe1df447a886914ea1b544e84289aafa0a22297c00714f10a260a1828886cb09241abca6f02a90926124800700220ffc53c845f14e90926003815500221d7c1ff877d06da43ec08d88eb109614bc13c814913a24ee45498dd91511055655780078ebe0ffc0038155083e0d5c14c8249074227e408d812f027e2d5c24f83650efa23ac47a885b038621a49da85bf177d0d9612483ff180e49e432943578ebe05544fc87a882ab001c1b2875f07fe00441b68155101a1a243be90fb11d223d4829886906ae048c662937b0e264bba22fc75f0efa23d443488eb10b6467c1b690fb007e109c8248f6908bd0d5e48e875f07fe1df447a886911d2214c82988eb10960db452b9289085a4dec9778e6d2152118437f86fd06ae07ec13082a88d13001c008836502aa20341b6875f07fe1a24508480d86da1d7c1ff90fb174a4ea20aac01106da0d943af83ff185243ec0aa8a4d024632e20aaca4d0bf61d7c1ff877d11e6210c0aa8d088d13289c60340078ebe0ffc5fe877d11d623d442d81c310d2203420f868919220a649da8c71000e2ed2406c36513ae1d7c1ff877d11d6212c406801093af17ec5fe83650ebe0ffc3be88f31086288c64581558452055499a480d9446536c63843658ebe0ffc2118baf0efa23ac47a884b10b621a451b83650c82026c50781f30022064c1d0846d17b23b640c6947e86cb0d942f78365175e1d7c1ff877d11d6212c51b880d10b6064c2368bb50366320c63d942f19350d965d7875f07fe1df447588f510d2070c42d84230ef22f942f48c9118e227a4008919f04f24ed41b28bb513ae320a4f4c5e918e2108c14c89e9172a320a51bc11b027628da5f2cbaf0ebe0ffc3be88e920a6322c64d93e718f52ebe3af83ff175e0ffc5fc85e9180e308c3af877b17fa108c04d8e25185216645f28c1897f31d7c1ff8c1117f2308c5d7c24717fa27645d78ed897f325ec211875f07fe1dec5fe864101360dd4603813d18522fde6ec84bb2ac60a6c2e243658b32442c87b849f06c92fb609d83a097cb029c320878b1c3e218e3bc87b28843461c95e811b08411b5611486d487430a641d088630e921582329c11b027e194a431c2991dd60e844318749264d2e568c392bd0236127c5ca4bdb8f66387a4f4c299014e04ec1d087450ea218d421e49d78ea21ecc4eb49d9848e27a2124c1430491104e14989d8800f104c003811b027e04bc2df8bd79c524d6a5e9c37d06f61ae425784bf00592f0e081905c8ca704bc2df849f16ad11a625d8912851312ec09b8b3305124afa124c4691dd60a64124865329161304a2f468982860f9c3444bc1a76200b25dec4af28bd2eee57992ba976f168ca1d92d8975f004408d9282975b0a1c35c48a5895e22925d2c279023637620a3cdd91cc204d60a381351c512e86931947b28992e7e2bb8c88973b411c1734b998dde0a4c7ab433f867e0af25c1c63f0d72512475786a5028e4e9209bce612afa04dc6ec4249883e47545ab86b90e9209220d5c6ef035514a68ce852893af1e344eb45c98ec617225b1c02317052b862728b628463039411846cf88321b3a4bec21712f925363198d529293) (ReplayFast.packedGroup 6 0x1fd4235c361014911a6213841908461d441498248884f10642138248885f1a9c714809512cd0be631a879105f206cc24e86b9097212ac8e78529081a505417f821f08864b42213c24d083a1d4457f82930e861a5c35c80690926447489f441f82464604985877a8833001c544932d223205dc1b08dbb208e25021f3d0f929b50f9644289a887ab08a45f343d38a1a18221e7c5e518be03041854377879e48ca149c7b107c90a2610487ca84271d7421741ab9c5216c20cfc0bf282d05ae2348288826719040cf40c7818e04cc30d8426826f160484040c78266186c0638ab107ce031c329412f85860f12063c1ab018e186c00340c7918e2abc14981ab08ee0f4c57e83771cca197c6b7879f1512031c35c94b70e8e1cf4352821302d60acc1f483c9020e0f5471440c7955e0a4c544813708ee2bf43c983d31cca10640978705055e031a20cc49f02360f0c402877b11d6070c5134213a73e012c109809d0a8a030c9bb441382de0f12063c37703561d5455e8847018e20f424c802c82d70ddc1e5916f02d50fa69c394990c4d05ae1bb83c70356399432f9213079605ac173439f81960c142048217213104ce1f38132873b033c15e428b81f635d4a01836882874f7419f4133835604cc20f81430c0e11aa136c50f067d050e0a1860504d9050e099841f142204cc3cf828b22c6050c1cf874917a60fa2148cad326b1050e1488143073a0fa6099841f155d0f8e9d3854a873b2b5c30442918bea09b2145c133083e1064136c1ab0266107c235413b82ce0642099c13306f23b24148413382762b5c51b8133052204ec3a29442827704ec38182910356092422883e282770a4414581ab08a204cc1f4839d052218ec1368a6f0276091c0f78ef9032201c412494730f7a406a1f4c7ad07d109b61ce8291026618ec09d9309048e09b21cec5ef02650a66067939a82670a44099828b86f23b22099c291051604ccac0864108250a2e015829105320a2c1ce8401155d0e7614c829100560a2c1ce8b99155d0e76148829900560a2c1ce84270a4d13369a38cc485170a2c573439d899a135c14c82910c820e7424688770a89149e53786f288274314492439d81061254099429985222cc45378a8685230a444fc8413155d0a46293839d05220a2c14c85e51d8a0dec3a087450e96279c4a1439d8a4e3b1436a829119220dec302839d19ea34245ec8b871a4228cc52646d58356001c68f46cf800e324a2f2d5650639175e5b49447085210b459e42918522449a293c4270a4d0cfe178833f05d90e761ce894d004254022ded0431881149e55b84778356001a235c007156d106656b8a8687cb1e2c54743e3a8e608ac80e43d1819602fc1b443b7a8121fac17743a39a261934672439d929a18cc17c802c873708ac81941ab876e02bc8dd81ab155d0df65678240864350a431343018f2e11dc45c42838b7a4e645934239999e2d3c682864519d102be11c80af030a39c211ccaaf015e061423540af815e38f411c40af815e2cc411c40af847222b4141893104720f8c1f2841906f2091409d93090322090424180af02c2175c3cb804d03de1164a2f945d0182516c29380a085070a0c4568238850724c4141839706f20df411c83e307ca10641af8367052209140c88161060203443878db90c8251c2141c3e3261208e611c85ef07c908e61f180b307ca17d411c861b0472106457e8aae84731b3c1e883e308321794190839b1d3e1b5414183a3073a21642a3804d08320f8c1ce837b1ce211ac37982388dab3a7c2af906d0daa16443cb80ef0a950a0e74f83e308322a74149828b05060a4437988cd047308e44f4439b87a217941cd8321810201f4498832122c5179636783d107c6106450787290bca0e8c1ce915f06fa21642a3849527ed17961e886cf141e1ca41cd85e48e53006403e80831262151c77588cc8bcb3a7c1af836127ca17941498291119a151c3088bb08bcb3a7c1f1841923421ca442c8ad887370f941f184190bca0e6c141829114b117961f284d70bca517a51bcec5155d28461498aae8e530f8c20c83a3153a28441af86f3146d0f4639483e306ee0f943ba87551ae20f44a7d841905062aac912802114b12aae1f282b70e091ca639485f507c929663aa959b09325402394caf70e5128de8d082ed06f60af2394c58907c61b3c51b87291ce2318426186f308bd1ca61f18a9d05261bcc39482ef0696296254ec3e323420b9c1bd906914b306041204a37a3760f8c1f28419146e0e8c1ce8291169528de8dd83e50eaa28dc02883970506296251bc3e314630bc436582e690b32164a3149d7a52a1622362c6c52b3525ce8a29478918b00a426448778b1219642af854b01221642350c55f0b210f9636783e48c6f18dc84a452f80a61322236c6d321ad0fde80c8fb707523ffa1f5c33106720cdc80643e587ee0f942368a4b118a2ada1f2c3e50832275c8e181850e820faa213cad7155d0fde21383e30a5e18144b98a4b07ee53ec84e82ed06f61a8483443f7884e0a4c1fb46a1918e2ada297c609084e2b5c1fb442787c6106421391bb0bca1a842368a4b0a5e2844544452f90ee14ba213c45b07160a4c43b8426944f16fc5494a138d923bba46dc6890c22236c2c848c587ca106446283e50ef2106416a8a250c112846257923c90ef1de446386f2861b)))) (q (q (ReplayFast.packedGroup 6 0x23bc74542f9851e10c40bb80a708aa2c9404c8e290ac200b212ac28f06c24c5c04c82550f0e0b9c1c08e29118d095698b809922321d443ba82af056616b41858e2906fe209c50040b5870217d4492828f014e095404d8641016a2f6a12ac5f51a2617d43ba8177051e24941c080a716a215cc0b182f90d721aec3a186a529a2528c16582b3064a0c7404c830b080a00b444383830f661c0c11582551c3e257c4a08a55186208a47ef42f98bea24941c0857302ee0a3c3a887f5095e12fc72a93a1005a002ca2886ad014e1ecc17c86331282349c6919337109d25062bb8c68924b44641c08d6b1ede0c2a485d26316a20f8a477d0d5230d1e1e3ba87868b5b44644aa830a87070e0c2d648c780d600b420084af05ba1ae2229c453269522b63d687cc8a3b048c71a851c910b04c40ca4061806e018243bc64d109d21661ae94310d65213e33c8ecf2695211e9e48904826b1ab409a4455803600a40b284552b29044e3b786e30f124a3c93b878f0d461d3c15b8113091a2bca41ec6b30d6a015441e47cb94a21f2c59747f5895e12fca2c47e78dee34823e5c12319791f2652a812319851e4654a812313a50f8e1f185888f0f0e0ca58452186fe110420885208eef0d8455847298aee0d8a2a5c6590f6a152a32fc48f0cbd0e8e1d18d268e1f0adc9e14705838e485a1c0c3811b2116b62d689f688ab1e1c22a46fb856626da22ac455047f033426e405780d6015a0afd477068a0f1a0a0c15f047d015e04c8141097a015a377c44125d91b560408a0a8d570c741a282e68d2f36bc933465f899214bc96146539096216c291461faa1a564a01dc03b179d173e140828d0b9e23da30dc18b030a3b62294cf4907ca3e02109c64d0425149e1b085270a5117960d7812d03dd17568ae847c8b5f14fc2498afe8b37039c06f8f4484070394101452986c22752293cde923a104e609c92c288ef10741f684768a4706fc81f94d88a3b066c87644c187da01c41b0841b063a2ce45ce44b98c9a28d225bc4250f9112c647588f51096216c43483648957109413dc37f04f50f3e1e78b24893b065464843a9940a137a1d0c01d074107061bc81c0866f0ea419b42758d5609d2005c43b019a1e3422882b711f2002c164890b0165109ea098b06879b00645614303a22a0c0a1d0c0231359070603f81c086c71d8c1e64337866e166a191cdef1d1506ae20e90b0832b2d3400740958e7a1bd4714400f86c602545448423001e12dca4b8b82801f2a2404a851d012a12e4255800f03562a241b18423084e5164377852307ba01c435a9495025a056c0c88747164a075c0ca41ab9512025428e8363001e2a24ab780950a46009c25c84ab093e0ffca478322812b1de404a81ab06c61ecc54484230742149a04ac5fb0129109e011807d16490c8e191878087fb105c1bf81af025a056c82d811883eb036c427409583ea0d8c5448423001e091c8aa83fd0d721aec04a87490e7a0f74096815b2aba0f2a191c8eb0386109a04ac423012907d60d5836311de2a2431d800f048e0ff435c86a70d4a07d4191812d00590ff62f7880507fe1df447581c3093e109a04ac6b90d4e38a404a8b2486471aec20b80951b9a0c8c192840505c20ff20fac4170fce07d40d780951c510f3e02583ce86c712741b184b7158d0d8e25881ab07fe12743a88c9b15121de43d9878111ea21a41b184c10c62386a293cc9b0983322c61f91db19050d8e5fe8a2319160d8c5da41558c6206e40aa44b18bf6127606383ff18e2004420f8a2289334d942054491819e42b223bc245090504d63a381352a59109e63890a718f506ae0d5800f15ee109a217c6f714ad109e37783d72ad60bc220cd4410f9d06ae57b81aa87fb1ae435d82cb03d90ae60c881630c1106ae00781ab085e1b9c8e5427587020ae20d5c00f07fe09d420c841d0c7e2a2418e81ab05e617a409e90ef048a07bc2128193100a1dec475885b07fa2ed220cc275001e2a2420d83251b760c7421383450831109e20d832508820f5c12982410df62beca2442f98ea21ad43a187a084eb003c17c841d15120c748778447088209d217cc2f90ef2109c3044469865a2d72217c3d7001d109e00783771512106c18e8325068a36ec20cc3d705cd0e7e17894a700921aea1bbc37f088249f217cc00f08320be400787510d761ae43a4873d0d4e0ddc544841b063a0d14a3b953e86ef1ec4208844112aa0e7c1498377059e11ea17cc00f05f2106620e841885f31ec400782f9151110661ec8a24873f0dfc2088e69277e0e7ca95437387b209040b8931c85f30f5c20d83250df6120a0d5c41d0c7e1d443c681aa801f003c5b0427584ea0c2c377915b1d5d06ae6bf9579170612c4260824905fe0c742328b28801f109c544800f03550926a0a863f209600b42e08b3683571d7c1ff877d11d2414c0bb8c8b1906325c9f98c9a801f2a2420c87910492108c1d09579084e0be421786b90c6a003c0aa819307fe1d7c3be88eb10b6446417983731769003e54484190f22092421183a12af2109c17c842f0d6a1bbc54484190f22092421183a12af2109c17c842f0d721d4431a80c722b6259c0078389012a06ac2d786250ef205dc1c2c5d50eed0be631a8c1d084606cc17c849d0d720e140aa84c50922187a213c4190c761d44213846904921a5c84a8e6900d2) (q (ReplayFast.packedGroup 6 0x150406385730dda05dc147813101761c0c1158609016a51cc228901d206e0b840c38164828f0a3c09881770dda03fc03486a50d4e1d242b980bb00161d4420a8e1b291246c43198609028e02d61ee80b4828f1c0c11585c7082a031c8828147029608fc68d84dd0532055c170855f026627f20b2c9411249055e7f690031f76193c80e414ba4660a6426e414782c23aaa07fc0690d4e0a3c0a380a722d203fc08c800707ba0be208cc6a7223251dc50c40ff851e051c053916900d21a9c39e87490e8e05dc07f931706c2446404c82fd1c5204642d683ed13b103fe3a8800b028e029c3d08633051e45a45a883fb236201a439e87490d361d1c36c80bb02ee031c003814b063a0c9404c8e2902320994003816501fe0e94381844d15a610141c1811b030e0f2c3c082a111d623c40e1883902ae13342dd91870e4a1b0c9af8b1a82af3eec3728f4b1fda0ab4808414b85c20b2ca27414782ee15cc03486a509bd046617282d10dea001c70689f7223237a40be8171023101a614786b90ea2002c03480a50ae605dc09bc0a7286104ce3e48010814b1e842a1832480d30a3c35c84af1cc24c9c376800b0ea20d6c03480a5019203340998d8307a6052cacd941519a104ce0058751026e0c6482f40a5851e1ae4257857302ee1372034c57302ee3a7a005c7430f161e4c0bb828f26321c0c35c800b00d2055c19282e305c202ca005c7450e761e3423580a50876114400582e123e902ee3a8809b026602ec831874309264c7a05dcbe301761e3c0998ed9084628a4084807f01361d440a3829b095e4384a1e8309080e4dcc833414782663b642118a29021201fc0a385b31c5206ba0a3c835067a108c0998a2900fe3b640848adb028e02ec3c7809b0ea206cc0d6830b1a56209c2d48623026e1bb41e940bb8266108c514807f0e7e2f8c1478835067a08dc0d680bb0a4a069205dc641289a02ec312423797c6108c0998a2900fe3b64084873d264e0a3c0d7c6b9095e00b417f9113017e03349b9944d0d220e22099c237048604cc6fd8181051e108c320809b03e646644ee88351bbe14944bb8b25035e2e82099c3cd0266091c32095730136108ca4a88ef025a07cc0d7828f164904ce12386412ae60f3411b813313ba20d419e8bb08267026c32084230d620a6c66b8132879b12bc352931e87135134a1e84b50b210e1613c886914190486090811b037e212442591af10da27b453841218c82026c2118ed903e6088c090435181ba23ea180c64d157e1dc2158c64d249a35e2153c0c700210a5e2438e4927c20222138c7470e920462135c0c7165d0876a5c8296800b09141f6836706be001410e85c30a0241e210ec21f17be462c52c40c581ba487c9344005848a00142b5821d00fe01f4062918b117218d4337400580e20b54171806b000a0fb41b0836706be15ac135821f2aee27ea135c56b048a10742e1847d0f2e561ca2a80c504320c040f780a1025a2b6c4669592843b001412283ed083a0d841b3835f0ad627ec10f8219043a11f41e6830101424bccac94005800a141ca9c400587da020c2b389fb043e170c1b0835f060e0012101c4e52a710016041856713f6086410f956708b60d841f682450b8610749a1847d28aa1e3c3ca87971b9a0d9c18080a1000a2c3c10181ef025a2ba413595b5054e0ac4157838504e10ac6041849500590a9e06382b705620e24973426b80be087410c821f03ee071406382ed053e27e412b826b0c12187c27286bd23560d4407092670fa61f648bc8809054e45047e743519f6a0d441538fd11f8a29bc67142a787d60a9a1a8c83322f220243e98ce300ce00dc7ee4203848a1074041856713f608641f6821f08fa1e5c0f7818508b60d840e283ed048a1464041856713f607dc10f8219043a170c20e847d0f2e0d9c1808005161e07bc08d84a7040611d478983511e2e3c8478d9141066e207a1a8ca6f22823cb41a88f2688eb3cf47a68f1506a23c8a101c24507da020c2b389fb043a116c1b081c50a3207dc10f82190b86107423e87971b9a0d9c18080a1000a2c3c0f7811b025a129c3ca878f1e8a071410182d715d211d478942039e6a3cc47888f1904063c9223ac1c5018e0a7c4fc826b0c3e1af454391411e5a3c9c78b84751e512a1e40f8a6f23723c6c89c8f1c894f190c15f82c90596129a537c81d22ea207c8c781050b3e068c2e38a638c1619a2253cf2b1e8a3ccc78f8f431e26117c0728043020a08b440f881d10f645d42538e330345296603f80c91bc6163a51bc103040b183410247918f22298a51ac4251291250e3b589429467539c7b0436590d2214443083648eb71df4476875b18cd0a6e14d82870059289e08092a694471cf43a494a52945000e0018064942303ac9db4a0b81ca15f2500c32b25190c1e0a4830693f3099c063829e93ef0fb476649e98b2e1d843268d792662240a4f3c659249250c42a249d58d8e435a4e9c551114d231643992d28f5b00dc031936301ba3f42233c7ad08cd10c600d88c4801f10c400749b7801e26b625d86ba8737376400742398e0619a411c839a92cf0f0c82c495f8cd21c0c63184a92065250e371878884eb0bfc13a492593fa29240088123196112e632484b891df5254016829b15b5231e00e829b0132259a413c6a717591dc63b892fe8ac31e2c319939288ab) (ReplayFast.packedGroup 6 0x23c7ff855302ae034c33b81ff02e63fe40b880c323c105ce9f1930682db023c7ff81ff01163ff433b8553103622d432e87a51b2e400a05ec08b1ffa023c7ff85530002055c06980e901da03ac79d8ff31f9e016433b80bd033e3fdc120845d065a08c440d816d02e6180c4ba419f83fe04442e381718cb620c4411822e817b022c7fe808f1ffe03ac7e7867701d2034c7d88f5b103e46d414d408f8002055c0458ffd01a6174c1858fcf070a4bcc7fc81711e761eb401b87d30faa1f640c1916d101206f47e1808f260e46dc1178f770cea03b40cf8ff30c1611740d18ff7020a0d42047c5d30cc606b47bb830b1f9e06f47e181c71f16012c000810b25e63fe40b8815701163cec3d687d310e6023c7fe80bd0c164b4c7fd849528be2c14ac741bda5e63fe40ab808b061605c479d87ad0fa621cc04780011ffa02fc08a81bd26020ab20d6d2f31ff2055c045830b02e23cec3d687d310e6023c7e780011ffa02fc0e481ad1f863fec08a81bd035f182c969417186163f3c0748f7702e207340d7408fa5e60c2c7e7815701163ff404780f31fe6440c38c90032a4a3fdc120845d0a122f9a047c08f1f8607149798ff90002174c1858fcf070a055c0458ffd01a63cec3d680371a7e1f4c3ec91b71eee060c40480ed045e3fcc33a845d033e3fdc3058111034604147d8408f838a4bcc7fc80010ba60c2c7e783850e921d043a5815701163ff406980c11cb60e2479d80590f5a34fc8da8f7701da023c0488ff3060648347f88ffb0aa209fa1c4c1c502e34bcc7fc80010ba60c2c7e7838501163ff406980f301d23fcc7bb93070fca202438c90032a4a05c21c2c1fd03f63fdc1a8c1111f6106b60e681ac867b38847e1430b8186030405f8de51eee03c479d815722ad0ab630592d31ff50a6e79d815724d1099e0e280c70299090e2a88ffa835b06b47c5423f9a363f0a0d7c1851f1505b6212845d16f609044b540018002030c72d8e5d047e05b47bb80e901da0bba0b6ce5d1cb6030c000823f20024bcc2e9808b1ffa06bc7f980f31e7605b438a900320e2022c7fe80850002055c0698e5b1cba36141218ffb0aa215f433a8acc84871874295907d033d06be000808b1ffa397472d80c3035e08fe2e9850714263bc2000c08b1ffa030c72d8e5d1ffe000433b8fcf01ee3fcc11f85070486284c27042438a0e17642e88a1e847f022c7fe81af8e4240020b6c89302cb055c1214001846e055c00087e3236a06bc7f980f302d900067ff800102ca3fec24a80bd047e3cec07980f11fe63f3c197832920063fc42b4909f01b24a743198fe11f1654bc1338b3a848746d458e423f81163ff42a9815701a62d640ab8b1c82cb022c7fe855302ae08fc4498891236a36948b681651fe603b4079816d1eed05960ab808b1ffa396c72e832d065e0ca47fb90031fe2090c7bb80d91fc2099c1568ff900aa2c7479d80f1053605947e742ada5a64c1c305860d038a25f47e1429b818602f424684ff005a137484986cd2881090e0ab80e918963cea11fc15701163ff4069857c8003000411bcf7701da3fcc0d7c08b1ffa1c64390900320021b1c385400181163ff47ff855302ae034c03a80011f62016c104823e8003022c7fe8fff0aa6055c0008fcf01e23cec01888e480df0a8c800400180ea022c7fe8fff0aa6055c0d785c7046e02a4000806f03ea3fea037c0591e7601bc32c423782ae022c7fe80d3046d06be7ff81ff00ea022c7fe855302ae034c0d7823f90ea08de447857c835f055c02c8f3b00de176c4c0415781163ff40ab900109da3cec07981898e423fca0abc4e501163ff4061823713aa1b1c2ed85d302ae3a7c7d88fff01e603a40788f7900b63fcc7bb8fcf035e1f7c054832903123fc211bc08b1ffa034c06180bd1cb639748018555046e3ffc11f8ff91a9612346ea867b0d8a1b242e385db1f62016c10482431e760a6c7f980ed01ee3ddc7e780750cee0c247c585c100a651045a582ad2b1a3fdc0e2833b06a10c260e68d2f29950ab605f80c1017a5054a2c84588537400c04587191ff9090e0458ffd0aaa034c07980e91fe63ddc1978075226e06ba11fc08b1ffa13a479d80f30e323fca11bc08b1ffa155427280d325e654e47fc8ffb09d201ec79d818b01e603a40bc8fcf1fe63ddc7d881af065e016c0fd9136836b05e47d841af81b20b747f041ad838a07247e18109257105f68b6929c82e30e647fb408b81ea3cec0778f77011626a20b6cb1d1e75022e3ea916d01ea3cec0778f770062034c0454165a53a3e2a0abcf3b1ffa13a46a58ff8829736dc6da87a0814b1b8c05241478e0640d209bc53712921c0c235413383e60bcc9c1411986de1e048cb9357070a23d207fc28f032902d636b856d02d902963b7874f0f164a3c9b586a3097e1fd43a685b1036a252a034c28f00d21aec0bb8573026e0a3c03486bb0ea2002c3d08543292a2c94052853d22d246c407f84bf26321cf408c8897016904661ff800707ba02541648528816b031c14789ad02ee1c0c56d93190e9210042b980bb0456182405a814b021204cc7d3871b1f4903fe20d8361014901a6147817700d21cf435380ff08364c5c1b0916901320464714895507da27dc0c589d881ff05dc03486ad0d4a15cc07f879f296503fe0a3828f01fe01a4353800b0ea21e848d89169164a))) (q (ReplayFast.packedGroup 6 0x3fe480080530b82067c08688cc820f014401e81851e7602347bb80310cea396c72e86930d1a1a0c34885011f9e3ffc0ff8bcf252a386c0e480a71f8619644c58109092e3cda046c00100a200f40c28f3b1cb639749f48c5f011a3f8401a81071ffa1a4c3418535252a3f3c7ff8ffb06320c5406e81ff0aae01ec7f98ff106524982083c051000200f462f86390ae2041c2fb85e30b824732083c57100a2000401e8c5f0c72061479d81071ff2151408285531ffe180ca9c4107811a00f4025848d09f6067c264810702123ec47e181a3021a13c2046c051000200f462f863927d2061479d8e5b1cba457c189831b02d2258c7f98ff1252a3ffc34a8f2f1ffa154c7e78105011a3fe427685c111be40020b4c6810d0a258a0b2c60300a10416028867501ef4d8c6d788a6807b014433a81c5007a3ddc0f081db1f9e3f0c0fc81051ff205947fe80e5045e207c8da936301ed059601e8f7703ce05c2082c03d1eee079c028816901ee00f47bb81e11f9e076c7e181f900a219d40e28ffd01ca08bc40f91b5020a49a20a9c539048615f2082c03d1eee07847e781db1f8607e40288675038a3ff4072822f101213b480085c111be05ca01ec0510c760714042803d1ff2061479d81051f9e054c7fe816509ca12342e094bf0bde1ed20a9c1531f8607740b8c05102d3396c72e929482a704147e781851e7600c406a8051038a19d45e486f8820b061401e8ff9038a01440ea823b049a3f0c08281691f610416349810504023cec06a805900ea3ff40b890010342367c0c481530aa2171c7fd84fd0cb1068679d803101aa1f7c04441898402367c0c188750fde06841938433074a0fd42278ff682e300c427688a0807b00f406a80f6807b01440b78fb1030a00f40e286751e7634fc7fe86931f9e2f247ad40e980e23cea028c0510a0203a2033c0671e75059607280311a75055e0728696827f37242cf40519ffa03a427285f3030206140b78fcf1e763ec427d85071ff240049b187d310e604fc7ff80b91f8601440c4413fa6c61f7441586770aa6229a05cc56b0b0a08647fd81af0cd501469b187d5100e1f4c6cf89c1006e07ec02c80e50002396c72e8077020a167c3f78769017202a443a8fff0aaa15448018ffb1736362424a8ff7074e04fc3dc8257005a01449668fe0827f1224245872e81734d8c3e98d9f0fde1f74415803700020c9c05c813f1fee282c33b8fff0ad62aea09fc00108564104a8f81c503923ddc18893e8825b234c79d40e982e206b40ab80e9015e05bc7d881bd0bea313c0968c3b07aa285a096c12d1ff2171c0b280e90b8e04fc0c28f3b025a3fe401b80dd00c61f5440387d310e6055c08d84a30b2e16ec44c90c10cb23fec1188fc3038208dc2548557255d08de2e38e5b1cba3ffca6b8ef50e1a1d5c6c2908d0d5108c64398d9f0fde39243b494d681d3055c0de80e9140a17d44c581bd0bea061479d812d1ff23ff49b187d310e607a632c95e51ff5055e0c28f3b037a04b47fc81c504623ff40ab8d3f1eed055e0ab81c503ce076c0f48fc300ee07e40c280e51cb6397479d8059006e4d8c8db87d30fb2116c404822f0aea21d419383551fe6321c7b882ec8463000435041bd825a3fe407481851e7600dc0c08fcf01ba05bc7d886090b8e06b403187d31b3e2234009925a835b04b47fc800102ae1a847fe417183023f3a096c05301d2396c72e88cd02e23f0c096819f0216041c7d881a30d464cfca20876b0c11068e2468e9f09be1374a3a8ffb0b8e153c7ff859f0c1a1ff46d2851e821b0434085848d1cb63974356908d034651020cfc0c72b1904b60748053091a131446686412ae604b40cf41a38bb2137a0cfc0e900a62334246802d1c5203a402988cd038a05c47e18e5b1cba4bcc0c2816f03023ffc79d8fb11f9e037445b817311be09a4acd94310c121dac57641738fb2037421c8fe082e303a402988cd00fe0424714848d098a05c432081db177654520b8c053119a031c3e7416d8b3e3ec2074c5ff01d23ff42e08ff902ae16d42f481851e7600dc9b187d5100e128c0b2c4870cb23fea0abc4e901ef061479d40e98002140435040bfa2360bba05ec1751f61023e2aa8553200615bc7ff4001800208da046c05903fe154c13f91b524d1022e18989f88003023c7ff830b1f9e022c7fe86770aa6055c069857d112245b404680bd1f160c2c7e78001017e07140e4823e817b022c7fe808f1ffe0c2c7e786770aa6055c0698039039a4f8c04440a39fee0efc7f840018c1602f40748fc301463ddc0e481cb1f9e3e2c07880f70002014417340018002182c05e80e91f86028c7bb81cb1f16042c04792d904cd028e04780010e96182c07486270c661e7c96c8fc3017a07140758fcf038e3e2c08580a32b1e0e5c1bc837b079d03a605e81c501163ff40478fff0aa6000405f81150c8e06ec7fb840704163fc40b28f7701d203b40758f3b1fe63f3c629867708ba20244f04165800202f40e286471fee045405f81bb080e3fc40478fff0416022c7fe855301a605b47f980f31e7601640b295c482db000405e81c5022a02fc0dd84071fe201e43238ff72082023c7ff820b01163ff406981711e7603c47e7867702da1b420b8c08b1ffa023c7ff855302ae00c4af640bd817a3ddc0b88fcf01e23cec0ab930282e302f47bb808b1ffa) (q (ReplayFast.packedGroup 6 0x367c06d41058a1605647bb853f021a313c2f7858881ef004c0338ffb00623e2c3068e2108e63cec405918f02f23ec406dc10d2995032e0188f8b038a07344f28f76817f07140a98dd08027004c7ff40b980023a1a04fc17718c102360188f8b039a02e2044c3110609004e11180671ff600049798ff9090e020c7fe80e500261394284925b1e75004e00080310106174c979856b09b6125c009960700a1004e2e9856b09b6125c77a8067002602343388668802702242e9856b09b6125c00f80010062020c9798609122654b484b866b013e064410c8f771f0e004a046c7970119022677a85d30ad6136c000803101064bcc0338b3300a218243b585450f2e17f2041c56b0d062d22033c0311f16019c7e780831eee073405c8501011254e47ff408980ce3f3c0ff80831eee00c47c581cd0172157406b80010a0257ac2e385db02ba3ec43fe830922da19d407b858a8107019c7e781051ffe07fc04185351ffa019c7e781051ffe19dc05f80e50a7602247fc8e5b1cba032c0e2823308b6042406d87d326c63cec89185ef014e17d421e4109810614d47fe80671f9e04147ff86770aa603941a486590afa14240ab8f3a820b019c7e780311f1654e489a84e50a123f0c79d8e210c16427a065c0671f9e03947ff80bf0cee08ba041c0830ba6020c0338fcf00623e2c1a490a10cb2483430585091f86388479d408380ce3f3c0418ffd01ca02247fc8fff0aa607fc33b80bf045e07146dd8f3b09d2055c2be40bf81123fe440f881b236a036c9b18f3b0a121962041c06702123f3a033c00100ce3ddc041855d0a6a0592041c0891ff2020c0008ffd020a062c79d805901c24d8c3e98183017a159424a86590a0e40040ba8fb1017e034430c893b03ee08447ff8fc322863fdc2a9864b0866069c3058530817f020c7fe81050316159432c850702ea3ec40448ff91e764d8c8da808f81963ff479d80e100b2000405f8ff7040e0bbc0478ddf2b8a3fc205ec0311f16040405e410581123fe406d87d326c6041206dcd9f0ba605747ff40678316019c2e3807501123fe40188f8b00023cec06a80db03963f0c2b284950ba6176c49d8fff1f620c9c0ae8101041242447bd87d90ab6478c80185cb2001036e79d80d500ce00c47c580891ff201040b84067869200c40448f8b00ce3f0c0e5818b1e763fe402088a080cf57ac0ba8fb1069a3ffc10480311f16016c03a80891ff201040008ffd01b6154c2b28659127613942848327229e019a044c13f01123dda094c0311f16083c10a833d1f9d02e67fe80db00623e2c01c801311aa3cea044c08902d9004e009818b1f9e05e47d881fb1ffa00c47c592f31ffe19dc94d40139ffa3fe498387df10e6004c272819f03d1004e7fe8ff9260e1f7c4398d3f1e7600c47c58085002616d4284819f00a219646278ffb0a8e062c9698c3b142e19140f580b91ffd004e98387e30ff2036c01c87e9002604a20cfc0db00623e2c01c81718ba63ffc0ae95490ff905b627d865882d31234582860882bb00c47c585c70bb655647d8413f8a724eb2044c4fb0b8e00c47c580892a72176c7ff8fb1041251e43fe909122da1f6458e8f3b031605c2044c4e52a72139432c85c71d3e123c04180311f163ffc0cf8fc302d204fc299853900923ff47bb80390396036c2f4808909921f8c5dd918f02ba05b20cfc4e50aca1964000819f2142182c0d084e31ff906862e380311f1600042a985db1f620a242bc867702e63f3c7bb81d71ba1067e27286590b8e159429985391ffa3ddc06d855302e606262ed8fb082e701d40188f8b000204041048f7b28f20c9c3fe893b22da05c694e8fce827f3cec10184e50cb2171c0188f8b00663f0c0b485330a723ff42ed8f7701b63ec40e5813f011105a674f848f0cb20004850948d25b2188426284c31ffa0154a8781950b790596349858e82b300c47c58fb103f64a6c33a87d6821b171ca8d410b80623e2ca65817d0ff904262ae800102123cec289858c821315740188f8b0002037408387d9101204240e281cd1eee027c00f852c82131574000858f0cea1a0c11781ff1ffd041e01883331f1503de0188f8b0a6a4a747bb4081800202045cd8fff00623e2c0ac85631f9e11c407181ff1f86071c306822f2a2611ca043c60d10750146028848d1ffa13ec26d80cd01ee021c80040f780a2237c27d943101ee041c26181950dc63262083c6390a9503de246804f24f5021e4e080010e421c547f98087200501467fc86751ffa01443438fff0aa603dc082c18b1e7502363b585fc80a33fe433a8ffd1f9e014479d803d1ff6180c32c40518a1219640da8ff91ffa3fec072867500623e2c0fd929b1eee0c7c0e28f5b103a3694af2403da6c636bc4e94031807a014472d8e5d011a05940188ff900a61704246819f119a52fc08586390a965454351933e8063041c02881851e7602347bb803101aa19d40828ffd0d261a0c7e78fff03fe04247fd8557090e04347e1817113c205cc0b4888882e7116c7fd803d0a36182c68d82171fee11741e88ff282e3207c0b4d1b5135104360e48296821301440b28108820b05940c28f3b020a154c2a88fff2a723fea083c08d1eee061479d810709ca455a083c1071ff60144084c5ef0cb1041e0838ffd00a200f40c28f3b011a3ddc01886750aa207d408284e509da) (ReplayFast.packedGroup 6 0x2e65628b6516da4cac88689f320a2046c211809b06ea3b641238b7c81474d7c05140b181620e9400340b1955e0e94063808f0cc902ae0918a4681473d7458a408f88360914320809b0a4e07c2046c599084102263208423013604cc4ee4087878623b447a88692746259a041c02b003e0a7a033c19b23b10146216924a806318e424e401381820d0c8c24001800213940378f3b00ce3fec28084fb1ffa3fe4070848724b500060378f3b00263f3c00080511ff200c42748ffd0103157c3dd403181063ffc04080311f1601bc79d803317260572041c5d30103020c7fe808100263f3c00087ba8107019c7fd80511ff2121c0378f3b01c213a492d408180a23fe40378f3b00ce3fec2af856b1ffa3ffc2749363007a313c3e986451189014624680510b8e136c965943100263f3c05e81750ad63ffc0378f3b0b8e546c7fe80e12006153c35e80311f1600cc0338ffb00f63ec4104808301023fcc1979260810708240378f3b01c2400c02c80671ff601ec7f883350fc2489c4128da50e02195428f40818ad63ffc7d8820900de3cec0709003019a033c02c80131f9e019c7fd807b00623e2c04087d3236a367c0c18c39144e3fdc1d2846f1bd2113c90e8fc2810301bc79d80e10062413c7c5405180623e2c0378f3b0066020c7fe80e100a24bcc7ff88c902b90146028808128621ba40b4405181060144043808300ce420401885e3010e18e433a80671ff6020415190030ab2004c7e78f8b1cb6397402788cd011207140f181d70d163f0c51b8ffe8113004c7e78e5d27a6029c34a8e1e810f021c04180810546400c02885e30bda136446f84c3032a08aa028c5fb00a1021e040848d09b6178c2f688df0986065464c40838002157c2c68e5d1cb600040448f772a36157c0338ffb01020a8c801855900263f3c0188f8b0a7a020c7d88b410bbe3ffc31285910cea1a3c0438fc303b24d92043c10303960812041c00101123ddc2af80671ff6020415190030ab2020c05c8ffe810701bc79d80d500623e2c019820902e651e47e187fd03965522040c06f1e76019c7fd80311f1600040408ffd0abe546c07b8fb101123ddc06a80831ffe155c104815d02e61ff47e19175010d022629f90b2810340040378f3b09da313c0c4806f1e76400427680311f1600cc07080630fa6367c8da85711382004c7e7800128f2167c1048fc31ffe15ac047893a80df004c0c58fce8027004c02d80a28027004c0408ffd0cee03940338ffb0aae07fc03d80311f1601bc3db922711f6463c8a581c5038e3f0c04080ab1ff23ff424680891f6202c4388900281130004040808d1eee02ac7fc804f013a01f408793651b4600b420683f5080a095c9088ff080df02ac7fc808900de3ec40659003065e02fc7f940cb891a176c965406f810202347bb80ab1ff2004c7fe867701ca07fc0188f8b00de3fcc05f900301621ff48c78801103e08bc0e292c722be3fc47f0825b11b902c60188f8b01563fe404480b0817f0c9c040808d1eee02ac7fc804f0002396c72e833b066a3fdc7f891250622150c232836880df02047fe871900de400a058d4cb0b8e2b22037c0ab1ff202047fe872100dd02ae0448081011a3ddc0098ffd0cee019c7fd855703fe00c47c58487007a3cec05584e720020b8c16e8ff30e32400c4ea85f511cd02ae0638041093e03942be8893112a21ec40484a3045e048c0e2831f15e9022600980811ffa19dc0338ffb01123fe401e80e881131394040808d1eee004c7fe867701ca07fc000850f025a207c44980bf045d02062808081002607fc0338ffb00623e2c05580891eee035c94e929b0fc61f7c322918f0e12532c051c05902123ec2044c0a300ce000472d8e5d0abe1ffc04440ab8146019c7fd80cb1ff2121c0188f8b0026155c0558f7700ce3fec2ab80011cb63974044815d0ffa369428d40ab890e4a749f0851a8113262c24b801f0052157c8598541256a1e640ef80888147019c7fd80cb1ff2121c00980311f163f0c3068473101e066472440899e6e386c04e408181123cec04085130002171c4c583270abe0094068802b1cb639740bc80a31f86056410b8f771fee0cb4820833b1fe6486c2c99003252a2cd2051c0891e76004c0bc8fb10156019c7fd80cb1ff2121c0188f8b038e22dc4458e488113140404085c701963fe472d8e5d011213ac800855f09c21b1c36490031dde0cec19a80a28113017c04085c7064e00c400982230002157c4c5802501a206440338ffb042a53dc094408181963fe40408fb101123cec28083270002157c2ed898b09c2313c01284eb1a8640047fb86c70676400a044c1b5010302c419380671ff6032c7fc848700623e2c020801303fe01ec08094cb0f82036c79d810b1eee02240408ff28113095c16a8fe104b602247f8408180ce3fec000832d06520cbc7fb8ff1200602042b186750539036e84887d9020d032e07b8fb100623e2c08694cb231e207c06580dd01563d6c33a80db09ca042c7bb853f0b11037600980f71f6204340188f8b0202036c27280671ff6155c0ff807b1cb639747bd80d701ba3ddc79d80450a7e3a544eb40f78bb6546a06dc0f71f8601fc06d8215020a04260bc8f3a820b019c7fd801300623e2c00080590066037403187d30e120c9c3e140db80623e2c7d881051e7600cc06e80630fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x264a0d0c095136626942fa899f0b3a01dc03d80c70c2a0044459886125ee2f444da852112a206842fa899e83431d9403b807b0b3a19549f88616812b270c0d080c70f5e1d3c0d38095035618cc48741a788221ebc04a94cf0c6624dc4c2807700ea048c7098815113a43cc0d1c5f5130d068606381a1123e15844ab41a18f5e1d3c0d181ab002201dc03a92f710be205c70981a0834718044cc41a1921e1584484419f888e11220cec09b07c6498a0ccc8eb1096065e1ca801083130bac1d982f0825f0b640974183871e00420b9c3d71cf105c668f8c9901762ada0b6cda91b561e820aec5c700da19340ae4169818248c20b2c4df09c200ac1ce415f920a47ca0aec645148904b68f88bd0825704b4095864d19ea066ca6e867311361c44720412d825605741808d1f1da630a42b08aae825704ac303815d02564dac1808d230dee27a418085ff198504ae0ae815f085210d4180864d025615dc08382b10cf2230c425889b29ba04b40578165038a0044a6181bf23e2046c13c816b2a1e32fa0b2c84b0022530c0df8ab71986046c037412d986225ec6178c19014a2d52095c15f085210d4180864d0ec604ac48087a717e22d6c634910718c504ae0ae815f08520c04425889b29ba04aca6181bf23e2046c13c8dd917d2310c623856114f904ae44d94dd02ba057c18081c508520fd433a8165025a2fac4b6812b014a18045f78be90dee27a20afc64d0ec647cc48089051096216c42190e506c63b442bb815f02ca031c56e4165815e00420afd4d9038e06fa0aeced302be07140b28bfd0a6e05720b2c60702bf0c0464c415d8c9a1d8c0ae815f187a1bdc2229325099624046208be7109602bc57794c30c0230da0afc107192d05765108107142d05662bb884e82ab1c1486c414787b602ca09bc1372725051621a8b768267167432a845321e1044e31d8b08820f15dc43b40db844a433206ac4170bc9032e3a98636807300cc01c40958f1a09ca007d2bb001d01beabe810680a70f741c0404b804e0e82017c04b1019006e01a9260802b2d6c630801b002a014c634802f150205dc25d849f07861d6c47581c3109631149d78a1a80a7006c01780bb1501011620b9489283100be540828f032a31a200acc6116b600bc3518eaf003604cc631870300a61aec065801505a20b3c7a590251fda037c02180630faa201c25284871d3e40aa00acc610d46005406a82e500de3fb45008c0b1f0601f4022809481ab3ce47a78f3f1402010c4178807094a121c74f8f50802b037c00a90051fc6010c03187d5100e12942438e9f200d005619580d51fde00dc00a94f081ab00d44408a0081971b6463086a301960b8417282cf1fca3d047fa80d511b221043ad8c6881ab208439140cb8db21cf480882cb03da1bbc21280cb0eb6415c47a933b17e9032e6368bf301b6348a029c6a30e06318c352873d003604cc1bf878d0ea20a3c14a86af00a6032c81a901113820afc016878706b9032e1eb82d30582404c4e083c3005a31b45f98d230ec2492c4708c3280a71c0c631805305b20b0454183c30eb640ec7a9900911d600dca78832b10961f4c130819c80a740d41e18a82805f318435c86b30dce0b5c16d82c505ba318c38180011e964044812803729e20cac00ac7d30faa45e440382a5002a129200dc13307be0dfc3e687992912044c37688ad18c6051c0ac86bb0036179c57189ad02aa257a00dc0cb0f9a1bb40ac86b50e8e1aec1ef837f0f3252240898c63028e1c0c3cb876f115a0e2c017801b214a02ec02993130bea221c190895e80a71f3437681590d7622b41ef837f0f3252240898c630e06051c35a802f0bea056c0a2895e805f127c7f68e2915be00bc027805300923e0c7ce8f4b071a03542d38c3681971f3437681590d6a1aec1ef837f0f3252240898c63028e4f743b78521115a0e2c0a49385089605740658e292b1a2b7c024839f05da41cc1d881908197032c2fa895e82bb318c0a385e715c6032c4af4133826605749a88a8082bb22b430086ed0f9a4f7483f87990f2e0f7c3b781592a064aec35a815f18c61d1c0a389c115021bec592831d009e529c71482f912be056c1f48a2282b30a3c540413398d631a40ac8a1b02662ea20acc0b91501055e1e1878082a747c40df813f84f2046c95d839a82670ffca1c937504f2046c09192bb07363112034c28f00d20652096cc5b18da2eac50e8ed317e504a61eb8e0c821f0d8488c828f264102360e1889b011904360cb8bd082170f7c089410986c21b5420d845b0a424efc7718ac108820f5c17e870308f6094c120932d0f6208340848f6f021612741ff880501321df408688eb0ae615fc0388aeb113604a408783af0819043e0c9810f0a1a2e32094cfed202240742348f4a821f13346f58cf4821b0f5c7b7860882171c0c1158fed202240741968b5d1e9601c430441098e0617fc084849d0b1216f41159030821304c4379818b05e1041e31e8bf6820b0f7476140ff8a221bca01cc03900823c2206ac0d51a6e1b7a074ce6103290376013940881b71d8492540cb804e0e1a05fc7a10e72102205ec84727cd02e605d80fe81631e2c3a880bb02922bfc003837f0b0e238a051ccb9155e02c406380b90786028c66e80c700222abc05880c70172046c9958a4d07861d743be842301360dd476c82471a11) (q (ReplayFast.packedGroup 6 0xf44009836901e6034c83980b50b8e1e6c3ce8795002a05840e38e2b1ac606d421c87d30bb6061c6cf8de12996052a0e3c0150ea21d3c3708ab082c33b0c75d84ed1a99004e39a8731019e004a05ac3d12ada1cd439880fb0bd651941b4409f84ae027c3ca8267016a087c10d84d1002a135c0b08217042207dc2e3879b0ea21e743a985ef141e09cc13a81c71d7605b42738268838f087c10b82110f361d443ce811b13fe3afc70a8df1038e3aea13ac0150f361d443ce82df2456061c13a8d351ab634e46af8d2d038f19dc0e38a4684eb13b47118db31bb625cc19942738f361e743ca8e2b1c0237842cf8ec321220b7c0c387d91ac60ccc0a54161813e095c13380b504220b8437582e3002a1d443a985ef0c2205840c88ebb09ae353427482698a5e3ad205ac35b08ad027e05a82570e6a0b8416382d3286e027c26c91ab034902fe16b8ec2816b095c1338eb10f361e7439987950e9e001ca3980bf0622360405a83e51a9902d639a873105920b8c05a426784ae1ce415b93a084c31c0c1158ec682271cc439c83410225095e12b874f0ea2141c37942578ea21d3c12b87770bde1d3c3a88a7b0e9e1d4c12b83530ea21d547618cb9165a342c61583dd17124ce4527874f02e1095e1ff87031e021d4468c87510fcd06d672782d31d85044e1e38006813f1e748b4956c80a32d4c758401598c2014400a809f018e06d457c4015813e031c1d281130216005449a409f8226095c29b8bf118d62d6c12b8113013e29fca87827904b6031c52d425b91ae1c4c9eb409f813e095e63280519502014412b811280a30a9c12d8051150209844258113187e31845ad8a1b26a2536c25d8c4484c3240412d8c6b16b64a245f8405180a2096e1d280c7002a0042028cc6b0ec22a0435e8b5b018e00440898c6300a22fc412bc10f18c1014646b805104f20d4c41a8c3e84a742141b28906822731a40898a81054e318461f8201036a001a09fd19f027e4a12089ca8118c231a4063811316b6055c475884b187e02ec50d823f188a17a4037811b032e09e41064113818e00441ff919f250a30fc13c811b0176376450d823f1889002e3d8800b0225090e063823fa772004211dca0313d501ee03d8a60846f00445388bd08467031c52e42318d3e1a7400bd2a9002d08be55292bd1525089617282e30481088613c8220800b001423b422196064ea45c3421987fe127413c919f170d085613c80c703a700449d48a6a82bb09640e9406d82ba01b425c8a3a841f055ca10412d825a0042106c1310c1104d60ab88eb109600448f889f081d326dc09a80e8840b10942914203850e09d2100c63900164ac200dc75108310036006801a83f300349ed41f5801a2e5a0a8c00d02a102a600680a883e3003493041ed801a45aa0f4c00d221d079e006925e83c700348c441e1801a48ea0efc00d22510776006822083b7003443a41d5801a1eda00bc00d002d074e00682a88397003443241c9801a22a20e0c00d225506f627d91a2836b0e9400a41af963e536a0d6cca7277228fa0d5ca43277232aa0d3c3ff0efa23ac42591f11795068e53489cb250a048c2ff8a8c83430a3c0074189851e2212084c1950b660d5c07440a58d8e1bca04ac09520221c8481840958e2a1c5c807407ba752299203cc2f103120eea03bc09b293901d608d8088801b01d4006878107fe003203ac9b9125e0a9c475881300ee01d403c891d1c26074c08d899900de264203cc0bb132101ce1478108801b003403c8073124101e64e18073014a06844948e091032232c11486072722248a039c9c300f201cc30289b480e701e40d08073014a01ec04a8cb080f7269400689c300ee01ec03a85b51bd6068c45988191c26074c37e801080f3069c48e800d00e6270c03b807b00ea01e44d5897f045222ac2cc859d1336179c4d14079818e01cc03b807b00f2382440890c70c26269a03cc0731386003403b807b00ea24cc4b886131166206403c407380e6271a052c1a71239025630089c280f3384c300896e80e701cc0d38095123a01dc03c80a51c1220448d78e8312c902960068978812b003403989c3034e025403b807500f224744b2897913623a0c42f88171322119c0088e130bf22662039c991001a25e44e18633034e025420a906f035601cc48e89b1045238244088819102e414c46588710f4e469433e40738ec21d944df89c300e6254c05289b8835718cc4e181a7012a1054837891d136208a4704864d1032268446585f12722260a0d3c92f132202ec4dc41a380ee01ec03c8975134a2f4465888b11d05003600681a18c0a270a04ad1bd1bf1003604a81a11386031c0d1893f0c0226542fa899d07e21ebc3a7807500f226ac334864d2792262442f890525ee47cc4ae842508221484830847b08fa2c344a7891502ea0fdc091800d1f19068e30083f10bea1ebc3a7807700ea069c459881910c206ac97b81ad035e264c70981a320c224420d7c3f10f5e17d430081a71166218497b81ad0822226c4618077035e266c191934c835f19142ce83f10f5e17d430081a71166218497b81ad103222bc43c807700f601d499e8e13093e06bc87889be835f1d3c947891720c2263a0d5c1a7115e21e449e89390c8a49640d58944835b069c457887912b2256c322925912c206ae4a189be834f01dc03d8deb208a) (ReplayFast.packedGroup 6 0x372a032c0810e9e1d4c30481910b8e0b3c04f86a1006a004c06980ef00ca1f4c3ea8d9f22f245b405f8e972a8a372a05fd55101b235da040c0f9010102d608d80130d96027c5184063808600f4009817b14610156021803d1c9e38fc0098e3701be1b2c5188e3102f64a946e040438086018c02a8ed51df602d42c180131d52358c01e8e4f065a1e6c3498e2b13ce3a7c2ed8ee91bc2155c0e440b58f2a018c02a8ed500263aa43ce869308fe38ac22e875117f5018e01e80130f3a031419280ef0d42010c381803d09ca14440098d631d52393c76a8efb1e02037c01a832d0416156c0f44043808614043df4043802601547548d63007a037c83680431c56018c3ed87c70169018e03184e51de902d60098ea907563b5202ac7510e9e03fa021c2171aaa010c69e403d80aa00f204fc013030e05ec6968da71b4236b417d8d98807b140401e82db013e02d46b182db0ea21cd439882c1017e3c0436b8084817f00dc0bd8de100263aa4737832b01be01643cd879d0f2a0f74a4d818d07da4a94032814b1c563b543e9810103f622ec6cf81db1df622342ab85c70cb23ba205ac09f007a0b6c00a80130ea21d3c2758b45016a0b0435e8d4102f634c41ee949b031a0fb46968d39020203f40fd8d51069e02fc3088456817f01043a887550cea17bc96584850106417494d8d45062634a204fc03d05b6355477080b507da027a05ac7510e6a1cc43a786d9168a0b0436b409f8ea21d3c0178ee1168a0b0435e817b1bae004c74d8e630656016406f83dd2936063495294c71b62387476590910666532c45d87d30b8e3b7c32c87091db500f601e8eb500ab015404ec7510ea613e4466403d9a9a00f476184eb0a02005201ecd4d006e00f476380131d261d3c3a982c50002140c04e86590c123adc34186930ab23afc70a81ff03e902766a680131d263b1c2e985db1d7e373c2ad820903e902163f38d18807b004c3a8874f005e0bbc3698ec30a022d12017c7510e9e140c05240138f361d443aa8013005e005405f803d010a0d0c05a86d9013a15b49659273013e35540fb8bb12a32152c08182ed062e020a081c02f002600f404f8015016a02142b692731aaa1e6c0fb8343017e2ec4a8c854b01f602746a092cb090a435c35e82d3030e0fb40bd8d3d1a5a34cc69880430622040482e8d44813f084416f8ebb005e004c04282df0ada49cc05a809f0029027601e809c816b00f40e3409d85920b1c6a64085810a00bc3a8874f168a027416f82e31d85027604e803d07fe35341708d62813b021401780130f36279c04e4085807a06d439a8731010a1b5a04ec7510e9e324a042c03d0592358c028c3ff02c100f601780130f361cd4398803d13ce027402882c70fe50146017879b002600f42a595890cb20214a1e875506c202fc2a2855f034a1ce4188840f131600a43a9801f029a283c02f875102821144028409d805e005404e84eb002619643cd803d0a9656242a2898b00521cdc042943d017e157c0d287390622103c79b8317042e1d4c00f8755029a12144f386bd0f3a1e544ea86d31cde052c7008bc31d19027601780130cb21e6c01e854b2b1215144c580290e6e0214a1e80bf0abe069439c8311081e3cdc18b82170ea6007c3aa814d090a279c35e80b51d0236c46fb86d3020641747314085805e004c32c879b007a152cac48545131602143a887550106027205ac02f0f36004c01e854b2b121d443a780b505961ef477040b5805e1e6c009803d0a9656244f387350e621b5c1708eb4807b00bc3a88753098600f41708eb5005e005401e94cd05c213a475d403d8ea21d4c01784c30026196402f80150e9e182433a9305007a13b40fb8edc807b3ba4779803d1dc1027601780131316007c924951b01f600543a78753042e044c30486830d2602d42758d931df6027471540b58ea6004c017874f0c121a4c34180fb1b0e387476f809d813a07fc0e295210169044e009802f1316007c01480fb0f360b8416594cd141e152c04e81c50cea059c089824d1c29044e07d87310e721e743a78369051635d408983c728e6091c70c416781f6004c39887390f3a1d3c11a92a108b60da414583d11aea044c1e3947302ce374a10bc037006a390a108c2c905c600bc00987350e62157c92492290dad07de27584e71ab5071e0da8d6305be3b0a05fc013019200bc01284da805f1e7401789c1038e07dc05f916883ef24c401741c7805e1e743a882d322d224aa017c507005d06d617082e31a9900be0178161020b001c1ff810482c31d443a78d1e818b1d44557402f80e213940628603005d031630183ed0026133c3cd87510e6e54342b5862505063afa017c3ed06ce0d841af845b00261e6c3ce87950e6e27ec0fb823d08fa092c6a182170322189c0b08e271abe37f40628ba7038a00bc6c741618ea20a0a009c257038e004c16382cb02c213442f78a0e82c3058426880148027095c26c8013036a45944fd41b584ae134400a81c700260fb42f786111d7606d40b041c78026095c16f82e309a23b0c26c89c113f600543a887530bde01ac30888cd1d76027e2738eb48027099c3a887390f3a027c00982e1038e03ec1458d7500a1071e00982e11d76095c00982e305960b840dac2d70d7a35340008e3b01c210e43e986c722f248b4763401384ae134404f82572ada))) (q (ReplayFast.packedGroup 6 0x33aa015c60519ea340c3038015005617d41f887a9021e2a640838aa2806717d41f88601194e327c3d48ca9005f041c681402b8c0217d40638011147a2dcc65881af1991004e27f94308007004c0bc8002802700bc00180130f361d4439887390f3a1d3c284802b25e654e43418545031e289401982d107961b3a019c79d002628943cd85450ea21d3c0828c92805f00d401780511d8500be00180330ea21d3c28a86f30d7a000c16e802f00260b941688e3b1d8e373c75f8e930002062c2ad820903f23852019c0030ea21d3c01985170de60b9416882dd0d7a00bc0098e3b1d8e373c75f8ebb1d260004197855b0412039c0ae4033805e000c39a8731006600f402084d7008e1b5a020c02f00261d443a78b451e023aa438c8ef2807b000c3cd87950e9e1d4c304818b0d3100be0178035831e000a017c00300e200bc001879b0ea200d4761803d1d760a8c36389d51d3e174c2a2818b1d7e322433b8e14807b03d48654035805e005400180351d6a139c3eb8eba806b000c3a887532a8500be00187510ea600bc75d8033002a00d427395431d6900d601987510e9e029476140338a12000a017c0030a2600bc00180331d6a012404e40338e9e1d447618b450d7a000c07a85630b1a004c3cd879d0f2a1d54369818500020ba40b685ef02f20104832854b1b9e121404183130202417473d402b8e9e1d4c2e98608800701540c680030e3e010c019802b006a004c026955724ce1f6c3e380031cce0cac1ac403580660054009804300c60bac375802b009a555c93387d510021f4c02c8003007a00d413e82590e3e399a01ec3551c0e391c22e8719015200f2031c0550056000c16d871d0e3e3bca02ac02b00061c7c75d404d800600ac38f8d5a8067000c02180130ea21d3c27280331a8201346aa805505d634f437986bd0fda5624694405589ca1d443a98033009a355424693d4809b00ac0198d5b09ce358caa6802b0066356c2738d630ea21d3c27286f30d8e35942aa86bd0006039c0218d4100260b9c69e817b03ce34c40fd818d1a7100ce2728003008600ac00987510e9e555c0268e6700aa3b740fb8ef30de61af475d82db0065015602684e500a900ce0198e4680ab1d443a984c30056010c73380030f361234ac493d52a2a362c72386bd0fd90136001804309d213b40268e6f1cc60a8c38c8e72809b13a40268ae105b63ad43a988de809b000c19584e909ca010c01580130ea21d3c17582e70de60134721958905464bcc0bd8d731ca2392c6e0855504124342026c6bd0026555c019cd592aa1000e021802b00261d443a787531d42352472b955700061f4c8bc803309ca13a42768e9b1d52237c15186f31c6e554ca8840338066004c0c38e92806700ac0098ea11a92555c0198d7d00061f548b680551d2500ce0098da7009a00cc3a8874f0ea6551c65d403380c600ac0098ea11a92010c72b95570f2a11dc0098e93038a00cc00187d50fee1e6c3ce817b1b964a940808e97024e06349158e111dce53b4a8f8e7712d20cc4414406380260f74749404d802635240158ea12aae000c3e991790086395c3a880630db20bac02686db2272022c73b406380263a4c75482db104238da001d26700264d8c74d87510ea6139424695890a5e000a021c0130056010c03180651de602fc160879d016a027c18e40bf8056018c75d4065859e3aea031c0650086018c04fc3dd208d018e03282cf0026010c3ce8063063a027c05ac7510e9e0ffc558409f80263aa438c87031e010196009871f1d25018e02182c1058a3b0c1ff874f04c1010e031804300561b2c3698ef30e323c02031c04300261b2c75440438026010c015871b1d4101560098187031a369c94e8e10808700ac38b87210da63bda01ece511c7e2e8c725402b80a21404021803d00261d443a780550de60ed417590690056359a02ac06500c60154040803d00261af404f8a310102004c167817b016a38dc7088ead1cae372c2ad9553039102d602c80df016a381c7288e3103fe156c0a888d103c102d605a855b0aae39cc77687ed2a3a365205ac0df016a382c6de820903cd02d606f81ff03ce39cc6e2832f0391027e0098ea91c9e38ac1788f0102f60cbc2ad81c91bc10196021803d002600bc1da856300260bac369907500561372031c04300aa00f40328063008600f400987510e9e030406783470696164417586830de639ac74486bd1105019601e8013076a556c1ee82e680c7020400987510e9e018c0328efb1c963a9437982cf0d7a39acaa891790fa65182032c21f07da115a031c013121a3afc10f845680ab0204021803d1ac634e402a86831abe018c0ff87510e9e358c37986bd007a34f40098d491a821fb40fc8d290aae54746ab40559a721d443a786f30d7a34f40098d490ea618242e380551a6207ec03182e71a82061caa88d2d162620ca02ac01302f6058c48682e706964b22021c0551ac6144404080551ac6144401e8d3d1aa2004c6a480430d7a34e40fe80651a821fb40fc8d290a9e03bca8e85911aae1a0c2ab8d5e80cb358c031c2cf1a990156280806300aa00f400982f1031a004c7548ed5065a38ac22e8b5c80c7015402186bd007a018c05a808100ca19d43418191059e027c05f80df28c21f4c3ec9179101255447358e0b1cbe082c36840bf80263a5c7088e5701fa) (q (ReplayFast.packedGroup 6 0x774433843f23e209e464a8089156502fe05f822302ae23cc421867f078649742a98643074a3a2c328801328b618d475991eb0be606340c081d70d7a00542b284270af20c9c15d81cb000103060ab88f310860f0c658925d0c86301c65e8a071d1656748518012817f091412382230f3e105c05381d9078600f492e86431d66004c3248ab2807b307c0868d0c8017002c01e8c908067108c0198691289a197c93140bd9cb206fc0c988490fa2189a05bd247002502d60918e58815f12f412440a997222f8421a8d2680f309c47144075a3e206fc13c80748007000c03c40a580060a4a04fc003186502760018eee8117000c7344083800616aa03dc00320c101de0018e1a80db000c94a406780063c0a032c0030f41018e001874c80ab55bc226827a80a323fc6dc866c809b0a3c01540498a96157ca054043805e0124021816b0bd2031c01582790236217416681990ef50126017802b04f2031c147807a808700bc05c8a89005e00ac13c80c70176074a015c02f032a00ac32080bb07fe031c0218781029223ac003841d00222ae453a82452412194a021c003000e065457f824d0e861ae42d792f325e100ae0178885002a00bc1ff92bb0056083c479884311d2414c2668b8f000e116c65f8b67198a28bc4cb9191264a4da45df8425041610dc1f6841104a232c42bb950b0cfe426c11381c0805700bc95d8b8f07fe00543bd88f3108623a4829800708b6031c008841f13ea295c529891b085e4a140a29369269641ac212820b086e0fb42088251149215dca85867f0056426a020c633002500be0178006806b000c57f402f955e02bc0178221093900be05780410cca00d4684863d00860054020802f171629443af836d0efe464c9d488eb11e6046c13c889b108617a49968cdf02aa004c2d18913098e53f442b40438bd20c0466e4041811e32541ff80350b12005401a8361173e071422d824507da09047ec900f084a038c47e905903fe1bfc116884506b100d600180350c761ec470d803507fe348401e863b049a1ec4020811b2b3e0d8405b84250d1223f4321858d0d3101061ff8d21005e4dd45ec403d800609343d8841b006601dc831809b1456454c6ce9427164900d601780af07fe00d45c5836d0ebe43ec2fd87ca806b000c1ff87b1083600bc0578a4d043200cc1498013006a23b494288eb1096216c03385fb047500d6001802f149a106c10c8293002618e484a91bd0f6200cc1ff8b430336120470182e51be500be0578b2a8027004c01e8035005e1814609402f806a17d40208015002600f46068043005e305a021c013007a33d40bb8a768027010c00980350c8204dc5524043806a31fc0878a848083181c01a403d807a180401a403d806a00f40208d030026181c30280150086012463e80bb153d01262168728808700d42fa803d00262a6405d8c76807b340c0208035194e00f467585f5017a332a020c0410086004c53480bb16bd011e36e801480872dd4020c035008222b467a404199ea010400980bb1905010601a8043006a17d401a8a9f124e340c54c8107009100f630280359a02004c55280b919e900ae07181c0802700ac6808605002500ae521802b048632aa015c5fb002700ac60c8d03006a031c4ef801315a233b458c82290852074458d817714b900d60098ced1486340c114803d006a2f349dc8301177217a45e24035885212c44378041008e281c55380351909011e1ff8d00808300ac67b8157000d00f61148bcb14660dbc214825310de21340918279007a17d4665403daa1e32a40988c808027011c54f8047007a010467585f507e61bb4147817726a25254009833e808f031c0088d03008e290c020802b009a30641b68229085a43f4426886b04f2414ca87937b0dee33ea026c0470082290c0158c151eea17d41414047807a2de2020c02b007a001c680403d948600ac60c8ced007a340c67a8041009a1094680837f24664d943b78046809b000cab7822906fe1e3423081d110d6414c6808cfb23e6080c37186a3107a3332020c229154e249c020842503a201260858aa280831dbc1bf804107be1e6424c83c8808f0f7c1e440438c0e0052020c7cd154100f667680c70022340c1808041199900ae0158aa48067000c8c6402b805600cc01e87b1088204a2019c03d018e010c1008b010066340401e8201093a09e46818759034d010e01e80c7163217ec021403d807a33b2021c033035a340201ec02b007a0dfc22093bf26ca05cc0198d011a060c04666403d80663404153802b0786340c024943904f212749ba811b0086011c6ec803c8093010c0198d011a060c045e24047806606ac6804043854e00cc68080418bd206aa019c0c7002218142fa802b0a4200cc0208a3d17a227bc66440419a06181c00a8605005614842fa80330082230c425804302b2011c5209107147d011e0e1884b0246530c8798bc4808701b432694c31789010630285f50c0e00542bb91a70cf100ce30380150c0200cc65840358236048c0378cac805700ac6808035018e01044ef823f161501060d58035808200d41ff804300de046c153928516f1010e24e8279018e2c048cf8b5e8083010402180150dc208cc53489cb07ce2a32021c3ff034608ca020c035018e0ffc534813f14b900f61808cca806b031c58c8d03035a17a466583010bf6) (ReplayFast.packedGroup 6 0x4f0c37a9163043605bc0bc92d708762ccc1738acb04ee0c3c1fd402b8bf61eca00cc0190016218a011c00b006600bc001802b095a12f401880430786031c614801113762abc08c8bd928d20a04011402b800617a401780190056564c28c803c805700640158038807b000c01882ab0b46004c2ca80330086055c475889b0506183a01cc02f000618fca5b803100720aac021803d012e024482582af247216440678306807b000c155863f005e16942d1939e8073108c04d890a8057006401780030c7e52dc01585cf0b4a0aaa015c2790066000c018804302ae23ac42580c7029200aa019c003005e00e414a8285097604f4010402f992202e4544400f8f1a0dfc031400b8006002c0078033017200bc02185f7029100ce007800b0822000c0638031008655c41eb807308823b8c9df87eb110a0f14142830d02b64d94a82837d122500c62ff8002801f2abc005878d0006032c0078aaf06c2002c00181570bd20f5c22088f30482210c1118d211a1239d466e402fa3f60522005c00f02ae23ac425800b0006031c53a80af155d00ae53991f114c100662fd80028017002c007c06d0005002e20d8361018e055c1eb88eb10b6292c0078279054e0c7435582f3068a0dcc2128a71001608da007ca4b000e055c475884b000617a4063812d001647c458a830104d5002e00380030bd22f1c1808bdc800f0624001c00f0ef2000c05c828f00d201340ca957907ba001c12a85ef0f65001e007800302ee0a3c0ca81a100d21e5c4f340038032003c15380670846001c0ab88eb1096216c00580c10236000c320809b1db201d404681f3044609140448013036600f41ba8bc680070064003815711d6070c00185f30056429c63c402b992a001c00580030032030408d802b07ba01c40c88d09029e16dc2f983c3042631e2015c007000617cc005815711e6210c1118c9500aa3222001c00b00ce1de400180890c11000e00c8067000e002c00a80030182046c0ab88f1106e23a41ee83c30ef20ae402f802b006200bc3ac8c94806300545cf84f6805f2ecc1538125023e12842db898d0f8a097400b402b82ae003c1bf9247002634240298c948007030408d815711d6212c479800f054e0e3c8f8836b191232545d993c918f2014c00180b68017019c003815711d6212c00782a7048e002c1ca811b08f1002e033800707ba180c123800f00160f0c13c802b1922026c51588351db200cc29492150596104a015c067001e186c6484007800e00bc033800f018e023c11084c08033003c3bc8019197202e41478069009a0654abc83dd0056080412a8608805733140078cb9009a05dc01584cd12cd00ae6038425085200640078cb9051e01340348797032a05dc5df827b13cd006600781a10be6028c637400f87fe00ac0ab88eb001e09e442582a723e2006453a814927f5003e55c8759155e055c4788839257600c435c869b0e92003c55a93a105421b0a007caaf032a003c00c8779041900c6557800f032a00643bc820d155e06540078a93093e4ab400984bf25760142015caaf042a00aa00ccab907fe2abc15380190056001c13c94391512022c53a4019808a006453a804507ae2ae41ff88ed11d6212c15391f104f200c4062885b1096107412682050b85011655c804514f229d42148086808b2ae41ff88ed11d6212c55782a7016209e41428295071e1cb41bf878d15720ffc47688eb03862a4c5578a890c72180c06285b9008a127c352808326a6279a058cab907fe23b447581c3155e06540188931018a105c0588247027208bc1fe8bd6818b4fec153402b801e00aa00cc3d7003103069af82a6809b068402640bf9472048c650408b8c72022a057c153002101b62ff804280cf29341218cb880ab39d463c4053884619241dc941b197217a463c4039821206542bd917101d100b60ab88e9218223c441c83c3074a43c436086c30b9a0ce4152914d144d008e31e80231069009673e806713cd008e20a878d13ba0bfc011926300da03ec0ce4023895a02ba010c63d296e171200cc44108220942001c5ef017e055c475884b02c6000c1ee870f056e0dac1bf944b162e062c15b80c705ce09e40c14003817e0224060802115a6000c1bf805501d603c405383c307ba4e8400c82c50a5100665a8849c8007022405f80c70bd2055c479884311d6212c11180190026000c13c812d1d1604d2001c021017e022450a943f0046058c1ee8ad30be6062c00a866d00060b2c131845e80071dd41e487450bc2528c3bc86f3000500660448021142a008ca1f8ad30032030405380bf018e17a41e18025093a2d443198b46804b09940f2816307ba0e9497188f7025e0afc16285f3129a3ee47cd8f491f96284417a84c30072177445e40238042022450a943f105a02fa010c0bf00a60304010828d06c2127404c84f28043093c05f837707b200642f481630eea022401080290dea56540cf85f3002a13240c5818107060fe46dc849d058a359c22f4021817e0064016823d049e35ac26980d08033008c00c8021004a17cc91240c1818e17a40448a5f1399022604480bf8be600ba044c2470112088c122815711ea21a401e8c1f09561182044c223048e17a41228e3d0182055c47a886911e6210c475885b10960f0c1d2867f24ba154c05f8b2f137a30b49af846308c2046c073832d0416)))) (q (q (ReplayFast.packedGroup 6 0x1ebc2418361001601ec3d7841d08fa120c1a08005295603cc0c28dbf03d602b4171807f01a2495c01dc1490d11007e00582b523850016005808900e214dc00286ed20fe0cfc5b1804a800b002c3d78005011201ec03a8589083a120c00f81c500e2116c261803b00c23df47eb90211e0a557a030c04300c100ee7a38f331e5624b478381ff007501867a2902d00c23f6200fc00b01da028400f85370bea137a03dc00b0c0e002c03d85370bea0334270407b80161ebc03d808b083a1752030c1ff00c1022e00587af083a120c320925705c602cc75c40898c0e002a043c5370015020e01786450ece2304a6b407d805e21da03bc00b23ae1bb49d940758c0a002a039c5f500150106020939280e31804005406f80161dac3718aed251d01b63088291027501a6374800a80cf0ac438987a280af0cbc0e04055a14e53d4029c047002900e61f080391e924be43cb83e10bea18043028659009240bc02190231baa1234a1880c900a900e697c879707c217d430089c100a600e47a2865900663d0c2468055286100e64e092f90f2e0f842fa8601006200e480f848d09be196402ac0550a92013c08588cc80ab2f54a8784c280a74be43cb86050bea0126024858880a301448134035806649247cb40038c0a17ec01a80c71496000a01ac11b0c76093420e81ef248600d2028d02d0c1a3f22026d4330532164200ac4ef0029011627a8014808713a400a403989da0052019c4e7002900c62758014805f15dc00a40138c52004a016c62b002500ae3168012804b06e400940238abe3582010c5091de9002e01680310042002c01180390bc6029c2d04023804a014c005805100461d8c017802b006610a43d5890706ca0a9a015c021005a18c4018800b005601da017c5c700ce17ec010402d8046004c010802f0bc600e4016813300d100b60188177005900be0188021001601440118043004a014c11485e9007228cc019878d082a1ecc1fd802e807b10b41b1402180620084009800b00a2008c01e802f005a00943d98633009a01dc2148032807b00940178021002618bc022803d00da00cc1bf802d009a109491b88bf036e0bf42c088a5081a12fc2a6404d809a01c485d889d10fa031c008805721d20e441ca849f0e561c9c13c86bb0cc21b6403480550d8101b615380230016014421480530042004c026805706ca02d44518193291a43cc01c4045808a0132010c031009a0084022c04500160144011842d005a009403880532176536c153402180da00cc026802f005a00941538599004201bc86f80718046240c88f817700d101be010841506fe182c212840b03264d94037825f007101be01186552192434a036c06d00a6008c0058051085200bc09082a680db0134011800b00a210a40cd80b5054d000e001879080d3000c691406780060e8a02bc0030f910156001822a80a7000c52a4051800630c2026c003198501160018b908087000c689403d8006271201cc00319c900ce0018be08047000c693400b800600c40058d13000600bc1008d1e8017000c0128a5500662f840058d270cea04ac0118ce48067000c0058013007a330c01c80c70022036c019403d800600c40178d1f051e04c201cc0031932000c06380110062008468f403380062e440018441001600c420d83d906ee094456082388043000c05d811b00de1f22005c0030062106c0528d130042271464c8d1f0c6615cc98b828f223205dc1f689410126026400582ff04561c0c81890791781008600180310836349c4e28be10066330c0128a55018e00443e48c991a3e02944a68633118e00842d49181017a1094054945924f900ce001817100062f840018a550bd217ec010403180062ada017c003193100b60018d1e804b000c0b840238006344c0098d2714aa031c008851d1ecd00860018d271a2604ac67240199df20444af4821b01ba4b42005c4af0ff5001e20293888007000c0188043000e0064001888500150066005800309763abc0ab88eb1096031c13c82950042046c0cb4007800e2a22005caaf000f001c24e828f1921001e003828d0502000c03685ff0bd218f400c904b00661e341bf80230016064c012802e8047000c036803306fe00642fd83dd000e0a3c13c815711d6212c2f480c70022334c1ca838f0eba046c395872d06e22ccc01688f71a0e056c387400b804600cc00c800b000e0a3c00185fb00da17a413c815711e6210c475889b1096204c01c811b166623dc9ce8013050605548728c10804700cc00c80030bf6001c147827900da055c475889b1096008c2f480c713c6291c51c8395242e046c0098b33273a23da019c019000617ec03685ff000e0a3c140828d04f2055c475884b002a031c09680330042127c063815711d6212c09688f1106e0f0c87f40398016031c1ca931515c900ce001806d02ae23ac42588130046002c063811b1cfa0e544a68ae513c62b548808012805f001c146828100060064825806d1666047447b4019800617ec03683dd000e0a3c13c815711d6212c011800b018e01fc03e8919128e0e546cd8f72800f000c31e85ff0bd2279c001800700da055c475884b0786002c06382b7137600641b5802f28b22ccc1ee811b02de06141738391078a0d4c25b8ae4805f015c00140198006015c001806d0bfe18f400c82b70ee6002c1ee85fb2432) (q (ReplayFast.packedGroup 6 0xfcc0054005800a28b200ac00b0c0e002c00e83a50032000400a86050bea1964813802d201e0cac00f80211e8a05e40c2818b1f6a04bc7cb8fd90202126c0fd81e30aae40b2010c00b005a403c00f801900020cac00e80150bea180402f80390dd2237c2708ef5203e153c816803703e208240ff8020803b002c0018019000200542fa8ebd005a00ac0188179030a062c16e8fb51f2e3f6401986bd0ed603f444b90170f2e114432c809d0e96100c00e4033801600b401585f509c100c6005802d005600642fa82ef0dd21382016c00b003200542fa860105aa0b5c7a2902f0062407ca18848d00de4f52015c0030a9e403c0158299202d00ae00f801900020cac02e802b03b607543e983371f6a05e40b781751e8a3e5c1998fd88057081c0fe80219f6a05d47ec401f8b36038c0c58fd88033002c00a85f5057e0b1400f902e802f002c16185f502ca0b1401c4015801617d400a82a1002e0bb437486ed13aa02148184017801605e47da81851f2e04047f4803f00d60064813801504b2017430080212a1e233480f8487002d0086005802105c617d486b835d286240c435b80848043002c0bc8fb5030a3e5c0808fe9007e062c7ec81fb0032005412c82a100ba17d480782e90656038c37490d70042137c818887f090a07b200ac00100160054168902f059217d400fc46d0129007600586050bea00b453180508033002c2fa8658802b002c7f48f4500b200543c182cb0dd2403c2cd94610fa6002c2fa8ebd21ae19640b2809f2062409c159826f077a0cbc6f38fb5040e405a00ac00b1e8a17d43008039205e00c40b2901f0ed6543c26188cd112e013c3cb854a800b002c3028cc50006002c6038cb1000a181c0178066800b01cc651400380160fbc005860700e2000c65c800b021e01d40388003196217d400c400380160054005801d000606040c582230bea01d400282a700e2007c6698c79017e00ac28284550081007e005801d0006088c03a80870066341c00f8a351dad00ce00e807d0035007600580030302062c2fa807100ea00140638033008a337c01a849f1a1a1f2c64a801d010614140204035a14e00d444f4045810e347201ac83700a600bc6864033801600562fa8087286201da001c00b002a127c00187af1d9a17d400e807700572a6c00fc08700fa2ab200ec0771565006654b807100322a2a00ac00b00e21ebc76680150bea2a2c0058003002a01c43d78ecd152e0066038808700fa2a4200ac00b00061ebc76685f5002a001401789c9010e001402a89ce802b002c00180150f5e3b342fa802b054e534c1c981c306da230c017867914ce193453640158016000c2fa8005003a006436c86ed002a429c51c4015913e20dc0178014803309e400585f50056021c01a8018803b09e401a8033003e0072019c00b054e534c451885129b6000c2fa802b010e1bb45b6802f00aa2e1200ec02b010e00140c8801d067d007e00581790bea00ac043801982ca0bb2001c00b0bea00ac0388075010e001415380031962292400d86ed23ae1d5c00c8035006616fc44c90c1008a06440a78057072609e419f8b63003d015e0158075054e1cb41b685cd16d5011603d800a8067021c00280c700e200cc02183a91e1d0066005801b0dda000c0158087000a011400c801d067e09e402b849f00ed015e0028075149201c465880030056021c15385bf0726227c1b6883700a62dfa00dc0751a11006600581910bea021c00c8fa31e1a50c40188f9e8033002c01587af1d9a470c3a085f51df2006c208840b088600642414045801617d40058075008a1bb468440458016017c3d78ecd008a01d40388cb1000616fc2dd849f0b2e015c669404580ea021c44f88371552011c022405780164ecc8e1403580ae00d40178002806b002c02b85710f5e05e40c285f5005601d4043845b1f123e140fd80351f360b8c11282d109063e3c00084110656195c7cc8854806b00d4a188f9480af002c2fa80872492002c00287af1d9a448c0bc818508b63e5c7ec8fb51efe07ec0e680d7045a05f440e402b801600143d7845b074a1484378801b00fe0204045805700563f6402d817922463ed46e38f7e80b73f647a28191119e0bda015c00b0f5e1bc4290801b01163af42fa876f010e001411e8ef109be3a7c04f84972b0a014401540578016022c2fa87af0de2148400d9257010e116c20d8ecd06c225243338175031608f480784471de23ed47a295dd0d7e037c816805b2062153c10480568117002c04080030f5e1bc40174081801601fc2fa87af0de2148400d9257010e3e5c0408f9500863c2c17190d71f1e1c647ce408180161ebc37885f5010e50c203fc00b0c0e01ee2fa8087000a031c03883a880c33f9c799804300463fa2013c0ab1961000e0018005054e01c41d68cb08037020403a801b11b6283c120401b80161624013853d22c614fc30880050ede495c0308147272601ec35687f500c6006c08b81ba80f700140388431037601ea00dc005018e01c403d86ad00363e1c4e8407b800a031c03884312b1a3e1c4e640618016495c3d782e313b641fc557402780161ebc7668077155d00760638071003a009c0a64005848a0012025c7610ec6338201dc6ed0015001603a800b083a1ebc2418005011211f429b836105ae495c8e1876d00761382002c00b083a) (ReplayFast.packedGroup 5 0x5d479581ff03aa039406b80151e0e16240b4854100560c64032400f800600d41d28f1329a212cc1e287ef001e0d0401b8f1e8037000c01a808902f20b24a6884b3078a004e007805709c1001e00183a5000e3d2c80890331fda05e40c28fbb1f3a289c40191471402000416890350fae0252003c085000600d403880890076013c005950305d21e5c3cc817900d606140c582b30d761ad41e494a7093e00fc56d8079032600dc00380d5004a0c74891801300c613340bf86491571004e00183a51f763e747ed8dc71f0500163cb81a88007004c0bc8075003e006c009807302de05d477c8003084607bc3208c90800701cc0388089003e031c00180050029000e009816f00e6262c0148002800b00bc002801119a6009c9ae8b7c803f004c0bc801b051e4aec01d81428037006c01d8aae803701cc0098ef901122abc32c885900a64ffc3cb879902de03dc6ea80c302ea2a2410e81b08027022400d803b00ea007c2e3802d00a61a8c35988530f2e1964019878f0042375406484d515e60164009804d00de0a543cc8051051e0a1416183b71652127c0388ab90ec61724861883f196201040af402d8036007c01d802c8043006c01d92bb0042007c016c5c710b1008600d92bb00764f7413686ba803f0124018802d0036008495d827900a61e5c03a80c700e6007c578802f04b62daa018c01b037a0082016c021003605dc55c4021804201cc670402180ea00840398b7119b2022400d803b00ea011c017801527ba05a401c82bd2a79008603980890042006c01d80750dee011c017801502d200e43839039085a2dba010c01b007601d45b586f7008e10b480d805b2069006e03a801b00da0224039802119c2334c0188b6d0dee00bc216801502d200e4383901c804301d40368077003601cc0258089018e008401680111a0e165c5be836d135e019c02386f7024a047c46b82310fe100b6010807d170a00bc01e4021805a01f4010407780da01c403a8cb1003601cc0448ca100fa32da036c06d00e6337a036c0750112171c68a801b005e008c00a404980e600c200dc089003500ae07d802a803f012400a401b80d201d400d80150066007c3cb80730091006e017801a80c7018c68a406796fa4d7466940638dee343a02dc05111f1016608b811500c5013632286551a29000e001806c8073000c026400b8072002a02bc003092101560018a08800f000c00340539286002a028c0030531013e3e6800a808b39fc00540418006175a01fcb23001500de0019386806b1dbc00540338ed6002a018c003182100b60018c1e8057000c1b440218006309a00fc789001500763c2800a8033))) (q (ReplayFast.packedGroup 3 0x31c0178011004e1c6c0348f9a80134aec161807300dd001e0018035056e01a403586f5162100060398089000e00040119431002a038404480430006017c0058009006a3ecc27089d5013e3bd42a7902506fe408402b820929c6405400b833b001a0182000c02302ea05bc00380090112000c01a8015008603840078f951fae138404f8ef50666153c1e08111204246d400081df2029003e0449430800f022477a8703000600d40448007001e05e409782c329a212cc009400f800602240058f4b00760212003c00301120e94003801b0166002c7998f471e960074165855b0002017412c8339054a20cc8dc9091001e) (q (ReplayFast.packedGroup 1 0x2a002c001000e05e40c2818b0006011415b80690e1e0014a7193c500aa073a003c0890012000407a85910ac603240034009800201c40c280150012) (ReplayFast.packedGroup 0 0xc807500060004002808900d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39068 : (runProg 6 (evenMask 217) (s39068,get4 s39068 0) p39068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s39068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z7595 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),Z4971,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5609,Z1484,Z1484⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6286,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3653,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z891 84),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1657,(R Z5727 u38 38),Z1657,Z1657⟩,⟨(R u108 Z2481 108),Z6462,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1060,(R Z5365 u38 38),Z1060,Z1060⟩,⟨(R u108 (R u99 Z1849 99) 108),(R (R Z5833 u53 53) u117 117),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R Z2851 u53 53),Z6710,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4477,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u121 Z1276 121),(R (R Z5490 u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6062 u28 28),Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6999 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,(R Z7745 u28 28),(R u65 Z28 65)⟩,⟨Z754,(R Z5007 u38 38),Z754,Z754⟩,⟨(R u126 Z1545 126),Z5633,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z6328,Z2336,Z2336⟩⟩,⟨⟨Z296,Z3713,Z296,Z296⟩,⟨Z917,(R (R Z5286 u22 22) u50 50),Z917,Z917⟩,⟨Z1714,(R Z5755 u50 50),Z1714,Z1714⟩,⟨(R (R Z2530 u50 50) u53 53),Z6514,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩⟩,⟨⟨Z458,(R Z4203 u22 22),Z458,Z458⟩,⟨(R Z1126 u118 118),(R Z5396 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1897 u53 53),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2897 56),Z6770,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z620,(R (R Z4607 u53 53) u117 117),Z620,Z620⟩,⟨Z1339,(R Z5515 u50 50),Z1339,Z1339⟩,⟨(R u121 Z2112 121),Z6118,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7164,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,Z7852,(R u1 Z44 1)⟩,⟨Z794,Z5031,Z794,Z794⟩,⟨Z1580,(R Z5661 u38 38),Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z6368,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3758,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z998 84),Z5319,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨(R Z2634 u35 35),(R Z6560 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u76 Z481 76),Z4284,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1163 71),Z5424,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z6838,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z650,(R (R Z4696 u53 53) u117 117),Z650,Z650⟩,⟨Z1381,Z5549,Z1381,Z1381⟩,⟨(R u108 Z2177 108),Z6178,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3323,(R Z7310 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3596,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u1 Z825 1),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5694 u50 50) u53 53) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2428,Z6416,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z341 7),Z3835,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1014 84),Z5344,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5807 u53 53) u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u56 Z2683 56),Z6622,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4399 u50 50),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u84 Z1219 84),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2012 71),Z6020,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z6890,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z689,Z4945,Z689,Z689⟩,⟨(R u76 Z1430 76),(R (R Z5582 u53 53) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u99 Z2233 99),Z6226,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7632,(R u1 Z7 1)⟩,⟨(R u7 Z723 7),(R Z4978 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1495,Z5615,Z1495,Z1495⟩,⟨(R u108 Z2289 108),Z6296,(R u108 Z2289 108),(R u108 Z2289 108)⟩⟩,⟨⟨(R Z269 u38 38),Z3665,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z899,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z899,Z899⟩,⟨(R u1 Z1668 1),(R (R Z5732 u38 38) u50 50),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,Z6482,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z418 65),(R Z4055 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1074 u117 117),(R (R Z5372 u38 38) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6723,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4523 u38 38),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1282,(R Z5497 u50 50),Z1282,Z1282⟩,⟨(R Z2077 u120 120),Z6080,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3119,(R Z7072 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7757 u28 28),(R u65 Z32 65)⟩,⟨Z774,Z5013,Z774,Z774⟩,⟨Z1557,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1557,Z1557⟩,⟨Z2345,Z6340,Z2345,Z2345⟩⟩,⟨⟨(R u7 Z304 7),Z3722,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z941 u20 20),(R Z5293 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1739,Z5763,Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z6526,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4227 u22 22),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5403 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,Z5954,Z1908,Z1908⟩,⟨(R u57 Z2945 57),Z6781,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z626,(R (R Z4636 u53 53) u117 117),Z626,Z626⟩,⟨Z1358,(R (R Z5528 u53 53) u117 117),Z1358,Z1358⟩,⟨(R u121 Z2121 121),(R Z6130 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7178 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z798,(R (R Z5038 u53 53) u117 117),Z798,Z798⟩,⟨Z1585,(R Z5671 u127 127),Z1585,Z1585⟩,⟨Z2404,Z6384,Z2404,Z2404⟩⟩,⟨⟨(R u71 Z326 71),Z3763,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1002 84),Z5325,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1762,Z5789,Z1762,Z1762⟩,⟨(R u99 Z2647 99),(R Z6568 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z485,(R (R Z4297 u53 53) u117 117),Z485,Z485⟩,⟨(R u71 Z1171 71),(R Z5430 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1974 u118 118),Z5986,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2962 121),(R Z6846 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R Z4928 u22 22),Z654,Z654⟩,⟨Z1390,Z5559,Z1390,Z1390⟩,⟨(R (R Z2210 u35 35) u44 44),Z6188,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3333,(R Z7357 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3613,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u65 Z845 65),(R Z5214 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R (R Z5703 u53 53) u117 117),Z1637,Z1637⟩,⟨(R Z2448 u127 127),Z6432,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1018 84),(R (R Z5348 u53 53) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,(R Z5816 u127 127),Z1831,Z1831⟩,⟨(R u84 Z2701 84),Z6666,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4420 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1232 u120 120),(R Z5472 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2019 71),Z6030,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z696,(R Z4951 u127 127),Z696,Z696⟩,⟨(R u84 Z1435 84),Z5588,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6240,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3380,(R Z7526 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R Z7696 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),(R (R Z4987 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1530 126),(R (R Z5621 u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6306,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,⟨(R u84 Z904 84),(R Z5272 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2497 108),Z6492,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4087,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u108 Z1861 108),Z5845,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6750,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5504 u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z6092,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),Z7123,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7762 u28 28),(R u1 Z36 1)⟩,⟨Z782,Z5019,Z782,Z782⟩,⟨Z1563,(R (R Z5648 u53 53) u117 117),Z1563,Z1563⟩,⟨(R u126 Z2380 126),Z6350,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3739,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z947 84),(R (R Z5301 u22 22) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,(R (R Z5770 u53 53) u117 117),Z1746,Z1746⟩,⟨Z2602,(R Z6534 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u7 Z1141 7),(R (R Z5408 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1923 u117 117),Z5962,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),Z6793,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z632,(R (R Z4659 u53 53) u117 117),Z632,Z632⟩,⟨(R Z1365 u28 28),(R Z5534 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7217 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z803 76),(R (R Z5046 u50 50) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1601 u127 127),(R Z5679 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2411,Z6398,Z2411,Z2411⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3787,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1006 84),Z5332,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 Z1799 99),(R Z5795 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2656 99),Z6584,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R Z514 u12 12),Z4343,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1177,Z5436,Z1177,Z1177⟩,⟨(R u7 Z1981 7),Z5994,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6873,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4933 u22 22) u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1421,(R (R Z5568 u53 53) u117 117),Z1421,Z1421⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z6196 u28 28),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3341,Z7418,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3618,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u65 Z853 65),(R Z5227 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1641,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1641,Z1641⟩,⟨(R Z2452 u127 127),Z6444,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z3862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1022 84),Z5354,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5822 u127 127),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u84 Z2712 84),Z6680,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u76 Z577 76),Z4439,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1244 57),(R Z5480 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,Z6044,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z702,Z4959,Z702,Z702⟩,⟨(R u76 Z1439 76),(R (R Z5594 u53 53) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2276 108),(R Z6254 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7738 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z4995,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1539 126),(R (R Z5628 u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2325,Z6314,Z2325,Z2325⟩⟩,⟨⟨Z292,Z3707,Z292,Z292⟩,⟨Z908,(R Z5277 u22 22),Z908,Z908⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2504,Z6500,Z2504,Z2504⟩⟩,⟨⟨Z436,(R Z4100 u50 50),Z436,Z436⟩,⟨Z1116,(R Z5391 u50 50),Z1116,Z1116⟩,⟨Z1871,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1871,Z1871⟩,⟨(R u56 Z2888 56),Z6765,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z606,(R (R Z4575 u53 53) u117 117),Z606,Z606⟩,⟨Z1328,Z5511,Z1328,Z1328⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z7134 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7796,(R u1 Z40 1)⟩,⟨Z787,(R Z5023 u50 50),Z787,Z787⟩,⟨Z1574,(R Z5655 u38 38),Z1574,Z1574⟩,⟨(R u126 Z2388 126),Z6360,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3753,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z958,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z958,Z958⟩,⟨Z1754,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1754,Z1754⟩,⟨(R Z2611 u118 118),(R Z6548 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u76 Z477 76),Z4275,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u7 Z1148 7),Z5418,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z5970,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6805,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z644,(R (R (R Z4679 u50 50) u53 53) u117 117),Z644,Z644⟩,⟨Z1375,Z5543,Z1375,Z1375⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6168,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3319,(R Z7255 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),(R Z5056 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1605 u127 127),(R (R Z5689 u53 53) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2418,Z6408,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z337 7),Z3828,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1010 84),Z5338,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1808 99),(R Z5801 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2666,Z6600,Z2666,Z2666⟩⟩,⟨⟨Z519,Z4383,Z519,Z519⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5442 u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z6886,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z681,Z4939,Z681,Z681⟩,⟨(R u76 Z1426 76),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6212,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3355,(R Z7448 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3633,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,(R (R (R Z5243 u22 22) u53 53) u117 117),Z864,Z864⟩,⟨Z1653,(R (R Z5719 u38 38) u50 50),Z1653,Z1653⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6452,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5358,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u99 Z1845 99),(R (R Z5827 u50 50) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2831 56),Z6688,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4455 u53 53) u117 117),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u121 Z1268 121),(R (R Z5484 u53 53) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z3071,Z6965,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),(R Z4965 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5601 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2280 108),Z6272,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R Z7596 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),(R Z4973 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5610,Z1485,Z1485⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6288,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3656,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z892 84),(R Z5256 u22 22),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1658,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1658,Z1658⟩,⟨(R u108 Z2485 108),Z6464,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1070,(R (R Z5367 u38 38) u50 50),Z1070,Z1070⟩,⟨(R u99 Z1850 99),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6712,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4499 u53 53) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,(R Z6064 u28 28),Z2067,Z2067⟩,⟨(R u108 Z3105 108),(R Z7000 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3475,(R Z7746 u28 28),(R u65 Z29 65)⟩,⟨Z758,(R (R (R Z5008 u38 38) u53 53) u117 117),Z758,Z758⟩,⟨(R u126 Z1546 126),(R (R Z5634 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z6330,Z2339,Z2339⟩⟩,⟨⟨Z298,Z3715,Z298,Z298⟩,⟨Z935,(R Z5287 u22 22),Z935,Z935⟩,⟨(R Z1734 u38 38),(R (R Z5757 u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2535 121),Z6516,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z459,(R Z4207 u22 22),Z459,Z459⟩,⟨(R Z1127 u118 118),(R (R Z5399 u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1898,(R (R Z5864 u53 53) u117 117),Z1898,Z1898⟩,⟨(R (R u56 Z2903 56) u64 64),Z6774,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z621,(R Z4619 u127 127),Z621,Z621⟩,⟨Z1340,(R (R Z5517 u53 53) u117 117),Z1340,Z1340⟩,⟨(R u121 Z2115 121),Z6120,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3228,Z7165,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z795 76),(R (R Z5032 u53 53) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1581,Z5664,Z1581,Z1581⟩,⟨Z2401,Z6370,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z322 71),Z3759,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z5320,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1759,(R (R Z5784 u53 53) u117 117),Z1759,Z1759⟩,⟨(R Z2637 u35 35),(R Z6562 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u76 Z482 76),Z4288,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u71 Z1165 71),(R Z5425 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R Z6840 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z651,(R (R Z4715 u53 53) u117 117),Z651,Z651⟩,⟨Z1384,(R Z5550 u127 127),Z1384,Z1384⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,⟨Z3324,(R Z7322 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3606,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u1 Z830 1),(R Z5206 u22 22),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5696 u50 50),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6418,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z342 7),Z3839,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1015 84),Z5345,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5810 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2694,Z6628,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4405 u53 53) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 Z1220 84),Z5466,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2013 71),Z6022,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),(R Z6891 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z692,(R Z4946 u50 50),Z692,Z692⟩,⟨(R u84 Z1431 84),(R (R (R Z5583 u53 53) u117 117) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2269 108),Z6228,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3375,Z7500,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R Z7650 u28 28),(R u1 Z10 1)⟩,⟨(R u7 Z725 7),(R Z4980 u38 38),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1496,(R Z5616 u127 127),Z1496,Z1496⟩,⟨Z2295,Z6298,Z2295,Z2295⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3666,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z901 84),(R Z5268 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1669 1),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2490,Z6484,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z421 65),(R Z4056 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1075 u117 117),Z5374,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u108 Z1855 108),(R Z5841 u50 50),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6738 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4524 u38 38),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1288,(R (R Z5498 u50 50) u127 127),Z1288,Z1288⟩,⟨Z2078,Z6082,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R Z7758 u28 28),(R u65 Z33 65)⟩,⟨Z778,Z5014,Z778,Z778⟩,⟨Z1558,(R Z5641 u50 50),Z1558,Z1558⟩,⟨Z2346,Z6342,Z2346,Z2346⟩⟩,⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5294 u22 22) u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,(R (R Z5764 u53 53) u117 117),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6528,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4232 u22 22) u50 50),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z5956,Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z6783 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,(R Z4647 u127 127),Z628,Z628⟩,⟨Z1360,Z5530,Z1360,Z1360⟩,⟨(R u121 Z2123 121),(R Z6132 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7187,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z799,(R Z5041 u127 127),Z799,Z799⟩,⟨Z1590,Z5672,Z1590,Z1590⟩,⟨Z2405,Z6390,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z330 71),Z3764,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1003 84),(R Z5326 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1764,(R Z5790 u50 50),Z1764,Z1764⟩,⟨(R u99 Z2649 99),Z6570,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z486,(R (R Z4299 u53 53) u117 117),Z486,Z486⟩,⟨(R u71 Z1172 71),Z5431,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u118 118),Z5988,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6847 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R Z4929 u22 22),Z657,Z657⟩,⟨Z1391,(R (R Z5562 u53 53) u117 117),Z1391,Z1391⟩,⟨(R Z2212 u44 44),Z6190,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z7360 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3614,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u65 Z847 65),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,(R (R (R Z5704 u53 53) u117 117) u127 127),Z1638,Z1638⟩,⟨Z2449,Z6438,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1019 84),Z5350,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R Z5817 u50 50),Z1834,Z1834⟩,⟨(R u84 Z2702 84),Z6668,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z574 76),Z4423,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1235,Z5474,Z1235,Z1235⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6032,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3046 121),Z6896,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z699,Z4952,Z699,Z699⟩,⟨(R u76 Z1436 76),Z5590,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 Z2273 108),Z6244,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3382,(R Z7529 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,Z7732,(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z4989,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1533 126),Z5625,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6308,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z289,Z3691,Z289,Z289⟩,⟨(R u84 Z905 84),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),(R (R Z5741 u38 38) u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2498 108),(R Z6494 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4089,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,Z5383,Z1108,Z1108⟩,⟨(R u108 Z1862 108),(R (R Z5848 u53 53) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6754 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z599,Z4555,Z599,Z599⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5505 u53 53) u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2082 u120 120),Z6094,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3199 126),Z7127,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R Z7767 u28 28),(R u1 Z37 1)⟩,⟨(R Z783 u12 12),(R Z5020 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1564,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z6352,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z313 7),Z3741,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z948 84),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨(R Z2607 u118 118),(R Z6536 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z472,Z4263,Z472,Z472⟩,⟨(R u7 Z1143 7),(R (R Z5413 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,Z5964,Z1951,Z1951⟩,⟨(R u121 Z2950 121),(R Z6796 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z635,Z4667,Z635,Z635⟩,⟨Z1369,(R (R Z5536 u38 38) u50 50),Z1369,Z1369⟩,⟨Z2131,Z6150,Z2131,Z2131⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7249 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z804,(R (R Z5047 u53 53) u117 117),Z804,Z804⟩,⟨(R Z1602 u127 127),Z5680,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2412,Z6400,Z2412,Z2412⟩⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,⟨(R u84 Z1007 84),Z5333,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1802 99),(R Z5796 u50 50),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2658 99),Z6592,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4355 u53 53) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1182,(R Z5437 u50 50),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5996,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6883,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4935 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z5570,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6198,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3351,(R Z7424 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3619,Z194,Z194⟩,⟨(R u65 Z854 65),(R (R Z5229 u22 22) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1642,(R Z5715 u38 38),Z1642,Z1642⟩,⟨(R Z2453 u127 127),Z6446,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1023,Z5355,Z1023,Z1023⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5823 u50 50),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R Z2713 u120 120),Z6682,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u76 Z578 76),Z4441,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1248 57),Z5481,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2036 56),Z6046,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z703,(R Z4960 u50 50),Z703,Z703⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5596,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6256 u28 28),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R Z7739 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R (R Z4998 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1541 126),Z5630,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,Z6316,Z2330,Z2330⟩⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,⟨Z909,(R (R Z5279 u22 22) u50 50),Z909,Z909⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6502,Z2507,Z2507⟩⟩,⟨⟨Z440,(R (R Z4105 u53 53) u117 117),Z440,Z440⟩,⟨Z1119,Z5392,Z1119,Z1119⟩,⟨(R Z1893 u38 38),(R Z5855 u50 50),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6766,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z609,(R Z4587 u127 127),Z609,Z609⟩,⟨Z1336,Z5512,Z1336,Z1336⟩,⟨(R u57 Z2093 57),Z6108,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),(R Z7135 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7817,(R u1 Z41 1)⟩,⟨Z788,(R Z5028 u127 127),Z788,Z788⟩,⟨Z1577,(R Z5656 u38 38),Z1577,Z1577⟩,⟨(R u126 Z2390 126),(R Z6362 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z961,Z5313,Z961,Z961⟩,⟨Z1755,(R Z5777 u50 50),Z1755,Z1755⟩,⟨(R Z2612 u118 118),(R Z6550 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u76 Z478 76),Z4276,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u7 Z1149 7),Z5419,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,Z5972,Z1959,Z1959⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z646,(R (R (R Z4680 u50 50) u53 53) u117 117),Z646,Z646⟩,⟨Z1376,Z5544,Z1376,Z1376⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6172,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3320,(R Z7256 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),(R Z5196 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2423,(R Z6410 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z338 7),Z3829,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1011 84),(R Z5339 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5802 u50 50),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u56 Z2671 56),Z6606,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u76 Z522 76),Z4387,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1209 84),(R (R Z5450 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),Z6010,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,Z4940,Z683,Z683⟩,⟨Z1427,(R Z5575 u50 50),Z1427,Z1427⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6214,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3357,(R Z7452 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3635,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5245 u22 22),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1654,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1654,Z1654⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6454 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1049 u53 53),(R (R Z5359 u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5828 u53 53) u117 117),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u56 Z2832 56),Z6702,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z4456 u53 53) u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u121 Z1270 121),(R Z5487 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u56 Z2049 56),Z6056,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6987,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4966,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5602 u38 38) u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6276,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,Z7611,(R u1 Z5 1)⟩,⟨(R u7 Z720 7),(R (R Z4975 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5611 u50 50),Z1487,Z1487⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6292,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨(R u84 Z894 84),(R (R Z5260 u22 22) u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1659,(R Z5730 u38 38),Z1659,Z1659⟩,⟨(R u108 Z2486 108),Z6472,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5369 u38 38) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u99 Z1851 99),(R Z5837 u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6713,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4515 u38 38),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u121 Z1279 121),(R Z5494 u50 50),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,Z6068,Z2069,Z2069⟩,⟨(R u108 Z3114 108),(R Z7043 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7747 u28 28),(R u65 Z30 65)⟩,⟨Z768,(R Z5010 u38 38),Z768,Z768⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨Z2342,Z6332,Z2342,Z2342⟩⟩,⟨⟨(R u7 Z302 7),Z3716,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z938 u20 20),(R (R (R Z5288 u22 22) u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5761,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 Z2541 121),Z6522,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z460,(R (R Z4212 u22 22) u38 38),Z460,Z460⟩,⟨(R Z1128 u118 118),Z5401,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1899,(R Z5868 u127 127),Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6779,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z623,Z4623,Z623,Z623⟩,⟨Z1341,Z5519,Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7166,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z796 76),(R Z5035 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1582,(R (R Z5668 u53 53) u117 117),Z1582,Z1582⟩,⟨Z2402,Z6380,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z324 71),Z3760,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1000 84),(R Z5321 u50 50),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1760,(R (R (R Z5785 u53 53) u117 117) u127 127),Z1760,Z1760⟩,⟨(R u99 Z2642 99),(R Z6564 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨Z483,(R Z4291 u50 50),Z483,Z483⟩,⟨(R u71 Z1167 71),(R (R Z5427 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1971 u118 118),Z5982,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2960 121),(R Z6843 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,(R (R Z4716 u53 53) u117 117),Z652,Z652⟩,⟨Z1388,Z5551,Z1388,Z1388⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨Z3325,Z7327,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3609,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z840 65),(R (R Z5211 u22 22) u38 38),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1634,(R (R Z5698 u53 53) u117 117),Z1634,Z1634⟩,⟨Z2438,Z6428,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z343 7),Z3840,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1016 84),(R Z5346 u50 50),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1818,(R (R Z5812 u53 53) u117 117),Z1818,Z1818⟩,⟨Z2695,Z6656,Z2695,Z2695⟩⟩,⟨⟨Z535,(R (R Z4407 u53 53) u117 117),Z535,Z535⟩,⟨Z1222,(R Z5467 u50 50),Z1222,Z1222⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6026,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3031 57),Z6892,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z693,(R (R Z4948 u53 53) u117 117),Z693,Z693⟩,⟨(R u76 Z1432 76),(R Z5586 u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2270 108),Z6232,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3376,Z7521,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,Z7659,(R u1 Z12 1)⟩,⟨(R u71 Z733 71),Z4983,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1497,Z5617,Z1497,Z1497⟩,⟨Z2310,Z6300,Z2310,Z2310⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3670,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z902 84),(R Z5269 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5736 u38 38),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u108 Z2491 108),Z6486,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u65 Z422 65),Z4060,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,(R Z5376 u50 50),Z1103,Z1103⟩,⟨(R u108 Z1858 108),(R (R Z5842 u50 50) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6743,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4529 u38 38) u50 50),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1296,(R (R Z5499 u53 53) u117 117),Z1296,Z1296⟩,⟨(R Z2079 u120 120),Z6084,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7115,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3498,(R Z7760 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z779 u12 12),(R Z5015 u50 50),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1560,(R (R Z5642 u50 50) u127 127),Z1560,Z1560⟩,⟨Z2347,Z6344,Z2347,Z2347⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z943,(R (R Z5298 u22 22) u50 50),Z943,Z943⟩,⟨Z1743,Z5766,Z1743,Z1743⟩,⟨Z2589,Z6530,Z2589,Z2589⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4237 u22 22) u53 53) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1137 7),(R Z5406 u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6784,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z629,(R Z4648 u127 127),Z629,Z629⟩,⟨(R Z1363 u28 28),(R Z5531 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),Z6134,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3302 126),(R Z7192 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z800,(R (R (R Z5043 u50 50) u53 53) u117 117),Z800,Z800⟩,⟨Z1591,Z5673,Z1591,Z1591⟩,⟨Z2407,Z6392,Z2407,Z2407⟩⟩,⟨⟨(R u71 Z331 71),Z3773,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1004 84),Z5327,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1794 99),(R (R Z5792 u53 53) u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2651 99),Z6572,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z491,(R (R Z4300 u53 53) u117 117),Z491,Z491⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1976 u118 118),(R Z5990 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2964 121),Z6851,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z663,(R (R Z4931 u22 22) u50 50),Z663,Z663⟩,⟨Z1392,Z5564,Z1392,Z1392⟩,⟨(R (R Z2213 u35 35) u44 44),Z6192,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3337,(R Z7401 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3615,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u65 Z849 65),(R (R Z5221 u22 22) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1639,(R Z5707 u127 127),Z1639,Z1639⟩,⟨(R Z2450 u127 127),Z6440,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1020 84),(R Z5351 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,(R (R Z5819 u53 53) u117 117),Z1837,Z1837⟩,⟨(R u84 Z2707 84),Z6670,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u76 Z575 76),Z4424,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1239 57),(R Z5475 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6036,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3047 121),Z6898,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z700,Z4953,Z700,Z700⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5591,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2274 108),Z6248,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3384,(R Z7530 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,(R Z7733 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R Z4990 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1535 126),(R Z5626 u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6310 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z290,Z3692,Z290,Z290⟩,⟨(R u84 Z906 84),(R Z5275 u22 22),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5742 u38 38) u50 50) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u108 Z2499 108),(R Z6496 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4091,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1110,(R Z5384 u50 50),Z1110,Z1110⟩,⟨Z1863,(R (R (R Z5849 u53 53) u117 117) u127 127),Z1863,Z1863⟩,⟨(R u56 Z2884 56),Z6759,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z602,Z4559,Z602,Z602⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5508 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z7129 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7768 u28 28),(R u1 Z38 1)⟩,⟨(R Z784 u12 12),Z5021,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1566,(R Z5652 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z6356,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1750,(R Z5773 u127 127),Z1750,Z1750⟩,⟨(R Z2608 u118 118),(R Z6538 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z473,Z4268,Z473,Z473⟩,⟨(R u7 Z1145 7),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,Z5966,Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z6797,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z638,(R Z4671 u127 127),Z638,Z638⟩,⟨Z1372,(R (R (R Z5538 u38 38) u53 53) u117 117),Z1372,Z1372⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z3317,(R Z7252 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,(R (R Z5052 u53 53) u117 117),Z808,Z808⟩,⟨(R Z1603 u127 127),(R (R Z5683 u53 53) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2413,Z6404,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1008 84),(R Z5334 u50 50),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1803 99),(R (R Z5798 u53 53) u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2659 99),Z6594,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4356 u53 53) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u56 Z1191 56),(R (R Z5439 u53 53) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1987 7),Z5998,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z679,Z4937,Z679,Z679⟩,⟨(R u76 Z1423 76),(R Z5571 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2221 108),Z6200,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3620,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,(R (R Z5716 u38 38) u127 127),Z1649,Z1649⟩,⟨Z2454,Z6448,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z367 71),Z3864,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1044 u22 22),Z5356,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1843 u35 35) u44 44),(R (R (R Z5824 u50 50) u53 53) u117 117),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2825,Z6684,Z2825,Z2825⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4443,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u57 Z1254 57),(R Z5482 u50 50),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u56 Z2038 56),Z6048,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3060 121),(R Z6936 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z704,(R (R Z4962 u53 53) u117 117),Z704,Z704⟩,⟨Z1447,(R Z5597 u127 127),Z1447,Z1447⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6260,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3390,Z7587,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R Z7740 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z5000,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1542 126),(R Z5631 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,Z6318,Z2332,Z2332⟩⟩,⟨⟨Z294,Z3710,Z294,Z294⟩,⟨Z910,(R (R (R Z5281 u22 22) u53 53) u117 117),Z910,Z910⟩,⟨(R u65 Z1704 65),(R (R Z5752 u38 38) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z6504,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z447,(R (R Z4107 u53 53) u117 117),Z447,Z447⟩,⟨(R Z1124 u118 118),(R (R Z5393 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5856 u50 50) u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6767,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z615,Z4591,Z615,Z615⟩,⟨Z1337,Z5513,Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7136 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7834,(R u1 Z42 1)⟩,⟨(R u76 Z790 76),Z5029,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1578,(R Z5658 u38 38),Z1578,Z1578⟩,⟨(R u126 Z2391 126),(R Z6364 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3756,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z969 u67 67),Z5314,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1756,(R (R Z5778 u50 50) u127 127),Z1756,Z1756⟩,⟨Z2613,(R Z6552 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u76 Z479 76),Z4279,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1158 71),Z5421,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,Z5974,Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z6813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,(R (R Z4689 u50 50) u127 127),Z647,Z647⟩,⟨Z1378,(R Z5545 u50 50),Z1378,Z1378⟩,⟨(R (R Z2161 u46 46) u58 58),Z6174,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R Z7297 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z821 1),(R Z5200 u22 22),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1614,(R Z5692 u127 127),Z1614,Z1614⟩,⟨Z2425,(R Z6412 u28 28),Z2425,Z2425⟩⟩,⟨⟨(R u7 Z339 7),Z3830,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1012 84),Z5340,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 Z2672 56),Z6610,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u76 Z523 76),Z4391,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1210,(R Z5453 u127 127),Z1210,Z1210⟩,⟨(R u71 Z2007 71),Z6012,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z684,Z4942,Z684,Z684⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5576 u50 50) u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u99 Z2226 99),Z6216,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3359,Z7463,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3641,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5248 u22 22),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1655,(R Z5725 u38 38),Z1655,Z1655⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6456 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨Z1051,Z5361,Z1051,Z1051⟩,⟨(R u99 Z1847 99),Z5830,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2833 56),Z6704,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u76 Z583 76),Z4461,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1271 121),(R Z5488 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u38 38),Z6058,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6993 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4968 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5604 u38 38) u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2282 108),Z6282,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3424,(R Z7592 u28 28),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7622,(R u1 Z6 1)⟩,⟨(R u7 Z722 7),Z4977,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,(R (R Z5613 u53 53) u117 117),Z1490,Z1490⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6294,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩⟩,⟨⟨(R Z268 u22 22),Z3663,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z897,(R (R (R Z5262 u22 22) u38 38) u50 50),Z897,Z897⟩,⟨(R u1 Z1666 1),(R (R Z5731 u38 38) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2487 108),Z6476,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1073 u117 117),(R Z5371 u38 38),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5838 u50 50),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6721 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4519 u38 38),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u121 Z1280 121),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6070,Z2071,Z2071⟩,⟨(R u108 Z3117 108),(R Z7058 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7754 u28 28),(R u65 Z31 65)⟩,⟨Z773,(R (R Z5011 u38 38) u127 127),Z773,Z773⟩,⟨Z1554,(R Z5638 u50 50),Z1554,Z1554⟩,⟨Z2344,Z6338,Z2344,Z2344⟩⟩,⟨⟨(R u7 Z303 7),Z3719,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z940 u20 20),(R Z5290 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5762 u50 50),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u121 Z2542 121),Z6524,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4224 u22 22),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1129,(R Z5402 u127 127),Z1129,Z1129⟩,⟨Z1902,(R (R (R Z5871 u53 53) u117 117) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z6780,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,(R (R Z4635 u53 53) u117 117),Z625,Z625⟩,⟨Z1353,(R Z5520 u127 127),Z1353,Z1353⟩,⟨(R u121 Z2119 121),Z6126,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7172,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z797 76),(R Z5036 u50 50),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1584,Z5670,Z1584,Z1584⟩,⟨Z2403,Z6382,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z325 71),Z3762,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1001 84),(R (R Z5323 u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1761,(R Z5788 u127 127),Z1761,Z1761⟩,⟨(R u99 Z2645 99),(R Z6566 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z484,(R Z4292 u50 50),Z484,Z484⟩,⟨(R u71 Z1169 71),Z5429,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1973 u118 118),Z5984,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2961 121),(R Z6845 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R (R (R Z4719 u53 53) u117 117) u127 127),Z653,Z653⟩,⟨Z1389,(R Z5553 u50 50),Z1389,Z1389⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨Z3326,(R Z7333 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3610,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u65 Z843 65),(R Z5213 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1635,(R Z5701 u127 127),Z1635,Z1635⟩,⟨Z2440,Z6430,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1017 84),Z5347,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,(R (R (R Z5813 u53 53) u117 117) u127 127),Z1830,Z1830⟩,⟨(R u84 Z2696 84),Z6664,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4408 u53 53) u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u84 Z1225 84),(R (R Z5469 u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),Z6028,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z6893,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z695,Z4950,Z695,Z695⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5587 u38 38),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 Z2271 108),Z6236,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3378,(R Z7523 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3449,(R Z7692 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),Z4984,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1498,(R Z5619 u50 50),Z1498,Z1498⟩,⟨(R (R Z2316 u46 46) u61 61),Z6304,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨(R u84 Z903 84),(R (R Z5271 u22 22) u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R (R Z5738 u38 38) u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6488,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z424 65),(R Z4079 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1104,(R (R Z5378 u53 53) u117 117),Z1104,Z1104⟩,⟨(R u108 Z1859 108),(R (R Z5843 u53 53) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6746,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z4531 u38 38) u50 50),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5502 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6090,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7118 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7761 u28 28),Z35⟩,⟨(R Z780 u12 12),(R (R Z5017 u53 53) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1562,(R (R Z5643 u53 53) u117 117),Z1562,Z1562⟩,⟨(R u126 Z2377 126),Z6348,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3737,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z945 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1744,(R Z5767 u127 127),Z1744,Z1744⟩,⟨Z2590,Z6532,Z2590,Z2590⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1139 7),(R (R Z5407 u50 50) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1921 u117 117),Z5960,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6788,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z631,(R Z4649 u50 50),Z631,Z631⟩,⟨(R Z1364 u28 28),(R Z5532 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z7201,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z801 76),(R Z5045 u50 50),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1600,(R (R Z5676 u53 53) u117 117),Z1600,Z1600⟩,⟨Z2409,Z6394,Z2409,Z2409⟩⟩,⟨⟨(R u71 Z332 71),Z3784,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1005 84),(R Z5329 u38 38),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 Z1797 99),Z5794,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2655 99),Z6580,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z493,Z4339,Z493,Z493⟩,⟨(R u71 Z1175 71),Z5435,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,(R Z5992 u28 28),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6862,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4932 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1393,(R Z5565 u127 127),Z1393,Z1393⟩,⟨(R u108 Z2216 108),(R Z6194 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3339,(R Z7413 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3616,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z851 65),(R Z5222 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1640,(R (R Z5711 u38 38) u50 50),Z1640,Z1640⟩,⟨(R Z2451 u127 127),Z6442,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1021 84),(R Z5352 u38 38),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5821,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u84 Z2708 84),Z6672,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4431,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u57 Z1242 57),(R (R Z5477 u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),Z6040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6899,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z701,Z4956,Z701,Z701⟩,⟨(R u84 Z1438 84),Z5593,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6252,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3385,Z7545,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R Z7736 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R Z4991 u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1536 126),Z5627,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2321 u61 61),(R Z6312 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z291,Z3696,Z291,Z291⟩,⟨Z907,(R (R Z5276 u22 22) u127 127),Z907,Z907⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2500,Z6498,Z2500,Z2500⟩⟩,⟨⟨(R u65 Z431 65),(R Z4099 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R (R Z5386 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u108 Z1864 108),(R Z5852 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2885 56),Z6764,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z605,(R (R Z4573 u53 53) u117 117),Z605,Z605⟩,⟨Z1322,Z5509,Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z7132 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7790,(R u1 Z39 1)⟩,⟨(R u76 Z785 76),Z5022,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1571,(R Z5653 u38 38),Z1571,Z1571⟩,⟨(R u126 Z2386 126),Z6358,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3752,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z952 84),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1752,(R Z5774 u50 50),Z1752,Z1752⟩,⟨Z2610,(R Z6546 u28 28),Z2610,Z2610⟩⟩,⟨⟨Z476,(R Z4271 u38 38),Z476,Z476⟩,⟨(R u7 Z1146 7),(R Z5417 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1955,Z5968,Z1955,Z1955⟩,⟨(R u121 Z2952 121),Z6798,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z641,(R (R (R Z4677 u50 50) u53 53) u117 117),Z641,Z641⟩,⟨Z1373,(R Z5540 u38 38),Z1373,Z1373⟩,⟨Z2145,Z6164,Z2145,Z2145⟩,⟨Z3318,(R Z7254 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3579,Z87,Z87⟩,⟨Z811,(R (R (R Z5053 u53 53) u117 117) u127 127),Z811,Z811⟩,⟨(R Z1604 u127 127),(R Z5686 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2415,Z6406,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1009 84),(R (R Z5336 u53 53) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1805 99),Z5800,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2661,Z6596,Z2661,Z2661⟩⟩,⟨⟨(R Z518 u12 12),(R Z4379 u38 38),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u56 Z1202 56),Z5441,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1992 7),Z6006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨Z680,Z4938,Z680,Z680⟩,⟨(R u84 Z1425 84),(R Z5572 u50 50),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2222 108),Z6202,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3353,(R Z7445 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3632,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,(R Z5239 u22 22),Z859,Z859⟩,⟨Z1652,(R Z5717 u38 38),Z1652,Z1652⟩,⟨Z2463,Z6450,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5357 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1844 u44 44),(R Z5826 u50 50),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2830 56),Z6686,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u76 Z580 76),Z4444,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1265 121),Z5483,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u56 Z2047 56),Z6050,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3069 u127 127),(R Z6961 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z705,Z4964,Z705,Z705⟩,⟨Z1461,(R Z5598 u38 38),Z1461,Z1461⟩,⟨(R u108 Z2279 108),Z6262,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R Z5001 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1544 126),(R Z5632 u50 50),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,Z6320,Z2334,Z2334⟩⟩,⟨⟨Z295,Z3712,Z295,Z295⟩,⟨Z915,(R Z5285 u22 22),Z915,Z915⟩,⟨Z1712,Z5753,Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z6512,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z450,(R Z4199 u22 22),Z450,Z450⟩,⟨(R Z1125 u118 118),Z5395,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6769 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z618,Z4595,Z618,Z618⟩,⟨Z1338,Z5514,Z1338,Z1338⟩,⟨(R u57 Z2099 57),Z6116,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),Z7147,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z7848,(R u1 Z43 1)⟩,⟨(R u76 Z791 76),(R Z5030 u50 50),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1579,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z6366,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3757,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),Z5317,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,(R (R Z5779 u53 53) u117 117),Z1757,Z1757⟩,⟨Z2620,(R Z6558 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u76 Z480 76),Z4283,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1161 71),Z5423,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z649,(R (R Z4695 u53 53) u117 117),Z649,Z649⟩,⟨Z1379,(R (R Z5547 u53 53) u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6176,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3322,Z7306,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R u1 Z823 1),(R (R Z5202 u22 22) u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5693 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2427,Z6414,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1013 84),(R Z5341 u38 38),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5806 u50 50) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2674,Z6618,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z525 76),Z4392,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1213 84),(R Z5456 u38 38),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6018,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z686,Z4944,Z686,Z686⟩,⟨(R u84 Z1429 84),(R (R Z5577 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u99 Z2230 99),Z6224,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3372,Z7482,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3652,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R Z5252 u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1656,(R (R Z5726 u38 38) u50 50),Z1656,Z1656⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6460,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1054,(R Z5362 u127 127),Z1054,Z1054⟩,⟨(R u99 Z1848 99),(R Z5831 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2834 56),Z6708,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4467 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1274 121),Z5489,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z6060,Z2057,Z2057⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6996 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4969,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5606 u38 38),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6284,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39068 ok39068)
