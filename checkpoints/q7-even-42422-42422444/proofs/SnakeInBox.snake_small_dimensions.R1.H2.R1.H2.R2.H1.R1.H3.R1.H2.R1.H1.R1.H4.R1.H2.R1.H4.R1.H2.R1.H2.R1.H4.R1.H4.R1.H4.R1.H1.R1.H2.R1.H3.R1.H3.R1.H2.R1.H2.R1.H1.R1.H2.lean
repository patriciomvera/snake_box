import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22466 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896026202248525037592) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 9150620987438333214772) (lf 127004935774371) (lf 127004935774371)) (node (lf 16174932173) (lf 7453277323980437848090) (lf 16174932173) (lf 16174932173)) (lf 3318163)) (node (node (lf 918828892453732493) (lf 9371756723147742019612) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 8634103159368411021388) (lf 1433647) (lf 1433647)) (node (lf 136904298930329) (lf 8191246172719034187814) (lf 136904298930329) (lf 136904298930329)) (lf 3277119)) (node (node (lf 963853893275631750) (lf 8412697174696010661928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691421737) (lf 7969714090555602108424) (lf 3691421737) (lf 3691421737)) (lf 6913024035) (lf 3408255)) (node (node (lf 6375612447) (lf 8855464070661142249516) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 972865486348091412) (lf 55531042086981) (lf 55531042086981)) (lf 132507192090799) (lf 1144037459715145824))) (node (node (node (lf 2483101701) (lf 8043735262827291246616) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 8855355989767643299894) (lf 3288670245) (lf 3288670245)) (node (lf 6107586627) (lf 7969732118148251156512) (lf 6107586627) (lf 6107586627)) (lf 3178773)) (node (node (lf 113261375783046) (lf 8264916056523206393896) (lf 113261375783046) (lf 113261375783046)) (node (lf 16040452267) (lf 8855446078252865290324) (lf 16040452267) (lf 16040452267)) (node (lf 14832853197) (lf 909820590197129258) (lf 14832853197) (lf 14832853197)) (lf 3391829)) (node (node (lf 48929945329673) (lf 8855491090059883266088) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 792708308187611144) (lf 1531963) (lf 1531963)) (lf 16040911047) (lf 810733703893778460)) (node (node (lf 6509830161) (lf 8855256909476329340980) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 972888576092618772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17248952559) (lf 8264843990133075312664))) (node (node (node (lf 319495) (lf 8412724187497681911832) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 9371927874227233570870) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12617996333166656897094) (lf 7969885240535582031904) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3375389)) (node (node (lf 1319057) (lf 9371756729744811786280) (lf 1319057) (lf 1319057)) (node (lf 132503030849709) (lf 9150666044325327929434) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 7453376422963449479230) (lf 69825364451415) (lf 69825364451415)) (lf 3375457)) (node (node (lf 32437539397651) (lf 8633895976193365557292) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685058221) (lf 7453160222693544607756) (lf 12685058221) (lf 12685058221)) (lf 1925227) (lf 963869285364187188)) (node (node (lf 11208532131) (lf 9371864822732938641460) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 7305658333195195957270) (lf 129207314800843) (lf 129207314800843)) (lf 1761463) (lf 8855193843688383250456))) (node (node (node (lf 106507) (lf 8264898035527627112476) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 9371909862027747311674) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 8781559996377811468324) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 46731190509573) (lf 9150422822457658785832) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187605) (lf 9150666053121420951658) (lf 3557187605) (lf 3557187605)) (node (lf 53332690018337) (lf 999907975907491910) (lf 53332690018337) (lf 53332690018337)) (lf 3391859)) (node (node (lf 18143888236557) (lf 9150503889449974857772) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796011694) (lf 8781505939988143390732) (lf 139650796011694) (lf 139650796011694)) (lf 827437) (lf 1117004866834595916)) (node (node (lf 125905692565637) (lf 8412697181293080428596) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 8781541974282720559126) (lf 7449731147) (lf 7449731147)) (lf 141304358756543) (lf 6715425574329711493144)))) (node (node (node (node (lf 1204357) (lf 8486322012608304431128) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 9150666023434607001652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974477) (lf 7969849208440028119066) (lf 1974477) (lf 1974477)) (lf 3211529)) (node (node (lf 385041) (lf 7822257242551085383708) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 9150621000632472748108) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 8781559997477323096102) (lf 52232909840411) (lf 52232909840411)) (lf 3522881)) (node (node (lf 1253401) (lf 8412724196293774934056) (lf 1253401) (lf 1253401)) (node (lf 450585) (lf 738665112659066888) (lf 450585) (lf 450585)) (lf 6778560549) (lf 136348502523915)) (node (node (lf 4228112407) (lf 9150638997438796218412) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 972868784883023892) (lf 117111747289283) (lf 117111747289283)) (lf 131407411994799) (lf 1117019160485757030))) (node (node (node (lf 4630618117) (lf 8855392002071987912728) (lf 4630618117) (lf 4630618117)) (node (lf 7046832169) (lf 8265096208204882935862) (lf 7046832169) (lf 7046832169)) (node (lf 1531272257522516036) (lf 7453250305681208459296) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293461)) (node (node (lf 3288473613) (lf 9371720700947792756776) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9150666041026793046100) (lf 1450033) (lf 1450033)) (node (lf 15101304989) (lf 7969849220534656024624) (lf 15101304989) (lf 15101304989)) (lf 3359063)) (node (node (lf 5972893705) (lf 9372062974519473537064) (lf 5972893705) (lf 5972893705)) (node (lf 1414164371814629402) (lf 855758702970912776) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 62129454243941) (lf 819747500218302504)) (node (node (lf 123705863938193) (lf 8043618184630142189620) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277897) (lf 999917870841004052) (lf 13356277897) (lf 13356277897)) (lf 140753663541424) (lf 8855139800492854706200))) (node (node (node (lf 1368199) (lf 9371954879332323426328) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 8634103147273783115830) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311441649815) (lf 8781559994178788212768) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 1812111379) (lf 7896026211044618059816) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 9150666047623862812768) (lf 132503030833297) (lf 132503030833297)) (node (lf 105785658228184424395685918) (lf 8781541996272953114686) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 8412553061706957799468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 7969687071156861091852) (lf 4228341815) (lf 4228341815)) (lf 15973834954) (lf 1053941275965161483)) (node (node (lf 88255274378863047984037892) (lf 8412670159695316156468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212802) (lf 7453250300183650320406) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 206716307046488) (lf 6715389545532692463640))) (node (node (node (lf 1155085) (lf 9150341751067296202780) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 9150611983537613340730) (lf 3020251149) (lf 3020251149)) (node (lf 123709622509781) (lf 7453277330577507614758) (lf 123709622509781) (lf 123709622509781)) (lf 3260715)) (node (node (lf 83418980732527781374738436) (lf 8486421100596199784488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1540277) (lf 675614712372822024) (lf 1540277) (lf 1540277)) (node (lf 1585320401457315872) (lf 8781623067663315697738) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539315)) (node (node (lf 1279039888305635340) (lf 8412670155297269645356) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 401441) (lf 8191264172823892541452) (lf 401441) (lf 401441)) (lf 69826572574827) (lf 1117009264881107028)) (node (node (lf 8412490009117514285188) (lf 9371927873127721943092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695947) (lf 8191327228716233981974) (lf 1695947) (lf 1695947)) (lf 17249067249) (lf 7896017195049270280216)))) (node (node (node (node (lf 1335431) (lf 9371765728147973521432) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 8412553067204515938358) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843345) (lf 7969885237237047148570) (lf 1843345) (lf 1843345)) (lf 3195149)) (node (node (lf 647199) (lf 8855464061865049227292) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 9372062994310682837068) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 1071947978162110502) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 18143619768329) (lf 8486529186987256873000) (lf 18143619768329) (lf 18143619768329)) (node (lf 434201) (lf 7969741112153366380552) (lf 434201) (lf 434201)) (lf 15369535652) (lf 810731504870522904)) (node (node (lf 18144022470681) (lf 7527091336166825705524) (lf 18144022470681) (lf 18144022470681)) (node (lf 15369674949) (lf 972874282441244692) (lf 15369674949) (lf 15369674949)) (lf 9372026984762366017710) (lf 1117024658043895920))) (node (node (node (lf 9463472261) (lf 8265105198911463276568) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 8412679167994082541622) (lf 97318121808009) (lf 97318121808009)) (node (lf 14497259716) (lf 8191147090228696973344) (lf 14497259716) (lf 14497259716)) (lf 3277079)) (node (node (lf 9731940489) (lf 7822230227550390878248) (lf 9731940489) (lf 9731940489)) (node (lf 3288702993) (lf 9150593984532266614870) (lf 3288702993) (lf 3288702993)) (node (lf 8265136760400524181660) (lf 7453376415266868084784) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391835)) (node (node (lf 87971199107208) (lf 8412526040109193527340) (lf 87971199107208) (lf 87971199107208)) (node (lf 104466222637226) (lf 8191264170624869285896) (lf 104466222637226) (lf 104466222637226)) (lf 62129454243881) (lf 1144006673389568040)) (node (node (lf 123156108116112) (lf 9150422829054728552500) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564237449) (lf 7969687076654419230742) (lf 14564237449) (lf 14564237449)) (lf 2040039) (lf 6641584554839210524696))) (node (node (node (lf 9739988966106397196292) (lf 9371972893730832941080) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 9150620988537844842550) (lf 129205167038635) (lf 129205167038635)) (node (lf 999917878962077846) (lf 7453232293481722200100) (lf 999917878962077846) (lf 999917878962077846)) (lf 3195173)) (node (node (lf 10335994003) (lf 8486322021404397453352) (lf 10335994003) (lf 10335994003)) (node (lf 1080961229026328720) (lf 8855491123045232099428) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202833862871) (lf 8781560010671462629438) (lf 140202833862871) (lf 140202833862871)) (lf 3342697)) (node (node (lf 120407060603027) (lf 7822338316140471222316) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 7453223273088327909388) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 925803) (lf 1144013270459334708)) (node (node (lf 125905692565667) (lf 9371900851529957670964) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 7305766419586253045782) (lf 13758980237) (lf 13758980237)) (lf 1810621) (lf 7895981166252251250712))) (node (node (node (lf 81000834017446539126980612) (lf 6715425576528734748700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 9150666026733141884986) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709622509721) (lf 7305766428382346068006) (lf 123709622509721) (lf 123709622509721)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 8265096200508301541416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309031) (lf 972852292208459784) (lf 4228309031) (lf 4228309031)) (lf 15101321377) (lf 3424633)) (node (node (lf 846764701413228684) (lf 8412697176895033917484) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033730115) (lf 855766396733407252) (lf 5033730115) (lf 5033730115)) (lf 69826438324327) (lf 1035945571099918422)) (node (node (lf 56628540153895) (lf 9150593965840568942644) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 7453205266386399789082) (lf 13893198023) (lf 13893198023)) (lf 17248952545) (lf 8486313005409049673752)))) (node (node (node (node (lf 873787397950718084) (lf 9371783742546483036184) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 9150422830154240180278) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 8781559990880253329434) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 1695889) (lf 6641602578033813061672) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 8855401042256591503444) (lf 12819243183) (lf 12819243183)) (node (lf 120960977551514) (lf 7453367404769078444074) (lf 120960977551514) (lf 120960977551514)) (lf 3293511)) (node (node (lf 5972893719) (lf 8634112146776456478760) (lf 5972893719) (lf 5972893719)) (node (lf 991273) (lf 7453250292487068925960) (lf 991273) (lf 991273)) (lf 61029942616103) (lf 1008889888475185176)) (node (node (lf 53328528777241) (lf 8264961099116549947444) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 1071961172301299732) (lf 125907840311429) (lf 125907840311429)) (lf 7584211049) (lf 6641530511643681980440))) (node (node (node (lf 13221798021) (lf 9371909843336049639448) (lf 13221798021) (lf 13221798021)) (node (lf 96768365985928) (lf 8412697182392592056374) (lf 96768365985928) (lf 96768365985928)) (node (lf 52232775721031) (lf 855771897110446112) (lf 52232775721031) (lf 52232775721031)) (lf 3195163)) (node (node (lf 10805715081) (lf 8486313014205142695976) (lf 10805715081) (lf 10805715081)) (node (lf 62125695639569) (lf 9150621006130030886998) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825498701915) (lf 8781560002974881234992) (lf 69825498701915) (lf 69825498701915)) (lf 3244383)) (node (node (lf 972865490711134344) (lf 9150395803058917769260) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466155389082) (lf 1071931485487693832) (lf 104466155389082) (lf 104466155389082)) (lf 66527500738601) (lf 1116987274648551468)) (node (node (lf 2885984291) (lf 8412634130898297126964) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 7969714098252183502870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2089175) (lf 7895963151853741735960))) (node (node (node (lf 10268844169) (lf 9150666008041444212760) (lf 10268844169) (lf 10268844169)) (node (lf 1053944578930204834) (lf 9371999931821271629878) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48934106603545) (lf 7453340379872779288612) (lf 48934106603545) (lf 48934106603545)) (lf 3211559)) (node (node (lf 46732801122323) (lf 9371765736944066543656) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 9372063007504822370404) (lf 3557187619) (lf 3557187619)) (node (lf 1144037465621479638) (lf 7969903275824812474438) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3309935)) (node (node (lf 119857237680274) (lf 8412634126500250615852) (lf 119857237680274) (lf 119857237680274)) (node (lf 140200551833775) (lf 7969786150348663422988) (lf 140200551833775) (lf 140200551833775)) (lf 925797) (lf 1026920779659116598)) (node (node (lf 99517145063557) (lf 8486466143189543338036) (lf 99517145063557) (lf 99517145063557)) (node (lf 990904631520952460) (lf 855766399552307222) (lf 990904631520952460) (lf 990904631520952460)) (lf 210015244632126) (lf 8486276976612030644248))) (node (node (node (lf 112711552966797) (lf 8412526031313100505116) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 8634058123372137234508) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368537) (lf 8781505954281794551846) (lf 14564368537) (lf 14564368537)) (lf 3359035)) (node (node (lf 100615582834835) (lf 8412679160297501147176) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292311) (lf 7969669054559328321544) (lf 12819292311) (lf 12819292311)) (lf 17248821409) (lf 3219847)) (node (node (lf 990895282651873420) (lf 8855446056262632734764) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624729795) (lf 909811792090447892) (lf 13624729795) (lf 13624729795)) (lf 110621361574202983892762670) (lf 1144034161180262490)) (node (node (lf 88859811120682653817520134) (lf 9150611980239078457396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 7453232287984164061210) (lf 16040714439) (lf 16040714439)) (lf 3227907) (lf 9371756720948718764056))))) (node (node (node (node (node (lf 286725) (lf 8043600154838469885976) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 8855491096656953032756) (lf 100617059377319) (lf 100617059377319)) (node (lf 1843407) (lf 7969786158045244817434) (lf 1843407) (lf 1843407)) (lf 3514795)) (node (node (lf 918828892453707908) (lf 6863008536317934354460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 8855464088253328293964) (lf 3288719403) (lf 3288719403)) (node (lf 16711884953) (lf 7969903258232626429990) (lf 16711884953) (lf 16711884953)) (lf 3309887)) (node (node (lf 7896026202252887867526) (lf 8855419032465845207080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421721) (lf 8191075019440519381000) (lf 3691421721) (lf 3691421721)) (lf 1876069) (lf 3441023)) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 909817289648668692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140203907735759) (lf 1117018059967332359))) (node (node (node (lf 4630585349) (lf 8265096191712208519192) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 9150503894947532996662) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 7453232291282698944544) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 1187857) (lf 8412490009113151242280) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 9150593983432754987092) (lf 12819226791) (lf 12819226791)) (node (lf 14832853149) (lf 8781559999676346351658) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 5972893717) (lf 9150638995239772962856) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 8781442887394336833544) (lf 34638576050203) (lf 34638576050203)) (lf 16040911015) (lf 819740903148535836)) (node (node (lf 87046200935750735069642768) (lf 9150404814656219037748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736550504384708614) (lf 999910174259494932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419363505) (lf 8412417942723020161048))) (node (node (node (lf 581639) (lf 8486511163792654336024) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8412724203990356328502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12617996333166656897046) (lf 7969903254934091546656) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3391773)) (node (node (lf 1450129) (lf 6863008542915004121128) (lf 1450129) (lf 1450129)) (node (lf 132503030849705) (lf 8486529217773582450784) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825364451407) (lf 7969885257028256448574) (lf 69825364451407) (lf 69825364451407)) (lf 3408225)) (node (node (lf 50031738724379) (lf 8855256905078282829868) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 7969669056758351577100) (lf 12685058205) (lf 12685058205)) (lf 7449960491) (lf 1008905281637974068)) (node (node (lf 11476967587) (lf 7896161325630509187124) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 7453232285785140805654) (lf 129207314768067) (lf 129207314768067)) (lf 1144050660230742198) (lf 9150341748868272947224))) (node (node (node (lf 221195) (lf 8412471988117571960860) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 8634085135074296856634) (lf 3288703019) (lf 3288703019)) (node (lf 53332287332377) (lf 8191327236412815376420) (lf 53332287332377) (lf 53332287332377)) (lf 3162411)) (node (node (lf 46732801187861) (lf 9371783751342576058408) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 9372063010803357253738) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818520) (lf 8781650087062056714310) (lf 193520556818520) (lf 193520556818520)) (lf 3424627)) (node (node (lf 15944730714125) (lf 9371864818334892130348) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 7453367388276404027404) (lf 516145) (lf 516145)) (lf 630829) (lf 963886877550231636)) (node (node (lf 125906229436549) (lf 8634058110177997701172) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 7969903249436533407766) (lf 6375989319) (lf 6375989319)) (lf 17114718431) (lf 6862999526919656341528)))) (node (node (node (node (lf 1335429) (lf 8633895965198249279512) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 9372062981116543303732) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16175079629) (lf 8191210137324945391642) (lf 16175079629) (lf 16175079629)) (lf 3227913)) (node (node (lf 647185) (lf 9150503880653881835548) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 8855491109851092566092) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275530) (lf 8191327237512327004198) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3547567)) (node (node (lf 18143619768341) (lf 8486511172588747358248) (lf 18143619768341) (lf 18143619768341)) (node (lf 991287) (lf 6272640657369000624136) (lf 991287) (lf 991287)) (lf 13134550210374361710628) (lf 702645113813434392)) (node (node (lf 6375596055) (lf 9150666019036560490540) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 909820588183601172) (lf 125907840311491) (lf 125907840311491)) (lf 140203773485263) (lf 1144040758250029158))) (node (node (node (lf 2483200005) (lf 9150539907251877609496) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 8412670160794827784246) (lf 7046766601) (lf 7046766601)) (node (lf 1531272257522515988) (lf 7969759139746015428640) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162391)) (node (node (lf 2214731785) (lf 6715425583125804515368) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 8412724221582542372950) (lf 3288703017) (lf 3288703017)) (node (lf 14832804045) (lf 8191210149419573297200) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 88520954929289) (lf 6715425585324827770924) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814563866) (lf 8781505937789120135176) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 66527500755045) (lf 963862688294420520)) (node (node (lf 88521156264080) (lf 8264979113515059462196) (lf 88521156264080) (lf 88521156264080)) (node (lf 1630345) (lf 1071975465952673812) (lf 1630345) (lf 1630345)) (lf 679987) (lf 9150287705672744402968))) (node (node (node (lf 1630343) (lf 8486529178191163850776) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 8855464076158700388406) (lf 129204361732267) (lf 129204361732267)) (node (lf 122609976533143) (lf 972865487422292000) (lf 122609976533143) (lf 122609976533143)) (lf 3211553)) (node (node (lf 1812127763) (lf 8043600163634562908200) (lf 1812127763) (lf 1812127763)) (node (lf 132503030800529) (lf 8855473108646722584676) (lf 132503030800529) (lf 132503030800529)) (node (lf 123710025195735) (lf 7969903271426765963326) (lf 123710025195735) (lf 123710025195735)) (lf 3539297)) (node (node (lf 85232590957989897477251082) (lf 8855274919476792344620) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341883) (lf 7010483400919983849484) (lf 8523341883) (lf 8523341883)) (lf 15973834922) (lf 1080962875676033076)) (node (node (lf 88255274414891845003001860) (lf 8634031088580233429044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 7969759134248457289750) (lf 1679437) (lf 1679437)) (lf 17181909208) (lf 6862963498122637312024))) (node (node (node (lf 42334217805837) (lf 8412490002516081475612) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 9371972912422530613306) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564384981) (lf 7969786164642314584102) (lf 14564384981) (lf 14564384981)) (lf 3309867)) (node (node (lf 83418980840614172431630340) (lf 8855355982071061905448) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482916) (lf 720650709317615624) (lf 1482916) (lf 1482916)) (node (lf 193520556769312) (lf 8781650096957661364312) (lf 193520556769312) (lf 193520556769312)) (lf 3252619)) (node (node (lf 88521223397517) (lf 8855392013067104190508) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926021586976) (lf 909804097522712588) (lf 175926021586976) (lf 175926021586976)) (lf 69826572574823) (lf 1144030862645379156)) (node (node (lf 8412526037914533249156) (lf 8412724202890844700724) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695943) (lf 972859989864153110) (lf 1695943) (lf 1695943)) (lf 17249067233) (lf 8043591147639215128600)))) (node (node (node (node (lf 1335443) (lf 7822257240352062128152) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 8486340043499488362550) (lf 2751782949) (lf 2751782949)) (node (lf 1974417) (lf 7969903251635556663322) (lf 1974417) (lf 1974417)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 9150611967044938924060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8265105231896812109908) (lf 7449468967) (lf 7449468967)) (node (lf 122060556427466) (lf 7453277332776530870314) (lf 122060556427466) (lf 122060556427466)) (lf 3227973)) (node (node (lf 2214797335) (lf 8855464068462118993960) (lf 2214797335) (lf 2214797335)) (node (lf 991285) (lf 8191102041038283653128) (lf 991285) (lf 991285)) (lf 15369535652) (lf 819738704125280280)) (node (node (lf 2214846493) (lf 7822239241346715402292) (lf 2214846493) (lf 2214846493)) (node (lf 15369543813) (lf 909831583300042772) (lf 15369543813) (lf 15369543813)) (lf 9372026984762097385646) (lf 1144050653854679160))) (node (node (node (lf 11074084997) (lf 8412679151501408124952) (lf 11074084997) (lf 11074084997)) (node (lf 96768366002340) (lf 8486466144289054965814) (lf 96768366002340) (lf 96768366002340)) (node (lf 14765695172) (lf 7453340377673756033056) (lf 14765695172) (lf 14765695172)) (lf 3293463)) (node (node (lf 10805715085) (lf 7896017203845363302440) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 8486529212276024311894) (lf 7583703085) (lf 7583703085)) (node (lf 1826911) (lf 7969903263730184568880) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 972865490711134344) (lf 8486313016404165951532) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466222637210) (lf 909801898499457032) (lf 104466222637210) (lf 104466222637210)) (lf 66527500754985) (lf 810742499986800684)) (node (node (lf 123156108083344) (lf 9371783757939645825076) (lf 123156108083344) (lf 123156108083344)) (node (lf 1777801) (lf 8191048005539336503318) (lf 1777801) (lf 1777801)) (lf 2040023) (lf 6715371531134182948888))) (node (node (node (lf 9740061023700435124228) (lf 8855473066865280729112) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361715875) (lf 9371981917422762115126) (lf 129204361715875) (lf 129204361715875)) (node (lf 1777753) (lf 747687705076613156) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 15944596496403) (lf 8633895973994342301736) (lf 15944596496403) (lf 15944596496403)) (node (lf 1080961229026295952) (lf 9150639028225121796196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 140202833862863) (lf 8191327250706466537534) (lf 140202833862863) (lf 140202833862863)) (lf 3162479)) (node (node (lf 120409073885339) (lf 7896125292435443646508) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 7453232280287582666764) (lf 105015911309487) (lf 105015911309487)) (lf 876645) (lf 954863185621057590)) (node (node (lf 125906229436579) (lf 8043744285419708792884) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931085) (lf 7453340372176197894166) (lf 13758931085) (lf 13758931085)) (lf 17181671612) (lf 8043555118842196099096))) (node (node (node (lf 81000834017453136398098442) (lf 6862999529118679597084) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 9372062984415078187066) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711885015) (lf 7453340380972290916390) (lf 16711885015) (lf 16711885015)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 8855392010868080934952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309015) (lf 5903633718300100444168) (lf 4228309015) (lf 4228309015)) (lf 15101304993) (lf 3449251)) (node (node (lf 990879889489084556) (lf 8634058105779951190060) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 909809593067159572) (lf 5033746499) (lf 5033746499)) (lf 110621361578709332567834670) (lf 1053959969609433174)) (node (node (lf 56628540137507) (lf 8486529193584326639668) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 7969714100451206758426) (lf 14966972619) (lf 14966972619)) (lf 1157564758855909600) (lf 8633886957998994522136)))) (node (node (node (node (lf 1089541) (lf 8412634115505134338072) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 8043699250522946633782) (lf 2751782921) (lf 2751782921)) (node (lf 5704933443) (lf 8191327230915257237530) (lf 5704933443) (lf 5704933443)) (lf 3244303)) (node (node (lf 1433735) (lf 6715389554328785485864) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 9150548947436481200212) (lf 16040468655) (lf 16040468655)) (node (lf 122060489179290) (lf 7453376411968333201450) (lf 122060489179290) (lf 122060489179290)) (lf 3342663)) (node (node (lf 18143619751945) (lf 8855473075661373751336) (lf 18143619751945) (lf 18143619751945)) (node (lf 991257) (lf 765686710423339016) (lf 991257) (lf 991257)) (lf 57731273252903) (lf 1026904286984699928)) (node (node (lf 6509830173) (lf 8412535051706494795828) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172895966150788) (lf 972885277557686292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584210993) (lf 6715317487938654404632))) (node (node (node (lf 1105927) (lf 8265123213309972791320) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8634058111277509328950) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 7453367399271520305184) (lf 52232775720983) (lf 52232775720983)) (lf 3244315)) (node (node (lf 11879456905) (lf 8633886966795087544360) (lf 11879456905) (lf 11879456905)) (node (lf 7583703057) (lf 9150666042126304673878) (lf 7583703057) (lf 7583703057)) (node (lf 69825498701911) (lf 8191327243009885143088) (lf 69825498701911) (lf 69825498701911)) (lf 3277151)) (node (node (lf 118757994471560) (lf 6863008545114027376684) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107381) (lf 855760899175251980) (lf 12685107381) (lf 12685107381)) (lf 66528037642281) (lf 819754097288069172)) (node (node (lf 2886000675) (lf 8633995059783214399540) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 8191075027137100775446) (lf 129206375243971) (lf 129206375243971)) (lf 2089143) (lf 8264898033328603856920))) (node (node (node (lf 11342585993) (lf 9372062965723380514840) (lf 11342585993) (lf 11342585993)) (node (lf 1053944579064422562) (lf 9150666024534118629430) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526963769431) (lf 7969903257133114802212) (lf 66526963769431) (lf 66526963769431)) (lf 3227943)) (node (node (lf 29139004497941) (lf 8412553059507934543912) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 9150639029324633423974) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465621479630) (lf 8191327255104513048646) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342703)) (node (node (lf 119859250954395) (lf 8486421102795223040044) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015844192430) (lf 7453340366678639755276) (lf 105015844192430) (lf 105015844192430)) (lf 925773) (lf 1035927978913873974)) (node (node (lf 125906229469349) (lf 8634040095779488186420) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 7453367393773962166294) (lf 1695823) (lf 1695823)) (lf 210015244501054) (lf 8633850929201975492632))) (node (node (node (lf 774704907479523460) (lf 8633886960198017777692) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846773498580123788) (lf 9150566957436944203852) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 136903762026649) (lf 7453367402570055188518) (lf 136903762026649) (lf 136903762026649)) (lf 3391803)) (node (node (lf 118207768879251) (lf 8486466136592473571368) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282290327) (lf 8191029983444245594120) (lf 12282290327) (lf 12282290327)) (lf 9445746397716005191840) (lf 3416479)) (node (node (lf 990895282853224588) (lf 9150593961442522431532) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 972862187813158932) (lf 1613893) (lf 1613893)) (lf 132507192090855) (lf 1026943869403299936)) (node (node (lf 88859811120685952419553286) (lf 9371972909123995729972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 7969741122048971030554) (lf 16040845519) (lf 16040845519)) (lf 3252619) (lf 6863008534118911098904))))) (node (node (node (node (node (lf 286739) (lf 8264961083723387158552) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 9150639001836842729524) (lf 127005338443943) (lf 127005338443943)) (node (lf 1974479) (lf 7231979445490303877146) (lf 1974479) (lf 1974479)) (lf 3383707)) (node (node (lf 139275) (lf 8412535038512355262492) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 9150611993433217990732) (lf 3288719399) (lf 3288719399)) (node (lf 9150593986187843240088) (lf 8191264187117543702566) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3350935)) (node (node (lf 963870386017198214) (lf 9150566937645734903848) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8120623157) (lf 6125057697579801018376) (lf 8120623157) (lf 8120623157)) (lf 7047258181) (lf 3506559)) (node (node (lf 4228112411) (lf 8855473077860397006892) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 972867685371379732) (lf 14295802051) (lf 14295802051)) (lf 140203907735727) (lf 1117018060974129252))) (node (node (node (lf 1409392645) (lf 8412670144302153367576) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 9371864823832450269238) (lf 7046766629) (lf 7046766629)) (node (lf 46734814781461) (lf 7969741125347505913888) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 1140957193) (lf 8855211866882985787432) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8855464092651374805076) (lf 16040452263) (lf 16040452263)) (node (lf 15101305045) (lf 8191327239711350259754) (lf 15101305045) (lf 15101305045)) (lf 3490133)) (node (node (lf 2214797321) (lf 9150666016837537234984) (lf 2214797321) (lf 2214797321)) (node (lf 32439015923739) (lf 7453340364479616499720) (lf 32439015923739) (lf 32439015923739)) (lf 15503777959) (lf 954848891969896476)) (node (node (lf 88521223381137) (lf 9371765743541136310324) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486466157489704943750) (lf 111057654333460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194289) (lf 8486204919017992585240))) (node (node (node (lf 1122439) (lf 8855446045267516456984) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 9150593966940080570422) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14967054551) (lf 8191264183819008819232) (lf 14967054551) (lf 14967054551)) (lf 3440925)) (node (node (lf 1204243) (lf 7527091329569755938856) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 8855464099248444571744) (lf 97318390276241) (lf 97318390276241)) (node (lf 69825364451359) (lf 8191246185913173721150) (lf 69825364451359) (lf 69825364451359)) (lf 3440993)) (node (node (lf 32437673615379) (lf 9150404810258172526636) (lf 32437673615379) (lf 32437673615379)) (node (lf 12684992669) (lf 7010456379322219577356) (lf 12684992669) (lf 12684992669)) (lf 61030076604459) (lf 1035926879402246196)) (node (node (lf 11476983971) (lf 8043735278220454035508) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 7969741119849947774998) (lf 981897982156300482) (lf 981897982156300482)) (lf 2039929) (lf 9371702677753190219800))) (node (node (node (lf 352267) (lf 8633832917002489233436) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8634103149472806371386) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 7453250308979743342630) (lf 66526426865689) (lf 66526426865689)) (lf 3195179)) (node (node (lf 46732801122309) (lf 8043699242826365239336) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 9372063014101892137072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1585320401457315872) (lf 8191327257303536304202) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473779)) (node (node (lf 18143888187405) (lf 7896161321232462676012) (lf 18143888187405) (lf 18143888187405)) (node (lf 516129) (lf 7453376395475658784780) (lf 516129) (lf 516129)) (lf 1957999) (lf 1008922873824018516)) (node (node (lf 6641602578041397330052) (lf 8855419039062914973748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731143) (lf 909809595080851478) (lf 7449731143) (lf 7449731143)) (lf 140203773386943) (lf 7527082313574408159256)))) (node (node (node (node (lf 1597573) (lf 8855256894083166552088) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 7822257256844736544822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174915729) (lf 855768598575562778) (lf 16174915729) (lf 16174915729)) (lf 3293449)) (node (node (lf 253959) (lf 8043735265026314502172) (lf 253959) (lf 253959)) (node (lf 4228243499) (lf 9150639015030982262860) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224275482) (lf 999890383721447462) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457347)) (node (node (lf 13745439023113) (lf 8855446054063609479208) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623145) (lf 6494001586253917896712) (lf 8120623145) (lf 8120623145)) (lf 1876164) (lf 756688309341978648)) (node (node (lf 6375858207) (lf 9372062976718496792620) (lf 6375858207) (lf 6375858207)) (node (lf 14295867589) (lf 972870983906312212) (lf 14295867589) (lf 14295867589)) (lf 140203773485231) (lf 1117021359509012586))) (node (node (node (lf 4630683653) (lf 9371900836136794882072) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 9150539923744552026166) (lf 97318121824421) (lf 97318121824421)) (node (lf 120960776315076) (lf 7453277327278972731424) (lf 120960776315076) (lf 120960776315076)) (lf 3211543)) (node (node (lf 3288473609) (lf 6862999535715749363752) (lf 3288473609) (lf 3288473609)) (node (lf 26941055115281) (lf 8486511197877514797142) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832803997) (lf 8781505959779352690736) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 119307817394327) (lf 7527082324569524437036) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911211163) (lf 7453376393276635529224) (lf 105015911211163) (lf 105015911211163)) (lf 57731273498665) (lf 1008898684568207400)) (node (node (lf 1008894837687255184) (lf 8412553066105004310580) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1777861) (lf 7010456384819777716246) (lf 1777861) (lf 1777861)) (lf 203416228479026) (lf 9371648634557661675544))) (node (node (node (lf 1122313) (lf 8855464059666025971736) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 9150611981338590085174) (lf 102815948431523) (lf 102815948431523)) (node (lf 14967038103) (lf 8781623044573571514400) (lf 14967038103) (lf 14967038103)) (lf 3277089)) (node (node (lf 5570224147) (lf 8264961092519480180776) (lf 5570224147) (lf 5570224147)) (node (lf 797232803100295312) (lf 9150621013826612281444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 140202833862875) (lf 8191264200311683235902) (lf 140202833862875) (lf 140202833862875)) (lf 3391845)) (node (node (lf 85232590957989897410068490) (lf 9150422824656682041388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341879) (lf 7453205258689818394636) (lf 8523341879) (lf 8523341879)) (lf 130857655943338) (lf 1116991671687872519)) (node (node (lf 99517145063587) (lf 8855392017465150701620) (lf 99517145063587) (lf 99517145063587)) (node (lf 5167996941) (lf 7453277321781414592534) (lf 5167996941) (lf 5167996941)) (lf 2105565) (lf 7527046284777389129752))) (node (node (node (lf 80999653353768227677749252) (lf 8855211860285916020764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 9371981919621785370682) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311441764505) (lf 792724800862027814) (lf 119311441764505) (lf 119311441764505)) (lf 3326251)) (node (node (lf 1237015) (lf 9150503887250951602216) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 855758700151996424) (lf 1499191) (lf 1499191)) (node (lf 123710025179297) (lf 1071978764487688286) (lf 123710025179297) (lf 123710025179297)) (lf 3375481)) (node (node (lf 103914654638221) (lf 9150539918246993887276) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 8781559983183671934988) (lf 1597507) (lf 1597507)) (lf 62129856897103) (lf 981902375571374166)) (node (node (lf 8412526040113556504708) (lf 8634085131775761973300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827023) (lf 8781623039076013375510) (lf 1827023) (lf 1827023)) (lf 17249018097) (lf 8264952076524132401176)))) (node (node (node (node (lf 1597587) (lf 8412553050711841521688) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8633913996089433210934) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080987069697327248) (lf 8191264180520473935898) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3293453)) (node (node (lf 1187975) (lf 9150638988642703196188) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8412679184486756958292) (lf 11879702699) (lf 11879702699)) (node (lf 122060556427418) (lf 7453340383171314171946) (lf 122060556427418) (lf 122060556427418)) (lf 3211591)) (node (node (lf 1677910025) (lf 9150611973642008690728) (lf 1677910025) (lf 1677910025)) (node (lf 8120606761) (lf 747672311913824264) (lf 8120606761) (lf 8120606761)) (lf 1892455) (lf 954846692946640920)) (node (node (lf 6509830175) (lf 7896026217641687826484) (lf 6509830175) (lf 6509830175)) (node (lf 125908377247941) (lf 972881979022753812) (lf 125908377247941) (lf 125908377247941)) (lf 9372022478413690945710) (lf 6198808653873847435288))) (node (node (node (lf 11074117765) (lf 8855401009271242670104) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 9150548930943806783542) (lf 92919873962120) (lf 92919873962120)) (node (lf 120960776315076) (lf 7969849211738563002400) (lf 120960776315076) (lf 120960776315076)) (lf 3326231)) (node (node (lf 11879456909) (lf 8264952085320225423400) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 8855464093750886432854) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034775) (lf 8191264192615101841456) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 118757994471574) (lf 8633886968994110799916) (lf 118757994471574) (lf 118757994471574)) (node (lf 855787295844155546) (lf 8781559980984648679432) (lf 855787295844155546) (lf 855787295844155546)) (lf 66528037642341) (lf 819749699241558060)) (node (node (lf 1335331) (lf 7896125296833490157620) (lf 1335331) (lf 1335331)) (node (lf 118760544960648) (lf 7010483406417541988374) (lf 118760544960648) (lf 118760544960648)) (lf 2039991) (lf 7527028270378879615000))) (node (node (node (lf 9740061028098481635332) (lf 9150620972045170425880) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837765199746654370) (lf 8855491097756464660534) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53332287348821) (lf 7453250307880231714852) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 29139004465171) (lf 8855256902879259574312) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080961228892078224) (lf 9150666049822886068324) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610245099727) (lf 972881980096708670) (lf 122610245099727) (lf 122610245099727)) (lf 3244399)) (node (node (lf 120409073868947) (lf 8043699245025388494892) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 7453250294686092181516) (lf 140200551866551) (lf 140200551866551)) (lf 876621) (lf 963870384875814966)) (node (node (lf 99517413531813) (lf 8265105214304626065460) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 7969849206241004863510) (lf 14832738445) (lf 14832738445)) (lf 2089087) (lf 8264916047727113371672))) (node (node (node (lf 81000834017453136196747268) (lf 7527082315773431414812) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384921) (lf 8191210143922015158310) (lf 14564384921) (lf 14564384921)) (lf 3522869)) (node (node (lf 84023517546404981246148614) (lf 9150539916047970631720) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691307031) (lf 7010438362724686807048) (lf 3691307031) (lf 3691307031)) (lf 15101272225) (lf 3506553)) (node (node (lf 990895282853224602) (lf 8855419034664868462636) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 97322144410151951708749891) (lf 972859988789870612) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 110620845065368920025317422) (lf 1117010364392734806)) (node (node (lf 88858040197222780681601030) (lf 8634103146174271488052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 7453223280784909303834) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 8855247886883911794712)))) (node (node (node (node (lf 872488965) (lf 9150503878454858579992) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 8412634131997808754742) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 8781623041275036631066) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 1695879) (lf 7527046293573482151976) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 8412724220483030745172) (lf 11745452199) (lf 11745452199)) (node (lf 15101305051) (lf 7969903260431649685546) (lf 15101305051) (lf 15101305051)) (lf 3244363)) (node (node (lf 2214797333) (lf 9150620980841263448104) (lf 2214797333) (lf 2214797333)) (node (lf 8120508441) (lf 7453277314084833198088) (lf 8120508441) (lf 8120508441)) (lf 56631493189671) (lf 1116976279532273688)) (node (node (lf 2214797329) (lf 8486322028001467220020) (lf 2214797329) (lf 2214797329)) (node (lf 56630151012419) (lf 909835981346619412) (lf 56630151012419) (lf 56630151012419)) (lf 62129856913457) (lf 6862891440528599253016))) (node (node (node (lf 73735) (lf 8634058094784834912280) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 8855419040162426601526) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106488855) (lf 7969876233336327274528) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 1187977) (lf 8855247895680004816936) (lf 1187977) (lf 1187977)) (node (lf 91882494582086001678942224) (lf 8855464095949909688410) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825498701903) (lf 7453367415764194721854) (lf 69825498701903) (lf 69825498701903)) (lf 3318163)) (node (node (lf 1269787) (lf 7527091331768779194412) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 909804095509004300) (lf 12685107373) (lf 12685107373)) (lf 13282196222757368004648) (lf 918833289090400308)) (node (node (lf 3422871587) (lf 8855355988668131672116) (lf 3422871587) (lf 3422871587)) (node (lf 129207314784459) (lf 7453223278585886048278) (lf 129207314784459) (lf 129207314784459)) (lf 1892567) (lf 8412471985918548705304))) (node (node (node (lf 11342651529) (lf 6346436651858344083484) (lf 11342651529) (lf 11342651529)) (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 53332287348761) (lf 8191264186018032074788) (lf 53332287348761) (lf 53332287348761)) (lf 3260711)) (node (node (lf 46731190542357) (lf 8633913988392851816488) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 9150666050922397696102) (lf 3959840787) (lf 3959840787)) (node (lf 1144037465621446862) (lf 972886378143219782) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3482023)) (node (node (lf 1286173) (lf 8633995055385167888428) (lf 1286173) (lf 1286173)) (node (lf 139650796044470) (lf 7969849200743446724620) (lf 139650796044470) (lf 139650796044470)) (lf 925741) (lf 1116992772206690358)) (node (node (lf 125905424130181) (lf 9150548929844295155764) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302214727) (lf 7453376400973216923670) (lf 5302214727) (lf 5302214727)) (lf 141304358887647) (lf 9150359763266782461976))) (node (node (node (lf 918820095555379332) (lf 8855247889082935050268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 846771849111306380) (lf 9150593979034708475980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711950553) (lf 7453376409769309945894) (lf 16711950553) (lf 16711950553)) (lf 3506491)) (node (node (lf 118209782161559) (lf 8855401018067335692328) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465886920854) (lf 7453178234893030866952) (lf 104465886920854) (lf 104465886920854)) (lf 6913040483) (lf 3359103)) (node (node (lf 2214846491) (lf 8486529189186280128556) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128323) (lf 855771894291628052) (lf 46734412128323) (lf 46734412128323)) (lf 140203907735787) (lf 1035951068658057312)) (node (node (lf 88859811120685952352403462) (lf 8634112153373526245428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695949) (lf 7453250302382673575962) (lf 1695949) (lf 1695949)) (lf 3260675) (lf 7527091320773662916632))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8412535036313332006936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 9371999930721760002100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1843405) (lf 7453340374375221149722) (lf 1843405) (lf 1843405)) (lf 3178761)) (node (node (lf 253969) (lf 9150404801462079504412) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8855473095452583051340) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 909818391173873702) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 963870385950048390) (lf 9371927866530652176424) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 450601) (lf 7453223270889304653832) (lf 450601) (lf 450601)) (lf 57731139018789) (lf 3539327)) (node (node (lf 6375596059) (lf 8855491092258906521644) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 909818389160312852) (lf 15369543875) (lf 15369543875)) (lf 131407411994831) (lf 1117018059967332363))) (node (node (node (lf 2483134469) (lf 8486457120597125791768) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 7896161326730020814902) (lf 3288670217) (lf 3288670217)) (node (lf 48933972254741) (lf 8191102054232423186464) (lf 48933972254741) (lf 48933972254741)) (lf 3277077)) (node (node (lf 2214731789) (lf 9150359772062875484200) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 9150611997831264501844) (lf 16040583343) (lf 16040583343)) (node (lf 15101305037) (lf 7453340386469849055280) (lf 15101305037) (lf 15101305037)) (lf 3539285)) (node (node (lf 5972959257) (lf 9372026945722454507560) (lf 5972959257) (lf 5972959257)) (node (lf 1414164371814629418) (lf 7969849198544423469064) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 130857387475110) (lf 810740300963545128)) (node (node (lf 123705863938201) (lf 7822257255745224917044) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630405) (lf 1071967769371164692) (lf 1630405) (lf 1630405)) (lf 17248952497) (lf 8633778871607937433624))) (node (node (node (lf 1237127) (lf 9150593950447406153752) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 8486529194683838267446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122610110881943) (lf 909815092638990368) (lf 122610110881943) (lf 122610110881943)) (lf 3490077)) (node (node (lf 1543675923) (lf 7822239234749645635624) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 9150612004428334268512) (lf 132503030833321) (lf 132503030833321)) (node (lf 105784551419033653416149022) (lf 891817186803892286) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490145)) (node (node (lf 85231410240267290920763402) (lf 9371765739143089799212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 7453178237092054122508) (lf 1564735) (lf 1564735)) (lf 131407411765419) (lf 1053941277911760948)) (node (node (lf 88253503491431971867082756) (lf 8265096207105371308084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1053955576194228418) (lf 8191102048734865047574) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 8121032793) (lf 6641602569237720039448))) (node (node (node (lf 614411) (lf 8855193845887406506012) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 8855464078357723643962) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769369) (lf 765703203097755686) (lf 66526963769369) (lf 66526963769369)) (lf 3244331)) (node (node (lf 83417800140907063963435012) (lf 8412634124301227360296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12617949348) (lf 7453115184498247565320) (lf 12617949348) (lf 12617949348)) (node (lf 193520556818464) (lf 972888577166475338) (lf 193520556818464) (lf 193520556818464)) (lf 3506547)) (node (node (lf 1279039888305635348) (lf 8265096202707324796972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228259873) (lf 7969903243938975268876) (lf 4228259873) (lf 4228259873)) (lf 62129856929895) (lf 1035944471588290644)) (node (node (lf 8412526040113757855906) (lf 9150566944242804670516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 8781559988681230073878) (lf 7449862223) (lf 7449862223)) (lf 1153061708313116862) (lf 7822230218754297856024)))) (node (node (node (node (lf 1204359) (lf 9150404799263056248856) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 7896044233139708969014) (lf 1384489) (lf 1384489)) (node (lf 1974497) (lf 8781505947684724785178) (lf 1974497) (lf 1974497)) (lf 3178765)) (node (node (lf 385055) (lf 8412724189696705167388) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 9150666036628746534988) (lf 7449468971) (lf 7449468971)) (node (lf 1558295504352788506) (lf 8781650069469870669862) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821)) (node (node (lf 1677910037) (lf 9150593959243499175976) (lf 1677910037) (lf 1677910037)) (node (lf 434217) (lf 7453232278088559411208) (lf 434217) (lf 434217)) (lf 1876132) (lf 774702707851493400)) (node (node (lf 1318945) (lf 6863008549512073887796) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 909823886718533652) (lf 15369609413) (lf 15369609413)) (lf 9372026984762366017742) (lf 1144042957273284714))) (node (node (node (lf 4630814725) (lf 8043744270026546003992) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 8265105215404137693238) (lf 92919941079177) (lf 92919941079177)) (node (lf 14765719765) (lf 7969786161343779700768) (lf 14765719765) (lf 14765719765)) (lf 3227927)) (node (node (lf 3288604689) (lf 7527082322370501181480) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 8855446079352376918102) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832738461) (lf 7453367408067613327408) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 119307817394313) (lf 7896017206044386557996) (lf 119307817394313) (lf 119307817394313)) (node (lf 855787295844155546) (lf 7969903241739952013320) (lf 855787295844155546) (lf 855787295844155546)) (lf 66528037642343) (lf 1116985075625295912)) (node (node (lf 123156108116120) (lf 8633913994989921583156) (lf 123156108116120) (lf 123156108116120)) (node (lf 1613961) (lf 7453178242589612261398) (lf 1613961) (lf 1613961)) (lf 2089209) (lf 6346436649659320827928))) (node (node (node (lf 79790579942186610048679940) (lf 9150611964845915668504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498147) (lf 9371972910223507357750) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430036119) (lf 999887085186564128) (lf 14430036119) (lf 14430036119)) (lf 3178789)) (node (node (lf 10403111059) (lf 8412535045109425029160) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 9371981942711529554020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123710025162959) (lf 909831585313407038) (lf 123710025162959) (lf 123710025162959)) (lf 3309929)) (node (node (lf 102814874558611) (lf 9371783753541599313964) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 7969714092754625363980) (lf 69823216705591) (lf 69823216705591)) (lf 15772237994) (lf 1116991672695062580)) (node (node (lf 125905424130211) (lf 9150539922645040398388) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758980293) (lf 7969786155846221561878) (lf 13758980293) (lf 13758980293)) (lf 2105533) (lf 7822194189957278826520))) (node (node (node (lf 81000833945388945089052676) (lf 9150359765465805717532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 8855491099955487916090) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101272279) (lf 8781442903887011250214) (lf 15101272279) (lf 15101272279)) (lf 3211569)) (node (node (lf 47832447000599) (lf 7896161319033439420456) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405351) (lf 909801896485748744) (lf 3691405351) (lf 3691405351)) (lf 17248821471) (lf 3408249)) (node (node (lf 121506840682637) (lf 9150548925446248644652) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 720658405899026452) (lf 4765294659) (lf 4765294659)) (lf 69826572574799) (lf 1008923973335646294)) (node (node (lf 8412526040113757855876) (lf 8855446060660679245876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1958095) (lf 7010483408616565243930) (lf 1958095) (lf 1958095)) (lf 17249018081) (lf 8412526029114077249560)))) (node (node (node (node (lf 1597603) (lf 8633913979596758794264) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 8855274924974350483510) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 909811794104107034) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 1433745) (lf 9150666010240467468316) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8486466160781729382484) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253801626) (lf 7969849217236121141290) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260743)) (node (node (lf 48929945346057) (lf 9371972902526925963304) (lf 48929945346057) (lf 48929945346057)) (node (lf 335897) (lf 8781397851398063046664) (lf 335897) (lf 335897)) (lf 61029942616135) (lf 963853892201398296)) (node (node (lf 2214830105) (lf 8043600170231632674868) (lf 2214830105) (lf 2214830105)) (node (lf 117111747289221) (lf 104460584468500) (lf 117111747289221) (lf 117111747289221)) (lf 1974385) (lf 6346382606463792283672))) (node (node (node (lf 13221601413) (lf 9150548914451132366872) (lf 13221601413) (lf 13221601413)) (node (lf 96768366002312) (lf 9371909859828724056118) (lf 96768366002312) (lf 96768366002312)) (node (lf 1761367) (lf 8191210140623480274976) (lf 1761367) (lf 1761367)) (lf 3162395)) (node (node (lf 1187981) (lf 8412526037910170271784) (lf 1187981) (lf 1187981)) (node (lf 7583703081) (lf 9150611998930776129622) (lf 7583703081) (lf 7583703081)) (node (lf 53332690034767) (lf 909823888732012592) (lf 53332690034767) (lf 53332690034767)) (lf 3162463)) (node (node (lf 118757524684936) (lf 8855247897879028072492) (lf 118757524684936) (lf 118757524684936)) (node (lf 103366643761306) (lf 8191327221019652587528) (lf 103366643761306) (lf 103366643761306)) (lf 62129454227497) (lf 1008900883591462956)) (node (node (lf 2617548835) (lf 8265060178308352278580) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 7453205264187376533526) (lf 1663051) (lf 1663051)) (lf 2089191) (lf 7822176175558769311768))) (node (node (node (lf 9740061028098951421958) (lf 8855491081263790243864) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053937981860438178) (lf 9150639002936354357302) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 66526426882133) (lf 7453277329477995986980) (lf 66526426882133) (lf 66526426882133)) (lf 3162407)) (node (node (lf 46731190509587) (lf 9150404808059149271080) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959857203) (lf 9372026978707803340900) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926708973774) (lf 1071961172301643838) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3285391)) (node (node (lf 102265051635858) (lf 8265060173910305767468) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200551866543) (lf 7453277316283856453644) (lf 140200551866543) (lf 140200551866543)) (lf 876589) (lf 1008906381149601846)) (node (node (lf 125905692598437) (lf 8412679166894570913844) (lf 125905692598437) (lf 125905692598437)) (node (lf 121509793800333) (lf 8191210135125922136086) (lf 121509793800333) (lf 121509793800333)) (lf 210015244632158) (lf 8412490000317058220056))) (node (node (node (lf 95118293082253) (lf 8043591149838238384156) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 9150548943038434689100) (lf 103915728511117) (lf 103915728511117)) (node (lf 16711885013) (lf 855775195645329446) (lf 16711885013) (lf 16711885013)) (lf 3277113)) (node (node (lf 84023517546408279781031942) (lf 8265105207707556298792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 7453160220494521352200) (lf 34638307581975) (lf 34638307581975)) (lf 141302345441441) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 8412724198492798189612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 855768595756695572) (lf 13624713411) (lf 13624713411)) (lf 110621361578709332567638062) (lf 1144031962157006934)) (node (node (lf 88859811084653856798556166) (lf 8855464075059188760628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 7969732114849716273178) (lf 14966972615) (lf 14966972615)) (lf 3195139) (lf 9150395792063801491480)))) (node (node (node (node (lf 1409359877) (lf 7896161310237346398232) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 8633995060882726027318) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839151123) (lf 7453223284083444187168) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 1695919) (lf 7895981175048344272936) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8486511196778003169364) (lf 12819226795) (lf 12819226795)) (node (lf 14832853205) (lf 8191264189316566958122) (lf 14832853205) (lf 14832853205)) (lf 3375445)) (node (node (lf 1677893641) (lf 9371981909726180720680) (lf 1677893641) (lf 1677893641)) (node (lf 11511308763640348606488) (lf 7969786148149640167432) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 61029808136231) (lf 1143997877296545816)) (node (node (lf 6509830169) (lf 8633895980591412068404) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883331) (lf 972886377069330452) (lf 56630687883331) (lf 56630687883331)) (lf 7584161841) (lf 7822122132363240767512))) (node (node (node (lf 188423) (lf 9371927857734559154200) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 9150566945342316298294) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 7453376406470775062560) (lf 52232641372183) (lf 52232641372183)) (lf 3293467)) (node (node (lf 11879587985) (lf 9150395800859894513704) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 9150612001129799385178) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232909938767) (lf 882809987549134910) (lf 52232909938767) (lf 52232909938767)) (lf 3342687)) (node (node (lf 32437673631771) (lf 8412535047308448284716) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 972854491231715340) (lf 12685107357) (lf 12685107357)) (lf 13282196226605860044840) (lf 954862086109429812)) (node (node (lf 6644097059) (lf 9150503893848021368884) (lf 6644097059) (lf 6644097059)) (node (lf 129206509461699) (lf 7969732112650693017622) (lf 129206509461699) (lf 129206509461699)) (lf 1892535) (lf 8486258962213521129496))) (node (node (node (lf 6198790635083801870468) (lf 6715371533333206204444) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 9150503897146556252218) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882073) (lf 909817291662245924) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 46732801155093) (lf 8855274917277769089064) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9372063008604333998182) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 8781623065464292442182) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 18143888236565) (lf 8855355984270085161004) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044462) (lf 855760901994168332) (lf 139650796044462) (lf 139650796044462)) (lf 827469) (lf 1144014369970962486)) (node (node (lf 125906229502117) (lf 9371909858729212428340) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 891795196571336726) (lf 6375989323) (lf 6375989323)) (lf 141304358887615) (lf 9371720692151699734552))) (node (node (node (lf 918828891648401540) (lf 9150395794262824747036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 846773498580074636) (lf 8486529206778466173004) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101272217) (lf 7969885243834116915238) (lf 15101272217) (lf 15101272217)) (lf 3522875)) (node (node (lf 819738705199775878) (lf 9150548923247225389096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 450613) (lf 7453205256490795139080) (lf 450613) (lf 450613)) (lf 6913024067) (lf 3383707)) (node (node (lf 2214846487) (lf 8634103141776224976940) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 909815090625380372) (lf 55531042021443) (lf 55531042021443)) (lf 132507192090831) (lf 1117015861950873696)) (node (node (lf 100616656707747) (lf 8855473082258443518004) (lf 100616656707747) (lf 100616656707747)) (node (lf 15101190349) (lf 7969759136447480545306) (lf 15101190349) (lf 15101190349)) (lf 3293443) (lf 7822239225953552613400))))))
set_option maxRecDepth 524288 in
private def p22466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9430385150dee195a07bce1b1ac631a46328b0f17f22f0c24b80f6821b01941238245037209746cc8c5081ef032c0c280ad007a0c8c0328287021a05340a3815d01ee32141a88111184602cc08b4351830a02b401e832300ca0a1c6ea862b0c621bdc36b860706a219a4155824486a300f40328d890d7a19ac7038246822f042408b84ed190503de25f8da101ee130c319868306a112fe26084bf0d020d42086c03d0c761bac3178dd5021a2e1a6b1c497052237a457e8c01175e02b410c81891ac604345bc4de9852201040318de9064606ec12386670dd6196c70e8d5c9bd337a464944ed89da06b2715c04b074937a6148818517922c6410c8de89c5318f412344db8932136a712c57d1b9b17a42f3463d9b9a18f270dce1b1c46125c7128e2786c631a2341c6bd0d0538960c2829114b20d8c58e8bcd16ae04540528d629bd302b46f44a59842e2962711cc73194e2c945e98285015a086408a8e2183060bd46b14e1f86c6324a70ec36314b3086c58e4a3b86c60d94616432f892e153c197449785e20bcc5e1432f9476296424b834b0ba20cbc50a4e1b97f2301c57e8c01175e0a4410c82f7015a04540c48d62951300cc5444e198dee18da6e0c0071b82197a70bc0c7021603c270ac0150735384e0e081e89b5336a41234e1185421652707c61d0125377e0208dde9c1b030c1f580a09b27030c1f680a080e3364c03843f987f20282705c46f0365189e36b86269c1302dc03d4e078006013a6bfcd7f012538161458d5c9c070a540504e01859202826ffc03700f936060498d8101e537f60248297014137e60c280631bf137ee01a80829bf3032c17b8da09bef091c00281469beb014c6f9cda30ccd37c66d180529bdf098c12146178c2e024a6f6c03d00ad37ae04986170dee181c029408f811e07da6f4c1151ac51a0634080928dc31bec37085ac9bcf0d2c4614de5807a0854010804e9bc704440558219050a358a028c03d00a1358e01e8d890d7a197c0fa80050006358a6c4c03d0c1a18cc6c44d7f9afe07ea340c61d0dae1a026f0c25d0599377e065818300ca0c8c17b81471baa360c31d4d69800e024c6b485f69bbb1af433546938dd61a4a34dc6850d35364e6c980929bb7070c0f24dd98c32024a311c01f007a02ac0af80510c46039a683c3871a0d375e6d186129bab032c0784241864609026e9c41d096a12326e8c0650481373e380867b8df619ea6e6c6d70cd1372e121806d1b9319ac35e86149b8f02d413a82cc9b8b02d413a8d989b87071414e825a9b831af42ff46038c061a926dfc7010d631bec3584dbd9b06199a378c6f30de1187e30f80928d5b1ab436487048d431bec3504dbb85ae0ca26dcc2ff126936de25d85da9b6b0b6c1a783289b670f4c03f46fd8dfe1bf42ed46238c461be4304405f817204ac02f4db187de02826d7c2e3038d36b60588d8e9b57011405e805e9b53024c6b486649b4f1bdc3314da58dd6196a6d1c6eb0c15366e02082191b35368601f80931b0203da33cc6ff0cf1367e27a81b29b3b101c0d94d878cca361c15e4d9b803e013a308c6f90c21366601a807a9b17019402081bb1b16090c32c8d978df219926bfcd7f0cb536560208d8a9b27185c37b860e9b2300dc03f4d8f806201ea6c6c61b0125195e32b8d8a8d33197c35e86989b1706ec0fb4d89809e00040784d878df219ba6c2c3e9014119c633880929b071bac3174d818c5e35fe375861a8ce3187469080f08c0318043384d7d8dee18aa6adc04f0126356c3034d7b8dae18f26bcc29f06bd35de1ed80a09ac3358432b4d7582ba06aa6b9c18301e135c600f811f009d35be37b86569adb011402f4d6b8df218e26b4c6f90c31359e14c835e8bf717ec30580569acb18c436b865c9ac703c4027862b1ac31bdc3034d5f8df2188a0f7c2e30056071a0f3c6010cbd023e32f80930c02187a005c1e7001607ba046c08f011a35760dd81f49ab71bdc30b4d5980920a8c0e082069aaf012415181c10411355604b835e99f3176467c85c89aa70e34255842c8c07180c37a4d5180ba08da6a7c3290b5612326a6c05d01fa352e23a81369a93050c0b346738df619ca354c34305d1181635486050d82138a6a3c0c1036135161af809f09b9350e18989309a83139420b86c51a7f1a8c2154d3d867e0ba269dc46d1a7312b42174d37883210aa371c6e30b5934d632286a38de61a8a35ac6b50d9219f2357c6ff0d5d34ce34f8d318dfe1aa2697c45d01de110a696c29f04a9095e14e82569a5717242718d298de21bcc3624d1186660cdc0e1829f04ad09be0e1826f04a92a2602280bb0462017a543c3791a2129fe53f8a870a5214d45444a87951e14ac5434a7f950a2a0c2978a7e9a4f17bc2e54d25867a0cda691c3f70896135a34bc6971a431b5c3184d1f86760b9a68ec5b909b5346e05c812b035534661fd80a08d6f1bdc35b4d17812a06c268ac47d0b95344e05f82d09a230fc41e244f389f213cc2e94d0f83b6144a685c3771a15343627883ed09b5342e1e78d0987d20f12683c1e303a60062682c4af1a070d142e94d01895e174a67fc1c504a91b3637d86cc99fb129c2e94cfb880610440504cf98dda33de37f86fc955f33dc5508457155d33de22d8461153133d616d8349064d33ce0e2829d041933c625a841d091533be185831911a9) (q (ReplayFast.packedGroup 6 0x35cc32c8d97048e0c8c6b1435180621b9c07b82ed06a2329c6008c93051a0c8c0dd82470cce36940fa820f00be0bf21a8c3510def0d8c64a46f3850a022c375c3af075632646508c9b06de146c0fd86998d320e82374c4270fcd0d46373803101ee0bb41a8805f025600c405881bb050a083c6b986591b2e090c341c25d1b3a01fa1a8c6e706a22f4c3418c068dcf389c6394057807a015a25fc18d097d19ae146866a80e30184038408f8082023a372c0411afd1b8e1468d888483019412046dd852237e2311c0c90c451b6e0bf8e168db3012c70646d782fe378a369c28b1b15014e01e8052809f00f40274055807a01520a3c063028d07d602081f480eb018403a424380ca090a0a4c06302910e8e02183a28743010c1d0406d80c201b21dcc0670771052e031814a83f301040fc41fd808207f20fbc04103ed07ee02081fa81e700fc07940f5807e03d2078c03f01e101be030806e80e70184039424780ca091a122c06504891b2637986e28d571bcc35546438df6190a2fcc6eb0bf1194e37586528c4b1bac31246178dee185a2fac6f70be91a2e37b86d28d131a2c344467f8d1619fa33ac68b0ce9192634586488d8f1b2436346a58d921a92323c6c90c8d0dd636e83748bff1bfc2ff46858d0a1b6a368c6850da11afe34286be8d7b1af436c46cf8d7a1b3a32ac6bd0ca91aee36b86ba8cef1b5c33b464d8dae19322fbc6f90bed1a4637c86908ca31be432845ad8dd216b236fc6e70b591a3637285ac8bff1b7c2d643758d1a0dd2003c5ff000d17f62fe80068bf317e400345f78bee001a2fac5f5000d35ce0208e0499e7032c01f8d728ccb05f46ba4631816200c46b6405f808a017a30dc33b05d1081e0248206841b0124106420980920822105c049041503fe02380fe820b011c0824107808e041a081c0470205040602381008c330124679409398d2024c090c229190d024e07b8bf91b3604bc6418109016201140658183007e31a4632828300ca186412e8d8f02ba05bc0b681210dd6186c31d8093028e0f6c19080a106ba0a9c64483e7190a18be2f085d28243032c0c1803f0c5e0484079802d087a31ec1d48c7c8c3b18c436b861d1b6118660588183007e31a414180650c320574332824300060484375861b1b61199602286650df219bc6eac2bd1b9718dc6434619806202c414180651b1e01f40d884a70c32090c08681b9064231441ae82790bd6174a30cc03f0cca1be430c8db182e6024a6cdc0b11abb38740b6866389e606ca31bc59d191211261538db082e701141ed80a1054e32241f2862a8243043c0658183007e189431780e705fe375207bc0f702e631cc0908d63194d048664a81bb180e018c6538285172604845ad80a904c200940b18dca8243301c5c98c950376018c65382851aba2c9405681210212198a090cb93180e35745928ca7192a011c0828121030e11346664121803e08640568063050a01046cd8121199611242238cc10c6e33326cdc0ad0376018c14286639b36181c37b86631bdd35760318c95194e04ac70e816d008e00c402f812b1c36004c5c982e91aba048c1d98cca9abb00c4059860b04ba097c03f8c5903da196e1c7850c8c17083c0dd82850082090c33386eb0cb6357418582ff03661fdc143c5ef1a2905ce0b9860b1bd6387c14380651c462de45fc8afd168e007c0dd80ad043209846f882429c47019414381850646388c0dd82470cce1bac7164e2995de058c5734e2380ca2d4c5c382610192058c122863d028d182e0b9860b1bd730046348d719926018c1918291037635c26bac0630192057c0a3460b8c16387a31bc3e31bd5182e0b986370c1535c612386670dd638a2340c0ad0bf700f42fd86668c171a042768d75050e01940dd8323048e199c375860b008203246c4815f15fe02b410c8d709aeb0d9c5bf463780ca0a1c0b980f70c6e06ec6ba81091c5a1bac333824706462bf45bc8df51ac2388a716c2871c53196c711c04105e229646ae4df5815a366a6bac1bb050e011c07f80c51aea2bf45bc82f1023e153c4054df1808237d26bac0b31aea362231bc0b300ca0a1c0b980f7161e2fe401e80ad030a0c8c6f88109170e089c00f80c9009e181c37b86370cc6051c0ae810c9be3011c07f8b87044e007c0628323030a02b401e80651c3a05740a38df10c75387605981aa82e703dc1b18c0102e631a270dc047025603fa0b9cc93052206ec51d80470256346c07f815d018a36220b8c1730ba205c2703c3e30cad37de6fb816102be2cf26fbcb4d02c62dfa335c0650646091c33586bd0c2a3624000806c9bd3090c33586bd0c2a35d40364d9982ba346a6c4c065030a0c8c71481468d030d9c611463980ca193432586d70df219a431c8df681ef03dc3408c73194e301c64a868317a5358e1b48c328d07032c0c1828500820bd410b8d5d0cba1b5c31880f1021e2e4a340c363180231a46498bcd00c6061419180cb052206ec12386670cd61bac35e862f0c7e05340a38109032e0574616865f817206aa32bc3ab193518ae1d58c7c86a30d445d7862b021e2de2315c2f703120a1c1d244ed86ce2fc21d2c041042e357432f86bd0c6603c40638b7886a306ec03282870646091c33386eb0cb601041438497042e35720a6c18500820bdc6ea40f781ee388c6034057815a015a08bc04100ae) (ReplayFast.packedGroup 6 0x367c597456d854e02841ed83fb0c3e061c59842bd8166042404980310d060aee0dd82830563090c3338da5061207d2005c093050603dc005808b01520ac45a68ae716d6177c1d7866116c60eac34d8b650a360dbc1d042b18016022c0518093050603dc1588aff008a0aec3698d95056a198434285750892312215dcc470a360eac61f42b1856203dc04982bd0ada378c0458087014606ec14182430cce19a43368da51af61a140fa82ed15de032415d86f902ba051c190835d06b61754153865f8aee2cd22cdcde30cc515b65778ca7160d0f561f58e2a857b0ac407b80a3012606ec14186d30486199c6d281f505da0af46f1856d02560f540b78dc917ca174c28c8d8b17cd0f56018807d03620f5427c85d28adb011405182bb0366103c67d8857054e153215ecdd5025637245de8ca716e5002e04981bb050603dc00582bd169a09841218ddd0c2a2d346fb83d716fd0af60dd8283057a2b9c13082431bba18545738e2907ae2bba15ec0b9057a19bc32f856d04c22dac2cd81b3095205e42e783431a2a103c42c83130fe9177e05c80450bbd166e05c859b036515b60dd82830486199c6d2856d05da07d2337c12b0fb6098433747db9b922d02337c1bb0506090c6ee86151b922dcc5a085e1804a058c03645df9b2a146428d8b6d16ca167615383f88b3702e4022859d16da100c6ce456d83661f6c2548179067e366c2a642bd857a09ea1ebc02500d90af60dd825d07ae02e402283451a3637246f58be4811b174c2cd854d0812215a005c093037603dc15e8aff016200c404683d704ba097c6d6807f183e12bc0ba83430ada017432d800a8adb10242a7885687af0a0c6c38242811b00c405883d71b5a01fc2578175067e0d0c15980450376010414180650da6090c2b686671bba187c6d2808d030e0bb4622835d0bca15346dc43d796fe329c60f81bb006202c402280410506019412e82790da6090c3338ddd1b4a07d42b683d70c3e01f40c3818302ea31145db84a90946348c61f851b188d0f5e17680c9016201142b6861f030e060c6228bb70bbe174c25384a107ae348c61d8c3f005a0dbc2fc45df8bc20cdc1ae456d87b615b405082a71891167e6e48bb6857b024c07b859f15de098c15e459b854e177c1af42bd994e2c1c6f181bb0506090c3338d971b4a19bc0fa82bd05da37bc0b785d31b16166c59a4def9bc602cc37c4de3806a02cc13c863782da01ea2cfc0b301ee024c018859f04ba36b403f815d02da05bc31b80c91bc604ac0978dc917c606ec020806507a62f6c016842701d218842fa836f07562f726f5c59d08922f9a6f1c03101661a0a6eac2330c6118de31b812b1b972dcc6e4c2f51b6335cc6b28cf28c6f01140598ba51b62174c0d985ef09ee17c431b8ba09b6316745d383fd1b3b0a9c0504d9b854e0d6a2cfc09303760a0c12186671b2e369433781f5057a0bd401880b300ca167c5f2812b00be346c305816d05d1363e0a38d8985da0c841ad4601837200841218df3009d024e04986009aff009c0dc86fb80da3724121460186d2308a0b9c25d02ba36b2049c28301ee024c5a98261015205cc37d820f01722e1c0b180c9004a01b4309860f0c4a360c6d3824303723144019805f1ada2f0c084830199e60c04073417396a602a41308283170e058c012806d0c2618546d18601057a05cc587811f009d05ce05c80451b9504860b986168127048404946fb844e2c3a049c09305da03dc1418b870192329c6288cfd021235fc0568b0f076604ac6418bc319e618b46af8d970562090c00186fb02ba03a421382188df702cc37d8dac9aff042417680b30506019430e8b0f003e013c3038d7d19e60be45e1461d82120bb40958bc3007e060c30e8cf299fb02cc6ae46ff8766320a31bc5c710b1024e0498b0f044e024c58780f70c6e2e1c6288035015a02cc064801f023e013c304860d1abe18046bf8cfd02ba03a437f8bc3008e04b4641842718f6362412e8db29b170a9c2ef83609b130a0c6ea4cfd8c0e369c01a80b3050601ec03e810d04f20c841ae81b10bd633f26bfce1d02ba05b437f8bc3020a0cdc31546ff803e047c056804f0c12357c06480e70c0e35f40c182ff01e118de6538b868c5716e41ae4093824203dc5c380c9008a02cc14186ff02ba05b40b78d631786060c087809301160ecc6418c870c6e35fc079843d0c5535fe31686331ad61af40a3832106b60d741538d758baa15dc6444d718bda172a6b1c0b302560cdc2e981b30bd60d72653c28304be28ee01586e68dff2e1c01880b3050636b403e825d07a631ec01686e718a21bee13c86f989e606c2373c1b905c6090c0e386530ccd08661d78c7a81ef1b9c10c80f71802324c37c8b568cd709a433546f9994e06ec5c7835182c61bea07bc0f71c3e325207bc6e7050a086407b82ed03760d445a382610df2090a1a8c1bb050a0d4437cc6671b4a085c0fa46f79b4a35ca1a8c24704860c8c1308b5a84331b9c1a88219194e35c46004111822233ca10cc2190ded13b612e81e484331b9c1a880f705da1be459282191ae6079c30684ed17251be61768a5903760a146b9865903ce365c306824706462bf45bc84ed823e37d21a8c35109da28ec65344ed86a21b9c07b82ed09da30a41b38c9489db1be42768c068df3085c37c46fb81921b8a37cc1bb050a))) (q (ReplayFast.packedGroup 6 0x1bc1b6842307960df465783b107520e6c6598cb10a06171c28d853c874b00cc5c78c570747058c405428581720114031828b00820a141768d7303ce187c15dc3db01420a9c1d58cb907ca32c2142c0b9008a06ec031828b0082386c0628b8f02c6009465b86631b2a19643088d5f0bee01bc07483af06fa32ba049c00b192631a46008dc9179a04ac67e408d805600a617180e6801703dc049800b005202340d6cb19023e2e2a029c60700a502360468c29023a2e2a046c217035a02a40468b54835b085c5fe8285035a02440c18bc907461baa0d6c109042e0a1415d8bc90746328432b80b917fa018c28d86e507b6381c1f28c9f194613c42f281ad074a34321d1c0b902120bb40828b8b0246382c64e42bb82320e8a0decb8b02460e8a014c00b00520da461440298126002c10b80f7005202a40568b551632023604686f28053024c0058bfd005206f45aa82171632007402786090c222e2c159c16303e701bc2b1806c837b002c049828517fa085c0148b191c422f2402380f7016606f40488187193e0acc6518b8b003e37d430386091ade1a2c0f981fb0a2a147c64d83f7089638ac00a82f9020d07ce5fe80c90166085c0318285057631546f181f30af2175468683ed09e21be41d2c4a309b507ce020851503e6147c2fb8c9b06da0fdc34d42bb85de19446af8041036e0b8c0e581f70bee03ac27e837f0a3e106c1ba868c85670a9c68c426180c6010400d8035006e013c5c58c551932182406481b705c6357c32885f701d60dfc0e541bd81660a1410b8e211792011c0318041171603246fa86071c32185c1ed80a1054e328c1f383e5193e326c278844b0c7a135a014c0f70126002c5fe81bd0052061c0c18c9f17922ff45aa80b9042e0a145c580c902c60094650826305da09840fd86590cc218446af86d100da039c15982ba87470ecc64e42bb862614fa131c12b089a04120dfc2e300da039c31286128053002c0de8b5501262ff407b8347005204ac5e481bf171500a600581bd16aa03dc049821717fa0a141d983af0756327464c8c9b1942146c1318bc905f20dbc0148e1b020a031421b8b8b0746058c21386951abe03a2131c2f519e635940fd42619942011428c851b1946167464d41bf804a058c0648217050a0bd4679862d0c66357c6b581e701ce03a40a4814703ea0b8420c8327037e16b20dec0f70126002c10b8bfd050a00c404681bd03062f24095805f046602e42cd41bd9716032405c806300820d1c13081f503f6000c0df81bd04c637646c68d5f1ad6360c0788bc9025638740ae8149028e03a419384190b59098e02283db01420a9c65185191941098605c804503ce187c1ed80a1054e328c07ac3ab07ca326a046c2ed05ea2f240958e1d02da05bc6b1400b81260a140dd808d04c2090c3338da50016085c1848d728017024c0dd8285011a098412186671b4a368c05480690016085c6b9836905ea2fc45d78b790576009457e8d990df50236005808d16f2047c0918afd0766304a046c36900162d1c5f8809301ee023457e81bb050a2de46fa86071b4e098c121408d874a02cc10b806500622de46538bf51bc6023410b8ca717ea378c01880b303760a1406382f5031635cc60a86590cba365c690824301ea097421b807b02de13cc1f6862f09b90e96059821716f2329c5fa860b015a2bf41d28baf0256166a305cb790166085c03282850082182c57e8df50c0e35bc30b8d731b2a0f6c17a8baf008e02841538c190a32305a305c21716f2329c5fa8de3006a02cc03283a5011b2ebc095805f1c3a05bc17483370c160974159808d00fd0e9614282f507492cbe67483e719c9215e17a8cf2901709946bf46fb84c21bea049cbf9012631922fecd210bf918f631e81b080af0dbc02b46f78a361b4a340c0a1054e32e2331c5190a3632e42ce8cb08b5b19fc2d64627854e164a12fc1270cc5002e1b4800a80af189c2fe400b8126085c04981bb0506002c056805704be2d34130801d0486199c6d18681009d097e060825e89ef06ec27b42bb815a37d4027801d1679097e005809304be098c15d469b889638aa15dc1090575097e02b800b012606ec34d8b3d04be0bb46b981e70c1a1a0c6fa425f812606ec005869b00ae1a0c12f469b815a0a0c0328261003a37a2341c11f1679097e07b81b3035612a40bc833f06860d6c153854d10160bfc3f940578016015c340825e8c7b121c31e4681823e2dfa31ec15d029113de6b78da7057b07d46c482468563051c31e824684bf015c005825f183e00d404981bb05062dfc0648df5003e181c3048d6f1b4e357c0fa824304ba0af40ae8e0880af002c04980f700ae047c08480b302521a0c5d08b831bc638740b781b309ee174a02bc0ad00ae079c3068dec80af0ac401a80b303760a0c0fa8d9505da015c30386091b4e357c121824704ba0c8403d835b02ba0a9c3408ba70a322e92158c26305611a06064801f057b0bfc07342bb83760a0c340824284bf02b4141825f0c010ac605681bb050618041218b830cce368c6fa400b8126002c15e81bb05060aec1588ae685770ecc15d826116ce048c59e42b184c20ac215ec00b057a1a6c57f469986de146c34c8d948d370ecc621812316fd1a0e0dd828304be0ac2337c6f70ccd198e673851b19b10af6059800b02120af42efcaef0246) (q (ReplayFast.packedGroup 6 0x144c6ec8051064633441f28cc080a329bc46e8a6314ca066c29b8c46805306140be8c32804705746d68aff02be2bba00dc00705360a2c0dd8065008206c4278801b164a2cd45988323030a0f9c6d4401b800e0a6c0d884f909e2179c14580650082346c17e800b16b62db45b48b410646125c19783e7097e1b72005c031080e01f2001cc650016000c5a98bf9161e006c052801d00461824308826900d9008e052801d00a1006e0b18b86800b13c40d8400380162c3c0038003041e001414c82231b8e3142002c6570046000c107800700162c3c6328bf9170e007c0028c73048a006a002c0c9000a1b8c31081b50372039c62882df025d008e001800700162c3c0ae8dc50037088c6284003800e02d40058b0f17f231940148c2301560a140008c730532000c00d80210046314463d82751b65000e055817d007a018c02786071b4635f470c80031786032c6c781108007011c05083db1b1a0a3c2bc8c8880030014303804f0002000c371400586460a3470c8da7021a00141234029800e02d40058b0f18ca2fe4075826718e60a641228c51004200a40448b870dce097411a82cc848b0a6405a8dc51bc609d40b782d10ba617a41224029809e18246af8b87019200a2133cb0f170e032400f810d060218ea097c03504ea0792086c323030a051a075c007016a002c5878c6517f205746e28c510042100c63982990362137c0758089010e022c36c84f109ea31f46428c83087201543038da70d6e04bc08640eb804206e401e804f170e18243288d5f0c0e018c06482e30bea071c0e580eb04ba0dfc1334403961e37146288021016a0a34191810d0cce0c066d1805484cf01ec01b8c7a848b0cdc1af400b800e02ec005840316a62fe41228c2302c2083c053836518e60a645c380c9004a14f43098625061e039a122cb53041e02ec6328b87019200940b1824518e60a6416682d304ba165c1338c510066017c5e181830602184c31d86d500da051c044808b06420d7c2d28d74860303243128d83060109160b1802501920a34191818506a2051c0da81b90c7618fc62886251bba00cc073824505be13b2201c00b000e100c1d2826718a1100e201865798460d94639463d84ea01fc317c40905a9100e003800b041e00c45fc8c6500be099c6288de3074a31cc17e83351b8e0c8c24b829b0a9a2852133c225190d002e0038c6517f2002c611826716a605842018c510c3b08c40b8860b8a9e219229ecde100d9100e05381610806202a133c00717f231940058c2306ca099c63944db8532364a133c3a518a20a141338403970e06e4064802b05c6023431086291c321954332823d038d0e9614c821884cf2e1c01582670dcd0a160af8b86825f050c26341218486365c6bb8dd881ef097403f840905a1024e2358d528017001c05d804518ca2fe4005829901ee2d4c049812f02562f0c5c38121011205cc628826384620b4c0e4c405014105ce01282628243058c01280cb19060a6405d804502420a3c644817318a208c416985a3190e172c2e38923037f15fc0504173804a09940df4121830600fc14c80bb00c6202c6288231059a097403681210c1d024e05d8a89035631440ae81b9004e09940b980890126090a0b9c265004e06e403686130ca6071c1718b8681ef0a6405d8bf902e604ac5e18b870306032c07b80890392314410cc2311b8d072614c80bb037200ac373825d1b5a0b440ae816d02de0ac42e983210bd20d7a07bc045014203dc14783ef191103de5fc812b1786032c0c1803f008a02841ed80631c1e187430f8d7b06b6377419080f7021905ce02280bb0142100c0d9400b98ca2fe40038c730646002c5a9817318a208c4019805f170e0bf424b81631186217c19f833482e70c8c14681b9004e099412380938cce194c0e48c870a0e0862005cbf918e606146328323000e024c0958bc3092e2e1c06580f1001618b46288d6b1b8a03de0ae8146812731945fc8c73000e2a246288b87001706e414680c900561b8c0b986e6800f03dc005800701262c7408f8b8e812731a41d28c93012630b408e8b8e812702e4142809318d10aee3428660850b011415d4007801630040318c9318d20a2c02080f7000e2c7452c8dc9179a011c1428c2d02fa02ac29e8b57003a013c303861709ee025c26d453d815605f40238063051601046f686070c2e02dc26dc4db0a7a32c2142c285192516766b78d94850b37245e6804705160a14051853d196215e465c851f1b2a079c3068b8f0b37007c02a4579808e112229ec28b074e32dc657866300460f8e6ca82ef9ac20152142cdc9179a011c0dd8063051601046f686070c1235bc3088d5f1ae636541778b8f0192007c2fa84ff050a2d5c0b180e900de106c1be868d06ea146c65b42858166198c65b4007801631a41d2800b000e31a464980f7050a0f8a26dc3db07ca1a021f1cc69180230b40be8063051606ec65b83ab1962146c6ca808f0cb20f941f18d97197232d412382a70bca0c841af43f78c22192a003c00b18d2001c1d2c21d196d001e0058c9318d2001c142c08b01270ebc0498cae84c70994373409385160eac65b86991961001e0058c9318d230046e48bcd01ee06ec031828b01262d5c1d28285030e32d465b826305da35cc32c866103ce18446af8d970da2091c09f8145171e0104012800701d2) (ReplayFast.packedGroup 6 0x415d8116873b0a6c168836d8b46174a08bc047051606ec03280411726032400f804f0c0e35bc30b85f51b2a0f6c1b6839d0142330414d811719a2112c1f38ccc85770a2c0dd83230bf6091a000c28b03760f5c5e983230002091c0ae86671b4637940278bbd003a0aea1ebc28b1c410aee6e28b408243097413a860118b1002e00180070016048457e84bf0176011414c828b03760f5c04882bb059a0b4c12e85970486199c3368da50d0a35cc17683610baa15dc050858318310aee15d8baf07ae024405d8299051606ec1188c170b3a2fc40c08c15092e35cc6ca82ed0a320d842f28c188b3b2fd468d815d10162d1c2b9c16d0adb0be429e42bb897e02ec14581bb07ae02440c58c150576125e14c86590cc2365c342824704860c8412e835f05a217542f285970aee30621ebc0bb0c750aee17a8d728243030c090812f02420aec57f817d07ae2bdc02386388577048409781211666048424b818716620a2c14c83d715ee06ec023806500820aec2cb82d104ba090c3698ddd0a3215b459a42bb851613c40d8862f0baa179459a85190ae60aec6ca4497853204841eb8af7008e16721ebcdc9025f0874599412185320a2c097806907ae125c4058657024205f42f04121841e0a2c02281bb00ca010409082cc8caf187432b8c1e8cd737245de45e1843a311a1ebc06905320a2c1eb812b1a3606cc0ae862f0952202c2f0820f059a0d140bc45e19512011414c80a107b6134c15e818718b90f5e14c828b03760f5c10782cd04ba090c3338ddd1b0618542f0860f90ae2dca1ebc299051613dc30784db101608645de8231059a2dcc12e83d689b7058c6e5412f825e136c331812f09b62d3432bc17d0c75136e0228299051606ec032804101420f6c26d820f0cae05f430f8ddd1bc2090a26dc0450c7605f40c384db1889198e10e8b6a8caf0e94326c213183d18fe1098bbc8c77011431cc2990b3b02841ed82bc825f011414c812f0256346c54481b30b3a2d44317821301420f6c26982bd030e2da2317c35f067e0cda2cec12b0366346c0ae8a89008a0a6414581bb02da18c4050820f07b613dc31082bd030e14f41768d73066e19641af8d9709a6091c5d18145011a317229ec33706b50af614581bb00ca01046c6861f1b4a377415e412f85320a2c097815d04322d041228b73177a032410984f9811a13b627b862084330a6414581bb0306032c158832106b60bb46d8821919e504be14c828b025e2d045b98dc51b5a2ef412e8213147504be14581bb0082060c09787db10ae0866107862d059a365c12e8242825f0114032812e8017001c0618003000e002c6038afd04320c7e1b28bf084330a2c10c815d018a2d1c276880b175e2fd40958a88818b05740188b7905e213b45d7812b00be2a241078bf51ae6305c17186590cba357c33b808d063e03142e38101036611bc6094219851606ec1808b4709da2ebc0958a8917ea099410c44ed85ee06245bc80c701e218cc0f38d73097f087460b4301851606ec6e28dad17ea097410cc21304860bc4337400b800606ec003800b0432125c180866b16490c06145880b00d20c0462c823102e206d4305430183760d44180449780d237da10cc1bb02960864592835115dd0866145880b04323164118803300be099a10cc1bb06a2377c5b9812b15122e0a0a5c06902ba058c714805197260a2c0dd8323048e199c6c1814d1a362dca005c003051606ec0328041000e002c028802904322c9457f83231bbe18e41238af7034619a46cb804709be35ec6ec814b07b6121c25b8b311a460284596829b07ca2cd210cc21916b60d945a6421980060864003437f83ce35dc30f4219865e0a2c0dd8b9301920dfc668829b0432090c12e84038b4a0b4210cc6670c4a023410c8c5886ff00a41978b9301920dfc6198031051606ec03280410806090c12e807f0c5e09a6145820f046209a2201c6691b2e35ec3268dd90292068c1f383e5090e137c6668d2319810dfe197826784ce2f4a19ac29b1b8d0cbe0dd86e301920c061b28b7e80a3002c00181bb00a20a1659286e301922bba028c00b000606ec0288b5b0dc6032459e4051808a002c001828b03760194020800700620a14028816d021a2e4c0888667048609741808bd30256028454483db05ce31646c682e3030e1fcc66683fb0a990c066e4820f05990a1600380310016000c145829b021a33445c980c904ce2f4c095805f1512083c134cc59199e023428c859d0c41099e6e481b5843a333a088c0c90c4a360c046801b18b208c402f410d851606ec19186e31bbe091c064866716e63694088805e8017000c005810d036a2c941b28afe836b37dc022802902ba0a2c0dd8065008204be6d6812184ba0482088c20f05e235ca086c00b02ba000c14581bb00ca01040288b250646061412386671b2e360c6ec814d07b62bdc075c04701410146001828b0376001c0288b5b0646091c3338d83029a346c5a04051851606ec6e28dad04ba090c3338d831b4a346c00d814d092e2ef41098d728037215c5e9400b82ba000c003829b0036002c5928ae7064637140118b0704ee0afc19a854d04262372005c02905360a2c0dd80650082002c5ad8b6d0646091c6cb8dd907ca0eac5b2400b80520a6c0ae80651b8a36b4005825d04ee0b0415f83ab04860cd42a683af1b2e)))) (q (q (ReplayFast.packedGroup 6 0x6e00080870112000c003801b15fa008c5a380a717e212fc5bc817300ae2fd417a82310066017c5d740238046301c04480a316f20e945fa802b00620a6402280a10426009c3734023810e02245bc8023168e029c5f882f1097e015e0b98d7317ea197411880331a42017c5d780c701e1008e051831f018a0c0200dc0010006001c011801a804f097403f4023853206ec04380890046015c5778e2901920ac4190835b06be0bb42ea80271b4a04bc6b940578532022402b8df7005201d430e808b014e02d45a8408b969a05cc60f40758bc2029c3314057853206ec04580890146015c0958d1b151206cc31784a90baa05e41a2833f1a260b341ad8597041e0bb46b986590cc2365c34282430aee01d45b6826518c101d62c180ea80af0a640dd80850112028c0208057041e0b3412e82430cce37743128d830c2a183c064808d02c6009410c80e90bf201d41be83af17b5023642b8b4080af011414c808901461f6c26d821916e605cc1318bbc80470a6404580890146008c0978dc915ee15e436c8b35165a147c6ca86d30cc21a142ae8574804f022c04480a30cce1b54121825d05a2165c2d2865e80470a6404480a3004e008c1078631076604d4075840505a5008e0518089004e0a640dd805701d6008c2bc86d901ea097412186d30cce19a46d28d7b1ae60bb41ad83210cca023207ac031053201fe03f840105a102d6276800a811b2e9c28f8b9c80470a645bf83a50192307c01586e704ba008c27c4057810a028c0da866b011a06ec02083af075637245b98bdd17b6002c064802b00ad02366e480f4804f0a64013815d0432023410780b51b8e18fa046c02702ba08640b6829909ee18842b6814500162dca013c0450532028401881b107fe01f200dc0030376000404280890146001c00d8285004e045c1978b93019206d462c8213011906d601882310c79023601881bb008200ac373808d04ba188403f85f507a632f41d5836f1981045e01480c90dc62d6c0538c3280532dfc0538b3c804f000c0dd80070002028c044801b050a00a4013812b151204440a580c90dc6084c62c4111821a2e4c5ad817318b104360dd81ca804f009c1334029837600c40868b9301920444333824304ba36b40b7816d036a37245e9805f04d2045a013c1bb1bbe00a200dc15d004e006c6fb8dc50296057c326414b84262e0a00dc027041e05740dd814b003607e45738b5b00be084c019806e83f3083c6e280b504262c1a05ac03100bd006e0dd81f9016a06ec6e28dad04ba090c3338d830036053431f40b596b602d45a041f983762c9457b80b5864605346de8246804f05740f980510296009c11880331b8a017c3ed40518376072c05a402783e605740a580271a3601420f9c1bb164a072e19182f10cde091a028c66b00a21f6c0158dad02e3097437340f5976e057c5b940b59726057c6194051964a2bdc17b8db0804f014457740018006001c000802701ea2e2c10d8bfd003e013c304861102e202d40f98b54816b2ff410d801f009e18246af8171001631543038d7d10ae2f246d1829900c6010405a8dc504ea09140758c2907b605f46c6829305a218bc2c18ca282e3086c00f804f0c1219440ae816316aa02d41308dc500f6315412e81b71b5d03d6013800117fa000c0038ca1192a2e2c148821b05e238845e4818500c6010400f804f0c0e18246b786170c2207ec1ed851919460a6c07a82b316a903d602380b50141009e0008003000e03d415d8299163202ec5fe81f916aa009c16681cb064a09f45448bfd16aa072c12e8b8b0a9e0094432806d02e2184c0958d8310ae2f22192c3450c15072e0b18b8a804f0a641188c5519422e2c01381b701760b8c0b1800b0c52195436781c70396097428382d11932165c1d883a9193a326c2e3851b0a7d07e658c829901762ff40fc817d030630a41ba8bc883f32c641d28c55053202ec0fc80eb064a2e2c1ed81b70532018c02080c900560b8c04686210c52386430b8655028e0a4c0e38321194609741af858305a10dd609581ab02da18bc2dd853c864b057468d8c2902be2e2a0fccb1919420e9462a81b7053202ec0228bc905ea215c31981e703ea07e4149851b19460fe464d40f58002000c07a82bb843a328207ac001192a001c58c8bfd00060bc407a832518aa0aec1a8ca89046204ac17e854f11a50c961788185052202ec0228063008206dc1bf81f481eb000464a8003000e0bc45fe829b194603d462a812105770d946144121806608c402f82fd0a9a234a07ac1850522018c02081b703ea079c07a861e8017032404640018006001c005812100010516122866a8243086c14581210c0e06ec6d38247064235bc6b982ed05320d6a090c21b1bd9024610a820f043e371c62f4001801600040018c0704360bc46b981e70c1a013c00f8b788003001c061800b0006086c000406f96a20d445c1402996820d445b940018016000c14581bb00ca01040038001030a00a45ad801d009e181c3048d6f1b4e18446af8d95048e0c9409f814500de17d45c984ff01d2106c1be868d06ea146c6674029830a00a40c38091051606ec032804102422e4c064801f009e181c3048d6f1b4e1a2c2fa8d5f1b2a091c12184ff064a04fc074841b0dc21c040468c591b8a378c2ae816f0bb615dc08bc39d19a1000600380030016) (q (ReplayFast.packedGroup 6 0x822149c6b1050b1b0c272427580ca0a0c30f426f81861052134c0cb03f5099e14a826b04cb070c12a426184c22c8410d8c6c84c702e40198d6c84c308a410b82271629097e37e86ec848b011c12242479b7e1232122c04b08a108665ef8be10a322f02036cdd700d9085614f80a083f700fc6c041f987ca145c1d041f3819e041a0e5c32d053e0d6a0e3c2d5012e0b3a0dec4af00f205ea0dac1b5037a22fc29b89f8837b14ec29a88b6836b282445e853913ed06b62408d268317105c22a842a82d3105c0b44173897605c66db816f89ca05b6363870482d311546db842b0d461c0a0a6c34d0bb5052e252842c82930d1c6db4147853e0d820a2c2a104dd04be2f685d28243127c2174117897636dc1b284e482230e34219410d82a60cda07bc1df05cd03d60ed82ea81d30e4421a40c580ba04ea05dc2511a4902d61a5832a815712841de84928117128c04540a38d42024625d808d8d86138a045c153092902261c8850c810f34fc35940858d8613aa03fc46102f6063c275407b8582380203ac6790c8101be128854a80af09441984053833605a2028c419091d013605980a0808301340c18040809b01345d6818b181501360c48185031a2eca002c0c1000901060c3818517ad00c6254817a805300c403e4027819e055a011c2f301e1008603683f70345006e69381b0800f127426584928003000400381bd0359001e00080230146001c052805302123574341400780020084003808715f9001e010802300360004003810901122a241d583b3004e00a403a811d0109009e084863100a2083c14c805680430004010807f15f9008601180a3003600040848007011a009c01081ab036612a4020808b02f1010614c8040804302341458109009a2a2403d8111004201bc0a5407b804e0a2c0dd81090c62346c107815d00f502360848d9e81170a642b981aa804f009c5d0810f17c5009e091811916e5008e01180270002014e08f812516fd008e01380010212001c05f8023036613d40948c128047001c013801b00460002020c33f05f20d6a011c0bf051604240118299035606cc31784a900821a0c0bc801d068a0b3410784f700a50106020829901d60f6c269808b030e047c5d1408b8532024415e4041822a047c5b940238516008c08f8b92804f0004020802701132bfc08e8aee804f006c0008007004e021e5f883b3024e304a042cb4d183e311c61f82650ded015e0428ccb024e30ca013c10915120a2c013829900ae01460848a89017600c4318820f07560ecc07b828b0376090c369866704be194c02840858516043202bcdf700ae202c5c1811d183d015e59e811d1699014660f81ef16fd009e1458109004e18c4107805700a20cbc08e8c328083006c0008007017e04242ef804100ff2de41d98123182501060848a89017e01040ae807f053206cc0228cfa80ff0a2c0dd8109004e18c41d9820f00f7015c06486e300df048c665404d85160c5c0f94041817e06aa013c28b0222052c0108b5b07463162010c1bb042601ba00dc00100362c3c08f8b868037000400d8b87000e000408480bb036613d40918c828037308c09386fe80170d0c173400380ca0a341918da88003001c00180010146022400d800b163202ac0528c2916aa2e2c00f802118aa371413a82451bc605bc64a8027073a083c6518ca10a320bc417781fa80432e2c00f81b7042a008414c86d91936328428d80551ac207da010c215036e2e2c00f8c9505e20bbc0fa400b8036000404280870112028c0018007004230a40538b5518522ff40208b8b036a03240af8c55036e00ac00586211c3235bc2fa86650292108410981b703ea07dc27f82db05e216b4193402180060004051801b00422d5415d804517fa021c04480071716058c026829900f6098c62a407b819206dc00586211c3235bc0a38d8903e9013600d8bfd00422e2c00080890146000c003804d1792346c09581b315120ebc25484f518aa32640bc8c9d086a0b8c1a186e8809b325417b814d0c66079c0fa81b706a23152010c0070006000400d82bb17fa02245c5804d05320e9462a81b700560b8c010815d02da002c3108d6f03ea0bb429e4021836e346c6d68bc904ba008442b404d992a0bc45c5804d02ba01ec62a81b7001607d46b7862080f708c419a8120809b346c6e28dad1792315412e814d036e00ac1718021838e1954319401b800202240018007003600845bc821b003e01ec14c804c80f7301c00f82f105de35ca02fc2f7018e35cc6b280f08043000400d80a50112000c003802100be087c5b5405f967a008c5ad8299003e013627b860700a9008e10d810c8043000400d8003000e008c10d8299015606ec0428089014601040108b7f0192007c2cf85790db2312461f851f1b2a1b4c32c825d0bee0dbc61d80371b65008614c808909ee181c2cd82451706008402a40238002006c05580030376021c0448007004630cc5bf83230192007c12382b10cce05746d18dc5183e085402a40238036000c10d8001003602240518003000e015c00f810d0046017c01a8c590dce0974013804c80bf022405180271b8a01ec0b88c58809b020420381b08047007c0268235199e371413a8de3004605bc2e985a705a1015e0dd81cb1725009e0b7816d0ba613cc2d382d305aa027c03c841480470a6c668851907c5) (ReplayFast.packedGroup 6 0x143a3c5c2ff128918ee16384218c7610823bec31313e91dce2b885d68ee30c3c4824767863223023b2c56112691d8e06e87f88eb712ec2eb473f8626221a0bfc0c702fd197e32f82e48e63155c4c1472b85960b0c05047258aa6155c49846f985fe2922367c6cf0df11c862aa855712c11c2e22b846115551bfe185892a8df7155c2aa892c8df31be42b0855f12b91be64bf856315011bde4c4856315191b3e2aa85530aae256235ec9350ac626ea01ac03500f919d633a86cf139d19d618986748d130bfc52246498a56172231ec63d06261af2154c6490d12066c19e8d25066204f41a3805306d601a4154827a8dab1b5456946f38aaa154c54246eb86261832374c2ff14451b9e18788ec8dcb0c6445746e387d20f241e346dd8746143236dc15509291b661f483c68daf12ec6a046d58abe2a32369c38108d1198e3318a068da30de41f883c68d9f0bfc51646bd861e243a35bc2ff147d1a9e45f8307134505660ac83368d3b0c3c434469b8336065c420469989ca34a42e444ab86262b4a1cbc4ab072d1a561828a4a822312ac08846938ee612ec3c74397872e10ca346c30f12491a2e18c88b08d0b0c3c49446838616292a340c5ef0ba519de1a685d88ceb0c2c4c9466f8616265a03fc4af0dea1b1c03f466d86361fba12dc3f50542096a1e4c3770a19096e12d8017079119ae29785c88cd30e3c289466783ae143a332c56b0a5e33e2331c34d133d19861bd850c8cbf16ac215465d8616266232cc1d70a25195e2b585d68cab030c1694653846e09ac11a4651861e0bfc46a464d861e0bfc46c463f81c6037c3d6463d916a0c644f8463b861e0c4c4914639863222da210c421140918de0fb81388c630bfc3ae462f869629a20b8c4bb08aa0d2c0cd81708c530c4c534462588aa038c0cd8085031518562a986148c470c4c17f8a4c8c430e640f085108c3f0c4c56a461d86262b6230bc319117918562a88ad48c2704d41d881308c1f0c2c438460d8616267a305c2fd0b85180e4d0830b1411180622d881e8bfb066c0b34011852a096c00880a08bf70d3c6da8dcf0bb117e63fb830b0fc117de570855915a51796230845513b9178618589a488430c6445d4185830a27d42a889f6830b15642a98a02811f0a0c0474021814e0082001c18500050fb61f684dc80bf062402f43e386361082146c4a107c5090614682408237046c31145078642141a2efc03f0db516b614e8cfe8b3f120c2e5459d88d610b22cdc47508a1164619d83308b1f004c00481ea8b0702cc31b451586760cca0fbc13b020906ee0dd81f686030c6c18987e285770c0460442918a2a0aec5f941f582462ba2027c0e302d1007600e804e816306dc14881f4805302c40144257838607a2036c1c504ad013e052806d009d03de1a080f68af30eec2a44577838208322bac58f013e16422b9caf1022a2dd22b6c45908ba117c551453f8a7e1d9422d87628a7f118422b876e8a7b106421440858d4202120fdc57b0a4d05fe0bf80af03f509d66e88ddd04e914560b2815f1691141e023804b08a202740908d1c89f317a42e944f785ee1b5a27ac4c70d7e18d211fc23f19e913ce00e8d5a89db0ef42a44269830609a226dc18f0261134e1a3816888d3105c214435b869a31d20f8c1f108d216bc2da85b10136012402385cb0bda0d84276875b09a60d6a25fc5b309b911a604e85b30b5e137219ac11915e50c7e0898ae885732bcc0878aea843f049408f811516dd07c619a84bf08ee16bc04e847309ba13cc229804b009201142da85b1063e136c2d2823709ea0ae40f88469043d13d6084809503650c7e04e84dd008e011418f4335897e16bc04e847309ba11dc2298047008a13b42da85b1063f1d6c3be87670ee20cd420b818f063d13ce0248047008a2c4c08a8bc689db027404d804b009214542c984e989b632346408517191d136e26d8ce10a32338a26dc51b0a3e33b225fc483097d134e1a6878a897f16d438987190b5e1c7c229834d094b176c24bc7050d8e138a240c6890e0d06f61a281bc88d3067c3ab431f89d20c7c697421f809201146138b03043e313a1fcc26b05990fde1fb83f886fb086c591431f9a621b0215ac417056a34cc69742b98e561cb404e809b0092011c2da85af0e521cc41b084dd069a0df215ac0df03150abe19e8332855b1a4c34e428b8f560c4c3cc424386ee0f120fec33f1a01008e0c480c7021e008a0fbc28b03f9023e021851f00ce15140dd8243011e07dc3698661056a1a142ba4243855a090c3368d970d0a376415c8574855b0abc156831f0ae9108618b8311117d106e237824519f500c61a2803087ff04f419443f98e161c54071871087ef0fdc39080df0e490fde06e80db0e7d0f9e404852b100d0f561ea83b4828b153c0a2854887c70ef41ec43d78496152a1d2c34500f209ea1d1c387072600621cec0091c290dfe01b808286fb12ec1ad437580ba08e21adcbd705ea31d21a8c3731ad10cd60778bbb024a2bea197c5fd0db50cb602e8136864b11e42174321894a11a4217431f8d7a187a167c6750d4d0af615e82ce86032e540b18b5c857b0af45be816316950bce2e38c0c859f0b3c5f742ef89721232171cc09186a05845ae42d58c0610aa167cb7702ca2d1215ec15f02c22cea15dc163169d0ace14e81c504110ac614b81c1045a))) (q (ReplayFast.packedGroup 6 0x1da422a877e836f0d0417440b1836e3704058436d80f20db22a3c4ad14c9096e2a3825a82a3128c0a84b79893e10b2338c03f0ce109a6031826896ef0b1c0ea823885cf0d040ea82e696e714340e783a296df017431b4b6d8682174a5b5c1d51a3d2da620c80dd085634d46a44a158336139212fc25f0b910e6625c85da83bb0e640ee48c1918232a41b48c348cbb230c32e45f98bf228525b3c4b309f51fee1a587fa96cb105c3b247b18032053c19943e387c60c4c3d846e78dce26fa5b1c57b0a952d6e2e785a892770d341a5893a859b025404d82cc82a3054424a4b4d813e2d325abc2950536152a5aac29504a92d4e01c850c96a3355414c82cc969b02641664b4b838609622b9c573023e043c57c40ff819e03fa5a4c37700312d1e06380f2968324741878a00966b0a8c1044595854e1652539ca7306922972586c5490a9e070c46b4aab86320c2c46c417f80ce0f840bf48e391b20d244714a6f869a379a507c9dd11bb0c3c47f468b86261a2a44cc3131131235e2a7858104a91a9e024809b0d4d00c6018854a915b0a941044809862620223bcc313063222b23bbc34b0bb6373c195476b8f021de425a87768d0b1dac22a8776897f12fc18986848cef0d2c1a68a0e84c319dc13085d891830d8c1b28c2e90770d2c193483186922062417c82f107613044184839907e12d441c48ab91560d8c1b48c36915732ac1b28c3087c72cd41f18a6e8f630f8c18c87b090d321a418383090f8521a6407831711ad1d9e18d830b06321eca326c8f5061e273a310c34d04c30d2c50c422984c208ac114821d161917c646e88ab06121ec2277c1a5014112fe3b38a0a86db12bc1ec41bd8c9a2302018c10d068a153c1fa850d0a1e0ddc0eb81df03a200c42bd8581041206f41b683c50946174c2d1827b097e01dc05044bf8d4e05da1b6c345095e0db41d241bd955604bc25183c48063143c0eb850d0a9e00c41a281bd0946174c2f985b100620d142a7850d0a1e00e40eb81d1037a128c2e985f306ee0fd42c9809b0032054425f8494837b0ddc1fa83c5074a0a6c16980bf037900c62a783450952174c2f8850f03ae07440f080310c4216fc2f8850d06ee0fd41e284a90b26026c00c815109de1252353c04703530d7c17e403180f20e9414d82d3035200c2310c34509521a040eb81df02ef29e4310410d868a094408682510a96153c1fa817707920f12310c8690d4d05de128854f0a960d1403c84af03fa18841d283bb04fa0a6c2d181d703a20b4c04a80bf0032053c0bb4a79862629e24b2c45f10511f464b2845708ca1f424b2c96508be1f3a59ec96d12de11643ee4b3b8a5614d44ff45f98b8a0c6c2fc4b3587c61fda598c09706c12b4e189892c95130a641b0477d861624f23b2c6ad0bad1c962b0893885df0bbc54487650e4a2b4c19f82e90ef91cc618989fa8e4b1cc417783130d521c92428c31b10a12a5622d8a948e631d9454482ef0e612cb623287ba948b03bc0a686ad8d5a110a3b2ca450ec92c9669d89ca8ecb34f42a9876495df0c6c3e34a4586262bba50aca1514892c8e235842e964307340ec8018963b0c2c4654b198616231a2f0c3130bc1274618989d095df0bbc5448aef15f52c4e50582ff14b92c1e18989ea96070c6c4204aff861624fa57ec30b0626266a4e4c31313912bee4c1855715a52bde34489f08dff0c4c37f466f862619ba374c6e9137d1ade35b89e695e70c2c4a14aef951226262b08553131109d61418274921714ac29c890a95d7119422b883095d3383c35d84c6848f107426082470bb52b9e18487ec82df05bc2ed4aab895e04ba544c2ef15121b3a546c2ff149d2a2625782ef067e04bc42bc8570aa2155c2a98980890312041b54a6588f610ba417c4b9097620ba4aec311107d237618882ff061e1eca432ca650931200e17f88028df70e344ae40b382a602ca177ca8d05de34f42d78a8884df09bc349c0c3013e0b42289c31911890bbe17785c50d522a22177c8650df60bbc69e89ec85df196c37d82ef15121e3455542ef8a260224432833f0b661a4c5558a071396276c46e8455027a0bbc04846fb8cb6219469e86fa95570cfc46e850d0a1e053c683486585be2192551c4bb0cad2a360a9833f11b92a0617f8a4090cb2a24540865b10c91a4e34981f095030cfc09784af0b6a0bfc5404147866e051c1994a8b87e60f1a544c65b0d7a196c18986f68d1f17d4347838285df1ac41774a819502158c2aa89409503287c2ab893c8d7b1bec35e49558832123246ecd110a1d144e46e85550aae2552177c41905dd07760ee851294f30c2c18c88aa94df0c3c3e145f9942a17e2532c3f309b9298e0228047027129660238045026d29163fb8309134528ee18d87ec81670cfc0594a1586260bfc188880e930f12b421940b382ea05e405981b292ff0c4c434c2ff061e235a1cac3950a19219643485550aae15444af472190ca155c2a8898a8def1c8437b49738976116c24b85d692bb12b423c843491bb25cc2b18a7891870c4c34448bf827a123a457c2ff0622201236bc4550dad21a6434855b0aba2572434ca8b0ac6261a432cae10aba262242bc8570aba15644bf485795a215844c3414999ee052240fc34d1b6d202e14b85a88fe30c6c3f84809863222ca3edc09f06c11eb62ab8938839f073c287478f83a2) (q (ReplayFast.packedGroup 6 0x14fc2a3463f8c7e20b23b6c81d06261f920fcc36f03f11dae22a864c8ec718b46cb8240844b2ae429c88fa8447088c629822b1609088e1118225162918fe31f87631101122e3b6876a810f1064043848a8edb067c0cb88608ed71eec0cd87948ed329841a48a36863f107422042b996ae16042d4421f843e0c7c15c475f874e143229bc41708ae10aa148c2910a6d16761c8859c86a317141f1414187ba0d4209fc13f028235a213ecb0b0a8a2c5a0d1c161034507560ea800a802309f4008827e849b0cf43ab824d06611d5e00c8155066501be00a825100de153c69283f502aa0f123aac2a70a951d163a2884e8ea70c6c18987ee8ea314ac429474b862623723a2c55910b11d062ac8a088e7b15643fa4737816e0f4c6ff4733953e119c413472788c21194421471f88c2119442247158abe288a384c2a5046d1ad62c285a88d5b0b0c10182368d0b0c3c4fc4631905e20e442443b9830605f40c38bba815b00f405682831c1d0c9e35685da855b105c6db84bb08aa1ab20cec37107720ab41c1400386460f842a28003033a205a16dc34f05b60c9a302c7ab06161e6a2ebc0c109f514de59f8b7b02c22e02296c5310a5a24544928529123914c62988537122614bc48845378a5614d448d45318a6614e429d8aca8a5b14b456a8531159914b6296853715b915be0898125024e2be2079c0cb01e512f65ab8d9288fb0b6c194431f823a063c10f831e87e31fb43f484bb0ff107160e2829d040d04060678100836702e40d9437987e20de4715442d8ade12f42eb430386160c4c4c842b5856a25843028ad2856b1814496842d0b9616d449e82b512a211ec18187cc856b10b42e582b508fa255a15ac42d0b66254c302892d0b6a24f42e585af12c612ec15a84830f9910b62f789570bda257c2e685af12c616cc4a9863112a211dc2d8895b0a5210b41c889588c6312ec4af8455011a1a84234855906f614344ac46058c621a144b080f512b218142f6895f0a5216c44ad46058d0a25842d789630c0a24f42e585b308a6254c143848308ee255c3e689510976105c52246858c0a1df2318c89d0c0a0c1c49e46058c0a16d44b046058c62227429986048ccb173c17446318b6a258407a89590a5618162df895a87e70fcc1e2453f8a7e1f5423087ce8a8f25b44bd84630fb914fe233846512cd14763e88b3c8a0f174421743c38786124a270c0391691107e35a848c87a3011c19980cf00310d6e2a8855511d506f60de830f060e2692197ca5105fe280217ac1e50c3634b216cc29d014101f605b83e907a201f400683c4826715f42d440cd8afa152a025c6470bf900ee077803b009607c42d785b3019a04cc2a3871708ba0c443a04133809616cc2d781f101de16d4178803b0d0a12ec39e40cd809616bc04d85b506c216cc0f8871f007603bc2708453008e011468b813302421c5c34283f708ba1d545be404b81de00ec025845b019a0c4c3a040cd819a345c077803b0096119c230845314c6141c38a40cd8076012c06684531a7214fa066c0ef0076012c23384610b820c2c3a98d3b0e25012e3a780ef0076114c02380450096345c332877508ba04e438e404b80761ccc2298d3914c900ee20f82f503e21d3c3938745083e0bd40f880ef00761d2c3b484170c0a110201dc41f05ea1d14025809d086e13740f880ef012a012401d80cd08f21c740d9819f184d03363a282f503e2107c04e843709ba00ec0668049008e1e4c3a780ef008a1cdc16c834705f90b6626d8172819b1e4c04d80490eba0d841ad403b8e8a0bd40f8841f0f261d3c077874b0ed218c420b870900760bb42df8789073e147c28e85d70eca1c0438286a10dc21b1c0c580cd05b21394072832e8e97107c17a8745009611e420f82f503e21d3c188871c8097027421b84dd03e21e4c02580ee8e8b107c17a81f10e650bd620f80ef05ea1ccc2d785b50b660bc439ec2ff0e811cce3a787750ccb170431842f5883e03bc21b86650e9e0bd4393c5bb0c61199607784bb0b5e16d43a882ff0ebd0ffe16d83fe883f0124023804506260c6418587270e7616fc2dd82fd0e8a1d441a386650e9608dc16384090e66158c39e40c7818e107c2214755869a1d52059c4a301651d0e0a18dd28e5b12b419240cd819a031c215449788f20482025c04b0092011c6458be919b6125c396473781de0bd404e84dd0eea29943b4871d090a037c5d4472d8bb6175c17b851f0eba16fc3c4471f81de1dac25d84b90ed91c5e38f84bb0e2d0bd63c984bb0ee90bc63aa84bb0ebd03be077877f17061cb404d80950092011411b823505ea0b440ea82f085eb01245c1872d008a08d411b82c70e6e0bd42b0877a85eb03bc5c1872d03b60bd22ffc2d70bfd1c6604d8049008e347c17e85bb06bd11ce24f849285eb1dfc178c3130e8503be0778049008e0bc40f884b308e61dbc0258bc108722f142418b930e3103be2da875703e212cc239876f05e2012c024843f087603bc5c38c7e85e32dfc17a82f088e711cc12242f183e212cc04d804b008e2e4c38c85b50b5e1d5c3c082f10906166c3b7836108720d345ea42f18b6a1d5c2d7809b0096011c178836117a12e4e2da83090ead0b5616a85c8971f15f42a44b8b8d4211a202bc33d00ad16461288590970f120c38c4b8386320c1c3bf8b7f8b6a1d5a532c4370a7e) (ReplayFast.packedGroup 6 0xef437c8184800f124c24c8007096604f4265899b14562214508804b1485132e0a687010cf636d417f89ac896b16e454689fa895716cc2f044499496154c52a444781260cfc1a085d10b6611b43b6442d86061ba2211c84503361ea21ffc619041a0a942a5433f8b660cfa172c30f11c10b3e16782e4867f0cfc33383410b8205da1b7c31b0fe90cfe1b783410b6611d419f43e58c3e27da1edc447004e12521d0c77d0efd0dbe1a0855f0ab60dbc4fb83130b662b521b7c36f09aa0d04265803b00f6157c2aa85b307b6173c1d085a887b712ac011407580ea0ce2025c33901c6012c33e436f8ab6157c1e585d1068a0d0419e84950926009c22885c10da216cc1b789f70d2a2b521b7c55b06de09141d0c413037d0dbe1a085cf0a9609b42d485e0867f157c18fc753063d0ce61a58dba863f213c18889f885b318a44d6423d82ae1262059c17d016502b6060844880cb019405641a381860ce20d0c12b0365065602482d882930cfc3d8408f87ca023a079c76710d103a633786b68167029c0d1406d830603ca00dc01b0c6d008e0d08a05032a0684502883113da281c01184bb1091008e0d08a050166171c4308a07004620c44f684e500da0524360406d886e06845028a070166008c41889ed09ca1b14360830b0de21aac67b899f0fba1d6c2df806d13fa278c28b831e81670684502883113da03a44ed845b047a281c25d80b2847b06845028195861616ec4cf40e9834228142e0860c81670684502802310621a644f6402386de280c01189f50abe10244dd4023906227b40cd887b033e1fcc01189cb011712b423c80e88047008c4ed836f140620c44f6819b10f606845028423032a12ec25a8a0713c6128c27c83450165008e2dc83db0b7a27f41d086ed19ee20c44f6819b10f60ffc33d8a07004617044cf86630732278c251808b047a12521ffc3db03422814377830b0742180c4cf43db906227b40cd887b033e1fcc0d08a0508b6118459289da87430e840d08a050616267c41889ed033e1fcc0c787470a6622ec02e8b7301f204c21d0c1a10b9228121b7c1a10b2e210c21041a186de17b40d0436f8b3e20b43f942dd82da2852147c4fd0a021a3a11ec3ff135d06860d08a0283930e9c29341a1830a156c32d89ba832b272c4ed8417106227b423085c50e8e0c6c210830b0fe6267c0ca84e50d8a1bc435585c9088603b402e81310182068435681c8834316fc2b74195906227b41b2830b133e276c4e5881d0b76281a059c4090d79008e259883113da218421b84d9004602cc229845b1ae22812059c861106210dc26c80230166267c1858309140a1fcc0bac5ed0b3d02ce4188861086e13644f68a0706de176c38286c7142a21ec05987fb139616d4502831b0e5a1fca059c83113da2184503843709b20dbc2ed87050d8e285443d8175106227b40ca81a106d2067c430843709b2281c011836f0bb61c1436380b3135e351417687030d561c0433d8749027a1ddc19484dd0b560b741ed83fb088619c4147823d0b6a32b431d893482eb20c426c84a310c902ce41889ed142a21ec25180b3067e054c0c7817486df281c1a383650696198c4d780b30d8a1bc42da806d8e8e2814210831b0b7e1fcc4fe864913ea2dcc07c815500da0bf2059c83109ca27b2011ca07106227b4501836f00462814417830b1376267c41b86ed19ee2a8c3014023940e008c24184770166272a011c36f140620c44f68a0710ee008c4e5436f906227b4229845510ee272a011c41709c6129436186c50d821a843558cf7031611a42218441154610b41b780230d2e0e8241bc8370b9102ce41889ed0fe6067c3fd86d7069603744d780b310f521de5bc8391030921864ed85b3140a212630685c113b5210e501855d0ab6061449a89bb1073075c33448319062101c4dd48378a6a196c4fa4831881e20be2ad8a02905b16d4184899e8c0716fc4fe416781c6059a2f0c60305fe0c4c52d45698ad22b742b88ae08ad315a42b58ada8acf178458944f395be2b942b38ae280c3018401e80a509e5209e2a785490542164a411c30f114d207622a84bb09491fee22a81728da7115436947dd93b626bc111c34b1b6d084e11182128fa3176c380867b0d62353a27bcb9517222dd45788b8109ee2e220a0c0970355019e03381408cbb143c29645798cba2bda246c62114b90a4e25c82930919088e10e82228427088c10d82131611096600b825504b20a842bc476f802600240f441bf8b0206fa399c033026d1806300888d01b62712300c0dd01be21da2b6c56d0c0211942338a928e4f1c9c39946018ada2ac42b68463153515ce2b988471056115441b45738ae62bac411457388c218022b7c9fd0a5e280a19ac56f066911b6236842e8a8f12845b64403877a153a1c4c0190712261a0face0907b104a62b98119025207d21fcc76f069a151a19cc29b08050abe2ba859307ea153a14ac29507f101b6157806d06711f3e07681348f9b16cc4644077868a01dc0bd47a1859602f411c479f8f3e1e8423087aa8edb1db4188831b137d187630e89fa8f3711942338a9c8f0329b41a48a528eff293c1a48a6a8efb0d341a58a108ef70d341a58a128eeb24ec4a38349129d151e418876e8417151c105476f8ff6204219ac335160204545dc433582520cd22bbc62114e5151e2bb82388a7f))))) (q (q (q (ReplayFast.packedGroup 6 0xd0425540038682170419e8345000e00042d980030b72159c1a5805f096601841898887147e050c026833880c3265c012887080bf0d2c2e785d108a616e41ae84fb031e017c1908061003a038c33a4061932e21c44d1814302b60bca02fc34b00be265c43881431a92190467b86af0cf2176419480b50aca150c2d5823b1062123c1db854c80bf03a400e814300ea3522026c67f0e0e176a025c9e71a9221fa021c551004501061a58d490dfa190201ec24b0a9900be2c4854880571e3c36e40298286106420f847c804b050c3e84021931e220c0718a0c803b1cfc4384003931e0c4c50c4001867a001c1a2800302b60d0400084710b66170431585b91812159c310834b069a0c4c4c74001800611c40848007068a0d042e885cf0042175c27d82450002010c2dc801d01fa04ac2d98029004a32ec6548cb3163e063403e8d8502ee03a42b38b590502083c0174029800611c4010801d0b6603f400080070682009401e8cba804b000c010801d0b6603f420d83410055007602180010006173c23885d10042175c08484df000e10dc12e845100520074136827704e60134140804107560092020c05f1995009609e804100c2018c0dc804b00da2fa45a18af9014a0092025c62d0c6a365c35f82410096334a026c47108a20fac12280a080870cf42e0862a803b32ec659804d179d000600185cf08e21744010824509f6175c09e810909be001c21b833d003a0194228804307d600a46728be3042a061c0368c9d0c6618d40f386bf0c560bb42dc835f05460a9c6418001165e33a40dd85710991019607e862a8087001c1a080650b6617040214065886e0424122845107d60854030818300da18d469086bf0096019c03283ab166d019e1f080ad19d501866528bcb009b061c030401d800611c42e885cf004213ec08484df000e10dc1a2801d00fa09c41b1804c80c7318c5df806189120f7c27a806c80bf327462d8be303721d8c036404d99a6332c64b818709120f7c26386b90d76360c032806d164e346c5ea401d8006173c23885d1004213ec09e810909be001c21b825d06c6334c0c3801d17aa114403680290c6a332c35f804b89120f7c263401d96ba042409582bb164e089c00e404397d200f624480e8805f130c0304029880e2a1a012c06309120f7c5748269007a2be2010c00308e213442788021004a00a4017836916b100be19e8d6706ca2d72014c00308e213c41a2813b080e00a2012c007068a09745a7807d04e209e413b8737188630ac6108c2f187a06e4110802f06e2018c09a8b81089603240f78c410c9e010c2fa402189e2133c26884b30642000c23884df0b66008409c8045017a02842e0833d06ba0d04012817680430d042d98069000e0cf409e810904ba03f41ae867502ee03a40108291041e011c12e801d160202f40508025857e2302010c16102fa029c05980210c9600943088087079a01ca015c2bf02ed000e190814b051611bc0038345067a097428084cf02b6000c023844b00562dec5cf8063008613c41488b8100fa09c413c82770e6e05f45d08b8d170a2e445cd83dd06e60a0c0dc802f015e04fc13a402b867a0d140ad83410baa00fc02f8143182200ac0a0804d00960d7c15d402b80860cf41a08345007e017c0a1815b052201f4138827904ee02dc050828117e6304c6018bff17ee02bc01581b90162064406980668163010c05887e70326035c03340b1808603540c9806680bf180441080e30fd5000e19e8007068a056c1a0814b0baa0a2c237843700060d746aa835f1af20a6417681ab05020a9c148807d0a9a017c01f80b10286057c300883d185631342a28c4280bf2e045bd8b7517222eac5d0806302fa032c05783e11b41000e28084cf02961754145846f0005012e1a5803f81b6012c3f14003867a001c1a2815b068210dc686829100fa09c413c82770e6e02dc0cb80a10502017c152854d02162e045bd8b9516ea2eac5c28ba1171a00fc0dc8002821702c40af8c35188630ac62683230a8a036c40b40b197e62ec46098c03183a042c0bf405f86ce02c45f98bb118122ffc5fb8c0317f6042c108805e8163018c0af80c9177230d46218c21185e30f4612803f06e200ac17b821101610d9e5c08b9506ce2e420cbc04500920fdc27b40db81b603744d3414b88de0d142e885cf09f2167c145846f000e0d141a0833d09a2056c301861f0c1a065c41f81430c52052c26c8b7a8c531cdc148460d8c3e11bc301833d000e0d140ad84d10b3e0a2c3068bf28c3f0cf4268861f0b3d180e003833d09a20d142cf828b08de06ac05f86030c3f0c4440c460389a205041af815b0c063024306c14312b9180e4ae814306c6300a2cfc28b08de001c1a28341067a1404268815b13d21fe44d98197028613c45f9450188de1402145c345068216cc145456f831e2d9a280c3450ba2173c27cc5d7035613ea26cc0db0c7d13562ac89bc89970c4c31c44b58d1a2822145c28b096a0c6c43f44b586220a2a223c68512290cfe18986e485bb27ac0cd8878830b0c4c4dc40078b82001a06fc2dd0299012e025888901be1e72025c0e301b6204a003c341067e001c02585b3107205da003c185068a174419e8341067e111c204800689570bfc18589b0830b0d0419f804b8b6610b2003c4ab0ab2154425a8007143a0bfc4dc4007800e) (q (ReplayFast.packedGroup 6 0x84a0ffc05d03e207fc07c801883df0c4c4fb40ad815a16fc29840ad83de02b411085bf0b8208ba120c52f0b7e07aa0b9c34b02e508be2978acf156616644b942218a5e16dc10ac31313e60b9c109c55d12f9084620b80e3059e10aa056c1ef1122299c2e3819b0b762b5c1a5816f0b8202b20ffc1ff039a08d20f8c1d905d507be562852f0b7e2b0a0f5c31313e5000e1a7800283cf129c5b6409d895e02720eac5870b1202820dfc251055106ee28382e883730afc16280a08357025c0d84191872e0642015c107026d002e005802a833b002c3954199801606fa0cbc00b1b09064e00584e08323002c1c4418d801609320c3c00b0ead060e00584bc82ff002c5b94149801605220bec00b09dd05e60058b4882cf002c590416180160e8a0afc00b1c050576005821480f7002c03d40a1801602820acc00b19f500660058018829738942dd849503960332077c3430ba5035e0e180cc813b0d1403c836d02f20edc45f4037806e160a04dc4b70339025600583c30031012e1898022809312842e9403b801600ec16082c908020282023ccd718f2146c664404581ae2f5a01dc34500f209fa007c34d0ff5002e007830b06320c4c01d873b0e520114391800b03aa076c39a85610eb101160af8047008a05740ac847f009500ee0af815908fe00ec2dd861b0d4d003e0af800f007611fc52c400f82c203bc0078791013a026c04a8049008e011439782d3060e0adc3ae82fd0b7616fc3c987890c4e052a0b0c0ef001e1e44173855d0e71056652c815e801f0584077809b012a01240238045001e059c3978307042608a43ae8295059a0bf4354834103be1e142a9855f0f1a1d8420185bb02b20d7a0b3c049008a2ddc0b3823482c3103c01d415f81de057c0b0831b062e0c44397874f05ce1c640b3c73903b615843c2416181de057c38e831906261c3438882e70e321c3c0ed85610e35057e0af830b06361c4a0afc75d06121c72077c5b501dd052e2b5837d18dd03be2d782870b6603bc0f882f102960c2438b414b808e01142418136828313fc147413f8a960bba09cc43f17d904ce06b8bd48257319c10d8b1a822b0edc678410b8382143a06ac54901a903f62ac855f151d038631686910705036e2b6857281af035c21f843b1985035e662843d19a502f611783af006602f206acdc304f5034e0698a4d0632233a069c30b060e245205ec50d0179032e22b846111ed02f60e08e13036e07aa05cc3190f2902de1bb838f0a960f1a05ac33d066102ce189836e816321641888a08815f2abc5648abb08aa2aa2056cac5156a12ec56b40a9849e152a053c115021e2bb2052cb71023e2bd2043c45712c902164c18559131501f60a3835c80eb15a427940738bd204ca038c43908762f42036c06d150a158c4c1406d8ac2157c4b0405f93122bea014c5610abe0ad2010c3450052222c2048345112e0d140108341068a21fc014888b10721a72014c345068221fc2af88930cce1a72010c5591125001e23c8d52800316cc1a28021000200a444b85590ab6224c445805f071e001a02fc5b3000200841a28029112e1564449807100bd00a61a285b30042000402f8029112601b4038c1d70d3901b62d98021068a0004014850f112500a62d98345004200042af84091115001e2ac85111125000600085b300be001c2e088c2800f008400385b300be00a43b880070b660084014806d0cce2afa036c021000e16cc014855f14f610242ac8ac0805300a40a1806d0b6600841a0833d00e2297c2af866705b101c62d98021067a102441c8a710ab229a2036c0290286017c01085b3067a0b92014c33d0042017c2d9819b0052059c320867905fe01b42dc85c1091901b66dd85c1143100a601085b300be0d040368029062220ac6a6867480db16cc1a085d100da11b41f1406d804216cc1a0864c80cf0664033405f8b66017a033c46316d1017e0038341068a008419e85d110fe279c4d8814300ce01b4010834100020d1443f89f10336019c02f406d8d62255459189ce80cf0d040008021000e279c4f884b90b72282a032c0230aaa10244df40638ab227e2030c74113f1017e36184e6809b15642f0403f96ae1952010c3130636013400080070682008419e803f0fc61fac3f681430bfa1914351805f00521f9a025cd17026100fe0268001000e0d04010833d0ba200fc4d589a9033611b44d38461009500fe0268001000e0d042e280210ba20c2c01f8999132e066c6a486450d46017c33a80930b3a26442af899a80bf118469b403f80020d1407e8475007e04d2026c34506821704307404b810a34da010c5c1004100961a58024807f06c405c8d4a804300a4000800706820d141898021061626644c9899710e211840cd841902860a4c2dc89a48053174459140218ba20084236833d06820c02010c341067a0c4c1a28873007e0c2c0108d4d0ef1000e25c80248003001c1a28341067a097400085c10b66000c026804b06160c841a485cf0ba2114c2dc835d02b60bfc50589e710fe1d344e780e1028600a42138db5096613142618c050cfe19ec27d8d0b0e6e1c1c343818f180e2d14130836b079a02a414480708097000c02685cf0ba2000422985b90b66001c1a2834100be0bfc50589e710fe050c6da867d0cfe191c383804b0ade053202fc30b00050136001833d0b66) (ReplayFast.packedGroup 6 0x20c2df822f0b7e020c18988b90a5e22f2122c2e90ba210ca120c31b048104060128089010609341128245020200940ef81c7045109063df852f0f8104060128225048a078c04185bf03a60904076850d03be09340ff81010c360bd43aa835e820314341c785c103be0bf4080851502b60994140c2af0a9507fe35481d303fd090604185bf004a09041c7835b124214bc48c4277802a03b2126c0830b7e0094120838f02b608240e080830b7e171432e422f8a7614cc18989fe82b7025c04f84148197032c1264083881e020a047c659058e075c1d78238811706642a54083810600943338025010603d404584090b8a1db4189856315dd022e0c48083804a022404586a90b8a00942df808b0502143c2e0848503be078c13b8409035e020c04781bf02b5023e04580250b7e0a040d780250b7e023c045850f03a60a2417e85c50502170424281df0a1a101420983af045e0cd45868b511a5a02dc11485650f8a1eec4b987b885130acc456854a811f022c354808b0c36022c012822503be2d2c0f185c50812020c2df8281035e170424281d301da005413b815b037e143420286d90ebe0ebc04741bf82020a420adc31b0f2a14cc3d2408f835e0cd40df8d4516a22cd40ad8595093618c404742818d520bac0e9850d02c207fe17480f9067607fa076c1610a19022e1a880ed004a022c122c5bf004a1704286837b048a171425f868b0c7a2024046c4bb011a11a2076c5c501da0f8a13cc209115a202a13bc7270a6609dc13c84670f6d09de2308b2c81db0094076824f872211e421840ed8b7e03b42e08245849e091422d8278849f118422b8aad0a6623da076c40501d90896287802481db090401280ed001603e420485bf0a1e093c0378224849f00943c781fe842b082445683d683ff184c0ff81ab0351056e2ca815b1a8a0852076c0250b8209041c9850f03ca376c085824f0a96159413b80ed0d1509e654f853311e1091654b853311dd03b612280ed05fa0d1c11780590b8a12fc31e827f101109de01285c104820e4c287824f1bb6152c2c0856503ca042c0d480ed048a1a2a136c9b50ac624ba122c5c5097e18f41228808849f102411242418a1a0092112c5c505120cfa0ffc209017a06ac09841bf8a1e06bc17e82b11181023e60d8cdb19ca322c65d8ca519d60ee4047407b89762852035c40d08020282014c09903610096012840f0b7608940358b03044a01ac0ff802900f62c1a035c22500d62144112806b03fe00a403d873080d701ac0df827680d706fc112806b04820a3c22d84bb033605bc18d828080d707fc03584ad164501ae0ff81bf044a00a40d785c7049e066c189866d05ce11ac049831b102a1f5c40d834b00d630d45a78d55010106fe0ff872d04da170430d8225004a06fc22d8212837f186c10984bb062621e42048a1513721b2c2b18555037e24c2136c1ff044a170413c85c70d5200a413684bb062626b423c805d069604ec0c7816e84f3171c2e0802903fe089413684bb062601ec16e89ad04eb0d2c0b7426d80520c4c03d89d683ff08940ff802904f200920ffc22503fe21440ff822504da08942e081ff04ea0904145828f849e1aa43a9428b83360c6c3fd82818696205213fc4bb082e0c9c0b780ed09b509e60c48b0284ef089413ac61b0ea509b618d882484d321042308824844b07fc29580290b7e0c4c3f882e7063615843ec41ff804a062401441bf837e008a0c4c05d018f1ab4078407b88f207fc1c28430805300942078025005209b401485bf04ee009420483470b8e09e413a84a50b82031a014c5bf005201ec295853906361efa03dc31b050100a62dd80290b821aa408480250b7e0bb4396807a818f031c13a84bb04fd031e48584bb044901ee13b85c50c7a202425d85c70d1609a427184a5082e1b0c36286a10d56062406340298b7e00942dd82770826102420281b10b821374014807b04f20a3a014c0250b7616fc20285c109ba09dc20981b108120a2c014828f84ea09fc25d88aa8517009407884090b4e0ae436741e9802e00340f442898aaa1082141c54b0d9d09e629585390abe23a213bc27704f109d613a890885031ef4299884a84ff23e42998ab284f3245c2998ace84ef14ac29c891e844b1714295822484eb14cc5614273885e0eb4219427180b20282136c35901e109a62e2840f097e20244b9863c84c3154c21041f997161c020c4c189088503c620281b4818f14dc20b8469018e110422180f10d2e07e212eca9515390936477845b11e108562498d67042908be1a980a0842b17342d441b588260282012c0250a5614d42df85c50a5a0c4c59d82e70ac22612056c561126d00962e08215049a16ec0da821511222ad456b80ad157a1304012822f14cd02b610a80ad0b7e1714296825d07ca2dac4c08563080e2a0a12ec215015a16fc2e2852d08fe0c4c4fb82e71302155c568825d05f60cb212ec5c50a5a017411b823504ce100c2b18a7e83ff07fc19642158b7e1714296852f0429093e18d87a284830c6c41941b58482171435481b484831aa43a980ad034e11fc06240ad84821aa4056424d86362132120c24103dd0236350808c848302b43548240848b12ec5b242138626275a056c213015a08be189861b13ed08861898878842702b4109861b0b8a06d618981b48427090417385bf0a5e))) (q (ReplayFast.packedGroup 6 0x2d6a00fc2e906760d741a0834305be083c06280eb021201740178067050e11fc09d8137004e03fc0d2857500ea15dc5958b99181e007c06480550c12357c0738163006e2d8207fc2e9067603ac03385d1064a00bc07a80c506820462033c2e901d6017401783410686019c19c813a80cf0ba41a180eb01ea006c01785d100ba0c9403385c2818715842ac8978805f03ac02e80c505d20d04017841102b2081411b8241039100be17485b106820c8c17480c303b20d0c075828f01ea03141a0833b005e0ddc1e7839a818703ac17483410472030c1ba40eb818a0ba419d835d01fe0a1c1d780eb022606942ba80750aee2cac17581db0e8a047c5cc4113822603ac17480c501fe0d0419d80f502330bac0e6811903260a6a08cc407073903ae07f82e9018a0ebc1438341067603d42de80ea81ff031417483410676173c07f80f50b62172c1d8811910ad03fe08982e906760d741a0834301ea0c9c08e831d035e049c07f8dad05f5049e29f81ff0455047607a8113018a0ec40338484822703141748341071a0e4416940c585d20d046878857018a0ba42e785cb068216c419d83b30231043e087811d02262dc2087cb7d021e2ed208cc22f0a9616b4180823481ff2e5408782f117aa03fc15d40c585d20d0468782b7018903ae144810506ba029413440c585d2343c1a08857065e0ba4687833b06820d0c2e8843304fa03146d6805d064e0bac0d7835d046203ac0138295040e049c08c8bb481d706bc15e835105e20b8a062c27d05d217442198d0f06760d741a0834305120bdc1a480c5026e00a40754349835e036c1a742f7865e0bac0e6827d05d20d041a1833b05ee03140d582ec85ef0ba419d83431a1e0cbc13e81af06920cd4103c20705ed0d46178879e869f0bec18e434984fa113c1da427d865e09f42e143398356344c105427d85d2343c2e884330766019e174833b06860d0423a832706ba174418e80a507b60c6c033827c865f0ba4687834110ae0ba419d835d0686174419c843505d616f41a4805d046206bc197434985d20d0419d833905d607642de85d1086a343c1a183b507d638241a480c5026e03ae0d580c101d50d261ae81af01b60a245ae82fb186a2e540b2c1650c090ce6174833b0682174421985bd090a017405382370b5a148c2a5402f805e09942a742d18ab2158443640a796ae030c16840a5814e0292194c5190a2e31c2172c32901fa2b5212cc25905c90a5e4c482968537209c04f82ec8133025c04c859284830a6c16841259652049461c422f84820a9411742418b260904105432d8cee1da2193c32707f10a5e0d28afa847301741ba82970469006e02e84830b6618dc060801a841b08e410682348437153c10d854880bf069402f431d8e8a0c2c18e40878aba021a15bc40705a50a560d788c085230a44407885b0f56037c4234291852a0a42134c32d063907fe134855903fd081e15b820710aa14a442c42078a6a081a197c0db11810cb6185808584560212194c55b0ab22a12148c25f05210c9e18d8576864706943904321857203c214bc29705a10c764068559100d0c06133823685f72c9c0928c34844f0d740d783f9044e0af42ab87a685c70b8c30242f7909e0c2c40342f5852a01b2179c8d70a910bc618d8309110d0ade1ae81af07f230e42118559056d019e2ae85590fae25244b4897112ee019c43542ef82b60a02176c25505010b961dd854e80b7016c11b42d990ca1252169c2d30aba156c2ac895885a70b4c4c0856315050b4e2af856112bd09f644b8aa9158229c442c8067159108ae2ae856115a9089e3e487970f961f543e980030fbd087612b854a84370a8412a4217843a085c10d8b1e843b2c441138c6a825704ac169821d04f904ae115821b025632442a28c8684fb09f458742d396662c6c2a28b38859f030420a42c98946174a145c89102862af20d2c30b034a0b3c14582d306320b24469428b86160a2c18581a505a60c6417388d2859f0c2c0d282cf05a60c6407a88d2859f069418582ce85a7069437542cf9492157c50f41a5834a0b3c07b830b0632155c07a889a859f0c2c14581a50b8a154c17380d2834b0c2c2e281a50aae0b3c12641a58aa62bf203bc1a500ed0b3e33381768397072c2f342b18562270c22d89c6859b157449f42c983b619a2106c29704190b160e182f485270a4c1974201840208d215ac4490ab20ad215bc69b0f46067c447428f88f20314060828e856b154452442078ea22132085c2a50216081a043c0871532119441a42a3856a0a8c51442b588c2116c51342b188c2115c4ea42738ba209ca157c24901e10a8e22b8a2e85331dec3c0420b841608da12ec70b04b90a56012830b06360f9a149c30b06262672134c79b04d10a461858810851f017423c81b102750a2e145893f0aa62502145c5570ac22922144c3a10ac21dd2126c3131255090604c82d0845f0a6c11b417d87161432080c54b0a9e162c1e2408382fa05ea012c5bb0b7e020c29780250202143c0ed8667062615744994083804a1434080850f03b6199c0418313126e0e3c112c563137907fe38f8aa108ce20a2080c101010616fc0ff80830b7e0904080c22f004a0bac0e9810108fe03b428680f9075e04da0ffc53b0a660c744294101844a04040198dab004a089411781d30b7e14340ff80ec845f) (q (ReplayFast.packedGroup 6 0x172404a80790ab201fa025c1310aa6012a098c181058e031c0128073081203242e486f50d8e157c18989b5026227020c0c0c7019200942e486f50d8e032a063c05d018e001c04a41638b8a05462af816480ef12b403b40b38ab202ca03fc31313de01fc4e641198d4219cc366850b0cbe0b8421286e0819703242ac831313de076443e40c986260ac204ac31302c5024e12583a480a301442a440698946054404a404d81960c54158401d80d2007429a804d00361024677404d803a14d403485c50812178200ec5c5003a024c00f804d081201a2049c5c51556006c2b3401d8616007400d8561036e046200ec30b00d203242e281a70af2007433784b91a56116c049818083931a641b2825e803b17140d38579003a19d20d3c5c50ab2103c2f040c98392069c00d80c8834f069c0e4c069034a07340e48a79007a151a0e4c30b0b8a01a400d840b0af2007433a81a5081617540e4401d8b8a11842e486f50d8e00740ecc19b09d5073618581cd0036158408c41cd8616158412641cb998e147c63b403d877a168401e806a8007000c48140ad8ab202b20e4c3bd01260fb423940038006237a0bdc30b0a2502e618d80b880d30c640bd8068834f1714026418186260c2c4ca417b8b8a006c2af842c82cf0c14151411d8ac204720b2c33f0dcd058e2af84d4823b157c496411b823a046a0abc3450591052e1898a3a828b0c4c0914131936e01ec43a41258632032a075c12501d5049e1f78e108247048c1128936824b15742ad893c8247156c2ae892c823f174c0bd81a70be504762af85611139046e451856311cd046618c889a803f16ec00f403380661f0c47f845d121d044e20784b0803f186c00f4103863201a200fc6a9003d040637986d4803f16e400f40ff838a152a075c9430ac62882073c55d0ab2228a06bc0d714f9007e0db801e81931564677407583be19a2034c30b0abe231202fc069114a158c475405586322c62019c03308ce116c3dc403391ee117c3dd401f8036007c17482eb0ba201d4064805f006606940758afb060e15844a2403380361dbc2be8055029608740198107000a04c202fc05f0109032606484090192039c0d286f68193196c00d80c900cd03d622a8a2c81930c64033806919dd01d603a840f056d01d6207807506320286203806680eb006c03a81a501030204492407585d20bac0a280c9099a0f0403a858d0141032620382eb05d2051400d85cf03c6074c13b80c881cf17a42be854b0572039a075c1a51246155c45340e784ca143a06bc45514ed02062ae88a680eb02042a5406780ce25842ad898a80d315742ad889c80ab006c03481e908120152034c57d03a6152c01bc075006e01a2064c10107e60b1412d85e680ab035c02a407580ea015200fc01b10d21d9c00dc01f003616bc00f40878c2a17da00fc01f0812021a00fc2e7003e03d4042401b8b6a006a050c4110141021e043801b05ce03d400f80c58b6a01b2061c62f15b1026e55b8aa703162b1a043c5af003e0b9c07a806c810317442e781cb0929019e2b1855d151d007e173801e806f0efc2c58548803f03d400f84090d9e007c033801f05d2173c01b85a880eb102c20080cd00d334b426b8e2480ab3424179405396aa01ca00fc01f00a6114c0dd405380be16fc42b861b00be007c02985c10b8a021c28e405385d6073402f8081003e114c029816704b20b4a029c0f9026e02f417682fd054e0a7c2a5401f803e0444169401f8d52186c00f405187f6209a00fc05f03e20094028885705a60ef4250801f0435014602982d30192129c02886ef0b91014616986a10d6201a4028855d154a2af4145805480a325a44b8886b0a7a050c1bd8051076e07d2034c6b10d4215642b0807512d625d402ac0510a7a0edc1bd81f480a7017c01280c90b920b4c1e588570a821bbc37a86430d421ac43638055018a026c5528abd0516224429e805300a20dec03483b705d217441ec409b8aba25a44b8886b083214f469b8143142a123c016809a80ab1bd436380c300aa13aa040c5bb00bd01d616885590ac2050c4ba405f80ea020402f40c9819215642b0894a805f00bc67a40c99292157453340c5958a15744bb40818ab201d657f855d0d05017e2b08af280ab0b440cd80c2805f08ec201402786c20cc200fc0130479006e07a82e9004e0d0c1a0801b00be007c17485cf004e01740178075006f0b2c2028036805f0ba41a18341003e009c02e801b00be0d0419d802f039a080201bc2c302be16940cb854c804f007c07a8409003e0ba41a08343004e0dfc19d85d1006e0e7402a82870b6635c40d781030762087c17581cd03260bcc11e8157044d015601b8027073a0ba4013801f06760d0417581cd03260bcc02f403784e60ba2013c01f0812009c6b883b3003e0ba42e78341006e102419d82eb1a1e015403ac5a90e12082a02ac5a504ce0a0a013c01f1a1e00dc174834106860cec02a8027081e0d7414481af05ea33545cb8b5f1872048c0b2402785d20d0c19d8341006e007c6878245041e103c16f83b3090a10dc144845305ea009a02acdfb0f420202013c1af06ba32fc5cb8c3916520494016811b00aa0a4460686070302009c6be8b4717b1019e2c080f0806f0ba42d8801f068200dc0d282eb03b60a5a01bc33b0af62d8c5ad826705d500be2bd8b6316aa) (ReplayFast.packedGroup 6 0x1264518319130500ee451855d1225001e02b840f0b8216fc00380490b6a0f8c127804d00ee01fc01d800b01f214341bd84690d3e33dc3c7863d00da16ec25f84bb0bb61dcc1a38421042a0bf203fc809141d01de345864c809b18f4026876b141d015e02480070b6a015c28680070b6a0e3c2ad816480db02545a0405780ee12d2025c1ab025a08240d44049800e000426585b5000e000422340078b82001a014c029059d001e003840f0076199c02480250b6a000403f806d015200042da80a08093001c20780490cce00ea024c0010b6a02842df85d50b6a000401d8ac7156e0c7c566805d01360234025827f01220d1c06180490796015c080409b80ba1cb423c80b2800f00ec33380010b6a0f942da800700020b942ad8184811b2724553404b84ba11545534007880e012c00386fb000216d41e585bf011a026c050c5bb0c39026e000807f00da0f9455187010e061bc4024802501921722024c6a113f21e1c3c18aa70136115420b8048800f012c2da8001000e01fc03680a1004a088406489c90b92105c37a82d50d8e038c16e84ea814327e44498625154d02360f58acc80ff084c55b406d960e2b1a025c03b0cce00042da831e807700ec207804b028a101c01d404b8096103c01d404b807616d4050403b8b6a0234025806d007602ea025c08d0b6a012c03f803b881200ea046c0bb015a02340c4814a815b16ec05640bb818a023400081ef0aba350a056c5c1015a023401280bb0196277c22d80890b92274437780d9882e035e35086610851032e04680ad0176009404480c90b921bb437a8cf70d8e045c32d826c818b02ec32d812281770c4c04640ad811a00043a98d4d00021cc4012831313ae02a622d84bb039102362da8001011a2b1c4bd850d071e158c53e408d8b8216ec2da80a9011214341bd838f015a02342b18a90811b14341bd838f015a158c53a8a7701ae0232056c98d12de25b422a808c815301fc20480c4810f24e42ae8a0880ff01fc2da850d071e019a03fc5b5010901de189861680db0c6444c404f839e07740be80188097208c49c404189760102024c0d901ca0b8423481410dc10106271816d0cad00062da804b010e00040db85c10b6a0004354804b0082007c30d856110de25ec4c6896f12da05c44a640418d52007c30d85030ac221bc4bd898d12de25341a5819b097605bc2298d5300d900ce245890f125200cc47f817311c100062da80490002046420581508077158c0b240018b7616d4000811b0092012c020803b0b82098405d8057027a054c1a3807e8077170402585b50002012425f8041023618f408c80fd0a0602b438286c70abe26fc027803b04c1013e4ee84bb024a138a020c0490b6a12fc0258001023621fc02085c10c7a2774130825100ae0aa41a387071b6d010602585b5009218f400084bf0b8226c41a5887f0336277405684bb0ff61c040b789cf0d62114c3a1812113cd00062dd8001009216d41304001800216d402484bf0236012c02080bb00ae04f40a983470ee2091c2e0874a8083170402485b5097e18f408c804b0e960c3c470811d05ae0d2c380867b1b7620ec09e823b16c6247427e86e1082e107447a80cb120900ee03b803b0b1e06640548190800301242da811b0c7a0004130804b009216d434e84bf0b82015c1a382510e9636dc1548706800301242da8261009601242da869d097e046c31e8119023e157c0b2804f0e96000418788e111ea24140cd80e309720102027c30f11c223d41a5804e823f01242da84bf0c7a170402580490b6a1a743a5830f0976238408e819b06961c040b786b108a61d0c0908904823716d4025811b0e49047611188e0823701242da804b0ac2208a08cc04b0b6a1d042da80490096156434640fd8b6a01241f140c782d20d9436b40b18286279a057c16b04f501262da801b009202bc2af84090ed902be024801b00961564058409d837208da024c0490b6a012c043c40f080e03f2024c189010d00f60fc875a8003000401e8048810f16d46a680c7023a04c42df805d003615641bd804b0a0628245648aa915ba2aec05784fd082e047c08c8ae5010e142408d8a7105ae084436488970d6601e4146809d1581046625d827f0a0a14241b281190509047e025811e826316d42ac80c70036012c2df8add1a9a13f40258aa91592282428180af1576105c234869f0d4a17fc5388085010e1b7c08d805705c2134c572412593e217944e740998132090208fc5030109032e24f82d8818f032c02e811f018e03c208fc007023b012c2da80fc82370d5402b40cb800e012c28180c4815b282c4f889dd044626c203fca0b13ba091c4f3407b87e2138c3f6404b80f602b400d804b06360c642b087ae80f71704056807f0096032c03d85590ac2006c18c840b114901ee35485c5003e006c0258025024a172437a86c70ac20c64454889f114201ec42e40cb800e01fa056c07f0812012c18980ac80ff012c03f801b0a060c6408d40b39a8e04ea03fc04b06260472025c1b7009601fc20485c50abe1db203fc0b30097012c207807e818f080c15f8236812b0c4c18c88b880ff012c20380948097170403f804b0812058a03fc5c50096058c03f8345095e01e42dd811e80ff009402585c50c7a202422d85c90dea1b1c065804b000e058a025c18900960d1406380c9004a)))) (q (q (ReplayFast.packedGroup 6 0x39405187b70b661ee42da87b301ce103c1a687bb09161fea03bc0770f85039605080910ab21ef2051c0a301ca1f0a051c0a301221ef46b885590141039604880770f79035e07287c2812301b414380890f6e01b43dd85b30f7216bc20b84550f8a035c04840fb8abe1ed2050c003020222f2001c00111aa049400088d501fa249407d890d090616bc49385b311fa003c47986a90c36125c0018866801f0d3400780a10559049618487c0824300042f8411f800205ea08ec0010605046e000866e823300040de41178002188a08ac00112fd038e0718a0881d3000407441018002194207dc1010f820c2407d4101835a249407ec00119dd03ee00088d481bf09ac09385a8809f037c02789ef0ab227ac286838f0ab626da027cd710906013a06fc0010af1037606e8001119a0bfc45a40dd80020c1c187899881870cf416080c281b3038416f801b01ba2492056c05d00d9028e23b847900d901ee03d80e50b5e1fda03dc07b014603ec3fa40a3814601ee3fc811901fa0a1c03d40a38ff2037c08c87e501121fbc1438101022a045a03dc7e70fda1fa4056841700f603643f7811b014610a208dc38108121f9206cc7e901b2024208cc0e50fed01ee03d873d0cb61fba03dc7e70fd202b42ea87ed0fca01ec36186a10da611a433087ee822f1fa43f680e50fee36dc38086a10da61f9c23b80fb1ae21fd208ac0e50fee16d41a687e081fb03942d987f681f702242ac87ee81f32d4c28740b788fe02da079c0010859037618380ba818f17b404240bb8002268c05d8a4d000203dc4a285630092288a05dc0010092000438a404f816e0004457804f001202dc573404f801202dc00d804f060e1eea027c309001302dc00080f3001222bc4cc831700362332004c0f3001202ec027800106220c5c06385611255031e000801b0ac2226a05dc0f900360c5c05d404f80da03cc00080fb009e03cc2af84090229013e02784bb01e611740048001033e0c440b783470696156415a89a10b22285a027c06d01e616bc08b40098002031c079806d0b5e045c06e817d0d520e540cf8311062e264c2f8804f039e002408c87fb01f904661a3834b0292263a08bc00106220c5c4d2801b11b1037607980dd022b000418883171322006c46240dd81e6067c06e41018b6601b206ec06d01e6000406e80fb86220c5c2d989950036232206ec0c701e6117425d816f00020c4418b834b0ac6155406e801b01ee226a06ec98f1256043401140c780da16bc079800101120c4407d899310e2269406e80c701fb16cc4ca40fb81e60c5c2d780010036231c42f88d901ba031c3e640f980020c444cd40f380da03cc23b800101e635c440685590112201a079c001016e20143ff80e5101e16bc2d98811100203cc403855f0ab21ff4204880c81e712ec20b845509c6035c36140ed875e082a073c5af0f8903962e2806c816f0a1c036c0b700d9038e2e280e18002178206fc06d050e01b400087e10b5e1fe42d987e91ae2114c2f687ed07e2207c06f87010f3219ec35881fd1a0a1f8c3e38cf5047e08ec01184030a9e04543f540db8ab202cc0db855d0ab2350c2ac855d0036039c000830d127d003600b800d03d9034e45c82ff11a101fe2d7801e800b16cc03f850d075216cc07d859b010a1aa4002861281a3121c68540cb8562049202ac0010cea006c02a40c985fe22c2062c0011ab1030e124827a817b000406940bb8f7a000418488ce817315d41528619050102de00d807e808b011409940b380022bf2056c45908aa1fb2028c051092502860c787ce813710e421f8bea811b07840c6401983c2074400c408b800229e2042c00102ed01a60008084807300e46c8803503a201a2042c4130dc6143428783e9011a021404d80a10386022a054c8b305fe2322050c3a703f60eb41f482430326028424a85cd0641028606780f108a20ae42f685c2813707041ff819516c5025663f843b178102361f4850d048612442878085081e104c07883ed0116094c0c9844d01a102162f480851c4a15f40c185a8810b0f24042401f8002007c0bb4085878e2a2c1fa8dcc80ff0004079407780020072038c001028d01b600085f880af0004149404b838607b400d8256809301242048a5a8093196c2ac8a4c805b105c25d84550eb600f43b287010e061c1435086ab0d8e062c22084e5005a177c1cf80e0808b01c4022403b94de238a019c5ef03cd0096009800903d900062e08000800f16bc00f40018b7e001c35480070b6a000407b8025080e103c03383190036017a012c0070b6a007c012803b00660bac30d8135026e06ac05e81a88077001c00085b5003e009417581d30c36006c02580330c261432019c0070002009417581d301f203b2012c00705d2173c00082eb03c6074c30d85b5003e03dc00d81af0076121406d80250a1a0e3c6fd803304f20ebc1148b4d16aa2d4417e80f1034606fc15c80b7017204ac44a403381b612140d781c70066012417e82171aaa35b2024cd57118100ce0e380db090a06bc17c88c0804b06bc2458033004a312a01dc3910489000601d80070b6a007c00d861b036e103c000804900ae0c644498ad9156e030c56382ab1b6e066c240405791f224244318917122a236c25d819b08b609d201dc007036e00ea026c40705c900ee00385b50002006c01d83190109) (q (ReplayFast.packedGroup 6 0x7432d8051003600e2028c0fd0b8a014400e40578926000a02ac0010dfd00fe2af80f2800b121c0028156806700043c5401d817a006c07740098b8a03cc00d811e800b000c019850d0722007428683870012173c07c850f000a152c0e1803f030e099c02a83d7053a0ba402b81e480ab152c287826500a3199c07b8084807f00142a5829f06be143428780050a96070c0b085cf00e1001600280011b1500162868387007e00242e785cd01f2143c028840f0afe01a42d185810a9e070c0b0818704aa12642498667042a033c26e80050452111402a40518a1a0e1c00485cf01f201440e78667030e0bb45ab82a500af02b411b4055825204dc06b40518012173c1748084807f0ef42768403054202ac1fd85dd00d6209a019c0030b9e03e4286850f070e000401981cf0cce05fc02885b700aa149c2a58205007e099202ac6670a4615ec053805b03a901461d485210a4a152c2e785b7046e099c01fc15500a100ce0008003007e1d7c019405180fa061a01fc10b01fd00ce32d80010b7a07ec29385870b1200cc01f800900da01640ea403f807e08a40ac82cf03ee18dc19a8090806702dc2db81fb0be600262d885af011a173402883c10066173c081800900ae143c32d85af011a173c07c82e900a9015e32d808d00ae120c167813a80ab376c17740098066196c04680090f1e00e6016805e80130f0428683870b66196c01985af0b9e040c07c850f02f20024030809709ba0ba401c805503c901861e085af011a0bb4138805781ee023a01dc02d007500ce07d80f9039e199c00d85af011a173c081850d02fe16cc1c380090b6a16c417683ff16ae08dc02e800f81ca01ea004c5cf0b9a061c36d85b50065000e00180090b660184080806113a600044cb812500ae27840048089138a120c031800f009d018e0d6800880af015c033805700c204aa02bc06300c2015c00d855913c9009e12880b50eaa009a02bc55900ae018e0308063005a0c24051406382ea0022030c2ff0002002403080630ab204c2030c2ff0012000451c80610cb6156c50d406381f6049a030ca39011a28f2004c0e90007018400181750011000e001855900c5018600d806500c1018e03f801b00c5002600d802d00120c2403b407f8cb601fc001801b0ab600b447240038036000a03fc065003602340304067803600b409640658002006c0168b1c800700b40014063805a2402030c02d1209015e01680a080ab092c5ab827a809b0b04049404981ee006200ec5af0b7601042f5804d00aa012400e800701be02ca02ac04100aa001c02b840f0245015e02a804100ae102c2d780070cb6018202bc04100aa16bc003865b0816036c071405586260136026850f00fe16bc0208055009a103c0eb806680ab196c026c055008216bc0264055881e0102024c4a91a0501062d7804900aa012402080570ab6001c08e4041809216ec0204057809216ec02b8041834a16bc003804101c1015e02480db000e16bc2db808b0092015c37786a10b76069405d850d06f614f408d40578cd6015a024c06300ca16bc2dd804880cb01fc2d785bb00c6288c032855b14b501962d785bb1446157c526866700821bda031c2ff0b5e001c03280e3010e018a05dc4ed0bc602aa043c07f0cce16bc0328007010d01962d780bb0b5e001c03f806500e70b1c039408b8b5e022c2dc85af000e032c2dd8166811716e400380cb0b76030c17f808a818716bc2dc8007019616ec344408f805a0482023c43902710116022811301ea011a046c50d0bda0eb42e5403586ba01a45864019811e0212005c0010cce143c04680970492030c00c801500150066073833d00320cc403e814f081200d2046c08d01ce16f406380e7067a009a046c50f0cce0cf404680c506620acc2df81c4811b02342d880df8cce0212046c33d011a002c0a782af066d0236286865b01ce02340008b311bfe030c1b0408d8a1a0e1c044865b01f2143c19e878f011a0f44075860a818f031c06f40e781ce03c2037c06f0015044e097801b02262762097c02d11f5044e00082ff146503d619481ca81d70cf4089812e8177001c0208001034a1eb4011408b81ea28d2020c07f171e01cc1f4819c80671f6c26e402d860e0c3c0168319017500b60048001090635c401680330cb6292c02080010ac206dc4a14033801200cc0168001090635c4525855f144100ce0048041000203dc2418d7101d500b602080010ab600b42ac8a1d0aba03dc49e402d8cb6022c00080410ab600242d88559148e15ac0998a2b0b6628c40168a4300660b32045c55b0082001c0008a250cb615645274041861e083c00080fb00f6022c4d185b1090601fc4ce8d71134a26842ac899b011216cc0d68993132a013c22a80408117083c045413388f606ea098c175147904b600088ca825700044cb41278002200a073c5e901cd049609280070b5e03a2092c127024a27a2093c0010036241c1838a40824b00045404117817e057a084c40f009d040e24e868080e30554038410181f601ea07ec0fd0b8a157c08e85590812038207ec01b0202156407e41018002006c204810281f70c24084800881df02cc08b89f8816302c44d840438086038a073c2c10d69039617f8008814701ec00d8091824201de07280d7012217b403b84af01dd024604880fb0f7901de04887bd00ee) (ReplayFast.packedGroup 5 0x7401a8007006e00940838007006a006c39981ed0382354201bc375003500d60008003001200c428686670cb6056c13780ec803f0d740228299065a007c27440039ae2000a019c5af000500c66938002805f120c00140278b96000a010c02d000202a200ec5b30005005e0168001002d006e003800e8033001c08c40178192231a009c013004a0832003c001000616cc00380170c360d7200bc003002e120c33285ca802f00b400c801b0122005c17540198002001c00d861b0075005e08280a504c6043a004c5b10007000c004802d003201ac00b801d0abe008200cc02d0032158c0104019805a00640284009881201ac001c55d005e00242cb8027000500be2ac801d0ab600bc001801b00ea00d2017c559003a199c08a400b86f6002a013c01b005a01a2011c8b705fe233a010c02701e5006600d8032801f03ec0074017811a0122005c4550079001619e81468007001400180550ac2158c02040038006019c2af80188007102c00b805b0042000c027803f0002018c0a687010cf6002c032802f006d008601180530085000e00280210006008a010c053000b011c07140038072000c00e85610abe0154033804d004201e42578401010601b2001c01700b600e4044840f0cb61434030804f00ce0dec2b180550062043411d806506960164002800280b30e64380867b0d420b6c29e80630b82179201bc00300e2011c07180370046014e2ab855300aa006600c801c806f0194029823b006e152a029c0650696011c071832b0cfe1c1c2ed84b90211011e2ad85590083019c32d801c806f15942fd8036807f12cc25c80ab000500de0008062804f006c02c401f804e00dc00f8218806f145c04d4027808e086421d8cde803f025421d851919b9005e00b840f01e2027c2c283570b72373426b840f008216bc24b806c802f16bc0138023003e005c06680530afa15241e080cd04a606d200bc01f004e008c2be84090b7203342a48037002e342201bc40f006d007e013802300e6007a013c027000e155c019c00900a9009e00f86670065002e0138409001601bc01f400b804e002a01fc03f0039009e19e80071a3e077c00e8001004e154c0114035805a0162005c023001600ce2a9801c8047000402f802d05fe00d400d8022801300240194071801202c2035c00901b101a60048080804300240104067801226fa032c0091361018e00489a280c300244e7405f8012295a02dc0091415016600488ec80ab002449c40518012229a01cc00910fd00d6491800981fa171400e865b0012158c01a805100a900d600380510002069407e85c5003a143c30d80390cb600d201cc5c501fa))) (q (ReplayFast.packedGroup 3 0x141d383d5002a00aa002c01d000200d402e83b5000a0e740154005801a001402e83b501a203041fe83d3000600cc0048027104e15d42e78011013a08b406a4005806600c400080270b9e0034002800906621864329805d036500161ae8b310fb605745448005015e06c2006c001006200cc009800d06ba2cc43ed815d027e06c2006c0130036009c2e78001003a00d40048003001a0cc4199861903e6007c1198693022d007e399804a8027006c0008009000600cc04c80b91aa1003600d8001003a00c401a8009000600cc00380250d2602fc6fe84dd0026007c715805d001a08d2009c0070342004c08340258002) (q (ReplayFast.packedGroup 2 0x42005c007003a0014010800d011200c400b80dd00161432009c02d01a500460168022801b00140198018800b000400e8005000e2dbc00740058036009c2e6801d00620024001803300ba0304006800500220ff426e805706f20f3c1da401182b60fb40cb8056801b1cb40888028800b0004004801d00ba) (ReplayFast.packedGroup 1 0x2001c017800e800300040018007000a0024009802d001a02842b5800b0ab2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22466 : (runProg 6 (evenMask 217) (s22466,get4 s22466 0) p22466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h74 h79 h89 h96 h100 h104 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s22466 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4804,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z947,Z5410,Z947,Z947⟩,⟨(R u104 Z2059 104),Z7347,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3326⟩,⟨⟨(R Z297 u69 69),Z4951,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,Z5739,Z1129,Z1129⟩,⟨Z2287,Z7615,Z2287,Z2287⟩,Z3610⟩,⟨⟨(R Z541 u79 79),Z5166,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1396 28),Z6789,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u57 Z2522 57),Z3882⟩,⟨⟨(R u7 Z714 7),Z5300,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z7078 u74 74),Z1729,Z1729⟩,Z2855,Z4670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z981 28),Z5461,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2100 57),Z7407,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3412⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5066,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1171 71),Z5771,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2382 126),(R Z7676 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3708⟩,⟨⟨Z561,Z5187,Z561,Z561⟩,⟨Z1447,(R Z6837 u116 116),Z1447,Z1447⟩,(R u123 Z2656 123),Z4058⟩,⟨⟨(R u32 Z778 32),Z5324,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1788 u36 36),(R Z7159 u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u104 Z2912 104),Z4744⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5487,Z1044,Z1044⟩,⟨(R Z2210 u59 59),Z7470,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3451⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5087,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1212,Z5835,Z1212,Z1212⟩,⟨Z2413,Z7776,Z2413,Z2413⟩,Z3758⟩,⟨⟨Z605,Z5218,Z605,Z605⟩,⟨(R u126 Z1544 126),Z6911,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2719,Z4278⟩,⟨⟨(R u65 Z840 65),Z5372,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,Z7220,Z1911,Z1911⟩,(R u123 (R u121 Z3060 121) 123),Z4765⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4914,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5558,Z1079,Z1079⟩,⟨Z2254,Z7556,Z2254,Z2254⟩,Z3506⟩,⟨⟨Z458,Z5113,Z458,Z458⟩,⟨(R u28 Z1291 28),Z5869,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2461,(R Z7830 u116 116),Z2461,Z2461⟩,Z3835⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨(R (R Z1604 u79 79) u96 96),Z7008,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u62 (R u54 Z2790 54) 62),Z4546⟩,⟨⟨Z909,Z5391,Z909,Z909⟩,⟨(R u7 Z1993 7),Z7277,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3247,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,Z5415,Z966,Z966⟩,⟨(R u104 (R u100 Z2068 100) 104),Z7366,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3352⟩,⟨⟨(R u7 Z305 7),Z4969,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5745,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,Z7622,Z2310,Z2310⟩,Z3619⟩,⟨⟨Z546,Z5172,Z546,Z546⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z6804 u116 116),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u54 Z2579 54),Z3967⟩,⟨⟨(R u7 Z722 7),Z5308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z7103 u74 74),Z1743,Z1743⟩,Z2864,Z4702⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4865,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z988 28),Z5466,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7428,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3418⟩,⟨⟨(R u7 Z337 7),Z5072,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5786,Z1182,Z1182⟩,⟨(R u126 Z2390 126),Z7701,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3716⟩,⟨⟨(R u28 Z566 28),Z5192,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6854 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2667,Z4130⟩,⟨⟨Z799,Z5332,Z799,Z799⟩,⟨(R u100 Z1848 100),(R Z7167 u74 74),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2926 u116 116) u118 118),Z4748⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4888,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5495,Z1051,Z1051⟩,⟨Z2224,Z7478,Z2224,Z2224⟩,Z3458⟩,⟨⟨(R u1 Z392 1),Z5093,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z5850,Z1224,Z1224⟩,⟨Z2426,Z7781,Z2426,Z2426⟩,Z3763⟩,⟨⟨Z621,Z5229,Z621,Z621⟩,⟨(R u32 Z1554 32),Z6928,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),Z4299⟩,⟨⟨Z887,Z5376,Z887,Z887⟩,⟨(R Z1923 u69 69),Z7232,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),Z4769⟩⟩,⟨⟨⟨Z247,Z4919,Z247,Z247⟩,⟨(R u54 Z1086 54),Z5575,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2269,Z7582,Z2269,Z2269⟩,Z3522⟩,⟨⟨Z462,Z5143,Z462,Z462⟩,⟨(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),(R Z6731 u74 74),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7839,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3841⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5271,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7024,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2827,Z4582⟩,⟨⟨Z913,Z5396,Z913,Z913⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7287,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3292 126),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4812,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z5425,Z971,Z971⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7379,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3373⟩,⟨⟨(R u7 Z315 7),Z5044,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5752,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,(R Z7632 u116 116),Z2336,Z2336⟩,Z3633⟩,⟨⟨Z551,Z5178,Z551,Z551⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6814,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3986⟩,⟨⟨Z759,Z5316,Z759,Z759⟩,⟨(R u100 Z1752 100),(R Z7124 u74 74),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2873,Z4722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4869,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z5475,Z1008,Z1008⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z7441,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3427⟩,⟨⟨(R u71 Z361 71),Z5078,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1196 32),Z5800,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2396,Z7712,Z2396,Z2396⟩,Z3735⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z5202,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6871,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2673,Z4186⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5338,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1859 100),Z7184,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u123 (R u121 Z3046 121) 123),Z4752⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4893,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1058,Z5501,Z1058,Z1058⟩,⟨(R Z2237 u105 105),Z7495,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3489⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z5097,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨(R Z1232 u96 96),Z5857,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2433,Z7786,Z2433,Z2433⟩,Z3800⟩,⟨⟨Z632,Z5258,Z632,Z632⟩,⟨Z1579,Z6953,Z1579,Z1579⟩,(R u62 (R u54 Z2774 54) 62),Z4310⟩,⟨⟨Z897,Z5381,Z897,Z897⟩,⟨(R u104 Z1954 104),Z7258,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z3209 126),Z4775⟩⟩,⟨⟨⟨Z270,Z4937,Z270,Z270⟩,⟨Z1110,Z5584,Z1110,Z1110⟩,⟨Z2275,Z7598,Z2275,Z2275⟩,Z3550⟩,⟨⟨Z514,Z5150,Z514,Z514⟩,⟨(R u28 Z1346 28),(R Z6744 u74 74),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u104 Z2489 104),Z3860⟩,⟨⟨(R Z699 u74 74),Z5286,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R u1 Z1666 1),(R Z7044 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2836,Z4602⟩,⟨⟨Z926,Z5401,Z926,Z926⟩,⟨(R u71 Z2016 71),Z7301,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3304 126),Z4794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z5429,Z976,Z976⟩,⟨(R u57 Z2089 57),Z7387,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨(R u71 Z322 71),Z5057,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5758,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7661,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3649⟩,⟨⟨(R u28 Z556 28),Z5183,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6823,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2620,Z4022⟩,⟨⟨Z771,Z5320,Z771,Z771⟩,⟨Z1757,(R Z7144 u74 74),Z1757,Z1757⟩,(R u54 Z2879 54),Z4735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5482,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2194,(R Z7459 u116 116),Z2194,Z2194⟩,Z3443⟩,⟨⟨(R u71 Z365 71),Z5083,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1201,Z5809,Z1201,Z1201⟩,⟨Z2404,Z7722,Z2404,Z2404⟩,Z3753⟩,⟨⟨(R Z597 u92 92),Z5206,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6883 u116 116),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2681,Z4246⟩,⟨⟨(R u1 Z817 1),Z5367,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z7198,Z1894,Z1894⟩,(R u123 (R u121 Z3056 121) 123),Z4759⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4901,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1074 u69 69),Z5505,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2246,Z7533,Z2246,Z2246⟩,Z3500⟩,⟨⟨Z450,Z5101,Z450,Z450⟩,⟨(R u57 Z1244 57),Z5862,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2450 u79 79),Z7819,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3824⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5262,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1597,Z6988,Z1597,Z1597⟩,(R u62 (R u54 Z2783 54) 62),Z4346⟩,⟨⟨Z904,Z5385,Z904,Z904⟩,⟨(R Z1975 u118 118),(R Z7263 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4779⟩⟩,⟨⟨⟨Z293,Z4946,Z293,Z293⟩,⟨Z1119,Z5728,Z1119,Z1119⟩,⟨(R u100 Z2283 100),Z7604,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3589⟩,⟨⟨Z522,Z5159,Z522,Z522⟩,⟨(R u123 Z1386 123),Z6760,(R u123 Z1386 123),(R u123 Z1386 123)⟩,(R u104 Z2500 104),Z3868⟩,⟨⟨(R Z703 u74 74),Z5295,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u65 Z1698 65),(R Z7062 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2851,Z4646⟩,⟨⟨Z941,Z5406,Z941,Z941⟩,⟨(R u71 Z2022 71),Z7326,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3321,Z4798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,Z5412,Z948,Z948⟩,⟨(R u104 (R u100 Z2061 100) 104),Z7349,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3337⟩,⟨⟨(R Z298 u69 69),Z4952,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),Z5740,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2288 100),Z7619,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3611⟩,⟨⟨Z543,Z5169,Z543,Z543⟩,⟨(R u28 Z1397 28),Z6790,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2560,Z3883⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),(R Z7089 u74 74),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2859,Z4685⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),Z5462,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2136,Z7417,Z2136,Z2136⟩,Z3413⟩,⟨⟨Z334,Z5067,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2384 126),Z7677,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710⟩,⟨⟨(R u28 Z562 28),Z5188,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1461,Z6838,Z1461,Z1461⟩,(R u123 Z2657 123),Z4062⟩,⟨⟨Z780,Z5325,Z780,Z780⟩,⟨(R Z1789 u36 36),(R Z7160 u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2913,Z4745⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5488,Z1046,Z1046⟩,⟨(R Z2212 u59 59),Z7475,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3452⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5088,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1215,Z5838,Z1215,Z1215⟩,⟨Z2415,Z7778,Z2415,Z2415⟩,Z3759⟩,⟨⟨Z609,Z5219,Z609,Z609⟩,⟨(R u126 Z1545 126),Z6913,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u54 Z2723 54),Z4286⟩,⟨⟨(R u65 Z843 65),Z5373,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z7221,Z1914,Z1914⟩,(R u123 Z3069 123),Z4766⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1080 54),Z5568,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2255,Z7561,Z2255,Z2255⟩,Z3517⟩,⟨⟨Z459,Z5114,Z459,Z459⟩,⟨(R u28 Z1302 28),Z5871,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7831,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3837⟩,⟨⟨Z657,Z5267,Z657,Z657⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7010,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u62 (R u54 Z2792 54) 62),Z4554⟩,⟨⟨Z910,Z5393,Z910,Z910⟩,⟨(R u7 Z1995 7),Z7279,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u123 Z3254 123),Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z5417,Z968,Z968⟩,⟨(R u104 Z2070 104),Z7367,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3353⟩,⟨⟨(R u7 Z306 7),Z5010,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5747,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7627,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z547,Z5173,Z547,Z547⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6806,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R Z2584 u58 58),Z3974⟩,⟨⟨(R u7 Z723 7),Z5310,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z7112 u74 74),Z1744,Z1744⟩,Z2865,Z4706⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z990 28),Z5467,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7430,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z339 7),Z5073,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1193 32),Z5796,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u126 Z2391 126),Z7702,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩,⟨⟨Z577,Z5193,Z577,Z577⟩,⟨(R (R Z1471 u30 30) u61 61),Z6855,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2668,Z4154⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5333,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7169 u74 74),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u57 Z2947 57),Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4889,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,Z5496,Z1053,Z1053⟩,⟨Z2233,(R Z7484 u116 116),Z2233,Z2233⟩,Z3470⟩,⟨⟨(R u1 Z398 1),Z5094,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1227,Z5854,Z1227,Z1227⟩,⟨Z2428,Z7783,Z2428,Z2428⟩,Z3764⟩,⟨⟨Z623,Z5232,Z623,Z623⟩,⟨(R u32 Z1557 32),Z6937,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),Z4302⟩,⟨⟨Z888,Z5378,Z888,Z888⟩,⟨Z1924,Z7234,Z1924,Z1924⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),Z4770⟩⟩,⟨⟨⟨Z267,Z4931,Z267,Z267⟩,⟨Z1103,Z5576,Z1103,Z1103⟩,⟨(R u100 Z2270 100),Z7584,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3524⟩,⟨⟨Z464,Z5145,Z464,Z464⟩,⟨(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),(R Z6733 u74 74),(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7850,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z680,Z5274,Z680,Z680⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7025 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2830,Z4586⟩,⟨⟨Z914,Z5397,Z914,Z914⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7288 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3293 126),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),Z5426,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7384,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3375⟩,⟨⟨(R u7 Z317 7),Z5045,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5754,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7637,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3635⟩,⟨⟨(R u28 Z552 28),Z5180,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6815,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3990⟩,⟨⟨(R u32 Z761 32),Z5317,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u100 Z1754 100),(R Z7139 u74 74),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2876,Z4730⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4870,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5476,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z7455,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,Z3428⟩,⟨⟨(R u71 Z362 71),Z5079,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1197 32),Z5802,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2401,Z7719,Z2401,Z2401⟩,Z3737⟩,⟨⟨(R Z594 u74 74),Z5203,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z6872 u116 116),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2675,Z4190⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5339,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z7185,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u123 (R u121 Z3047 121) 123),Z4753⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4895,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1062,Z5502,Z1062,Z1062⟩,⟨Z2242,(R Z7499 u116 116),Z2242,Z2242⟩,Z3491⟩,⟨⟨Z441,Z5098,Z441,Z441⟩,⟨(R Z1233 u96 96),Z5858,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2435,Z7791,Z2435,Z2435⟩,Z3818⟩,⟨⟨Z635,Z5259,Z635,Z635⟩,⟨Z1590,Z6965,Z1590,Z1590⟩,(R u62 (R u54 Z2777 54) 62),Z4330⟩,⟨⟨Z899,Z5382,Z899,Z899⟩,⟨(R u104 Z1963 104),Z7259,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4776⟩⟩,⟨⟨⟨Z271,Z4938,Z271,Z271⟩,⟨Z1113,Z5586,Z1113,Z1113⟩,⟨(R u100 Z2276 100),Z7599,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3564⟩,⟨⟨Z515,Z5154,Z515,Z515⟩,⟨(R u28 Z1347 28),Z6749,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u104 Z2495 104),Z3861⟩,⟨⟨(R Z700 u74 74),Z5288,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R u1 Z1672 1),(R Z7047 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2847,Z4606⟩,⟨⟨Z932,Z5403,Z932,Z932⟩,⟨(R u71 Z2018 71),Z7303,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3315 u96 96),Z4795⟩⟩⟩,⟨⟨⟨⟨Z35,Z4853,Z35,Z35⟩,⟨(R u28 Z978 28),Z5456,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2091 57),Z7392,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),Z5058,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5759,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7667,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3651⟩,⟨⟨Z557,Z5184,Z557,Z557⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z6827 u116 116),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2623,Z4026⟩,⟨⟨(R u32 Z774 32),Z5321,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1763,(R Z7148 u74 74),Z1763,Z1763⟩,(R u54 Z2882 54),Z4736⟩⟩,⟨⟨⟨Z88,Z4876,Z88,Z88⟩,⟨Z1023,Z5484,Z1023,Z1023⟩,⟨Z2196,Z7462,Z2196,Z2196⟩,Z3445⟩,⟨⟨(R u71 Z366 71),Z5084,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1202 32),Z5814,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2407,Z7727,Z2407,Z2407⟩,Z3754⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z5208,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R u126 Z1533 126),(R Z6892 u74 74),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2684,Z4254⟩,⟨⟨(R u1 Z823 1),Z5369,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z7199,Z1903,Z1903⟩,(R u123 (R u121 Z3057 121) 123),Z4761⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4903,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1075 u69 69),Z5506,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2248,Z7553,Z2248,Z2248⟩,Z3501⟩,⟨⟨Z452,Z5109,Z452,Z452⟩,⟨(R u57 Z1248 57),Z5864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2451 u79 79),Z7827,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3825⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5263,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7003,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u62 (R u54 Z2786 54) 62),Z4350⟩,⟨⟨Z905,Z5386,Z905,Z905⟩,⟨Z1977,Z7266,Z1977,Z1977⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4780⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4948,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1126 u118 118),Z5730,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2284,Z7606,Z2284,Z2284⟩,Z3591⟩,⟨⟨Z523,Z5160,Z523,Z523⟩,⟨(R u123 Z1387 123),Z6761,(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2503,Z3875⟩,⟨⟨(R Z704 u74 74),Z5296,(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1712,(R Z7064 u74 74),Z1712,Z1712⟩,Z2852,Z4650⟩,⟨⟨Z942,Z5407,Z942,Z942⟩,⟨(R u71 Z2023 71),Z7328,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3322,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z5413,Z950,Z950⟩,⟨(R u104 (R u100 Z2062 100) 104),Z7362,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3341⟩,⟨⟨(R u7 Z302 7),Z4960,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2291,Z7620,Z2291,Z2291⟩,Z3613⟩,⟨⟨(R Z544 u79 79),Z5170,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u28 Z1398 28),Z6793,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u54 Z2572 54),Z3885⟩,⟨⟨(R u7 Z719 7),Z5304,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),(R Z7091 u74 74),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2860,Z4686⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z985 28),Z5463,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2145,Z7419,Z2145,Z2145⟩,Z3415⟩,⟨⟨(R u7 Z335 7),Z5070,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5776,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2386 126),Z7682,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3713⟩,⟨⟨(R u28 Z563 28),Z5190,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1464,Z6850,Z1464,Z1464⟩,(R u123 Z2659 123),Z4082⟩,⟨⟨Z795,Z5326,Z795,Z795⟩,⟨Z1817,(R (R Z7161 u74 74) u116 116),Z1817,Z1817⟩,(R u104 Z2914 104),Z4746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5492,Z1047,Z1047⟩,⟨(R u123 Z2221 123),Z7476,(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3454⟩,⟨⟨Z387,Z5091,Z387,Z387⟩,⟨Z1220,Z5840,Z1220,Z1220⟩,⟨Z2417,Z7779,Z2417,Z2417⟩,Z3760⟩,⟨⟨Z611,Z5220,Z611,Z611⟩,⟨(R u126 Z1546 126),Z6923,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2735,Z4294⟩,⟨⟨(R u65 Z849 65),Z5374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u69 69),Z7223,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3071,Z4767⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4917,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5573,Z1082,Z1082⟩,⟨Z2258,Z7572,Z2258,Z2258⟩,Z3519⟩,⟨⟨Z460,Z5140,Z460,Z460⟩,⟨(R (R Z1313 u30 30) u58 58),Z5872,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7837,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3839⟩,⟨⟨Z663,Z5268,Z663,Z663⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7016,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2825,Z4562⟩,⟨⟨Z911,Z5394,Z911,Z911⟩,⟨(R u7 Z1996 7),(R Z7281 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5421,Z969,Z969⟩,⟨(R u104 Z2072 104),(R Z7368 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3357⟩,⟨⟨(R u7 Z311 7),Z5013,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1143 7),Z5748,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7630 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3627⟩,⟨⟨Z548,Z5175,Z548,Z548⟩,⟨(R u28 Z1403 28),Z6807,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z3978⟩,⟨⟨(R u7 Z725 7),Z5312,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1749 100),(R Z7114 u74 74),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2866,Z4714⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4867,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z5471,Z997,Z997⟩,⟨(R (R Z2183 u105 105) u122 122),Z7438,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3424⟩,⟨⟨(R u7 Z340 7),Z5074,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1194,Z5797,Z1194,Z1194⟩,⟨(R u126 Z2393 126),Z7704,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3722⟩,⟨⟨Z579,Z5197,Z579,Z579⟩,⟨Z1487,Z6863,Z1487,Z1487⟩,Z2670,Z4162⟩,⟨⟨(R Z806 u79 79),Z5334,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z7179,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z4750⟩⟩,⟨⟨⟨Z141,Z4891,Z141,Z141⟩,⟨Z1054,Z5497,Z1054,Z1054⟩,⟨(R u123 Z2234 123),Z7485,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3472⟩,⟨⟨(R u1 Z402 1),Z5095,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u96 96),Z5855,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2430,Z7784,Z2430,Z2430⟩,Z3776⟩,⟨⟨Z625,Z5233,Z625,Z625⟩,⟨(R u32 Z1560 32),Z6940,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2769 u118 118) u125 125),Z4305⟩,⟨⟨Z892,Z5379,Z892,Z892⟩,⟨(R u54 Z1934 54),Z7242,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 Z3202 126),Z4773⟩⟩,⟨⟨⟨Z268,Z4934,Z268,Z268⟩,⟨Z1104,Z5580,Z1104,Z1104⟩,⟨Z2272,(R Z7586 u116 116),Z2272,Z2272⟩,Z3525⟩,⟨⟨Z493,Z5146,Z493,Z493⟩,⟨Z1341,(R Z6739 u74 74),Z1341,Z1341⟩,⟨Z2487,(R Z7852 u116 116),Z2487,Z2487⟩,Z3858⟩,⟨⟨Z692,Z5275,Z692,Z692⟩,⟨Z1659,Z7026,Z1659,Z1659⟩,Z2831,Z4590⟩,⟨⟨Z915,Z5399,Z915,Z915⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7289,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3301 126),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5427,Z973,Z973⟩,⟨(R u104 Z2080 104),Z7385,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3378⟩,⟨⟨(R u71 Z319 71),Z5052,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5755,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7654,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3644⟩,⟨⟨(R u28 Z554 28),Z5181,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1409 28),(R Z6816 u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2613,Z4010⟩,⟨⟨(R u32 Z768 32),Z5318,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1755,(R Z7141 u74 74),Z1755,Z1755⟩,Z2877,Z4733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5479,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7457,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3430⟩,⟨⟨(R u71 Z363 71),Z5081,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,Z5804,Z1198,Z1198⟩,⟨Z2402,Z7720,Z2402,Z2402⟩,Z3739⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z5204,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R Z1497 u125 125),Z6873,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2677,Z4194⟩,⟨⟨Z811,Z5364,Z811,Z811⟩,⟨(R (R u100 Z1868 100) u116 116),Z7193,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u123 (R u121 Z3048 121) 123),Z4757⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4896,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1070 u69 69),Z5503,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2243,Z7506,Z2243,Z2243⟩,Z3495⟩,⟨⟨Z446,Z5099,Z446,Z446⟩,⟨(R Z1234 u96 96),Z5860,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2438,(R Z7792 u116 116),Z2438,Z2438⟩,Z3821⟩,⟨⟨Z644,Z5260,Z644,Z644⟩,⟨Z1592,Z6976,Z1592,Z1592⟩,(R u62 (R u54 Z2780 54) 62),Z4334⟩,⟨⟨Z901,Z5383,Z901,Z901⟩,⟨(R u104 Z1965 104),Z7261,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3211,Z4777⟩⟩,⟨⟨⟨Z272,Z4941,Z272,Z272⟩,⟨Z1114,Z5715,Z1114,Z1114⟩,⟨(R u100 Z2277 100),Z7602,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3570⟩,⟨⟨Z517,Z5155,Z517,Z517⟩,⟨(R u28 Z1349 28),Z6755,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u104 Z2498 104),Z3863⟩,⟨⟨(R Z701 u74 74),Z5289,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1680,(R Z7049 u74 74),Z1680,Z1680⟩,Z2848,Z4614⟩,⟨⟨Z938,Z5404,Z938,Z938⟩,⟨(R u71 Z2019 71),Z7314,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4857,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z979 28),Z5458,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u57 Z2095 57),Z7394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),Z5062,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5768,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2377 126),Z7674,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3665⟩,⟨⟨(R u28 Z558 28),Z5185,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1414 28),Z6833,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2629,Z4042⟩,⟨⟨(R u32 Z775 32),Z5322,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1777,(R Z7152 u74 74),Z1777,Z1777⟩,Z2885,Z4737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z5485,Z1025,Z1025⟩,⟨Z2198,Z7464,Z2198,Z2198⟩,Z3446⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5085,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1205,Z5825,Z1205,Z1205⟩,⟨Z2409,Z7770,Z2409,Z2409⟩,Z3756⟩,⟨⟨Z599,Z5211,Z599,Z599⟩,⟨(R u126 Z1535 126),(R Z6895 u74 74),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2690 u36 36),Z4270⟩,⟨⟨(R u1 Z825 1),Z5370,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1905,Z7209,Z1905,Z1905⟩,(R u123 (R u121 Z3058 121) 123),Z4762⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4904,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1076,Z5508,Z1076,Z1076⟩,⟨Z2249,Z7554,Z2249,Z2249⟩,Z3503⟩,⟨⟨Z453,Z5111,Z453,Z453⟩,⟨(R u57 Z1254 57),Z5866,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2452 u79 79),(R Z7828 u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3830⟩,⟨⟨Z652,Z5264,Z652,Z652⟩,⟨(R (R Z1602 u79 79) u96 96),Z7005,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u62 (R u54 Z2787 54) 62),Z4362⟩,⟨⟨Z906,Z5388,Z906,Z906⟩,⟨(R u7 Z1990 7),Z7272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3245,Z4782⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4949,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1127 u118 118),Z5736,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u100 Z2285 100),Z7612,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3595⟩,⟨⟨Z529,Z5162,Z529,Z529⟩,⟨(R (R Z1388 u89 89) u92 92),Z6773,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u57 Z2509 57),Z3880⟩,⟨⟨(R u7 Z707 7),Z5298,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1717,(R Z7073 u74 74),Z1717,Z1717⟩,Z2853,Z4654⟩,⟨⟨Z943,Z5408,Z943,Z943⟩,⟨(R u104 (R u100 Z2057 100) 104),Z7337,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3323,Z4802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4807,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,Z5414,Z964,Z964⟩,⟨(R u104 (R u100 Z2067 100) 104),Z7364,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3351⟩,⟨⟨(R u7 Z304 7),Z4964,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5744,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,(R Z7621 u116 116),Z2295,Z2295⟩,Z3615⟩,⟨⟨(R Z545 u79 79),Z5171,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6800,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2576,Z3886⟩,⟨⟨(R u7 Z720 7),Z5307,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1741 100),(R Z7101 u74 74),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2863,Z4687⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z987 28),Z5464,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2151,Z7420,Z2151,Z2151⟩,Z3417⟩,⟨⟨(R u7 Z336 7),Z5071,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2388 126),Z7699,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3715⟩,⟨⟨(R u28 Z565 28),Z5191,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6852,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2662 u113 113) u116 116),Z4126⟩,⟨⟨Z797,Z5330,Z797,Z797⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7162 u74 74),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u104 Z2924 104),Z4747⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4887,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5494,Z1049,Z1049⟩,⟨Z2222,(R Z7477 u116 116),Z2222,Z2222⟩,Z3456⟩,⟨⟨(R u1 Z389 1),Z5092,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z5841,Z1221,Z1221⟩,⟨Z2423,(R Z7780 u116 116),Z2423,Z2423⟩,Z3762⟩,⟨⟨Z620,Z5221,Z620,Z620⟩,⟨Z1553,Z6926,Z1553,Z1553⟩,Z2761,Z4298⟩,⟨⟨Z885,Z5375,Z885,Z885⟩,⟨(R Z1920 u69 69),Z7224,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u28 Z3091 28),Z4768⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4918,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1083 54),Z5574,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2261,(R Z7576 u116 116),Z2261,Z2261⟩,Z3521⟩,⟨⟨Z461,Z5142,Z461,Z461⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z6725,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7838 u116 116),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3840⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5270,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z7023,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2826,Z4570⟩,⟨⟨Z912,Z5395,Z912,Z912⟩,⟨(R u7 Z1997 7),Z7282,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3261 u125 125),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z5422,Z970,Z970⟩,⟨(R u104 (R u100 Z2073 100) 104),Z7369,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3372⟩,⟨⟨(R u7 Z314 7),Z5036,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z5750,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7631,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3632⟩,⟨⟨(R u28 Z549 28),Z5176,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6812,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z3982⟩,⟨⟨Z758,Z5313,Z758,Z758⟩,⟨(R u100 Z1750 100),(R Z7122 u74 74),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2872,Z4718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z5474,Z999,Z999⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z7440,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3425⟩,⟨⟨(R u7 Z342 7),Z5077,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,Z5799,Z1195,Z1195⟩,⟨(R u126 Z2394 126),Z7706,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨Z590,Z5199,Z590,Z590⟩,⟨(R Z1494 u89 89),Z6870,(R Z1494 u89 89),(R Z1494 u89 89)⟩,Z2671,Z4182⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5336,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7182,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u123 (R u121 Z3045 121) 123),Z4751⟩⟩,⟨⟨⟨Z162,Z4892,Z162,Z162⟩,⟨Z1056,Z5498,Z1056,Z1056⟩,⟨(R u123 Z2235 123),(R Z7486 u116 116),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3488⟩,⟨⟨(R u65 Z424 65),Z5096,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),Z5856,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2432,(R Z7785 u116 116),Z2432,Z2432⟩,Z3799⟩,⟨⟨Z631,Z5234,Z631,Z631⟩,⟨Z1566,Z6942,Z1566,Z1566⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z4306⟩,⟨⟨Z894,Z5380,Z894,Z894⟩,⟨(R u104 Z1951 104),Z7244,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 Z3203 126),Z4774⟩⟩,⟨⟨⟨Z269,Z4935,Z269,Z269⟩,⟨Z1107,Z5581,Z1107,Z1107⟩,⟨(R u100 Z2273 100),Z7587,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3546⟩,⟨⟨Z503,Z5148,Z503,Z503⟩,⟨(R u28 Z1343 28),(R Z6742 u74 74),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u104 Z2488 104),Z3859⟩,⟨⟨Z693,Z5283,Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z7038 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2833,Z4594⟩,⟨⟨Z916,Z5400,Z916,Z916⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7298,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3302 126),Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4822,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),Z5428,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2086 57),(R Z7386 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨(R u71 Z321 71),Z5054,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5756,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2345 u125 125),Z7656,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3647⟩,⟨⟨Z555,Z5182,Z555,Z555⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6817,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2619,Z4014⟩,⟨⟨(R u32 Z770 32),Z5319,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1756,(R (R Z7143 u74 74) u116 116),Z1756,Z1756⟩,Z2878,Z4734⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5480,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2189,Z7458,Z2189,Z2189⟩,Z3441⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5082,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u32 Z1200 32),Z5805,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2403,(R Z7721 u116 116),Z2403,Z2403⟩,Z3750⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z5205,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6878,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2679,Z4226⟩,⟨⟨(R u1 Z814 1),Z5366,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z7196,Z1871,Z1871⟩,(R u123 (R u121 Z3055 121) 123),Z4758⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4898,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1072 u69 69),Z5504,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2245,Z7516,Z2245,Z2245⟩,Z3498⟩,⟨⟨Z447,Z5100,Z447,Z447⟩,⟨(R u57 Z1242 57),Z5861,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2449 u79 79),(R Z7796 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3823⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5261,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1594,Z6986,Z1594,Z1594⟩,(R u62 (R u54 Z2781 54) 62),Z4342⟩,⟨⟨Z903,Z5384,Z903,Z903⟩,⟨Z1968,Z7262,Z1968,Z1968⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4778⟩⟩,⟨⟨⟨Z287,Z4944,Z287,Z287⟩,⟨Z1116,Z5723,Z1116,Z1116⟩,⟨(R u100 Z2282 100),(R Z7603 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3585⟩,⟨⟨Z519,Z5158,Z519,Z519⟩,⟨Z1358,Z6758,Z1358,Z1358⟩,Z2499,Z3866⟩,⟨⟨Z702,Z5292,Z702,Z702⟩,⟨(R u65 Z1692 65),(R Z7059 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2849,Z4618⟩,⟨⟨Z940,Z5405,Z940,Z940⟩,⟨(R u71 Z2021 71),Z7316,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5460,Z980,Z980⟩,⟨(R u57 Z2099 57),Z7405,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨(R u71 Z332 71),Z5064,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5769,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2380 126),Z7675,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3707⟩,⟨⟨(R u28 Z560 28),Z5186,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1418 28),Z6835,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2632,Z4046⟩,⟨⟨(R u32 Z777 32),Z5323,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1779,(R Z7154 u74 74),Z1779,Z1779⟩,(R u54 Z2891 54),Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5486,Z1032,Z1032⟩,⟨Z2207,Z7468,Z2207,Z2207⟩,Z3447⟩,⟨⟨(R u71 Z368 71),Z5086,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1209,Z5826,Z1209,Z1209⟩,⟨Z2412,(R Z7774 u116 116),Z2412,Z2412⟩,Z3757⟩,⟨⟨Z602,Z5216,Z602,Z602⟩,⟨(R u126 Z1536 126),(R Z6897 u74 74),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2691 u36 36),Z4274⟩,⟨⟨(R u1 Z827 1),Z5371,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1909,Z7211,Z1909,Z1909⟩,(R u123 (R u121 Z3059 121) 123),Z4763⟩⟩,⟨⟨⟨Z188,Z4906,Z188,Z188⟩,⟨Z1077,Z5540,Z1077,Z1077⟩,⟨Z2252,(R Z7555 u116 116),Z2252,Z2252⟩,Z3505⟩,⟨⟨Z456,Z5112,Z456,Z456⟩,⟨Z1288,Z5868,Z1288,Z1288⟩,⟨Z2454,Z7829,Z2454,Z2454⟩,Z3833⟩,⟨⟨Z653,Z5265,Z653,Z653⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7007 u116 116),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u62 (R u54 Z2789 54) 62),Z4366⟩,⟨⟨Z908,Z5389,Z908,Z908⟩,⟨(R u7 Z1992 7),(R Z7276 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3246,Z4783⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4950,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1128 u118 118),Z5738,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u100 Z2286 100),Z7614,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3596⟩,⟨⟨(R Z540 u79 79),Z5163,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6787,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u57 Z2521 57),Z3881⟩,⟨⟨(R u7 Z710 7),Z5299,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R Z7076 u74 74),Z1720,Z1720⟩,Z2854,Z4666⟩,⟨⟨Z945,Z5409,Z945,Z945⟩,⟨(R u104 Z2058 104),Z7339,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3325,Z4803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22466 ok22466)
