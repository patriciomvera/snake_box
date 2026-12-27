import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s15390 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7969660049559096819724) (lf 90117) (lf 90117)) (lf 7449485359) (lf 1008928926440472734) (lf 136354878021734)) (node (node (lf 1663115) (lf 6272640667264605274138) (lf 1663115) (lf 1663115)) (lf 4228341815) (lf 811091) (lf 7896107283534492270646)) (node (node (lf 10256632915856606773254) (lf 101160439038008) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 48933703852041) (lf 3227943) (lf 136355549724758)) (node (lf 11208532131) (lf 118761551708356) (lf 3506547) (lf 6789140484234552836104))) (node (node (node (lf 1335431) (lf 6789167508031340363788) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 57731139018789) (lf 126458870415388)) (node (node (lf 1433745) (lf 6494001601647080685604) (lf 1433745) (lf 1433745)) (lf 14161633475) (lf 16712130775) (lf 136353132675130)) (node (lf 12416360585) (lf 981897982156300426) (lf 3359035) (lf 136355549855846)) (node (lf 15302172834) (lf 1108004270019068054) (lf 16643358731) (lf 8781397851398063046664))) (node (node (node (lf 4630618117) (lf 828743699054985236) (lf 4630618117) (lf 4630618117)) (lf 1499191) (lf 108203214782563847118798918) (lf 136353669611564)) (node (node (lf 2214731785) (lf 7010528451209908797478) (lf 2214731785) (lf 2214731785)) (lf 125908377215173) (lf 3227907) (lf 1026943873765376072)) (node (lf 119857371897994) (lf 5436465223) (lf 3342663) (lf 666607516339306504)) (node (lf 2617548809) (lf 16711885015) (lf 126453166161978) (lf 855758700689211400))) (node (node (node (lf 581639) (lf 6789149499130388987926) (lf 581639) (lf 581639)) (lf 135801968320663) (lf 1630361895557480490) (lf 136353669611572)) (node (node (lf 10403094675) (lf 909818389160575014) (lf 10403094675) (lf 10403094675)) (lf 1646665) (lf 3326223) (lf 1117012568583127124)) (node (lf 4228112407) (lf 5839151123) (lf 3359067) (lf 6272586614173472079880)) (node (lf 7046832137) (lf 122610245001371) (lf 136353804247126) (lf 74773770665992)))) (node (node (node (node (lf 155659) (lf 5682272791614206427148) (lf 155659) (lf 155659)) (lf 4228243495) (lf 15101313240) (lf 16644964491)) (node (node (lf 80999653353768227677749252) (lf 7010528444612839030810) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1564857) (lf 2023651) (lf 1008923976489680950)) (node (node (lf 12282159251) (lf 101162049732664) (lf 12282159251) (lf 12282159251)) (lf 14497161412) (lf 3195179) (lf 1117018066544001114)) (node (lf 11476983971) (lf 118761551593620) (lf 3219847) (lf 738665112659066888))) (node (node (node (lf 1597579) (lf 828739304229896204) (lf 1597579) (lf 1597579)) (lf 16174686353) (lf 1603338648727093284) (lf 136354877718556)) (node (node (lf 1695883) (lf 747687705076613156) (lf 1695883) (lf 1695883)) (lf 55530505183301) (lf 16577650871) (lf 126458870415418)) (node (lf 101165137297544) (lf 44535388921925) (lf 3350935) (lf 5682227753418909384712)) (node (lf 15302172804) (lf 48934106603593) (lf 16644137012) (lf 8191120055436793167880))) (node (node (node (lf 11074084997) (lf 6789167512429386874900) (lf 11074084997) (lf 11074084997)) (lf 34638307581975) (lf 1108016365720846502) (lf 136354743484460)) (node (node (lf 5436219409) (lf 792724800862027814) (lf 5436219409) (lf 5436219409)) (lf 125908377182341) (lf 3211529) (lf 136354475868232)) (node (lf 18143888236557) (lf 6375989323) (lf 3260747) (lf 6272568599774962565128)) (node (lf 7046832167) (lf 136903762026697) (lf 918844284475113544) (lf 8781505937789120135176))) (node (node (node (lf 1122313) (lf 8191183113528157863958) (lf 1122313) (lf 1122313)) (lf 9076653869361651826838) (lf 13503516619794991923246) (lf 125359358771252)) (node (node (lf 14161207443) (lf 91266445082662) (lf 14161207443) (lf 14161207443)) (lf 40136939708425) (lf 3162391) (lf 131956429455444)) (node (lf 12819095707) (lf 14295916691) (lf 3457381) (lf 7453178234893030866952)) (node (lf 95668988559498) (lf 120410617757850) (lf 136354072715354) (lf 5682263784414951669772)))) (node (node (node (node (lf 548883) (lf 6789095450437302304780) (lf 548883) (lf 548883)) (lf 12819243183) (lf 7181492323) (lf 1035927976698888220)) (node (node (lf 918813498284261508) (lf 8191210137324945391642) (lf 918813498284261508) (lf 918813498284261508)) (lf 12752191664) (lf 1859763) (lf 131956429209654)) (node (node (lf 118209782145171) (lf 1071967769371164742) (lf 118209782145171) (lf 118209782145171)) (lf 14497161352) (lf 3522861) (lf 1035953273654001764)) (node (lf 15235113123) (lf 48934106488855) (lf 100064886702108) (lf 7010510420318724866056))) (node (node (node (lf 7158066364012550996100) (lf 76972793921548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3959873587) (lf 125909249589412) (lf 15032811564)) (node (node (lf 1695903) (lf 7969786163542802956324) (lf 1695903) (lf 1695903)) (lf 97926681079912863791333380) (lf 16711876792) (lf 16643866682)) (node (lf 118759605043336) (lf 112713566560397) (lf 3227973) (lf 6493884492663606050824)) (node (lf 127005875364007) (lf 123709622509781) (lf 981884783653765174) (lf 792708308187611144))) (node (node (node (lf 13221601413) (lf 81370840350740) (lf 13221601413) (lf 13221601413)) (lf 105015777091751) (lf 57731273498697) (lf 123157516566580)) (node (node (lf 96766755176584) (lf 7453313359374526644262) (lf 96766755176584) (lf 96766755176584)) (lf 8412670172895966150788) (lf 3195149) (lf 136355549610056)) (node (lf 1302559) (lf 16040714443) (lf 3260753) (lf 675614715594063880)) (node (lf 3825606693) (lf 15101272265) (lf 136352864755784) (lf 7969876220142187741192))) (node (node (node (lf 1138699) (lf 8781505945485701529622) (lf 1138699) (lf 1138699)) (lf 16711622839) (lf 131957436235950) (lf 16644833332)) (node (node (lf 1220629) (lf 1071950177185087530) (lf 1220629) (lf 1220629)) (lf 57730333745223) (lf 3162395) (lf 136353669791828)) (node (lf 14966841503) (lf 8043744303020015894674) (lf 3359083) (lf 792708304429383688)) (node (lf 26941055082509) (lf 123710025195735) (lf 15033253899) (lf 6272559594774731063308)))) (node (node (node (node (lf 1204357) (lf 6272631652368769122316) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 15369789603) (lf 123159664312348)) (node (node (lf 81605370723245044590002182) (lf 792724797103849504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 5033746499) (lf 974903) (lf 136351656525878)) (node (node (lf 14563860629) (lf 118754235842630) (lf 14563860629) (lf 14563860629)) (lf 113813212455107) (lf 3506485) (lf 16644964576)) (node (lf 6778363941) (lf 122610110881943) (lf 100064886702124) (lf 747672310303211528))) (node (node (node (lf 2483101701) (lf 675621310113693716) (lf 2483101701) (lf 2483101701)) (lf 1387139475112869908) (lf 61029942616103) (lf 963880277192015916)) (node (node (lf 1140957193) (lf 855774094523088932) (lf 1140957193) (lf 1140957193)) (lf 125907840311491) (lf 3162371) (lf 1117009269242888264)) (node (lf 50031738724379) (lf 112713499443340) (lf 3211591) (lf 630578719991365640)) (node (lf 1035927981531652230) (lf 123709622509769) (lf 100064887128118) (lf 7453313342881852227592))) (node (node (node (lf 1105927) (lf 6051225692985136201750) (lf 1105927) (lf 1105927)) (lf 105015642841239) (lf 61030076604459) (lf 963880277192015924)) (node (node (lf 3422724115) (lf 828753597881057318) (lf 3422724115) (lf 3422724115)) (lf 98530627489893313900199942) (lf 3162383) (lf 1117018065604477004)) (node (lf 6375612447) (lf 1513254010252492816) (lf 3539285) (lf 8191029983444245594120)) (node (lf 7046897701) (lf 1794139) (lf 123159664713814) (lf 972852292208869384))) (node (node (node (lf 614411) (lf 855768595756744730) (lf 614411) (lf 614411)) (lf 1414164371814629418) (lf 16175186096) (lf 16643866676)) (node (node (lf 14295408787) (lf 8781505964177399201848) (lf 14295408787) (lf 14295408787)) (lf 57729796874309) (lf 3178785) (lf 136354475982934)) (node (lf 158331889238032) (lf 1531272257522515988) (lf 3285391) (lf 999873890375434248)) (node (lf 1433647) (lf 1008928926708973774) (lf 136354743484427) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 155653) (lf 8191020978444014092300) (lf 155653) (lf 155653)) (lf 3154468903) (lf 1004422578034032798) (lf 16643866635)) (node (node (lf 1155085) (lf 6789149501329412243482) (lf 1155085) (lf 1155085)) (lf 12819292335) (lf 811059) (lf 1117002670965063734)) (node (node (lf 10256777031044682629126) (lf 999900278654812216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 57729796874249) (lf 3260711) (lf 1026943874973335642)) (node (lf 11476967587) (lf 118761551708308) (lf 3252619) (lf 7010501413119470108680))) (node (node (node (lf 1597575) (lf 7010528436916257636364) (lf 1597575) (lf 1597575)) (lf 3288719405) (lf 1603338648727339076) (lf 16107962396)) (node (node (lf 1695889) (lf 6789149506826970382372) (lf 1695889) (lf 1695889)) (lf 15235375299) (lf 16712130743) (lf 136353669611578)) (node (lf 14563844233) (lf 981896882577490058) (lf 3440955) (lf 16644964458)) (node (lf 125355399856260) (lf 1108007568621101206) (lf 16644137004) (lf 7010528434717234380808))) (node (node (node (lf 4630683653) (lf 855765297221861396) (lf 4630683653) (lf 4630683653)) (lf 34638441930791) (lf 131407143526567) (lf 136354072313900)) (node (node (lf 5435957257) (lf 6789194543922755797030) (lf 5435957257) (lf 5435957257)) (lf 125907571875973) (lf 3285391) (lf 1035951073020133448)) (node (lf 119857170497674) (lf 6376005711) (lf 3162443) (lf 666607517010395144)) (node (lf 7046750245) (lf 123709622493385) (lf 9329000506) (lf 7453340364479616499720))) (node (node (node (lf 1122439) (lf 8781397859094644441110) (lf 1122439) (lf 1122439)) (lf 7010591510958326464662) (lf 13355938164155175485482) (lf 123159664312372)) (node (node (lf 14161191059) (lf 999890383050162214) (lf 14161191059) (lf 14161191059)) (lf 44535120453701) (lf 3195157) (lf 1026943874570682452)) (node (lf 6375596055) (lf 14430150867) (lf 3440987) (lf 7010456377123196321800)) (node (lf 7046897673) (lf 122060489244874) (lf 136353804279894) (lf 8191327221019652587528)))) (node (node (node (node (lf 286731) (lf 675616912067182604) (lf 286731) (lf 286731)) (lf 7449600047) (lf 1843416) (lf 16643358748)) (node (node (lf 81000833945388945089052676) (lf 8191120065332397817882) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1564849) (lf 2023635) (lf 1117010367546572854)) (node (node (lf 12282224791) (lf 972878681561825336) (lf 12282224791) (lf 12282224791)) (lf 118760746287240) (lf 3375405) (lf 1117019166055645274)) (node (lf 12013854883) (lf 1761367) (lf 3416479) (lf 6272640657369000624136))) (node (node (node (lf 1335443) (lf 882782497476739084) (lf 1335443) (lf 1335443)) (lf 131953275027600) (lf 125909316706469) (lf 16643866652)) (node (node (lf 1302663) (lf 6789167521225479897124) (lf 1302663) (lf 1302663)) (lf 55531042054213) (lf 16712122584) (lf 16644833338)) (node (lf 118757323341960) (lf 44535388921869) (lf 3547567) (lf 630578716770140168)) (node (lf 6912663591) (lf 1549287205854937160) (lf 100064886734902) (lf 6789194527430081380360))) (node (node (node (lf 13221568645) (lf 765693305211404308) (lf 13221568645) (lf 13221568645)) (lf 93696104730989123407855654) (lf 130857387704486) (lf 136354877718572)) (node (node (lf 9731940489) (lf 7010591501604692099110) (lf 9731940489) (lf 9731940489)) (lf 7822338331541218279556) (lf 3227913) (lf 1117018065336041544)) (node (lf 15944730714125) (lf 6375989319) (lf 3178833) (lf 6789077433839769534472)) (node (lf 3825524745) (lf 14564368585) (lf 123158725189704) (lf 882780298453483528))) (node (node (node (lf 9740205138888510980100) (lf 828744801788035094) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1515577) (lf 132507192058063) (lf 126458870415412)) (node (node (lf 12013756563) (lf 8191327237512327004198) (lf 12013756563) (lf 12013756563)) (lf 48933703852103) (lf 3227927) (lf 136354475966548)) (node (lf 14966579355) (lf 14698602707) (lf 3506533) (lf 693629114774667272)) (node (lf 11678343306) (lf 999919527894007962) (lf 125359358771211) (lf 666609712812425228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7010456379322219577356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040468655) (lf 7181459491) (lf 136351656099868)) (node (node (lf 112159850864778) (lf 747687700647411744) (lf 112159850864778) (lf 112159850864778)) (lf 1597507) (lf 1728691) (lf 136354475720758)) (node (node (lf 7896026205551422750854) (lf 118753162035270) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1663051) (lf 3375413) (lf 136354744500324)) (node (lf 1351717) (lf 52232641372183) (lf 9328607260) (lf 7231871349203642138632))) (node (node (node (lf 1089541) (lf 972854492306014220) (lf 1089541) (lf 1089541)) (lf 12282388643) (lf 15369535652) (lf 16643424300)) (node (node (lf 1695919) (lf 7010591500505180471332) (lf 1695919) (lf 1695919)) (lf 97926681115943860034904068) (lf 909375) (lf 16644964410)) (node (lf 1269787) (lf 13758972100) (lf 3260741) (lf 6789032397843495747592)) (node (lf 819750800901554310) (lf 119311441764553) (lf 123157517230134) (lf 7010591485112017682440))) (node (node (node (lf 11074183301) (lf 909808493958610964) (lf 11074183301) (lf 11074183301)) (lf 105015777091735) (lf 7047274597) (lf 136351656099892)) (node (node (lf 1204243) (lf 828753596270444582) (lf 1204243) (lf 1204243)) (lf 47834058006599) (lf 3244301) (lf 1117009269511323724)) (node (lf 2214846491) (lf 16040845519) (lf 3342673) (lf 7453160220494521352200)) (node (lf 3288637449) (lf 16711950553) (lf 136353133191244) (lf 8191237149027105013768))) (node (node (node (lf 106507) (lf 999881586957139990) (lf 106507) (lf 106507)) (lf 16711622839) (lf 1080995317645164718) (lf 136354743484468)) (node (node (lf 46732801187861) (lf 999892582744703018) (lf 46732801187861) (lf 46732801187861)) (lf 48933166964745) (lf 3195163) (lf 136355549708372)) (node (lf 1297054836638056464) (lf 1744981) (lf 3391851) (lf 828737101985218568)) (node (lf 1351106279510458404) (lf 123710025195727) (lf 16644833415) (lf 6493920523659648335884)))) (node (node (node (node (lf 1335429) (lf 6789140486433576091660) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 15504007363) (lf 136353803845660)) (node (node (lf 1187979) (lf 828753594659684384) (lf 1187979) (lf 1187979)) (lf 13624713411) (lf 7986798679) (lf 136355549462582)) (node (node (lf 12416376969) (lf 999910174930747466) (lf 12416376969) (lf 12416376969)) (lf 120410416455883) (lf 3522869) (lf 1117019166726733924)) (node (lf 6778429477) (lf 122609976631447) (lf 126453166161964) (lf 7969741112153366380552))) (node (node (node (lf 4630585349) (lf 6125012668180596998164) (lf 4630585349) (lf 4630585349)) (lf 11363446580124630417428) (lf 57731273252903) (lf 136352864206892)) (node (node (lf 2214731789) (lf 90166933372964) (lf 2214731789) (lf 2214731789)) (lf 125908377182403) (lf 3187075) (lf 1008923977697640520)) (node (lf 85232590831888008332066826) (lf 13758922892) (lf 3227975) (lf 8190984947447971807240)) (node (lf 8486322024707295297670) (lf 136904298930391) (lf 136351656796214) (lf 828737103596027912))) (node (node (node (lf 73735) (lf 7010456384819777716246) (lf 73735) (lf 73735)) (lf 100617327796375) (lf 1630363545429098570) (lf 123158724673588)) (node (node (lf 5570207763) (lf 8781478932684030279718) (lf 5570207763) (lf 5570207763)) (lf 98531217785703672605851654) (lf 3211535) (lf 1117019165116121164)) (node (lf 2080595991) (lf 1728595) (lf 3490135) (lf 675614717875765256)) (node (lf 7046733833) (lf 52232909840411) (lf 123159664746582) (lf 74773770584072))) (node (node (node (lf 1155211) (lf 6125057707475405668378) (lf 1155211) (lf 1155211)) (lf 1414164371814629402) (lf 16175186096) (lf 16644964404)) (node (node (lf 14295408773) (lf 882806686732550200) (lf 14295408773) (lf 14295408773)) (lf 44535120437257) (lf 3211553) (lf 1117018066275565654)) (node (lf 158331889221648) (lf 1531270608053633044) (lf 3342703) (lf 74773770272776)) (node (lf 3288719403) (lf 8265145767599913156766) (lf 136354743804004) (lf 666609715362562060))))) (node (node (node (node (node (lf 548869) (lf 666609717644263436) (lf 548869) (lf 548869)) (lf 4228243499) (lf 15101313240) (lf 16644137066)) (node (node (lf 24740957888517) (lf 8191102050933888303130) (lf 24740957888517) (lf 24740957888517)) (lf 12819292319) (lf 679987) (lf 1008922876978036790)) (node (node (lf 10256777044239291965446) (lf 101162049650744) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 57730333745161) (lf 3309863) (lf 131956429504602)) (node (lf 12013838499) (lf 972894631594852500) (lf 3449251) (lf 738665110377365512))) (node (node (node (lf 1204363) (lf 8191120057635816423436) (lf 1204363) (lf 1204363)) (lf 3288702993) (lf 1603338648727339044) (lf 16644833308)) (node (node (lf 1302667) (lf 747687702794911780) (lf 1302667) (lf 1302667)) (lf 1613893) (lf 16577781975) (lf 136353803845690)) (node (lf 14564139157) (lf 981897982089117834) (lf 3473723) (lf 5460866824533992112136)) (node (lf 125355399856260) (lf 1108007568553951382) (lf 125353654517812) (lf 7231889363602151653384))) (node (node (node (lf 9463472261) (lf 6789140490831622602772) (lf 9463472261) (lf 9463472261)) (lf 34638441930775) (lf 135805726941351) (lf 125359358771244)) (node (node (lf 3288604689) (lf 792724798580326438) (lf 3288604689) (lf 3288604689)) (lf 125908377247941) (lf 3318163) (lf 123158724952136)) (node (lf 981871590588432522) (lf 7449747535) (lf 3195211) (lf 666607518621007880)) (node (lf 3825606695) (lf 136904298930389) (lf 16644104250) (lf 855758701360300040))) (node (node (node (lf 1237127) (lf 7010528442413815775254) (lf 1237127) (lf 1237127)) (lf 9076653869361651925142) (lf 1957999) (lf 136353803845684)) (node (node (lf 10403111059) (lf 91266445000742) (lf 10403111059) (lf 10403111059)) (lf 48933166964805) (lf 3227925) (lf 1035951073825439828)) (node (lf 6375858207) (lf 14698586323) (lf 3514795) (lf 7231817306008113594376)) (node (lf 58827831877675) (lf 122060489244826) (lf 123159933182042) (lf 972852293282758664)))) (node (node (node (node (lf 548875) (lf 6272568601973985820684) (lf 548875) (lf 548875)) (lf 11879702699) (lf 6913040483) (lf 126450682724380)) (node (node (lf 81000834017446539126980612) (lf 7010591495007622332442) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12819308721) (lf 2023603) (lf 1008926175512969270)) (node (node (lf 14429708439) (lf 999900279326097464) (lf 14429708439) (lf 14429708439)) (lf 13490487432) (lf 3440941) (lf 136354072445018)) (node (lf 15235080355) (lf 52232775721031) (lf 3383707) (lf 6494001586253917896712))) (node (node (node (lf 1597587) (lf 76971183226892) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 15369781444) (lf 16644964380)) (node (node (lf 1695879) (lf 6789194542823244169252) (lf 1695879) (lf 1695879)) (lf 55531042086981) (lf 16712122552) (lf 136354743484474)) (node (lf 118759605059732) (lf 42336231399437) (lf 3178821) (lf 6124949611188743929864)) (node (lf 88859811120685952352403462) (lf 189121973370952) (lf 963870384875814966) (lf 792708305905909768))) (node (node (node (lf 10000375941) (lf 828743702276407316) (lf 10000375941) (lf 10000375941)) (lf 93696104730988573316399126) (lf 135255434215590) (lf 16643866668)) (node (node (lf 11879456909) (lf 7231952430489609371686) (lf 11879456909) (lf 11879456909)) (lf 8412634141899923931268) (lf 3260681) (lf 1117019164847685704)) (node (lf 18143888187405) (lf 7449731143) (lf 3211601) (lf 7010438362724686807048)) (node (lf 7046897703) (lf 16711885013) (lf 123158725222472) (lf 7453367386077380771848))) (node (node (node (lf 9731907717) (lf 8781478923887937257494) (lf 9731907717) (lf 9731907717)) (lf 3825655861) (lf 132507192058031) (lf 15033253940)) (node (node (lf 14161240211) (lf 7010591503803715354666) (lf 14161240211) (lf 14161240211)) (lf 57729796874311) (lf 3277079) (lf 1117018066141347924)) (node (lf 12819095703) (lf 14430134419) (lf 3539301) (lf 738665108095631368)) (node (lf 11476942986) (lf 1826911) (lf 126458870685798) (lf 6051198665889813790732)))) (node (node (node (node (lf 1106053) (lf 828739301008474124) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 15504023779) (lf 136352864206876)) (node (node (lf 112159649513604) (lf 792723697592205344) (lf 112159649513604) (lf 112159649513604)) (lf 4765294659) (lf 135255098540210) (lf 1117018064128081974)) (node (node (lf 10134659209) (lf 6979977286) (lf 10134659209) (lf 10134659209)) (lf 58829979623499) (lf 3424565) (lf 136354878718054)) (node (lf 6778298403) (lf 103367511432038939215151126) (lf 9329000476) (lf 747672309632122888))) (node (node (node (lf 872488965) (lf 1071933684510949388) (lf 872488965) (lf 872488965)) (lf 12282388627) (lf 1892455) (lf 123157516566572)) (node (node (lf 7600842271574581133446) (lf 8191183121224739258404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 125907571876035) (lf 778303) (lf 1117004871196311624)) (node (lf 32437673631771) (lf 112713499443340) (lf 3342661) (lf 7010393326728413020168)) (node (lf 1035923583015338118) (lf 136903762043093) (lf 123157517262902) (lf 7231952413996934955016))) (node (node (node (lf 13221666949) (lf 81370840432660) (lf 13221666949) (lf 13221666949)) (lf 101717107859607) (lf 7047274569) (lf 15032860724)) (node (node (lf 1543675923) (lf 7969822193439333613606) (lf 1543675923) (lf 1543675923)) (lf 56630151028807) (lf 3260685) (lf 1117010369022967884)) (node (lf 2214846487) (lf 12396576851988690042896) (lf 3375445) (lf 675614716265152520)) (node (lf 7046832165) (lf 16711885001) (lf 136353670029396) (lf 882780300735184904))) (node (node (node (lf 221195) (lf 747682203089240090) (lf 221195) (lf 221195)) (lf 2039993) (lf 131407076245678) (lf 136354877718580)) (node (node (lf 10182981046450943836164) (lf 828759095439196208) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57729259986953) (lf 3277083) (lf 1008926177660452950)) (node (lf 1297054836638056464) (lf 48933972254741) (lf 3457387) (lf 74771488571400)) (node (lf 1351104630041640972) (lf 123710025195679) (lf 16644833291) (lf 6789068428839538032652)))) (node (node (node (node (lf 1597573) (lf 738667309400621068) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 15504007331) (lf 123159932780572)) (node (node (lf 1187975) (lf 855785088431357984) (lf 1187975) (lf 1187975)) (lf 14161584323) (lf 7986798647) (lf 963880277192015930)) (node (node (lf 14563860617) (lf 118754235842640) (lf 14563860617) (lf 14563860617)) (lf 8043708269824413548682) (lf 3359031) (lf 136355549839460)) (node (lf 55528894341157) (lf 1108007568621101266) (lf 9329000492) (lf 8191102041038283653128))) (node (node (node (lf 1409392645) (lf 6789095454835348815892) (lf 1409392645) (lf 1409392645)) (lf 1387137825643986964) (lf 61029808365639) (lf 123158993141804)) (node (node (lf 3288473613) (lf 90166933454884) (lf 3288473613) (lf 3288473613)) (lf 117111747322053) (lf 3195139) (lf 8486466154184659615816)) (node (lf 85232590957989897410068490) (lf 1695823) (lf 3260743) (lf 630578721601978376)) (node (lf 3288653861) (lf 15101272279) (lf 109960491499578) (lf 828737105206640648))) (node (node (node (lf 188423) (lf 8191048005539336503318) (lf 188423) (lf 188423)) (lf 105015642742935) (lf 1630363545429098538) (lf 136352864206900)) (node (node (lf 1812127763) (lf 8191210143922015158310) (lf 1812127763) (lf 1812127763)) (lf 98531217821735768226848774) (lf 3244303) (lf 136353132920908)) (node (lf 4228112411) (lf 5839167571) (lf 3227993) (lf 693629111553441800)) (node (lf 3825606665) (lf 1558297154224275530) (lf 1035945571099918422) (lf 8191264170624869285896))) (node (node (node (lf 1269899) (lf 6272631660065350516762) (lf 1269899) (lf 1269899)) (lf 1414162721943142426) (lf 16175186096) (lf 123157516599350)) (node (node (lf 116558232961156) (lf 882806687403638840) (lf 116558232961156) (lf 116558232961156)) (lf 48933166948361) (lf 3244321) (lf 1117019165787209814)) (node (lf 1335331) (lf 1531272257522401300) (lf 3482023) (lf 6125057697579801018376)) (node (lf 3288719399) (lf 1008928926708973726) (lf 126453166194790) (lf 7453151215494289850380))))) (node (node (node (node (node (lf 155655) (lf 8781316788803793485836) (lf 155655) (lf 155655)) (lf 7449468971) (lf 1843422) (lf 16644964363)) (node (node (lf 42334217805837) (lf 6789167515727921758234) (lf 42334217805837) (lf 42334217805837)) (lf 105015575691422) (lf 1666396739890462770) (lf 1117009268034928694)) (node (node (lf 84023517546408279781031942) (lf 1071957873766481976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 119310502109321) (lf 3326247) (lf 136354476015706)) (node (lf 15235063971) (lf 117112082825364) (lf 3187075) (lf 7969732104954111623176))) (node (node (node (lf 1335435) (lf 7010591487311040937996) (lf 1335435) (lf 1335435)) (lf 16174686383) (lf 1603336999258325028) (lf 136354743484444)) (node (node (lf 1433739) (lf 7969741127546529169444) (lf 1433739) (lf 1433739)) (lf 46734412161093) (lf 16577781943) (lf 136354072313914)) (node (lf 14564139145) (lf 1679437) (lf 3522875) (lf 5534653800828964536328)) (node (lf 125355399856260) (lf 1777753) (lf 16644104244) (lf 7453250292487068925960))) (node (node (node (lf 10000343173) (lf 6789149498030877360148) (lf 10000343173) (lf 10000343173)) (lf 31339772698647) (lf 135255904018658) (lf 16644833324)) (node (node (lf 5436088337) (lf 7969786164642314584102) (lf 5436088337) (lf 5436088337)) (lf 125907840311429) (lf 3178761) (lf 131956429357128)) (node (lf 18143888236565) (lf 5302214727) (lf 3244363) (lf 5682272789415183171592)) (node (lf 3288653833) (lf 15101272277) (lf 16644137018) (lf 8191210127429340741640))) (node (node (node (lf 1368199) (lf 7231952421693516349462) (lf 1368199) (lf 1368199)) (lf 9076626847213796245654) (lf 7449960551) (lf 136354072313908)) (node (node (lf 12013723795) (lf 8781559997477323096102) (lf 12013723795) (lf 12013723795)) (lf 57729259987013) (lf 3277077) (lf 123159530258516)) (node (lf 10671579287) (lf 14295916739) (lf 3375461) (lf 693629114103578632)) (node (lf 90068884532267569981440010) (lf 122060489179290) (lf 119856096428122) (lf 5534689831825006821388)))) (node (node (node (node (lf 286739) (lf 6125012663782550487052) (lf 286739) (lf 286739)) (lf 11879702695) (lf 7181475939) (lf 123157516566556)) (node (node (lf 79174300680324) (lf 8191183115727181119514) (lf 79174300680324) (lf 79174300680324)) (lf 1515697) (lf 1859795) (lf 1117012566569861174)) (node (node (lf 14429905047) (lf 8781650079365475319864) (lf 14429905047) (lf 14429905047)) (lf 118760746287240) (lf 3457325) (lf 136355549757530)) (node (lf 12013887651) (lf 52232775720983) (lf 112159246352395) (lf 6789149491433807593480))) (node (node (node (lf 1597603) (lf 8191264172823892541452) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 15369781412) (lf 109955995041836)) (node (node (lf 1433759) (lf 792723699068698660) (lf 1433759) (lf 1433759)) (lf 97926090784102505085681668) (lf 136905708208312) (lf 136354877718586)) (node (lf 118759605059720) (lf 44535388872717) (lf 3195205) (lf 6272523563778688778248)) (node (lf 127005875298467) (lf 189121973354568) (lf 963870385144250422) (lf 7969786148149640167432))) (node (node (node (lf 11074117765) (lf 81369229738004) (lf 11074117765) (lf 11074117765)) (lf 101717107957927) (lf 135255904018598) (lf 16644964396)) (node (node (lf 11879456905) (lf 828753595599355942) (lf 11879456905) (lf 11879456905)) (lf 8412670170696942895236) (lf 3326217) (lf 136352864485448)) (node (lf 1279038238836817932) (lf 14966972619) (lf 3244369) (lf 7231799291609604079624)) (node (lf 7046750217) (lf 136904298930377) (lf 136352864723016) (lf 882780299124572168))) (node (node (node (lf 900799099506311300) (lf 8191210135125922136086) (lf 900799099506311300) (lf 900799099506311300)) (lf 1515703) (lf 131957436235982) (lf 16107962420)) (node (node (lf 7748434236364146507923) (lf 828755796904312874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 44535120453641) (lf 3326231) (lf 1117019165652992084)) (node (lf 14966579351) (lf 14698569875) (lf 3408231) (lf 747672307484590088)) (node (lf 26941055131661) (lf 6376087639) (lf 126458870415371) (lf 6124985642184786214924)))) (node (node (node (node (lf 1138821) (lf 855760899175350284) (lf 1138821) (lf 1138821)) (lf 12819226795) (lf 15369789635) (lf 136353669611548)) (node (node (lf 253969) (lf 828752495148040224) (lf 253969) (lf 253969)) (lf 5033730115) (lf 974935) (lf 1117019163639726134)) (node (node (lf 12416376981) (lf 999917870841004102) (lf 12416376981) (lf 12416376981)) (lf 99739700883462732043010058) (lf 3473717) (lf 16644833386)) (node (lf 3557138469) (lf 119311441748119) (lf 16644136988) (lf 7453232278088559411208))) (node (node (node (lf 1409359877) (lf 5682272796012252938260) (lf 1409359877) (lf 1409359877)) (lf 1387139475112869924) (lf 61029942616135) (lf 136351656099884)) (node (node (lf 1187857) (lf 828752498369429540) (lf 1187857) (lf 1187857)) (lf 117111747289283) (lf 7449862207) (lf 1008922878185996360)) (node (lf 32437539397651) (lf 13758972044) (lf 3162439) (lf 630578719320277000)) (node (lf 1035927981061849222) (lf 14564384981) (lf 1035927979182309430) (lf 828737102924939272))) (node (node (node (lf 13221798021) (lf 693636808134836246) (lf 13221798021) (lf 13221798021)) (lf 135802102669479) (lf 7047258185) (lf 16643473460)) (node (node (lf 1812111379) (lf 8191183122324250886182) (lf 1812111379) (lf 1812111379)) (lf 56630687899719) (lf 3326221) (lf 136354475901004)) (node (lf 4228128799) (lf 12396576851988690042896) (lf 3490133) (lf 7969669054559328321544)) (node (lf 3825508361) (lf 9150593986187843240136) (lf 136353670062164) (lf 74772159971336))) (node (node (node (lf 352267) (lf 828746997589868570) (lf 352267) (lf 352267)) (lf 34638576050203) (lf 1974510) (lf 16106995764)) (node (node (lf 10182981059645083369476) (lf 8191210153817619808312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 48933703852101) (lf 3490077) (lf 1035951073959657558)) (node (lf 158331889238044) (lf 1531272257522516036) (lf 3539307) (lf 74772159660040)) (node (lf 1351106279510409228) (lf 122610245099679) (lf 16644833419) (lf 7010429357724455305228)))) (node (node (node (node (lf 1204359) (lf 6789149493632830849036) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 1876069) (lf 136354072313884)) (node (node (lf 1302673) (lf 101162049536032) (lf 1302673) (lf 1302673)) (lf 15235326147) (lf 16712130791) (lf 136352864206906)) (node (node (lf 14564139159) (lf 999917871512141912) (lf 14564139159) (lf 14564139159)) (lf 927853687049044106) (lf 3424567) (lf 136354877751398)) (node (lf 11074289796) (lf 999917878962176150) (lf 16644104236) (lf 747672311913824264))) (node (node (node (lf 2483134469) (lf 7010456383720266088468) (lf 2483134469) (lf 2483134469)) (lf 1387139475112755220) (lf 61029808136231) (lf 136353132675116)) (node (node (lf 5435957261) (lf 6789167522324991524902) (lf 5435957261) (lf 5435957261)) (lf 125907840344261) (lf 3219847) (lf 1117010368754532424)) (node (lf 86871821664394) (lf 5436465227) (lf 3293511) (lf 5534689829625983565832)) (node (lf 3825524773) (lf 14564384969) (lf 117657073008698) (lf 7231979435594699227144))) (node (node (node (lf 319495) (lf 6789140491931134230550) (lf 319495) (lf 319495)) (lf 135802505322647) (lf 1630363545428901930) (lf 123159530078260)) (node (node (lf 10134659219) (lf 8781505954281794551846) (lf 10134659219) (lf 10134659219)) (lf 98531217821735768159698950) (lf 3260687) (lf 136355549642828)) (node (lf 6375596059) (lf 6107603027) (lf 3277145) (lf 6125012661583527231496)) (node (lf 7046897713) (lf 1558297154224275482) (lf 117657073172566) (lf 972852292208951304))) (node (node (node (lf 1400971) (lf 6789140494130157486106) (lf 1400971) (lf 1400971)) (lf 1564735) (lf 1974448) (lf 136351656132662)) (node (node (lf 1237015) (lf 882806689014251576) (lf 1237015) (lf 1237015)) (lf 57730333810761) (lf 3277089) (lf 136353804009558)) (node (lf 2886000675) (lf 119311307415701) (lf 3359091) (lf 6493992579054663139336)) (node (lf 4228259887) (lf 1008928926708908190) (lf 136354877718539) (lf 666609716033650700))))))
set_option maxRecDepth 524288 in
private def p15390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fda44ec4a1078212ba413c827029222724fbc215031206d24fac20f13e5063e0c78191092927ce0c081b493e303744ac49ed80f20d2426c48c9819a02423d8c9ed0f62072c46449ef905200f442649ed83be07140ee879e873f01941cf49eb881e109a4d9c9b305b127a617782dc93cf0f6c18b455b8086156a4f2c0d501ba1fa24acc05d12b1278e02b803093c3106c253849493bf0d3421b82da93bb059c072811292bb05544ae810493b70f4c25849d9881a10924ebc4a3095927561b583e48bff038409f45ef93aa17fc2f749d5881617ba2ffc3d30bfd25061b2894093a70d941c049d180e601dc0cc81f4939f146c11b49cd86ca0e1a4e5c2c106c60e1214ec48f085e10b402b829d059527261b18382938f15c428549c5858a10c24e1c18d12e5270620c8030937f106420b8030937b08bc13e49bb830607a2230c07900ee103c23049b98032067a448c0510121216e190832505360cea0b2c16502b626e20b2c16510b6058c448416582c205740b2885c9373057c0ae886e936f01741c9857b1262041a044c14d011126d601d82e905b626ce4ce806a9363011404849af82ce039409f49ad82c20924080498986d60fc41f14141827e050407683e2930f0d0c26c49858aa60d6225fc4bf011116260b8858892bf0ecc1b1894092670a5416c492581be044a27dc1750116134427d458d84be096424a4589843e24922c3c4e509a5161611782788b070cbc04545038206140c0d645818726041a2adc37501e9121e14a82da853f156c2434269853e0a7424a426384c6123413444dd80ce13722bfc0c3131115f61a183588af70d244af457982aa26122b2c341130d1576180893280d7016c035408d80e6023209dc075027504f603a813c85b7018416d408980e6022216cc06105b10b7e03082de85bb018416e41ad80be06b2083c05d020d040e02e8102820b0174082431780f20c5a045c0730115079e03b81e68a3f161428f40138b06004a2a1c5830ab913962c184e489b3161c26c44b98b0e12e2295c5870a85149e29585268a3714ac28d45118a5614422adc5650ab5155e2b2855689ef159427b45758afa15d22b4c57d0ad113062c684c08ae316342b845298a5215ea2a9c5290aa514d629485348abf15e42af44ff8af213fa297c5890a5d121e2c08486898315fc24340138982004a25cc4b90025255606e805d12a925d60338974927701fc49d431d81020c7204ac07b012906ce03381b2863f020418f432381020c8a0ddc067037506de03381b6836b019c0da41b980ce06e20f4c07f03d107ae03f81ea83db01fc0f6411380ca044a048c07b0121023e03d808e812701ec049406f80c601ba09fc07d027d050e03e81429357127c25549238092248a4d4c5170a1f15f428749a782360a424d2c4a10955268e1ff840113430dac1f4496189f205540bc495785da258226fc063009201ba04cc4df013113ae1e8840a89cf15e427344dd80b6026402d84dd0b0613ac4ab499f80ee25aa4cec953098d266e279853893330e2c201497992f205e24cbc5390a8b16242a2499580fe083405a432181020c824c9c34106b1264602d899092b302644ac8102932301ac00282d8931f0974143498d877a102a192c0810649262e033820f0169262617d8354930f016c17782da89c3138404c498580b6040a0b9c14902e514de29b85871307152c1ac49818996153a26cc4d9013124ae06081788ae702644958178897b004c04c8573097925fe10984748a63160c29845418a5215024bec183033d136e26d809887fb02641ac83fd09b125ee109847689eb060427a494b80ce252a4bcc95b09f925de2a9852909ad259e03d80cd12cd25d610781b29297083c4a54969845e065c4b44973845e08e24b8c22f04f525be117823692cb032c4b2496d845e25a2280c5830a01132e2c184ca92d7017404c8959020d25a611b818d04f514862c6852089a316242684967809e023a284c5890a11259603d8045011d258e26e809892c3026416d84dd0a77160c29d495f85320e4c16f44c380ba130a080c05d020125764ac80988987130c04c495b8b0613aa4acc4eb0b061372261c4c309bd13a62c384e892a302644a884c689eb086c0338251036513b62bc84f48987130c276810092af06cc120810092ab056c08044f38b1213ca25fc4d1097e13ec0b949538b0e14da25dc09909b212ec2a583548ae7162426d44f18ae613c2495c95109f1050603e81408b17026426c8573897613e40ba450389da15e428144e38b12138a0d4c07f03511416040892a898b131428242178b1615ca0d4c21703d506860d0801b0351051603e80e5028925462c384d8929f027c0508286929b019c10d894b830206ca017c01d005e067a4a4c07d0289250615e8380831b2504290418b8316063424a4947821e099a4a2c4a3128709c4257451d8b1a14724a0c58d0a2524fe1af8378927b0f4c20545618b1a158228ac5850a29089e1148227016924ee10a81e892730ea449bc35d06ed24d600c802d05951f7e49a87df05da1f6249ac9330fc20bc43eb493385fe0bac3ed49318a7a24be2bc84ec925b06140c3849492570d3c192492989420fe2493c47708fe084c492c3530169248e03180cf00dd0ff62c3854a8747084c239439f8746122c1cf43f987fa02c41fc49218926122c0b3816904c9) (q (ReplayFast.packedGroup 6 0x18c3a147458e82018c17782ed0e891d063a5884f00c621443a0474b851604941c7428b80c61dcc14588730f750a2e1458773071e0fb4177840700c601943a583930bb20f061e085f28ee7240403188710f6d0e3e14583ed08120e3c031839f0fbe1dec17587e0873f0bcc3b9438f860a0fb41cf806500c61f643a8838f0bb11dee03187df0fc91dce17782f51239163e11081c710d90a2e145840b095d0a2e3bd84af111e222c033806310aa04941e3878f0ee6163c10481fd0f660a2c3d5458f85c6018c3da82e10046005416583270b1e031c032874b02aa0d0402c857290ab1dec447806310a9222e447888b0ef5223e3bd812510e221cc480487185de21c2445c063024a1eda257c4af0be50c16182830106062462182c913060a24523bdc0630ef61d044278851860621423bdc77b05de113a444c4ff02f11dee031877b0e85221e29e853b125e258c00481028f9f0b9c3e74885882a10ba440c48f09120e8242ac1250f75113e17a88548897113c244844a90e70bd4484487186062412434c06500c603c40944587829a161a42ec24904122572421c997062d208e14c83168ebb056c4f8472b90461cac0a5875c904705340a387288e67067421445878116161c07a458f80c601cc03c858f0e660cc43dc477b80c61d1417687408eb70194031875b05da1d422f6c0630ef60bb43ba45b38bda16cc41144af84ea210c2574857894609c613884ac895f2174257806700c61f8c47581cf123d12be257826b0b5b0194031812e895f019c0328945134a09d442b88d7095e240c434849f072216b2437c295136921b603380630f2a219645281d311891ebe0de81c10f5d217643280ad01560194200885d07fd219605680ab09421002431c52f055d16ce2d981ab0bd9177625184ae8b5b17740d585ac90bb0dac1d04857815a02ac4fd84009087275c2d980ab015a0f042008843095a127c2ec885705ae17b242bc3d50b95210e0338065120621cc12388e29083147c4b9483b91d2070445e4837838e0704456482380ce115416b88e490431054226480d899a14f4177899090170a5417282d89013086c4c745e78146028423a45e58662177e14d831c8b7f035c0a5813a81c7038c1b280fc8b6b0f6c09e410782b6037408345b1840606b22d7c055059a0b441bf83108b57032c037459d8592014c218459b8ae2144a22dc31308b504ae0328063025516661b1859589521252211c2ab081e108a161c41508590ad615a82c30061164e02880948b23103c21289cf0ad909161ea84b08487164412185c683df23bc41481ef11e9090e2c88595049a16c412184ad0b56045c05480a7014a128424f8599125216fc2e082870b6a170c23a846710ba09144874243849a16c42c885ab022e02a405380a50b2612bc24f85c1050e170c23a84670485164e1e685910b2616ac12685b1022e009400b80fd00f601f440588088b2b0f4c12684b0848721c4436824310c5164612685910b5e20342d8859507a612bc2ce81170152029c052849f0b3611d41438467050221c447c824711bd165612685b1022e029c052807f0bbe16540f28287050220822efc24d0b62222c08b80a9014e029403e85e707b204e414384030bca208c0f283ef0bbd208e03f807d110e220412188888bcf093441b882303ca020403e88410bcd20de421808100fa2102411c5b1022e029c052807f050e20864608865048e23b2406c591049a168c2cb88590ba6021c40681e50c09203608b80a7014a01ec03f8821101a091414388228b5f17dc126889d0b5e176a404c07d00f6202441d89ff048e215c41b45bb893e12b22d7c38b0b22093408b80a9014e029401385af07f616ec24f81bb050e16d4140885d91ee21bc12388dc897b0a6425e45e5911e217412388848b77093425645b587de17922d8c0a7004e06ca2d7c24d071612b42ccc0a9014a020403e848b08020faa2c8c5b50b7609342d8888b0b2216bc2cc488b877627ea2d7c13907b202a4052807f00fa16bc20183ef111607942dc45b1849a020403e85b110830fa4245880f87a612ba404c8111012091c40743778aae0dda41ec841107a05243fa424d84ea0932446c9fd0a3121ee21288138ad2145a405c813028e052c4054879845a08e243ac4a50741215e0a688568b4b065c0cc85a490b3020403d8336907f066441cc40f0849209e207881783ca117224cc08100fa1262409c8370fce052441c424d8b8e045c1268597027217a42dd80a7014a020403d807d07d20d9440982870502205a409c025002e03f228fc51b0ab112661b283e8849b09342d1826b12d216a2126c5a30b76029c013807d04f606cc12681970b5109ee00b8027033d093643d824910b1045e05380a5107e21e41438025014a044c07f807d022e22742cb85bb0462209c43a827b0a46147c40981150ec612640e5824c90eb00940528113010204e42f489890bed209e03d807d104e223208bc2750b2e045c409483b80f601f443a883b029a203a43cc83f004a029408989f9078221e24fcc83f014a009408989a510f30a042dd4843850216c2409c07b1026205e4fc88430296205a409c07b00fa204c43c49ff80f601f443b8811029a20f24fec55706f12686040807d134127ee25084ae907f20fc0528025022622742e3483f84ea171a409c83f029a204a4fcc1470292) (ReplayFast.packedGroup 6 0x239e0ab80c709c1238610c81e8878b0f142554815902a238421b88e6902b10ec21c8910902320540a388109403065c0cc8672913b012444e471d8e3a114c39049ff88ae1c722efc34f07c2177a4fec34f0bbd27e61c883aa806b00d4035453582d604fa0d3c42b034d135e29a84d68313062410a81b293e30bac1aa49eb853623024ecc21d037118f631e863e939f0cfc1ab41a780ae069a1dac3b5095518f613a863c938306bc0cf463d89620f4c31e49bd869e0c724dcc285052126b61378290901700dc06b8147018204ec4d6806a8fc30d2c405477786820e444054751868e0a6416c45f381ae054c09d45d981ca1d422c0c1630b01172e14a82e506ea0aba1cac53d125e040a1b0c0d506c20e522d9c2c1085900562f985b3002a21c42e545b38be61ddc438872d0b9617643f0849f0b651f863f085f28eef09ac4eb85f2831f08640c781e887770d043bb40bd89420eea01fc0bd007d022605d8088901f128c139880e90bb017c42e488780ba221a4b4c15512d126ce17d803b00d515e63bb82ef125e15e4008800313651d7603a875c87770eec25549b781e625ca4dac05505950e0e1e383828fcb1f9423b491f80f6020419c491780fa02041f4411182220e823f1c91f122e0bd43f1448d8916123407749b1882e0aec21645958b2a0fa24d6c4f3099126962228494932f129c226436986ca0da44a44191832207a24c8c80d0e0d263e20c842e83e707940f9498987e227524bbc053033d166e0f2893b0b3611722cac08112ed0836494859483d708340f5459586d6165246fc1e504f1160e020858283db060c0f641858922061446f497f805626e24bdc057085925de14d80308dcb06ac372496981aa040a49cc9390c65257624783e891ef027c47b4947843606d24a2c4a7125212523d5c03700d51d6e3d587810eb6228a49dc19712dd24e632b81e50cf124b61e3840a925308cc49445e78bce11ea48cc16f025d1dee3bd81ea8f5724643d54929846a00c248ec21d036924660e981bd0f1d24563de88f5038e2362489c4a9128d1eae461875b0f551ec63d881e303be07343c6485b90b6230c0e787aa921f08bc116867c90b707240f0878e86330cdc42d83190a0923e61d3840a8b9f00542e746b5855a1ad21e7c49f079e12aa47bc0a308051ad615586b491df1244246844685a7106c16948ed92ee0d52462c8c50a2523ae207845c87f70d3c1fd48e9833a20da471c7d50851237e2168057033d23761a983fa86430d3c19048c58ac20f7a404c22d032e2022460c34f063d22f61538938915f1bac36483a90df122b605980a30455229614d831e846f065c11b489d925a067a1cec3630739223e026808e911b0f34445c27509610e761da839c90e70134066808e901b0fbc37c456b894a1252211c80d13d50dde155842306ee15aa404c26d046d1f5e40487d690e309d4122486d87a626aa434c01b12e9219624f8275095921561ae888c90a306ac454484f8ce6114433a44418822119c220483b886610bc16389c0906f08b411b480d902608fa404c97b08fd1f964bf847e8fc309ac25647df809e025223ec35d06f11076442844b08fa10744a547db82aa25623ecc19b13b11f5e1a88474864b028c192439d89420e723eac5570ad50a8e151829b085916c6106877a832306440c1842e828b059c0a2439f882a16c2182c305073d12be257812e831b26f40c6896e88830b5c22044638822119c23147cf855624e23e0c62d01e61bca202c3d308091eb6096830702511dee10c847881ef010c07b477781862032046c163136d00fe01f808c8eb7072c41b444f85ea113a2dac15f0b69160e05f8582811300f4044457d818e15f22bdc0610af50a2e19f828a8ea305ac3e54745807a1d42398c16d101116ae02285aa8e5b09d444e472b80ea01dc4de45ed86a6086405a45b1893e111a2c7c19d03e915760c081b289f7083c0dc40f786ea03da257c925026111c60bf85b088df014c07e441d894e10542234305860a1f7a1cfc3050fc215743f24305873e0c121e0c0cb13610be60b585fe85a71074018428b852e0ca418b412b831224ea056c865038e1dea055c46f016611c202cc20f0369008e0ff80c907f90086028808e802b019400a806300421d6c3aa401585c20be40118015025602ac1e382cb00b21d1419b40ab82560f042c785d9072612ba02cc0ad00460c7c3d6828f05f20cc4010858f00c60164039873905da1cf202cc02100c601642f6877680b30be4198832700420a2c06a858f0156019c0318059003e055427d87390e5a1cc41a080c703fa1f04169839302ea1cec39587cb87c2252227dc155051600f405d84fa8f830554062895885a713f427c895b09b20b4c08142f980420be225fc14d017612fa010c58f00420bd41778067107504ae14580f102551ece0b1874b8726040a2c7c7ad0e960084147858e8f5b21a4145458f8b1e21b43bdc1c1115d1dce0de87ac8ea3053405d808a8e970a2c03187b70eea1f5c063806300ca1d440aa80d500ce1e543a5817509fa256c4d682890f811d2e031814d0e6e1d1604e8015011d13ee0a684fa80430054010819e8b0f00f405d85868e8710b43a0c48f070d0be603187410f961f5c17c87da8e83113c3ea82e30fc1113e17687ce871f12941d2408d83e20232145c28b071e04943a28741089e))) (q (q (ReplayFast.packedGroup 6 0xbb40ef81c903aa1fd43f787ed09ea1fac3fb81570736277c0068022873707543f681df0fea1fac0e487ef09ea1fdc0ab80c904020d04030853b12c60cd603b812b82561fc2187c28d0fed0bc640281cd02361fd2173c9c312e10b46408883c859f0b3c429832d0ffd0b3e19783290ff90b360aa8391020909fe1a082eb06b103f602a80fc84e70ca44e7427181860c041ac898100d5094e4ac8887049b004416c41c3838622dc46c81c10f79070e12681cf03861e02126c8a303b61e3a121c2431152078c3be424383ae07643cf41a58f62216c48a41a3830a06820b2c0eb027d02f606780a9809601ba053c3c308150296162891e805300a442b824280fb0d1c25e40298b8e181401481e303b607842d185a900e324ec4d481f28053090c038802901521f92038c8570c1100a6014827b110900a6121802900e2128c04d801700de0f544a140718bf6005c03f80270c0a01c413f826f0b8e068c2d1819903ca16a4455858503be149428781f280e3181403e807f0b8e005c03d80270346168c2d285a9045e26b411081e503e621f440c850d0a2a08f40a58596805301c401480a510ae1802052c071014a114442b8766814b215c2fd40718052069405380270376029414380710b7217f42e1843b05021e42038c117014e009c0dd80a900fe11d403880bd02ca10ec2db82810b8105963c584590f4102f63d184590f9101c60538027037602043e187530f2e205412485b68053029c05280710052129c143402982ca02f401480ff00e2069405380a5049a123c1d2828704e202042f486050bc60e4c3ee831510b2174a126c44d00e20934256877482cb01c4040807d02ca094c1f5848b091e113412684ad0bed094e038899b02cb020403e83e90916123c226824d140612b42fd84570ba100a621a81a501520294040807b0052005c0b282530e4e1d4c05e83d90932268420082730e9e280c167427385320d1c173832d10860b6a05ec253034a02a40528029002e0ffc20180bd094a0b3413983b9059e113c2e8427390b209ca166c36307620e82129c0710052094c1cd8399122e02f442c8273070216bc4e442738bae17ec0d28029002e0b442e9830f055a174417887d084a702a40528081004a01f4089840304ba25744cb416580e2020403f807d02ca1d843d387490f520f6c19a416582ca01c405380a504e60a1c040825304ba1ee40e6879684e701c419a81a5014a00941398315059a044c2538253095a1812166c2cd066b029c0528287010201f4253825304ba265c24783eb095a17a2139c1a505320d1c0388435014a00941398335062e151c29d850105be0b6c1c582e70226090412e84710f250cd614c8347086a0294012807d059a044c19a85070a820b6c173876507b61f4a166c299068e10d405380a500fa0e2c1ce82de84e7069414c834700e210d405380a500fa09cc16682e1073a0b6a166c029002e2164166439d8a7e1314143833584820974238875f07b61e72139c299068e02940148025002e0c5c2a3853b0a020b7c16d838b05c20bc408982cf0482097424c84710f360f342f44165886a0694040807b0052005c03e87470e4e1d643a983db0696057c14c8165062e151c2a4853b09da0b7c16d85bf071a0b84173873f0eae1d3c1bf82ce82cb02043a9807b0e4e0cac3aa4071886a0694040807b00e201fc03e8775093e16ec2558735066a059413987270e921d643a9820506960a643aa8061017e255a1cac53b05b50cd624f85bb09561cd405480a5010201f405e8499072a0e744d1807f01021e9c03d872f0052005c1e782cf066a1e921cec0bd0932020403d8029002e01f413b87290ed2266c1e782cf0eca0cd619a844f0b910e5605e80a9014a020403e89a3093200a400b83cf059e113c2de40bd815202941ff80bd080509ce24f85bb09561cd40b0843500c2020403d807100fe09cc3ee873b0f520d1c10283950a76258c05d8778872b02043ee8299068e00a400b82df05b60e4417082e70fc61f4c1e682ce84e7127c21a80810052005c1a5839304e60e5416f82dd052a0b843e682cf078a0e742ed439580fa02043b480dd0a7a24bc3d94273886a01ec03e857b0a7213cc13983950e5209dc06e85b484e715ec29e892f072601fc03e876101ba041c1408272872b10d42bd853b06960584030807100fa08141ca8963017e1daa39ac435010201f43e187630e6a1d341ca87c68957047c255473581021f0c03d8735093e00a400b899b079e0f14167844f0f7e0cd42e4c32d0b91266e04080a9014a01f44d1439582b603741c983950af51dd62fd84570ecf174450185f684e701fc03e87610e921ea42bd899b0b69093605380a504a20a1a0d2c1a5049a01f43b3807b0e6e165c0a48774849b127c25682730499280e014801710b20c44501830c834b029c00b8027036a1e540e181a50f091d061628741138914d61f4853507c5286e33481990c6119160cd81970c8928661378130942f03040354a158ce203cc312499d933a1d42509c4d10e8928464a9852c941f030c4d94a0d86a6111a505c40b0d81172e02185ca941308bc13ec1e504f911e64ec84fb08f1281e0cd826d045a164204ac04d012928161628380849706ac118824a94070b441e182cc92230d8c254810f074121de140823104f120464888811029621da488c14d1021) (ReplayFast.packedGroup 6 0x1ffc2a082990726113c16c41c9877214e40c7416d877203bc40380590fde017c3f387fb043e1fdc12483c3031d03be09587fb01de041e1ce87f281df017c3f380590fde05b4077410184920c3a077c1c90ff50166015810701de0ee402c87f281df04cc08380ef005604040c740ef8ff6017c00f8025005603fc19e834d0696201c401821d037602d411a80ef06de0db447b41e78482130a0e4c34d031f017c3f3807502b6057e069808d0985041e3fd83c300be04cc0c7821d0256110c3f3815b00ea1fec02e808d01a600b400c801f004a00ac07f8099125e057c2c0810710060e2c1a9840306de25140d9418f891a23bc223848f01dd057e0158548820309040db405f80be04043f9820f0fde0576178811a82030e6c02f80e90fde086c11089a681d30724402405f804a017c074818f0fdd017e08087f701d21fbc02f80e50fd2023419e812b0ff60574403835306a21ffc40187fd02be113c4f6898282bb0e743f982f10e4a072c283413d851a1fca080c0e50fd2034c0158101027a13b40f3835306a2057440141e781d21fbc012818f900a05fe07f81c9039e1fcc27a872482bb1ff42da8277089904f609580e50fd2057407487ef00be01d4046853901310406080812b821a1ffa080c80701ca1fa40ae80e90fde017c03a808d01a600b401581e90fe205fc13b810103ce11643fe83a5013213b409e83d90a0a12dc401410180ea023428483a509b503a6084802b03650236101808d100e081c095408d840607e4069802b07d60d4c1a887ff0ff6200c3fe808d0376090422780e90fce0e4c2c089310ea103a6015820303f202340dd80e904c209743fb818f020102361f5843506a21ff41a988030ff6080c0fc80d3005603fc0f487f1040a1fdc1438731048202343f343eb840607e400f8025005603fc05a81e90fe207ec10287f30fee13d439283eb100a1fb4281894a8947110c4d2444d83d21fc2101c7ef04061fc40fc802b03d10ff64c284ce87371c940f08804860705641fe416d848e09242864101840a1fc2001c16100ba0434001816d098e132c4a984e9020200443fd83410aca12f421a839a82db04340b6806a800705840028003007204043f684ef13ea150421a85650ff50bd63fd82f5086e201217ac7fb052a0d0417082db0a76153c2be42cf8ff21fec14a834100c20204170810d01fe0d3c16788070fd60c3403180cf09ea262c4ca82110fde1fc43fb843f02ae0e5425e42cf869e03fc10984f5061907f63fe82cf139d076644382d8835b03fc0fc820109ea1fca0b6c303100903fe07f87fa82a3154c1aa410d818e1faa07fc0ff0fde043408dc4a30e49043608d87e702a20474086416785c624ca086c7ff02361f9c0b7880310021024175838d021a1aea0a8c7ff02361f9c0b387e900ea054407f87ef00be1fac063816d0fee08240b7880305c20ff208dc7ff068203fc3f781510fd6031c08d8393100605c40b587f70fd2279410482490af5046e3ff87eb018e0d040d687f702d21fa43ae81d90ffe1fac1a080c701fe1fbc0fe87f302360b8429b82dc859b153c1ac411b8ffe1fac1a080c70af21c9408d880101fe1fbc49181270fda06fc3fa41d981fe11343f741ad8ffe1fac1a080c701fe1fbc104844d0015046e3f587ff02a2031c4bc811a831313f40bc411b81fe1fbc166811b04921fda08dc15102da05a40b887e713ca1d2c40140ff815e03fc3f382f5031215743f6811b0359062607f810b0fcd03fe0c480ff05e9062605781b30036027c17a806f05c21fac0c487f100ee06043f681b9086a05443fd880503b21fd4093880107221ffc063834105ba094c29e8205125e1fdc081816913c903fe2d281af048203fc3f58805020a1fcc0ef87f5024e20043fd84f30ffd169605789f303721fb440281d904de1fd217ac8050e4a02bc0ed81e30fda1fd42ae82550fce0bd43f5457b80ea130a16fc00d0fe20b7c21a89f685eb1c9406080af0b4a076c3f6855d13ea090421a87fb05ea15ec401816b0fd22554277892f0a82133403580050aca1ffa2d2c72503c21fca2bdc0c107260d2c2bc87fe8a9309040d941ad835a1fd2294c16d0225140e12881e30fe914060aa87ea88370d3c40141058fce1fac2a380cf041e2014014824100ce06d421a84a708d201bc170826f0f5a1fe43ff87fb052a0d0416d853d125e255408281010fd20e4c0698803006205ac20d8a0d09e913ce06382cd04fe154c2774469900a09bc02480c887ff151c0bc41ad83b22012064c3ff0fd9003e21a87ff042a1fc403b820f0fe60874403805d03f202cc05780c9068a138426d852909e611a422c84b70ffa200c20183d907c21fa44f282770279002e0b0805d049200244b1896b0a02003c0d640098012002c281454782aa055c3f3825d0fed0fae40280a3013e028404d853f0e4a13d41f5453f83b6201229cc7ff06821fea286c30f0fe90ff61a183fc8a0f0a343fa44f580c6033c05a406980d22862262c1e3100912f603b820512c512ae3f784a3839e201224cc26913c509ce06482e30a9e09ca238c8890aa1114605080a308e5113e1768804889b10ec40243ff83b21fd21f5c1d50fe50f6e06787f303aa20121e7c0c906b10f16434806e873b0e743ff43c386821ffa1dcc0c90ffd0e961a287fe873b008c402439b93ee1fc2011c34100c2)) (q (ReplayFast.packedGroup 6 0x44e23b83530fc904362498233027e1652083c425102603b2082c72108ce1c8a080c2bf085903fe4bf846e81df10542b540ed845e08f2024c26504ce086c024409d86820d5a020c041055e135c045409b813a026a074c3410af1034e0aa817481a30afc21940c9827e050c0b583e2818b0d244f3407d80f201f2059c0e1129101360268090813b070c0e682428137070c12181cb037e1e22046c08d01361dc40e088988137074c0de876e811b22543b681c7112501a60cd859080cf05ac1fd405f845e067450481e50b1e052c11e405986c6281201cc0f310820df2012c2bd0711008e1608385091e10b200fc4e501e9003e0f288768017031401c4009818e261a001c0230e4a000c03387ef0016008c392894d001d000e0118725095600243f9800300461c944a5800f8a7e1fb2004c00300461c940e981c700121fb40c087ee8013009405080230e4a071c0d987ee80071fdc03387ef0ffe008c01280d100461c9400487e70482000a004c15d0fde00244a980590ffe017c1c580230e4a007c21a87fb0a7227a2004c05900be008c39280670fde007c252800910020e5c0c58975004a1fac03387ef09f202dc1ff400980be0094011872500b2019c3f7801f094a131c3ff80b7013a026c0048301001e26cc3f687f91296060412d849880cf008c08d405f80461c9402f811f098a1fd202cc0590fe5017e0118725001203fc0348112804b009402cc023073500963f9880500b210d4012405980461c9402c8067039e1fba02cc02900461c9400480ff039e076c0f187ef0fda1fd44c5894b0302095c19e824f025612643fc886f0ff501260c581b4804b008c39281cf03b61fbc4fa87ec8047016421a8049004602343f940238ffe012402c84350ff6008c40388050052018c07f834105da02cc10e80b506a200943fe854f05320e52024c059086a1fec0118807100a00a403180090142033c3f987ff06820bb402f87ef088a07540ef87ed0fea01242ae8181049e00c4251849905260a843fc82db0ffa14ec139405f900a028c050802902fd0166402802900be1fbc02c80a1014605fa02cc7fb100a017c3f7843b0046201c01487eb00c603fc05980590fe502ce07487ee811b1fec0118807100a00a43f5806301fe016610980590ffe02d43fe810d06820bb41a9829910060b6c0ac88890a79017e0118807100a00a43f5806301fe08744ec891d13e6151c00d87ed07b602d403782e10fd61ffc086833d08e20d62011c805004610dc3fd402380461ffa01cc20112c5008e3fd880500461fcc01c880100be049c49180c880bf00e440087fb100a008c3f982ed021a1fac18387f900560bd429d88030a9e0b3c0fe403980be17bc3fd880505da04341a68061005209fc2a785530a760b6c16e8299071a0e443fe88030fce00e41a781ad09c1017e3fd880500461fcc06782ed021a0d34232802901fe112c4c5805f011a1fe4183880104fe153c29d82db05ba0a641c6841b0ff902363fd84650896017c402802901fe008c3f980cf13160bb408687eb00560bd429d88030a9e0d3c0fe405f900a008c3f980cf00de11a41e2405986a2084c27a40398fd605640a988030bb21fa2015c34105c6121a012c341089e0f3a00fc4fb13ea1fb43ff801f03ae1fd200fc24104aa09443f380030fed003e01c8a170fd5002e281880480131fec1e187eb0016056c095800900be1f9c04680d30fb5002e004800f0fde1fec02f87e7011a04ac00f8807087e002c3fb8211020d007e004800f0fde017c3f3808d01a6087c10c87f70fe20584124899e801304ac02f87e70a02017c3f3800f0fde002412387f5003e1fdc3fd8391100204f40e3810080130e2c004401f80be1f9c1c5800f0fde0924004c02b00be1f9c04680d30986002440180590fd2007c01280ff00f21ff41a783e111ee02d2015c009100601643f480ff016600ac03c87fd01d70f84201402b80be057c3f3400f8fd6003c10a87f100ee023410787f30772017c3f3805d04361fdc0b084d909f205840bc400f8ffe04ac02c87e901da03ac02f87e7011a034c015800f0e4a1fac0aa80ef100e128c0ad81e7037503be3fd805f005606cc402810500461fca007c05f0fce1ffc095808d01a600ac007850109b9003e3fd82ef0012200c02c87e9005a01e400087fd00d60d3c1f0831d099e0c9c0a84009805600243f7800f0436152400487ef00be1f9c0b187fb07260234069812b066a25aa007c7f70ff6034c02f87e7001e1604277854112b600243f7816307260174046812b12d612f416f400f80121fbc120805f0fce058c1f680590fd203b401581b703660e3c007400980be1f9c004824901de1fda004c7fb02da201c21f805f0fce058c1c9808d01a604ac004896a81df03bc3f9805f0fce091c283416d81de1fcc02f87e702c61fec1c9808d01a6084c095895902b700ac03b844c81df017c3f381630ff60e4c04680d3077203bc4038959005601dc47087f081df0e743fd40598ff60f0c02c87f701de1fcc0b680ff02b60904143415b81de1fcc1dc818e8203049c392405981de1fcc02c87ef00be1f9c12481c881df03bc40380590fde017c3f3815b00ea1fec04680d3004a03fc109812b040613d439287ff03960d043fa81010985080e077880700be1f9c0ad80750ff60174046833d06a20d4c27087fd1006) (ReplayFast.packedGroup 6 0x1b3437e86ef117a1b6a049c6d10c9e1c0439086b30e460b5c098405f832e06f2024c96500bd008e0e8804910ae09ac0bb813d0046034408086eb0dae19c43238625012603cc043800301fe10cc12e810901f9040609e8161110a0b0c20a897f0362090c05a81af0215034615f80d10202123c244889d0619008e2d982870045012602488570d91012642b80210e26191c338826b0c4a04440bd871502ca01240cb86eb021e03cc35581fd0a2e14642ba855706f21c5c2408467102d05ee42b80210e2609ac161888500ae068c0ec416590ae1c1c01087130c4a191c338826b032e06cc375810f01e624fc28f81fc8223215c010871303ba1c5422a86f9092e191c355871708ce07942088441042e1172024c36b095204440b281b9054601240bd820c83bb129c16188851042015c4e0410f874e043c4408267040604b20ecc257033d05de42b80210e25044608889d2826307944784107867602c6439847e80bf0254098402183be13ac42b80210c66077c0cc865d08ae24b4330898d04a21992010c1df10ae02c40ec84eb131a066c20f892d020e103c0ee802102ee109c02f856c83bb15dc02fc45700bd076642b841f09d60762058c98d09d6066c49680b1020f077413b40b1907215b402f8279020e02c43514107881e041c10e81ca84f3186c17a861684ef1ac431586ff04ee1bc20efc85703be19c202fc5270a36144430a863b0d9e017c34f41df90ae0c3c0cd86470e2e1aac0ef822f03ca07cc28585210ae209e425988ea861f215c33888570c8e1894355821d0e2d0c2e31580f30de10c0e37780f30c51075e490836883a3215c38c41cb8c8203cc30541c58336066431741bf837e072c0e2877c837f07440df81d70f1905061f9831b028108760ce821c85eb0d741d483768163094435240af815e02c423a42f1844211fa10ec21d10710b7e156837a84b309b412c409786ce025a15dc0c706050ad62c980950126273416f424990261cca056c0ad056a1e12024c48f009104461b1811105920aec12442df880e102c1d888f682cb12a41b181b90092059212ec25d085d0b76496871885a726bc09442b5815a1dcc3ca401b8036023a0bbc2b502ed0b3e32086d3010e185a15cc919095d0ade1af86f0856b0ad437682a705561b6215ac2a905561b4a150c22b08f5074e0e9878e851b0a3421c843b120d0a36467843711b5074e46782ef11a5071e0e987af0f0e071c45841d3918e074c45341dd8dfe1bc41d486ce839707740eb81cb1141094615588e30f9d092612582490b31093e4f08251049d02960528741138a0a1e07c80fb049509f6240837a84e70f4415f833b12ca0c2a12cc19b106d091e063827c81d303040744235848e083e20b827281cf0964073410d846a043203ec06100f904fe107813e80130564004427d868227c2118c23104f90a1628a880884ff0b0421942558902109a0b2c36307c60fa412a83f702c909de11781bc84e70ae4216426786da0442132c1331411098e1fa8406836f0b041e581b6821709bc142810b04c506c6253846d03621122088c4a9022109862d881e8836f26c4014842d091e10640db425d892209720c2c49103090976244825c830b0614217425d84ce09940c0894680b30edc02c42578302244a010c47704ae008212dc4770fae008212bc46508b509561b2849483c7078c4b941bd86ba03cc0de837884a714842c241c9876207220f1c1391189005600a81e2836f00540db410d802a0432128c01505a5093e00a8944849700544df420d802a0832124c0151251091e00a883a8487005415a4241802a2652115c0150b11089e00a8226843f005449340b5802a02d2018c0150061085e10b856e828305041f3418b815e027c115818a82f70b242ce838682ef1ae435a86ca812f0adc1c04065852a0aba031c17b012e05da00ac015043e09ac121859f0b5a0e9c12085d500c6019409480f1077a17841ae83790ab2146c2e285a7032e03b2121c3d30b5909061e385ac843f087c13a806500c600541e9812e843f087c2e783d10029087e10f85ce84670d0416c421f80c60c420e2c1c50efd074e0e9879a843b159c2b685210a22146c02f421b84361c6c22b86cc8437115422986ca84330b143a140238796008a0c0c419030210ba10ac04700dd084e1de84088423191450d42098c3a0fbc30c42079052053444f41d993fe1b42006c253001a07620dbc1b7070908161a98402840711bc07e843083fb19c407686aa83cf0d4418f41e380fe17b2010c47f066e033419b80210665076e502848f138900961e5802483ab0f2c4a041cf86c60edc1c041cd926a03f20e4c3630701070e435885f0842219a024c491009101a6117806880730aac01c41c18412081445f41bd8a3e08f20ddc3f1080d06e61cc89af13a9039e0738528836f03e407d803082e7054c0b941b582a6202a0d3c0c704fd061e1a3882282cf0d040b340b9830e069a01ac0b9006906ce1db8910835b0e343f0418f828e17ca0c5c26f137105fe1d989ca80cf0f840334173817605ca0b6c3e10a09058e10c89ba82c311ac20e415f843606e20aec7d5126d056e25083b4828712741254113822619b209fc1b513ea263a09ec22908fd04ae24f839f1042221410e855c822719dc33c8405022619e208fc2c50585044e1e989ab0225046e22a81ab11c9)))) (q (q (ReplayFast.packedGroup 6 0x234c10a83f907b21e3c50784c70a560a2c468834f12321002038c8d711aa01944668165119d01960008055119e01c406588d500ca235c1c6807c80cb032c032807111aa22bc46788d305d6042404c85dd0571032e091878f00ca01c444d811910c20f5c46788d303a603a41c988d70216027623b83530b761f92038c8cf071601c4091878f0232226c065886080e30e2c46788d5019a1e3c038832711a6226c1a082f3048e153c29d84cb013a0b62038c8cf00ca00044da829b11a201c4448881e819b0154000806e819703a4469407d82120bcc03e408b80020852032c8cf019a032c1b1806511aa234c175808b0742128436440cd81960e2c03288d511a60bac1b983ab022a157c1dd878e8197019446a88d305d6022c084838d0722235c43080fb01f205bc49285cd07f2274c1b2810d049e1b0c200835311b6119c362408b85c2019446a88d306e60004467830906220d0415e8891022a207c43080bf13f2150c166406580ca0c9c045406591a60dfc46680b306e6048c3c7803b141e13242978065119d02ce17d81230f1d027e27f81748117233c1bf88cd11a60dcc00082e3052a048c026878f103e00ec507832f10c6132203ec06f0f1d01c6179899d0069012e05f804a80830cbc020404b91da022a004c4ff125500160ab81551196039c4304001819a233c065881f1136002446a800111a602dc02588cd000a0c9c19588d1053627f40b083d9110605240a984f1031e04ec42380dd00f9001646983411136032c40f800911aa000406882470a9e153429d854509a21d144238071000a0b6404cc39100fb045443040718196207c44d8745108e02dc04f808b00e205241ec80b31105012e44d80cb103e234c19782470a9e14ec29887770b96218408a88468013233c004881f019a012c46688d3065e01f2025c0cd1136033c4618009103e234c4678001016e028c025830701c60c9c19588d105360584165888306fe054c42380990296236a071c0cd0012207c467807d9136234c1a080d1016e0d542a684d100f9033600088cf0012226c40f878f11a60d0406880b7026e13f42a780c5119a0d540b983270656220c2ef88d080e302dc04f87450116061c03840c586820cbc1aa4009819603343c78009118501ce1a28356807f273c468400191ae233c000881f113601cc03088d301a20aec09a88d306860344099878f019e230c0fd88bf01c6153c2a6853b0a8a134401f88d105320cac3a880c5062e0e4c44183d9029f0514430403f91a602840a5803f1376228a0a5c327065e079c14d88cc826b236c09a88c3019e04cc3c7413781a2062a09ac07300c2234c06882010576226a000c8d7019a230c469834301a200041e7409d800a285a000c89b01961e3c46980d1016e000406688c303f622fc10088db0196058c04e413391a60d0c06880b707fa034401a400983c22362000c05b0a9e152c2658009000201aa071c0d1079e234a070c8d505fe2362038c84700e22342068c8d3119e0bb446c4085823a218203ec7450246211a038c149110603843e5402380461c5202fc4270aae09f2011c71f00461c2c03886970cea18a432586af027208c41428522804724b432581bb0dfa01c434b8675045a18a437784eb0046017a038c6af0c5201c436d808500fa146427b814f02721c2c09985570e2a2624275892d01a10216314867500e2000c078830304de1c5415a838303ae204203ec64b0d5e19d41178003046d01c6357871f0c9607943148675035a068c0018071032e24ec2cd8223044a063428b840f082604cc09c8135026e143c2ba871b0e1607d422f8083010a052c189833900fa0fa416380e3109506b638f864b0d5e000c0f2819712de144c259825283471c840f5877a829f053c043864a832303042c5418b899600d20bdc61301e61a1a0b2c38d02c905de136866482cb0b940d6853d0abe0eb20b0c3e1137902660a5803d01ae01d4030834d0402026426d84ed09a204ec04583d9064e0c720a1c3d907f104fe0e586328263066c098413d826228040cd86328263280432441118da2042e13a84b107a61b1a084c6590c72042408586bd032e1a744b785130a3a044434088570d7d04461408142821f145c2b484530849042e35f886d0d750426001826d0d0101c60cb80708203000c341826d0cb902ae0308079068e258a04ec1bf0eb5024e0f281f3138e23aa03fc33f065215fa013c2e30139005e274895307260d2c12687b28007000c03d801700fe009c13589d7033e21642e985c70b5218142cb85a3010e07940cb881880471b341d486ee804325fc125400380420774011898d0006008c0108093015604fc085821f080d02ae08789ac8127000c00cc2290bcd000e01184eb0046008449681010032000c3ef8593086500661358023004224b408082730222006404980ff046a042412e4019811e006402782348127008c010810104d609cc088818b0262050405a80ab020a0a0c4d68241012504c649682730222083c19d82c7015204a4084823506e2092c4be8131115a0e8c0828092826316344d641118142114408281910125043e15084068043008c4c6802309d6008c01081010ce619240cb80210d5a08bc36586fb125a189c37683a903790406407802280071b4432787010cf618b439087c10dbe1bcc16b8087054e000c0e6882a81a3) (q (ReplayFast.packedGroup 6 0x233c03088d30012234403c8001018e239c2a9803f1121001e00588cb0416055c00288d50012234403c804d108e0dd4006878f002e01740038861003e207c00e80270652234a013c00911a20a5c026884700860abc29685330a56139c18b80f507b2051c0a28882803f0cb42c340178012234403c800511aa002c4658157041600343c7804d108e005c00e881f01760cb450984da803b0b842d54017800a235400588cb002e006e06388d2802f0024468807902ae082c006878f052e013442383750086258c29882af064e0cb41e0881e801b016c17e80c112a200ea005c00511aa234c00088d7007a207c03d822b11b60384467800911a20a6446c89df0a76153c0d3400591ae0034002803d03a616ac40f4005809a211c46b801d0f1e00dc060806b099e154c26384cb0036233c469803d103e0144002886102aa002a002c8d7003600f440f805100f6234c00680170212233c00488d1068e0a640268847003a1e3c01b80c100d6131c4a982db0936133c2a984cb00c20e9c03c80010016054c00281571106232c07289dd0456097c46d8269087a00c40be84b901b2036c14f8360801701ec00488d1068e018403c84d90016230c0208356803b006c00680010151006e466800911a2233c1a3804d108e234c063832900aa0d543c7854d09a21d144b2881e802f233c00488d1009a006c423400d919e0024468804d108e0b8400b83d1001a006e1c583990ea2022c430401785c2002446888cf05320d1c030804d108e000418388d30f1e2364063803700d600a403984c709fa254c16d828d0456232c0ab84bd117e019400a400d919a002446888d30652031c46788d9001a220c0b580270a9e153429d854500560a2c14683d911b9003646980c7009a211c006814702a6031c04f8550801b00244688329004d002602688471136002400f881e8013233c44d801d11a60c9c01a88cd001a220c03a8153008a002400b8081000207e405a81711196070400d81e8808b0b8c1a08061018e12ea006c01700020204004816b016a07e41f088d3006a233417183411136031c2ec886102aa26640064009803a234c01a88cd05c60d0444d80c7064e235c1aa854f001214ec022878e802f00744698035119a0b8c1a0889b018e0c9c0268847069e0c6c46b804b02b205d41aa81470a96220c00b814e803b226c01a88cd11a600741a788cf11ae0b8c1e0878f001215f200ec8d3113600d4466801d009a211c027808507160e64467886106820b8c499808b926225a2042c8cf010a0f043c7408591a600d44668a0f099a13fc1a08061009e226c0638081009a211c0008065016a07e404280eb1105021603a8153028e0642027c89b11a6031c46b815902f2012e4678035119a13f42658a0f0f1e14ec46b804580fa059a020c327119100d60268847006a010440f403580a200041988090803b012c40f8035008a007446b88d5009a211c00088cf071a0244193833111a623340b38a110b9500d600e803511ad007602688470096207c00e8331119a234c19380851106035c000808f009a211c46a837500860bdc022804f0f1e228c50784c90a5e138c159819b01ed0076026884713d623341a780851106012c40f88d501160074022831d0f1e0f6417e81b51135022e025881f00020242042c04b103e021446b889b07c20d3c2f288cd11a62354045832702da0bdc026884706ea010c14982af119e14c42a782468117021446b83e106410216025881f11a600d446a8343009a211c1e08327066223341ba82f7010a0d542a78543075d021646980c71135012e02688470083007c44d403d809a211c00fc14d003d00d646a804d108e1e3c01b88d3068609c2008c58309a6139405f83750ab60044020401f91a602fc0268847007a00d446a804b119a0bdc1ba85830082134c008801e809700d446a88d3009a211c01e88cf05d60d04025832b11a20a6c44d8341009a211c01e82eb00960cac4688327017e069c2a884ff02ea05cc0ac888302c2235a01ac8cf11a60134423803d068200d4466832f05c6012a01ac03500020c1c054403591a602fc3c781d3006a133c2a98993119d01fe125842e80fb0e341c9808511a9019e23f8923085d0196026884702de05ac430889b1106051c0694055941e260403f403b8076285a026c04d08160152026c1230f1e233c03288d303a60d04061804d119a0dfc033832706aa01cc2a74067809a23340618001112226d440f829b006a2344267832b02a101961e88054809b013450789810afd00fe1938331007d015602a88d511a60194170889b018e019c08a88cf10c20e441a0807182aa25844a984e905b20044081406780aa0c44032400982b200242a84055919e226c08c886102aa048c3c7805b11a6031c03283bf05c20d04074839311ae01c402a88d90052019c441807500e613f44b1800b118601f40b9881e8017000400581ff11b608ac465407d824601f2039c08b0f1d019e46c878f00ca0b84033816b11a201cc045c4cb006a207c0d2807d92ce026a039c0290002153c05581f9016a0d4c46d807304020c9c19588c31192207a038c123061a0192026c001064e0cbc026881e80cb226c038800102461e3c03288cd11a602cc44788cd11a6283c26785530182207c06288ce80e3019446688d501161e3c17e86c900ca2334000807113f6) (ReplayFast.packedGroup 6 0xf7c49682b68097012c38b405386ca00e2010c2c1085a014c010405b8752004a02bc6730d5a189c02d86ed01e6017401c813906be001402b84b503c50176389805d03761bea02ec0050c4e19cc02d86ed01e61c4c35689b7009b14642ab84eb009a004a02dc92d0e25015e07982e6804b067411f4015802a0f244454015814e002400a81d5057a0094199831307960e041ad80f1007204c402b83dd0ac6145411f80ed00b5015e05381d512be264200ac3cb002901060c0819e807b0aac0094039807a015c0048057111a21c4009804111160e9c001861d00161c14016800100721c0a02bc80f008100f638786430cce010400186a70e0e007c384803d0e190106020806300ae0174384870700ae187c37080f30d1e08b403a8643033a08f428b856910721c3203ac4eb00e7115c0094071855a095416f405d8082018c02b870900ae1a3c321819d00e2017441b85170ad201cc053801280e7115c41f870c80e3015c383404180ae1c3c02b804080c7199c02bc88b07a6223439688710026002430e868d00161bd411680f3009a156428d80050471010600f8706807f114c0114013808224f402088650d86010400980010221004e020888b002600fc00281c500ae15b428d896f0082222c1e9802c80c3001449d85130a42003a02fc005116d0106088863b0d3e19740808041007e00f4367401b8342006a017c00912de00b2000c275013a0014445806110ae1cb44ee888d10e209d42568489085e25fc21680fd08fe259c0c9802f025611e41d3801f00020b44104805f00ca1834031861080c322344388275095a1224217897f085a03f423f8061025101b60d5865280d702941eb40658dee24f40114063845a002c0de862080c3248c05e8432809f10644bb4007800e2172022c6dd0c7e0794350403b855a066c002804f0906121421387d505bd0016022800504d6018a002c0050075011e0538670800b0014022806104d601942dd8673027a18cc02381010226115c41c85670a42003c32b404789d609ac03285bb008d0196002804500c2000c1358065048a19cc01184530356068409e800c80cb000c23c8005008a018413581a100c6040409e8023109e2142031c9db00110186022801f00110016030893d000600143294061801201160228004805f16ec256848b091210bc2168031005e25fc165853506361f92022c88b04da000c396888d07a6002c31a819704da000c344888b074e243c0de860e800b09b400186370006001413680030d36065c00f869500c21a1c275810108ae09444c6804480c3000c4968004808f000c00240339116004e1e980088023241400889090682227c06780b70b5601b4019890b05d6004c08a886b072201c2009c89f1052213400982070112135427f806280670044036889f019e16ac08e886b02aa0194009c8f5105207c40f7897d116d004648285ab00de011c0088207109900464848007015223fc14a806100de011c42684df116e00cc2d58829065e160c17184d3002214c448582b1023a070c0ca80d5002501962d58123105227bc25f884c80bf243421d890280bb000c347826d0ccd016e001867f04da195a01dc03b0cf501160bb804480af114c3ec4007800e24f400380570c06168423085770a22274202bc5f9003e181a003c5f500f201dc004802d0be21cac292857508c611842f780070bd501564a7829080a30924474404f83360ab411d85170a3215a402f404d875211f200ac09704320b1407d89d30029012e00f8722808b000c3454043881a09640cd810e8083007c364403f8d961b041e98a0a801319bc00480030ca209ac33885bb0cd61cb443886630cb60b5c23c811a80130024335803f0cd2001c338403f8ce2002433589ab0c6206641ea872d079a196c331800b08ae0942004c4350ce2215c32884790356002201ec22f033a25bc28b85130aea148441384b311bd00ee001826d0d3500b601686aa806f119423b402d84ea00b432a85bb0d52215c33e815f006b09b40d58000805b09d42dd88570caa19f413682750d5206ac00084fb052100ae27d815f052100a600180290225007e275802b003e00dc01a803b005a14d201dc02b003e00dc01a83e307e61f9444282c300ae24b41654035854600d201bc365053900d600f88c1080d00ae0158406806325ec217402b88ee263447b8205015e221401584eb09bd00ae4c68205015e24b423f816f110a0a3c07f8128805309b434c401f803e221412d402782f6194a00fc40710b2007c19b8319069e098c00b401f92ce11fa00ec18304c1006e09e88b6802f089c23f40158676023c1928332801b11e4454400b8dd21bac00588570d09002e00586e310e21adc22b865f140e1b9a005c65f0dd6001c37588570d0a09b43728479001309d4000400790ae04aa002c67104da1a4a000c89b0016218400088d3119e001c0e982eb0009001e00488d10532132c29d88d3018e01344238233000e1eac3c740018002234c06381590311002e00088d3018e05644bc804d108e035400087b3119d001e03e8000800b047446a400180122344000833f11a5000600388db0016232c00288d7009a000400d801d001a070400b8014803b0184467401782de04b2006c00b1196055c00488d100f215ca003c007007a207a003c005000e03844694007800e233400588cb0416))) (q (q (ReplayFast.packedGroup 5 0x140138845005218cc02b8657127200dc455822103520a42014c00f003e04f402b8027000a00ec00b842300520a94083863c8053003c00f813d000a009c11f851300ae00ec014840f0daa016411786a0807b003c00f813d000a009c42280570cc2190400b802901620b3c40d403983ca00b2007c7190d66193c33d80270de618b401c800309d6003c02d855511f224fa007c69b0c9e1bcc01e800e80731acc327802712e6144c290804d0e02016c0388075002e099401c405b8a4204e402d404d804e01344b9405986ba125c2604037806e024a02ac0c900ed013e045804f0f6a022447d404f8122020c3db401380ee230401c400782b6001c02b804f00e6001c0d0809b02b6001c02b892d0026017c028c28f08fd0026349805d0012014432340138ce206743234007876e27241b1815b009e001c02c80130fbe061402a84df0142028c077847300460414040806310690156003836302b6013c02c8013030a1f7c1db80ef00460204031873d106601f44184013809e073c003842b00ce0edc025400782b6013c04d807f076e02940e78593110a03ec01181b307160154090828f051211e404681c7015a025c0478085002602ec3aa8799000e1f1202ac12f017a0154037407f81f601fa04dc15b05b901fe0d9811701be01fa027c09b02fe16cc027827e81370ecc4e4809b06c60ecc43a81150621026e002815b004606cc02b813d008e026c021c0430d25026e0ad81c9004e0a9421180168133001411f4097812e1cdc03e882c812f023c0428738811723f43dd808b1201016e5048016808b0c540224025804e015c011840d0e3a001432780250cf5003e013870100b60d7435983790aaa1484007801680c7018c3164025833a21ec01240638c9e021c36f402789d624b449e8063012e03cc01386f2812f24f4013867a80c724f4013862c807b01d41094027927a007c02b80730816001449e801f034204f400d83bd074e24f4496813f003e015c093826f0512009c04b803d00c622e40418782812f0144214866102ba1992009c2d5002502461718012811f0bac009408b85d2004a044c2ef00250216179801281070bec009408188aa004a03ec301002501ee16b801280f30f64191403987ca00e203bc3e9007101d61f8803880e30dac01c402f800600ba034c00500d1018e34382810d450176154801280970c140094029833a108c01282a50a2e0cec287808305e207da00bc717125a1ac432681130096015c0ce871700ba00e4014896f0a32155c28b85690c0a1bc4185872300e21b741318141002d0176089864d0096015c0ce86b1005225bc28985610e2e18ac09c896d096a) (ReplayFast.packedGroup 4 0x11dc245846b114a0154406814300310036006800f0026006c13d8021000a00441bf81250246013a008c00d001e006c13d801300420014012804b0242004200dc00d0036007c007800704fe008c03581da8047006c006800f04fe001c009801f0046025437c807b0c8e19c40cb8029103900660148017104a01144174013804e003400d800f00720b04164842f08320064130806f0025009e00d800d001e00e416082c9017225f4033801380360034012847f001e08644d8801f004e014c009828f05a5009e00b800f000e009a01cc743001d009e03c880d0286246c02288f2804b008c00781b70101006e16e800e801b00340128718801b015c01f80050036003c09e802300ae1034212856d0a3600340238099004e010a006c02300ae103409e84250ada146c0d08023001e001c00688bb00da01ec41b868a8007003c1e58015000609bc05380490052206a00dc003001e008c02b826f0036029c01f8057081a04f4212802f8ada146c017401b8436006a01bc69300c200b2014c6470c4a021c36b400f801e014401481a10052003c07f801f0dd628540028647002e07b401c8848805300a43388029006e065c3234037801e00a400286eb0c4a285442280b11036225c0a4887f0bfe0be40b488b5096a22ca014c98d002e00f4007801f027a)) (q (ReplayFast.packedGroup 3 0x16001801500260014003893d0e5a003c004888b074e00d4032800b10aa21e200ac00d001e00aa009c0130022000c000893d0c45004e00180110002001c49e800901e61ba2008c003000a24f4438800f0026005400880810e210056001893d0421004e001800510e20024039819b0023068445b400f8b76000a006c857000500260198002800f2234001c00f125a1c64006800f0006047c00a801700ae01cc33880690059000e00186470ce200dc00b4003800e068409e80030dae001c02b8073027a002402e802f085100260038057000a01cc00486d6800f00340078885000e00741618593082a00c4020897f1042) (ReplayFast.packedGroup 0 0x609d40018005001a0044000893d0d21)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15390 : (runProg 6 (evenMask 217) (s15390,get4 s15390 0) p15390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h94 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s15390 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6897,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1139 7),(R Z2452 u127 127),(R Z4704 u60 60)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z7320,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u63 Z1566 63),(R u57 Z2945 57),Z5445⟩,⟨⟨(R Z514 u12 12),(R (R Z7749 u99 99) u104 104),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1836,Z3501,(R (R Z5814 u56 56) u60 60)⟩,⟨(R u65 Z840 65),(R (R Z2183 u110 110) u122 122),Z3840,Z6796⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2576,(R (R Z5037 u48 48) u78 78)⟩,⟨⟨(R u71 Z321 71),Z7490,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1703 65),(R u121 Z3047 121),(R (R Z5540 u60 60) u93 93)⟩,⟨(R u76 Z586 76),(R Z1921 u117 117),Z3589,(R (R Z5866 u56 56) u60 60)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z2239 u99 99),(R (R Z4247 u60 60) u86 86),Z6817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7072 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1341,Z2634,(R (R Z5275 u60 60) u86 86)⟩,⟨⟨(R u7 Z339 7),Z7569,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1752,Z3321,(R Z5687 u48 48)⟩,⟨(R (R Z649 u78 78) u93 93),(R u7 Z1984 7),Z3651,(R Z6741 u99 99)⟩,⟨(R u20 Z973 20),(R u76 Z2278 76),(R Z4404 u93 93),(R Z6849 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7217,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1387,(R (R Z2744 u54 54) u61 61),(R (R Z5380 u60 60) u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z7612 u99 99),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1818,Z3390,(R Z5766 u60 60)⟩,⟨(R u7 Z722 7),(R u57 Z2099 57),Z3733,Z6767⟩,⟨(R u20 Z989 20),Z2336,(R Z4614 u60 60),(R (R Z6876 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6901,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1146 7),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z4724 u56 56) u60 60)⟩,⟨⟨Z268,Z7334,Z268,Z268⟩,(R u96 (R u94 Z1633 94) 96),(R u121 Z2955 121),(R Z5474 u48 48)⟩,⟨⟨(R u76 Z522 76),(R (R Z7761 u104 104) u116 116),(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R (R Z1865 u99 99) u104 104) u116 116),Z3519,(R Z5826 u60 60)⟩,⟨(R u65 Z849 65),(R (R Z2188 u110 110) u122 122),Z3868,(R Z6804 u116 116)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6999 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1228 96),(R (R Z2586 u54 54) u58 58),(R (R Z5049 u60 60) u78 78)⟩,⟨⟨(R u71 Z326 71),(R Z7499 u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1724,(R u121 Z3060 121),(R (R Z5567 u48 48) u93 93)⟩,⟨(R (R u76 Z593 76) u80 80),Z1925,Z3613,Z6715⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z2244,(R (R Z4308 u60 60) u90 90),Z6826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7108,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1358,(R Z2661 u116 116),(R (R Z5301 u60 60) u86 86)⟩,⟨⟨(R u7 Z344 7),(R Z7586 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1758,Z3352,(R (R Z5691 u48 48) u60 60)⟩,⟨Z654,(R u7 Z1992 7),Z3666,Z6752⟩,⟨(R u20 Z977 20),Z2282,Z4472,Z6855⟩⟩,⟨⟨⟨Z141,Z7254,Z141,Z141⟩,Z1392,(R Z2848 u56 56),(R (R Z5397 u48 48) u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R Z7625 u104 104) u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1822,Z3422,(R (R Z5771 u48 48) u56 56)⟩,⟨(R u71 Z745 71),(R u121 Z2119 121),Z3780,Z6773⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z2346 u110 110) u125 125),(R Z4644 u60 60),Z6885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6922,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1163 71),(R u57 Z2518 57),(R Z4961 u78 78)⟩,⟨⟨(R Z295 u78 78),Z7367,(R Z295 u78 78),(R Z295 u78 78)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u121 Z2962 121),(R (R Z5491 u48 48) u56 56)⟩,⟨⟨Z535,(R Z7822 u99 99),Z535,Z535⟩,(R (R (R Z1869 u99 99) u104 104) u116 116),Z3534,(R Z5838 u48 48)⟩,⟨(R u65 Z856 65),Z2198,(R Z4064 u78 78),Z6809⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7029 u104 104) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1248 57),(R (R Z2611 u118 118) u122 122),(R (R (R Z5201 u48 48) u86 86) u90 90)⟩,⟨⟨(R u71 Z331 71),Z7518,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1735,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5582 u60 60) u93 93) u117 117)⟩,⟨(R (R u76 Z598 76) u80 80),Z1957,Z3635,Z6720⟩,⟨Z961,Z2269,Z4340,(R Z6837 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7156 u99 99) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1372,Z2669,(R (R Z5320 u48 48) u90 90)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z7591,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,Z1763,Z3373,(R (R Z5705 u56 56) u60 60)⟩,⟨Z705,(R u71 Z2019 71),Z3692,(R Z6757 u99 99)⟩,⟨(R u20 Z981 20),(R u76 Z2286 76),(R Z4508 u60 60),Z6859⟩⟩,⟨⟨⟨Z194,Z7264,Z194,Z194⟩,(R u96 Z1427 96),(R (R Z2873 u117 117) u127 127),(R (R (R Z5401 u48 48) u60 60) u90 90)⟩,⟨⟨Z440,(R Z7672 u99 99),Z440,Z440⟩,Z1826,Z3441,(R (R Z5784 u60 60) u117 117)⟩,⟨(R u71 Z751 71),Z2131,Z3801,(R Z6782 u80 80)⟩,⟨Z1088,Z2428,(R (R Z4659 u48 48) u117 117),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1171 71),(R u121 Z2542 121),(R (R Z5022 u48 48) u78 78)⟩,⟨⟨(R u7 Z317 7),(R Z7412 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u1 Z1672 1),(R u63 (R u57 Z3031 57) 63),(R (R Z5504 u60 60) u117 117)⟩,⟨⟨(R u76 Z576 76),(R (R Z7828 u99 99) u116 116),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1898,Z3569,(R (R (R Z5850 u48 48) u56 56) u60 60)⟩,⟨(R u20 Z877 20),Z2222,(R Z4196 u86 86),(R Z6813 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7038 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1311 u30 30) u58 58),Z2620,(R Z5249 u86 86)⟩,⟨⟨(R u7 Z335 7),(R Z7534 u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1744,Z3317,(R Z5670 u60 60)⟩,⟨Z609,(R (R Z1975 u110 110) u118 118),Z3644,(R Z6726 u104 104)⟩,⟨(R Z968 u84 84),Z2273,(R Z4356 u117 117),Z6842⟩⟩,⟨⟨⟨Z88,Z7174,Z88,Z88⟩,Z1379,Z2735,(R Z5354 u90 90)⟩,⟨⟨(R u1 Z395 1),(R Z7595 u116 116),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1787,Z3382,(R Z5741 u60 60)⟩,⟨(R u7 Z714 7),(R (R Z2055 u48 48) u56 56),Z3715,Z6761⟩,⟨(R u20 Z985 20),Z2295,(R Z4594 u48 48),(R Z6865 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7298 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1469 u30 30) u61 61),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z5413 u60 60) u90 90) u117 117)⟩,⟨⟨(R u76 Z470 76),Z7740,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1830,Z3469,(R (R Z5800 u48 48) u60 60)⟩,⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R (R Z2159 u46 46) u58 58),Z3823,(R Z6790 u80 80)⟩,⟨Z1129,(R Z2448 u127 127),(R Z4687 u60 60),Z6893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6898,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1141 7),(R Z2453 u127 127),(R (R Z4715 u60 60) u117 117)⟩,⟨⟨Z247,Z7322,Z247,Z247⟩,(R u96 Z1584 96),(R u57 Z2946 57),(R Z5452 u60 60)⟩,⟨⟨(R Z515 u12 12),(R Z7751 u99 99),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1837,Z3503,(R Z5817 u48 48)⟩,⟨(R u65 Z843 65),(R (R Z2185 u110 110) u122 122),Z3854,Z6797⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6973,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1183 20),(R (R Z2581 u54 54) u58 58),(R (R (R Z5039 u48 48) u56 56) u78 78)⟩,⟨⟨(R u71 Z322 71),Z7491,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1704 65),(R u121 Z3048 121),(R (R Z5549 u60 60) u93 93)⟩,⟨(R u76 Z587 76),(R Z1922 u117 117),Z3593,(R (R (R Z5869 u56 56) u60 60) u117 117)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z2240 u99 99),(R (R Z4248 u60 60) u86 86),Z6820⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7073 u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1346,Z2652,(R (R Z5290 u60 60) u86 86)⟩,⟨⟨(R u7 Z341 7),Z7578,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1754,Z3324,(R Z5688 u48 48)⟩,⟨(R (R Z650 u78 78) u93 93),(R u7 Z1986 7),Z3661,(R Z6743 u104 104)⟩,⟨(R u20 Z974 20),Z2279,(R (R Z4408 u93 93) u117 117),Z6850⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7226,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1388,(R Z2745 u61 61),(R (R Z5383 u48 48) u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z7615 u99 99),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1819,Z3413,(R Z5768 u48 48)⟩,⟨(R u7 Z723 7),(R u121 Z2112 121),Z3737,Z6770⟩,⟨(R u20 Z990 20),(R (R Z2342 u110 110) u125 125),(R Z4616 u60 60),Z6878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6902 u80 80),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1149 7),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R Z4935 u60 60) u78 78) u86 86)⟩,⟨⟨Z269,Z7340,Z269,Z269⟩,(R u96 (R u94 Z1634 94) 96),(R u121 Z2956 121),(R Z5479 u60 60)⟩,⟨⟨(R u76 Z525 76),(R Z7764 u116 116),(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1866 u99 99) u104 104),Z3527,(R Z5830 u60 60)⟩,⟨(R u65 Z851 65),Z2189,Z3875,Z6806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7009 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1231 u84 84) u86 86),Z2596,(R (R (R Z5052 u60 60) u78 78) u117 117)⟩,⟨⟨(R u71 Z327 71),Z7502,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1726,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5570 u48 48) u60 60) u93 93)⟩,⟨(R (R u76 Z594 76) u80 80),Z1928,Z3620,(R Z6716 u80 80)⟩,⟨(R u20 Z926 20),(R (R Z2264 u12 12) u48 48),(R Z4316 u93 93),Z6829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7111 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1363,(R (R Z2662 u99 99) u116 116),(R (R Z5305 u60 60) u86 86)⟩,⟨⟨(R u71 Z361 71),Z7588,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1760,Z3353,(R Z5696 u60 60)⟩,⟨Z657,(R u7 Z1995 7),Z3689,Z6754⟩,⟨(R u20 Z978 20),(R u76 Z2283 76),(R Z4486 u48 48),(R Z6856 u99 99)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7255 u116 116),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1394,Z2857,(R (R Z5398 u48 48) u90 90)⟩,⟨⟨(R u65 Z430 65),Z7627,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1823,Z3425,(R (R Z5772 u48 48) u60 60)⟩,⟨(R u71 Z746 71),(R u121 Z2121 121),Z3782,(R Z6774 u104 104)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z2347 u125 125),(R Z4651 u48 48),(R Z6886 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6923,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1165 71),(R u57 Z2525 57),(R (R Z4964 u60 60) u78 78)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z7398 u80 80),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1659,(R u121 Z2963 121),(R (R Z5492 u48 48) u60 60)⟩,⟨⟨Z545,(R (R Z7823 u99 99) u104 104),Z545,Z545⟩,Z1871,Z3563,(R (R Z5841 u48 48) u60 60)⟩,⟨Z864,Z2207,(R (R Z4068 u78 78) u93 93),Z6810⟩⟩,⟨⟨⟨Z35,(R Z7032 u116 116),Z35,Z35⟩,(R u121 Z1276 121),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z5206 u60 60) u86 86) u90 90)⟩,⟨⟨(R u71 Z332 71),Z7522,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1738,(R u64 (R u63 Z3220 63) 64),(R (R (R Z5584 u56 56) u60 60) u93 93)⟩,⟨Z599,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3637,Z6721⟩,⟨(R Z964 u84 84),Z2270,(R Z4342 u48 48),Z6839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7158 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1373,(R u20 Z2670 20),(R (R Z5325 u60 60) u90 90)⟩,⟨⟨Z387,(R Z7592 u104 104),Z387,Z387⟩,Z1770,Z3375,(R Z5715 u60 60)⟩,⟨(R u7 Z707 7),(R u71 Z2023 71),Z3696,Z6758⟩,⟨(R u20 Z982 20),(R u76 Z2287 76),(R Z4548 u60 60),Z6860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7275 u99 99),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u76 Z1430 76),(R Z2876 u127 127),(R (R Z5406 u60 60) u90 90)⟩,⟨⟨Z459,(R Z7685 u116 116),Z459,Z459⟩,Z1827,Z3443,(R (R Z5786 u56 56) u60 60)⟩,⟨(R (R Z779 u12 12) u32 32),Z2136,Z3803,(R Z6783 u80 80)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2429,(R (R Z4666 u48 48) u60 60),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6949,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1172 71),(R u121 Z2547 121),(R (R Z5027 u60 60) u78 78)⟩,⟨⟨(R u71 Z318 71),(R Z7413 u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1692 65),(R u57 Z3032 57),(R (R Z5506 u56 56) u60 60)⟩,⟨⟨(R u76 Z580 76),(R Z7840 u116 116),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1899,Z3570,(R Z5855 u60 60)⟩,⟨(R u20 Z879 20),Z2228,(R Z4236 u86 86),Z6814⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1312 u58 58),Z2623,(R (R Z5256 u60 60) u86 86)⟩,⟨⟨(R u7 Z336 7),(R (R Z7550 u99 99) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1746,Z3318,(R Z5673 u48 48)⟩,⟨Z621,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3645,Z6728⟩,⟨Z969,Z2274,(R Z4364 u60 60),(R Z6843 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7179,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1381,(R (R Z2740 u54 54) u61 61),(R (R Z5356 u48 48) u90 90)⟩,⟨⟨(R u1 Z396 1),Z7596,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1788,Z3384,(R Z5745 u60 60)⟩,⟨(R u7 Z716 7),Z2083,Z3722,(R Z6762 u116 116)⟩,⟨(R u20 Z986 20),Z2310,(R Z4596 u48 48),(R (R Z6867 u99 99) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7307,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1470 u30 30) u61 61),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z5415 u56 56) u60 60) u90 90)⟩,⟨⟨(R u76 Z481 76),(R Z7741 u99 99),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1831,Z3470,(R Z5805 u60 60)⟩,⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R (R Z2161 u46 46) u58 58),Z3825,(R (R Z6791 u80 80) u116 116)⟩,⟨(R u7 Z1132 7),Z2449,(R Z4688 u60 60),(R Z6894 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6899 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1143 7),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨Z264,Z7329,Z264,Z264⟩,(R u96 Z1585 96),(R u57 Z2947 57),(R Z5466 u48 48)⟩,⟨⟨(R Z518 u12 12),(R (R Z7752 u99 99) u116 116),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1838,Z3505,(R (R Z5820 u48 48) u56 56)⟩,⟨(R u65 Z845 65),(R Z2186 u122 122),Z3861,(R Z6799 u99 99)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6979,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u20 Z1194 20),(R (R Z2582 u54 54) u58 58),(R (R (R Z5040 u48 48) u60 60) u78 78)⟩,⟨⟨(R u71 Z324 71),(R Z7494 u99 99),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1712,(R u121 Z3058 121),(R (R Z5557 u60 60) u93 93)⟩,⟨(R u76 Z588 76),(R Z1923 u117 117),Z3594,Z6713⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2241 u99 99),(R Z4292 u90 90),Z6821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7085,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1347,Z2657,(R (R Z5292 u48 48) u86 86)⟩,⟨⟨(R u7 Z342 7),(R Z7581 u99 99),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1755,Z3326,(R (R Z5689 u48 48) u117 117)⟩,⟨(R Z651 u93 93),(R u7 Z1987 7),Z3663,(R Z6746 u116 116)⟩,⟨(R u20 Z975 20),Z2280,(R (R Z4414 u60 60) u93 93),(R Z6851 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7229,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1390,Z2825,(R (R Z5388 u60 60) u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z7616 u99 99) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1820,Z3415,(R Z5769 u48 48)⟩,⟨(R u7 Z725 7),(R u121 Z2115 121),Z3763,Z6771⟩,⟨Z1032,(R (R Z2344 u110 110) u125 125),(R Z4624 u48 48),(R Z6879 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6905,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1158 71),(R u57 Z2509 57),(R (R Z4947 u78 78) u90 90)⟩,⟨⟨Z270,Z7353,Z270,Z270⟩,(R u96 Z1637 96),(R u121 Z2957 121),(R Z5481 u48 48)⟩,⟨⟨(R u76 Z526 76),(R Z7766 u116 116),(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R (R Z1867 u99 99) u104 104) u116 116),Z3530,(R (R Z5833 u60 60) u117 117)⟩,⟨(R u65 Z853 65),Z2194,Z3881,Z6807⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7017 u99 99) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1239 57),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z5054 u56 56) u60 60) u78 78)⟩,⟨⟨(R u71 Z329 71),Z7512,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1729,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5575 u60 60) u93 93)⟩,⟨(R (R u76 Z595 76) u80 80),Z1931,Z3632,Z6718⟩,⟨Z943,(R (R (R Z2267 u12 12) u48 48) u60 60),Z4334,(R Z6832 u99 99)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7135 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1367,(R (R Z2663 u99 99) u116 116),(R (R (R Z5308 u60 60) u86 86) u117 117)⟩,⟨⟨(R u71 Z363 71),Z7589,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1761,Z3355,(R Z5700 u60 60)⟩,⟨Z663,(R u7 Z1996 7),Z3690,Z6755⟩,⟨(R u20 Z979 20),(R u76 Z2284 76),(R Z4488 u48 48),Z6857⟩⟩,⟨⟨⟨(R u76 Z178 76),Z7256,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u20 Z1396 20),Z2858,(R (R (R Z5399 u48 48) u90 90) u117 117)⟩,⟨⟨(R u65 Z431 65),Z7643,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1824,Z3427,(R Z5777 u60 60)⟩,⟨(R u71 Z748 71),(R u121 Z2125 121),Z3783,(R Z6779 u80 80)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z2401,(R Z4654 u48 48),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6936 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1167 71),(R u121 Z2535 121),(R (R Z5000 u60 60) u78 78)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z7400 u80 80),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u1 Z1663 1),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5497 u60 60)⟩,⟨⟨(R u76 Z574 76),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1879,Z3566,(R (R Z5845 u48 48) u60 60)⟩,⟨(R u20 Z868 20),Z2212,(R (R Z4108 u78 78) u117 117),(R Z6811 u99 99)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7036 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1277 121),Z2613,(R (R Z5215 u48 48) u86 86)⟩,⟨⟨(R u71 Z333 71),Z7528,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1741,(R u64 (R u63 Z3221 63) 64),(R Z5661 u60 60)⟩,⟨Z602,(R (R Z1972 u104 104) u110 110),Z3641,Z6722⟩,⟨(R Z966 u84 84),Z2271,(R Z4344 u48 48),Z6840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7165 u104 104) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1375,(R u20 Z2676 20),(R (R (R Z5333 u48 48) u90 90) u93 93)⟩,⟨⟨(R u1 Z389 1),Z7593,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1771,Z3376,(R Z5723 u60 60)⟩,⟨(R u7 Z710 7),(R Z2052 u48 48),Z3707,(R Z6759 u104 104)⟩,⟨(R u20 Z983 20),(R u76 Z2288 76),(R Z4582 u60 60),(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7294 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u96 (R u76 Z1439 76) 96),(R (R Z2877 u117 117) u127 127),(R (R Z5410 u60 60) u90 90)⟩,⟨⟨(R Z462 u12 12),(R Z7695 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1828,Z3446,(R Z5789 u48 48)⟩,⟨(R (R Z780 u12 12) u48 48),Z2151,Z3806,(R (R Z6786 u80 80) u99 99)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2431,(R (R Z4667 u48 48) u60 60),Z6891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6952 u99 99),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1174 71),(R u121 Z2548 121),(R (R Z5029 u48 48) u78 78)⟩,⟨⟨(R u71 Z319 71),(R Z7444 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1694 65),(R u57 Z3033 57),(R Z5523 u93 93)⟩,⟨⟨(R u76 Z581 76),(R (R Z7844 u104 104) u116 116),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1919,Z3572,(R (R Z5860 u56 56) u60 60)⟩,⟨Z882,(R Z2236 u99 99),(R (R Z4240 u86 86) u117 117),Z6815⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7058,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1313 u30 30) u58 58),Z2625,(R (R Z5261 u48 48) u86 86)⟩,⟨⟨(R u7 Z337 7),(R (R Z7559 u104 104) u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1749,Z3319,Z5675⟩,⟨Z625,Z1977,Z3647,(R Z6729 u116 116)⟩,⟨(R u20 Z971 20),(R u76 Z2275 76),(R Z4376 u93 93),(R Z6846 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7185,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1384,(R (R Z2741 u54 54) u61 61),(R (R Z5361 u60 60) u90 90)⟩,⟨⟨(R u1 Z398 1),Z7602,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1790,Z3385,(R (R Z5748 u60 60) u117 117)⟩,⟨(R u7 Z719 7),(R u57 Z2086 57),Z3727,(R Z6764 u80 80)⟩,⟨(R u20 Z987 20),(R (R Z2316 u46 46) u61 61),Z4602,Z6871⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7308,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5424 u48 48) u93 93)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z7743 u104 104),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1833,Z3471,(R Z5809 u60 60)⟩,⟨Z811,(R (R Z2162 u46 46) u58 58),Z3830,Z6793⟩,⟨(R u7 Z1135 7),(R Z2450 u127 127),(R Z4696 u117 117),Z6895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1145 7),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z4723 u56 56) u60 60)⟩,⟨⟨Z267,Z7333,Z267,Z267⟩,(R (R Z1605 u93 93) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5471 u60 60)⟩,⟨⟨Z519,(R Z7753 u99 99),Z519,Z519⟩,Z1859,Z3506,(R (R Z5821 u48 48) u60 60)⟩,⟨(R u65 Z847 65),(R (R Z2187 u110 110) u122 122),Z3866,Z6802⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6992,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1217 96),(R (R Z2585 u54 54) u58 58),(R (R Z5045 u60 60) u78 78)⟩,⟨⟨(R u71 Z325 71),Z7497,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1723,(R u121 Z3059 121),(R (R Z5564 u60 60) u93 93)⟩,⟨(R u76 Z592 76),Z1924,Z3596,Z6714⟩,⟨(R (R Z915 u86 86) u90 90),Z2242,(R (R Z4306 u60 60) u90 90),Z6823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7097,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1349,(R (R Z2660 u99 99) u116 116),(R (R (R Z5296 u48 48) u60 60) u86 86)⟩,⟨⟨(R u7 Z343 7),Z7584,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1757,Z3351,(R (R Z5690 u48 48) u56 56)⟩,⟨Z653,(R u7 Z1990 7),Z3665,Z6748⟩,⟨(R u20 Z976 20),(R u76 Z2281 76),(R (R Z4416 u60 60) u93 93),Z6853⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7249,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1391,(R u63 Z2836 63),(R (R Z5395 u60 60) u90 90)⟩,⟨⟨(R u65 Z427 65),Z7622,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1821,Z3417,(R (R Z5770 u48 48) u117 117)⟩,⟨(R u71 Z742 71),(R u121 Z2117 121),Z3775,(R Z6772 u99 99)⟩,⟨Z1049,(R (R Z2345 u110 110) u125 125),(R Z4636 u117 117),Z6884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6919,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),(R u57 Z2512 57),(R (R Z4959 u48 48) u78 78)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z7359,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u96 (R u94 Z1643 94) 96),(R u121 Z2961 121),(R Z5486 u60 60)⟩,⟨⟨(R u76 Z529 76),Z7767,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1868 u99 99) u116 116),Z3531,(R (R Z5835 u56 56) u60 60)⟩,⟨(R u65 Z854 65),Z2196,Z3931,Z6808⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7024,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1242 57),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z5196 u86 86) u90 90)⟩,⟨⟨(R u71 Z330 71),(R Z7515 u99 99),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1734,(R (R Z3120 u122 122) u128 128),(R (R Z5579 u60 60) u93 93)⟩,⟨(R (R u76 Z597 76) u80 80),Z1937,Z3633,Z6719⟩,⟨Z958,(R (R (R Z2268 u12 12) u48 48) u60 60),Z4336,Z6835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7153 u99 99) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1369,(R (R Z2664 u99 99) u116 116),(R (R (R Z5310 u56 56) u60 60) u86 86)⟩,⟨⟨(R u71 Z366 71),(R Z7590 u99 99),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1762,Z3359,(R (R Z5703 u60 60) u117 117)⟩,⟨(R (R Z677 u30 30) u46 46),(R u71 Z2018 71),Z3691,Z6756⟩,⟨(R u20 Z980 20),Z2285,(R Z4506 u60 60),(R Z6858 u104 104)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z7262,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u96 (R u76 Z1426 76) 96),(R (R Z2872 u117 117) u127 127),(R (R (R Z5400 u48 48) u56 56) u90 90)⟩,⟨⟨Z436,(R Z7650 u116 116),Z436,Z436⟩,Z1825,Z3430,(R Z5781 u60 60)⟩,⟨(R u71 Z749 71),(R u121 Z2128 121),Z3786,(R Z6780 u80 80)⟩,⟨Z1079,(R u63 Z2413 63),(R Z4655 u48 48),Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6937 u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1169 71),(R u121 Z2541 121),(R (R Z5019 u60 60) u78 78)⟩,⟨⟨(R u7 Z304 7),(R Z7401 u80 80),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u1 Z1666 1),(R u63 (R u57 Z3030 57) 63),(R Z5501 u60 60)⟩,⟨⟨(R u76 Z575 76),(R Z7827 u99 99),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1893,Z3568,(R (R (R Z5848 u48 48) u60 60) u117 117)⟩,⟨(R u20 Z875 20),Z2219,(R (R Z4116 u60 60) u78 78),Z6812⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1310 u30 30) u58 58),Z2619,(R (R Z5220 u60 60) u86 86)⟩,⟨⟨Z334,(R Z7529 u116 116),Z334,Z334⟩,Z1743,(R u63 Z3231 63),(R Z5665 u48 48)⟩,⟨Z605,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3642,(R Z6724 u99 99)⟩,⟨(R Z967 u84 84),(R u76 Z2272 76),Z4352,(R Z6841 u99 99)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7173 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1376,(R u20 Z2682 20),(R (R (R Z5338 u60 60) u90 90) u93 93)⟩,⟨⟨(R u1 Z392 1),Z7594,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1773,Z3380,(R (R Z5736 u48 48) u60 60)⟩,⟨(R u7 Z713 7),(R Z2053 u56 56),Z3713,Z6760⟩,⟨(R u20 Z984 20),Z2289,(R Z4584 u60 60),(R (R Z6864 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7297 u80 80),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1461,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R Z5412 u56 56) u90 90) u117 117)⟩,⟨⟨(R Z464 u12 12),Z7738,(R Z464 u12 12),(R Z464 u12 12)⟩,Z1829,Z3456,(R Z5797 u48 48)⟩,⟨(R (R (R Z781 u12 12) u32 32) u48 48),(R (R Z2157 u46 46) u58 58),Z3809,(R (R Z6788 u80 80) u104 104)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2440,(R (R Z4668 u48 48) u60 60),Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6961,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1175 71),Z2560,(R (R Z5034 u60 60) u78 78)⟩,⟨⟨(R u71 Z320 71),(R (R Z7451 u80 80) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1695 65),(R u121 Z3046 121),(R (R Z5530 u60 60) u93 93)⟩,⟨⟨(R u76 Z582 76),(R Z7849 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,(R Z1920 u117 117),Z3575,(R (R Z5864 u60 60) u117 117)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z2237 u99 99),(R (R Z4246 u60 60) u86 86),(R Z6816 u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7059,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1314 u30 30) u58 58),Z2632,(R (R Z5266 u60 60) u86 86)⟩,⟨⟨(R u7 Z338 7),Z7568,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1750,Z3320,(R Z5678 u60 60)⟩,⟨(R (R Z646 u78 78) u93 93),(R u7 Z1981 7),Z3649,Z6731⟩,⟨(R u20 Z972 20),(R u76 Z2277 76),(R Z4388 u93 93),Z6848⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7205,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1386,(R (R Z2743 u54 54) u61 61),(R (R Z5375 u48 48) u90 90)⟩,⟨⟨(R u65 Z415 65),Z7604,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1791,Z3386,(R (R Z5750 u56 56) u60 60)⟩,⟨(R u7 Z720 7),(R u57 Z2089 57),Z3729,Z6766⟩,⟨(R u20 Z988 20),(R (R Z2318 u46 46) u61 61),(R Z4608 u117 117),(R Z6874 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7310,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1553,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z5429 u60 60) u93 93)⟩,⟨⟨Z493,(R Z7746 u116 116),Z493,Z493⟩,Z1835,Z3472,(R (R Z5812 u60 60) u117 117)⟩,⟨(R u1 Z823 1),Z2177,Z3833,Z6795⟩,⟨(R u7 Z1137 7),(R Z2451 u127 127),(R Z4703 u60 60),(R Z6896 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15390 ok15390)
