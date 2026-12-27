import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s35747 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 14832722117) (lf 1080992560946430054) (lf 14832722117) (lf 14832722117)) (node (lf 7584194605) (lf 8781415867995595816972) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731907717) (lf 125353654517800) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 100067101687852) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 138001058578458) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 7969714100451206758426) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 12886040678) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 981902378725490774) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1071965570817966150) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 828759099599880230) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 1080992560946429963) (lf 50029725442067) (lf 50029725442067)) (node (lf 56630687948871) (lf 8634040106774604464200) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616135) (lf 8560054936911655288840) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 8191327254005001420868) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 1324114368224616454) (lf 119858981978152) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 909391) (lf 1130494775062216712) (lf 909391) (lf 909391)) (node (lf 7584211047) (lf 8781559983183671934988) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 963864884028997643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 7896161321232462676012) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 1130531060557086752) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 909828290133966874) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 1117002667811340360) (lf 14295408787) (lf 14295408787)) (node (lf 141300197695665) (lf 131953610063974) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 8560081977201117233194) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477269) (lf 1053928081825529884) (lf 33537319477269) (lf 33537319477269)) (node (lf 48933166964805) (lf 963886875335639124) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500754985) (lf 7969885227341442498568) (lf 66527500754985) (lf 66527500754985)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 85771235426332) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 1026930672914726952) (lf 57727649128457) (lf 57727649128457)) (node (lf 925769) (lf 1130496974353940492) (lf 925769) (lf 925769)) (node (lf 7584211049) (lf 7305658332095684329492) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433739) (lf 116560447463508) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 1026915279886385196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401673) (lf 1130514568285077542) (lf 5973401673) (lf 5973401673)) (node (lf 1121531562716496056) (lf 7969786161343779700768) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12282224791) (lf 117656804704342) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 116561118281812) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 7231799291609604079624) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375389) (lf 7969876242132420296752) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 963870386285101084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99135754527523827993837576) (lf 8855491114249139077204) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136355549880548) (lf 6124985642184786214924) (lf 136355549880548) (lf 136355549880548)) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 94567328481320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538393350187) (lf 1117012562409111592) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011597586608) (lf 7305658333195195957270) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 139273) (lf 136351656640523) (lf 139273) (lf 139273)) (node (lf 12349374612) (lf 128655746842730) (lf 12349374612) (lf 12349374612)) (node (lf 16711885013) (lf 1130522265537675312) (lf 16711885013) (lf 16711885013)) (node (lf 974959) (lf 828753601907441700) (lf 974959) (lf 974959))) (node (node (lf 12416458901) (lf 125351171489803) (lf 12416458901) (lf 12416458901)) (node (lf 125908377182403) (lf 1053967670016032868) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1044943977549987910) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 8043735265026314502172) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874296242312) (lf 1026940568653824090) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13355938164155175485482) (lf 7969687071156861091852) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 100067101212712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832672909) (lf 137997837049864) (lf 14832672909) (lf 14832672909)) (node (lf 1941739) (lf 909828289194442764) (lf 1941739) (lf 1941739))) (node (node (lf 1138699) (lf 128649974317067) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 900825490133680172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641470535) (lf 1130522264061280282) (lf 52232641470535) (lf 52232641470535)) (node (lf 991349) (lf 7305658335394219212826) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 131954281373808) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1080981570527821910) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 1130531063375659082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 1117024658043895920) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 1026930673049174088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 882806691161735176) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 8191264204709729747014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 131953610063912) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 7449927759) (lf 8781695091172493295628) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246853) (lf 94567328956460) (lf 10537246853) (lf 10537246853)) (node (lf 11216124826914660876304) (lf 8855392013067104190508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653068439) (lf 1130500274499485732) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583272) (lf 1071957876719599642) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295408773) (lf 1026937269984591883) (lf 14295408773) (lf 14295408773)) (node (lf 140750441873584) (lf 1117024661198012528) (lf 140750441873584) (lf 140750441873584)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 1071957877793341482) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 864785696924467228) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4899528713) (lf 8412697198885266473044) (lf 4899528713) (lf 4899528713)) (node (lf 62129454227497) (lf 8191264170624869285896) (lf 62129454227497) (lf 62129454227497)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 4630683653) (lf 4630683653)) (node (lf 7181017131) (lf 1117002666804314152) (lf 7181017131) (lf 7181017131)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 972878684514615316) (lf 7584161841) (lf 7584161841))) (node (node (lf 1695879) (lf 119858982379610) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 1053936877919060012) (lf 1499315) (lf 1499315)) (node (lf 8120901717) (lf 138001058709546) (lf 8120901717) (lf 8120901717)) (node (lf 958525) (lf 891813892027105312) (lf 958525) (lf 958525))) (node (node (lf 7896026205551422750854) (lf 1080981567373705302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 981902379396579414) (lf 15235375299) (lf 15235375299)) (node (lf 778273) (lf 8559964864919107715080) (lf 778273) (lf 778273)) (node (lf 3490077) (lf 8781541988576371720240) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 1053942378832674844) (lf 14966595743) (lf 14966595743)) (node (lf 128107668906183) (lf 981902373356781654) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621449416) (lf 7231790286609372577804) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391835))) (node (node (node (lf 319495) (lf 12885229579) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 1117018059967332392) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726248130400632900) (lf 1130496975025029142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 972878684648833046) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 109964048818248) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 963880283634581576) (lf 135801968320663) (lf 135801968320663)) (node (lf 52233044189259) (lf 118759604789336) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018097) (lf 8560081973902582349860) (lf 17249018097) (lf 17249018097))) (node (node (lf 14564139157) (lf 1080989263955099748) (lf 14564139157) (lf 14564139157)) (node (lf 125908377215173) (lf 131954281152614) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 7453205256490795139080) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260715) (lf 1044946176573243466) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 8855392004271011168284) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 1053962166686498906) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 7305631306099873546252) (lf 131407411765419) (lf 131407411765419)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 981879282806915112) (lf 11611185285) (lf 11611185285)) (node (lf 129755929673868) (lf 138000521404464) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177901) (lf 1071957875780075532) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 136348502523944) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1026926279700283436) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 1130534358689366042) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991351) (lf 7453250302382673575962) (lf 991351) (lf 991351))) (node (node (lf 1243008891726479364) (lf 963880280480464968) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 417835) (lf 1053962171786805338) (lf 417835) (lf 417835)) (node (lf 761947) (lf 1044957167193227358) (lf 761947) (lf 761947)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 100066027438108) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 118211393151171) (lf 1053952271081848904) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 999900281473581064) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 8560289158177139441734) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 117660629778472) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1130531058946473992) (lf 14966972619) (lf 14966972619)) (node (lf 131957436268750) (lf 828747003763834900) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 647185) (lf 1080958477897957420) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 963864885103083564) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 1130525563267301412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956299961) (lf 8191327230915257237530) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1237015) (lf 1080980467862077524) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1026930679088971848) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 7969660047360073564168) (lf 778319) (lf 778319)) (node (lf 3162391) (lf 8191327239711350259754) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028805) (lf 9150566961834990714964) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 8560262102494514708488) (lf 66528037642313) (lf 66528037642313)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 85768752300043) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 116555078336552) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 1130493676355878932) (lf 5839151123) (lf 5839151123)) (node (lf 141303419363505) (lf 8560181044298291658772) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7600842271574581133446) (lf 12214952038) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 9150638997438796218412) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 1130522265135022122) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711431637323710524) (lf 7969885240535582031904) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14563860629) (lf 1117010364661170262) (lf 14563860629) (lf 14563860629)) (node (lf 11953940565910847266882) (lf 1080981571198910550) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6913040483) (lf 828747002958528520) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 8781695110963702595632) (lf 3277089) (lf 3277089))) (node (node (lf 999887088878043286) (lf 963875883843239964) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 119310502109321) (lf 8634103164865969160278) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564976683) (lf 8191020978444014092300) (lf 59930564976683) (lf 59930564976683)) (lf 3539291))) (node (node (node (lf 1368199) (lf 116557292929064) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1117021358502264872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237829) (lf 1130522263792844822) (lf 121510599237829) (lf 121510599237829)) (node (lf 13651122103079349665842) (lf 7969885235038023893014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456905) (lf 117660630212694) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1053952276182155336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 130854232694894) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 1071957877390688292) (lf 3162371) (lf 3162371))) (node (node (lf 14564139145) (lf 1117018061242564708) (lf 14564139145) (lf 14564139145)) (node (lf 15369543813) (lf 1117024661869101168) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 8191093033839028895752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391789) (lf 1044957171689521246) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 8855401011470265925660) (lf 12013838499) (lf 12013838499)) (node (lf 14698537163) (lf 9150639022727563657306) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 8560027917512914272268) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 1080958476085461032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7969885229540465754124) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 100067101990956) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1116998272247857196) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 1130500274231050272) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 8781415875692177211418) (lf 974935) (lf 974935))) (node (node (lf 1220755) (lf 109960491745352) (lf 1220755) (lf 1220755)) (node (lf 499757) (lf 1053967669344944228) (lf 499757) (lf 499757)) (node (lf 761885) (lf 5460866824533992112136) (lf 761885) (lf 761885)) (node (lf 3326221) (lf 8560181054193896308774) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 963856087935942684) (lf 18143888236565) (lf 18143888236565)) (node (lf 963883583378350214) (lf 9150639012831959007304) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642343) (lf 7969876220142187741192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 8781695125257353756746) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 128655746220072) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 1130488178260787212) (lf 16040845519) (lf 16040845519)) (node (lf 131957436039342) (lf 7305631310497920057364) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302673) (lf 12886392843) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 981879283612598316) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1130500274633703462) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7305658338692754096160) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 152837887811590) (lf 981902375571374166) (lf 152837887811590) (lf 152837887811590)) (node (lf 13356277955) (lf 1117002671636545608) (lf 13356277955) (lf 13356277955)) (node (lf 1004422578034032798) (lf 6051207670890045292552) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293463) (lf 999900284157935664) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 7047159881) (lf 9150611997831264501844) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803301) (lf 5534689831825006821388) (lf 136905372803301) (lf 136905372803301)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 1080981565829988392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916691) (lf 1130514567077117972) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 7969714098252183502870) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473613) (lf 131953610252400) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 117660630564950) (lf 12349489316) (lf 12349489316)) (node (lf 14564384969) (lf 101166881873968) (lf 14564384969) (lf 14564384969)) (node (lf 2105581) (lf 8560262115688654241824) (lf 2105581) (lf 2105581))) (node (node (lf 12416376969) (lf 1080983766396960858) (lf 12416376969) (lf 12416376969)) (node (lf 13490495683) (lf 1053962172457893978) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 8191047997842755108872) (lf 15369789635) (lf 15369789635)) (node (lf 3162407) (lf 999906881764573252) (lf 3162407) (lf 3162407))) (node (node (lf 10805829789) (lf 7822320292945868685340) (lf 10805829789) (lf 10805829789)) (node (lf 972888033719779464) (lf 1117010363385954390) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13355938164705535475786) (lf 6272586616372495335436) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 119852807553035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 954863188104085548) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217428) (lf 1130493676758532122) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023603) (lf 8560262110191096102934) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 125357211287563) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 116560447193172) (lf 1515703) (lf 1515703)) (node (lf 12765561280206010400794) (lf 1071964471306338372) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3285391) (lf 8560181053094384680996) (lf 3285391) (lf 3285391))) (node (node (lf 972878684649324680) (lf 131950724382822) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 47833655337027) (lf 8634031099575349706824) (lf 47833655337027) (lf 47833655337027)) (node (lf 1062977070778040484) (lf 7453232278088559411208) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244337) (lf 8191246189211708604484) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 9150566931048665137180) (lf 15235080355) (lf 15235080355)) (node (lf 15772377291) (lf 1117018059967348836) (lf 15772377291) (lf 15772377291)) (node (lf 7584194667) (lf 828755799320117260) (lf 7584194667) (lf 7584194667)) (lf 3506539))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1116978477548748828) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906463941) (lf 1117021358502264934) (lf 15906463941) (lf 15906463941)) (node (lf 7315693613) (lf 8191147079233580695564) (lf 7315693613) (lf 7315693613))) (node (node (lf 13490004101) (lf 9060532264) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 1053942379906416684) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 1130511268944838682) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 8781370839695903424538) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 128655746220039) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 1026938374999277654) (lf 1581241) (lf 1581241)) (node (lf 120410684874907) (lf 1130534361642156102) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 8781442903887011250214) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 1080992562758418538) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 8855401035659521736776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 828759097586614280) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 8560262135479863541828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1324114368157466630) (lf 125356540198952) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (node (lf 7449960551) (lf 8191327223218675843084) (lf 7449960551) (lf 7449960551))) (node (node (lf 9887652997286160605194) (lf 981879282806915083) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62125695672337) (lf 8043735273822407524396) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631495) (lf 1130534359092019232) (lf 122609976631495) (lf 122609976631495)) (node (lf 136356019486902) (lf 972878684917268506) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1286293) (lf 1117002668079775816) (lf 1286293) (lf 1286293)) (node (lf 141300197695649) (lf 136351656640614) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810645) (lf 7969624018563054534664) (lf 1810645) (lf 1810645)) (node (lf 3293455) (lf 972878685991010346) (lf 3293455) (lf 3293455))) (node (node (lf 33537319477261) (lf 1080949679992406044) (lf 33537319477261) (lf 33537319477261)) (node (lf 40136939708425) (lf 8634040113371674230868) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 8191246156226359771144) (lf 57731273269289) (lf 57731273269289)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 100066028216348) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 109958008471592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 598033) (lf 1130500272888872972) (lf 598033) (lf 598033)) (node (lf 62129856913457) (lf 7969759133148945661972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695883) (lf 116560447496276) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 8634103141776224976940) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901719) (lf 1130525563401519142) (lf 8120901719) (lf 8120901719)) (node (lf 1153058409375531192) (lf 8191147090228696973344) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14429708439) (lf 117654589980683) (lf 14429708439) (lf 14429708439)) (node (lf 14161600707) (lf 1053958873923010644) (lf 14161600707) (lf 14161600707)) (node (lf 778333) (lf 7305586267904576503816) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 8781532981377116962864) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489035404) (lf 981884784794615836) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119310502125765) (lf 9150639019429028773972) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033566408) (lf 6272559594774731063308) (lf 131957033566408) (lf 131957033566408)) (lf 3490135))) (node (node (node (lf 1105927) (lf 12214919208) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 125351171489832) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 8560054944608236683286) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 136351656796280) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 131954281726064) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 1130525564072607792) (lf 16711885001) (lf 16711885001)) (node (lf 974943) (lf 8560054952304818077732) (lf 974943) (lf 974943))) (node (node (lf 14563942549) (lf 125353654534244) (lf 14563942549) (lf 14563942549)) (node (lf 14295834821) (lf 1080989267780304996) (lf 14295834821) (lf 14295834821)) (node (lf 57731139018789) (lf 828750301493461000) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 1071965575314260038) (lf 3326247) (lf 3326247))) (node (node (lf 864779649745649808) (lf 8412670146501176623132) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663051) (lf 8634103167064992415834) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 8191048000041778364428) (lf 130307900137643) (lf 130307900137643)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 105564659351592) (lf 11611185315) (lf 11611185315)) (node (lf 15906414733) (lf 137999045009434) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 972878683977744396) (lf 15906726061) (lf 15906726061))) (node (node (lf 106507) (lf 128652189450280) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 954868685662224428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65427317907527) (lf 999883787524096026) (lf 65427317907527) (lf 65427317907527)) (node (lf 958565) (lf 8191102050933888303130) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 136352327729163) (lf 14161240211) (lf 14161240211)) (node (lf 499763) (lf 1117010367546851414) (lf 499763) (lf 499763)) (node (lf 9224362949183415074970) (lf 1130534361910591562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 1117024657037197323) (lf 120407060603027) (lf 120407060603027)) (node (lf 113812943986883) (lf 8634103157169387765832) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798886) (lf 891813890416492552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 8781560015069509140550) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 100066766635142) (lf 136351656640552) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449731143) (lf 1130514566271811592) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143666995278) (lf 7305586274501646270484) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11610988677) (lf 1053936877918584843) (lf 11610988677) (lf 11610988677)) (node (lf 1369155862660481040) (lf 9150539918246993887276) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 135804116066455) (lf 138001058660388) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264583256) (lf 8191246166121964421146) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1745045) (lf 1026937272601968724) (lf 1745045) (lf 1745045)) (node (lf 140750441873568) (lf 954873085050912840) (lf 140750441873568) (lf 140750441873568)) (node (lf 6376087639) (lf 828743704423596040) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 8560172049193664806954) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 7822194192156302082076) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964745) (lf 981901273845153876) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738633) (lf 8560199052099731406856) (lf 66527500738633) (lf 66527500738633)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 954848892238331932) (lf 4630814725) (lf 4630814725)) (node (lf 7181000739) (lf 963886874261880872) (lf 7181000739) (lf 7181000739)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 7305793440084505690132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1433759) (lf 125356540198923) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 1080958476085936172) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 1130511270018580522) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 972878685319921696) (lf 893021) (lf 893021))) (node (node (lf 10805764245) (lf 1080981565829988363) (lf 10805764245) (lf 10805764245)) (node (lf 8338874188302428700867) (lf 1026938375670366294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 729121) (lf 8781325793804024987656) (lf 729121) (lf 729121)) (node (lf 3522845) (lf 8191327243009885143088) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 1080963976596946972) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125705) (lf 8855419057754612645974) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227)) (lf 3440987))) (node (node (node (lf 581639) (lf 12886040616) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 131948912361512) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1130500273559961622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 1044936278686892054) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 116561118134279) (lf 10805715085) (lf 10805715085)) (node (lf 828762948696850582) (lf 981894682144096328) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398212635) (lf 138003608961118) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 891813892295540772) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458889) (lf 1080989262411497483) (lf 12416458889) (lf 12416458889)) (node (lf 125907571875973) (lf 136352327729254) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 7969714090555602108424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309867) (lf 999917876880851032) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519692063694858) (lf 1080983764853375066) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 129207851638955) (lf 7969714092754625363980) (lf 129207851638955) (lf 129207851638955)) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 1026915279751708712) (lf 15369347237) (lf 15369347237)) (node (lf 129757137682572) (lf 138004682154094) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941733) (lf 7305793435686459179020) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 136347495235595) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 105564659826732) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215052822) (lf 1130493677161185312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 7969759136447480545306) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 981894678989979720) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 417819) (lf 1080983769551077466) (lf 417819) (lf 417819)) (node (lf 6241869909) (lf 1071978764957499486) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 105563585576988) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7896134315035445444742) (lf 1080973869248725064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1044936277747367944) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 8781650087062056714310) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 119859653066792) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1130534357481406472) (lf 16040714443) (lf 16040714443)) (node (lf 131957436268718) (lf 7969687075554907602964) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1216014781417340934) (lf 1116987273641295883) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 132504104607919) (lf 8855401020266358947884) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076770979996205891734) (lf 1130531060825522212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 8781650062872800903194) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 152833659912198) (lf 1117009264881107028) (lf 152833659912198) (lf 152833659912198)) (node (lf 4765294659) (lf 109964048515144) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 8191020976244990836744) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230805) (lf 774704904660156444) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899512329) (lf 1026937270118940756) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642281) (lf 8560289124092278980616) (lf 66528037642281) (lf 66528037642281)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 85771235934236) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 1080980466318344232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 1130494775867523092) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 8560262109091584475156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 128655075131399) (lf 1187857) (lf 1187857)) (node (lf 12416606373) (lf 9150666019036560490540) (lf 12416606373) (lf 12416606373)) (node (lf 136903762043093) (lf 1130525563669954602) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105595) (lf 8191246169420499304480) (lf 2105595) (lf 2105595))) (node (node (lf 10805764233) (lf 1026940571136852058) (lf 10805764233) (lf 10805764233)) (node (lf 11953868501719538221060) (lf 1117010368217940054) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181475939) (lf 7231817306008113594376) (lf 7181475939) (lf 7181475939)) (node (lf 3178789) (lf 891820490707484740) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 981890282352754716) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 9150611998930776129622) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 8559955859918876213260) (lf 61030076801099) (lf 61030076801099)) (lf 3318163))) (node (node (node (lf 1630343) (lf 116553870016523) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1117024657037197352) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307415701) (lf 1130525562327777302) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056439) (lf 8191246163922941165590) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 119859653066763) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685179542) (lf 1080973873946427464) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287955625001034) (lf 138004682702958) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 828750302433935496) (lf 128649974824971) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377182341) (lf 7896161336625625464904) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132901) (lf 6272640657369000624136) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 1071978769453793374) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 15772278987) (lf 9150666044325327929434) (lf 15772278987) (lf 15772278987)) (node (lf 9224435015574619766954) (lf 828753600296828940) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1116987273641295912) (lf 1368103) (lf 1368103)) (node (lf 647243) (lf 1130488177992351752) (lf 647243) (lf 647243)) (node (lf 62129856929895) (lf 8191246158425383026700) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 105564659351563) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 8412616112101741101100) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804653084887) (lf 1130514567882424352) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 7969786158045244817434) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 1053952273028038728) (lf 14295408787) (lf 14295408787)) (node (lf 499741) (lf 1080989267109216356) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 5682227753418909384712) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 8191327237512327004198) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 981870486713860124) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583311200390) (lf 9150666034429723279432) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243913) (lf 8191237149027105013768) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293511) (lf 8560289168072744091736) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 9060024331) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 131954281152552) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 1130491476795719692) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 131407344681134) (lf 7969714097152671875092) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433745) (lf 12886392971) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 8634058105779951190060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401685) (lf 138001058676774) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315186392) (lf 828759099197227040) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1252047976952643590) (lf 1026938371845161046) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 13624713411) (lf 963886881375436884) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982622) (lf 6124994647185017716744) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326231) (lf 1044936280431722544) (lf 3326231) (lf 3326231))) (node (node (lf 720662262378037388) (lf 105565331357724) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973286921) (lf 1053958868151615572) (lf 5973286921) (lf 5973286921)) (node (lf 132506789388489) (lf 5682263784414951669772) (lf 132506789388489) (lf 132506789388489)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1116978477548142603) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981793255562) (lf 1117010363385823272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698602707) (lf 1130522263658627092) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 8191075027137100775446) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 139277) (lf 131953610063883) (lf 139277) (lf 139277)) (node (lf 12349489300) (lf 119859653820506) (lf 12349489300) (lf 12349489300)) (node (lf 16711885015) (lf 138001058758704) (lf 16711885015) (lf 16711885015)) (node (lf 2105565) (lf 8781623044573571514400) (lf 2105565) (lf 2105565))) (node (node (lf 14563860617) (lf 1080983764853276683) (lf 14563860617) (lf 14563860617)) (node (lf 125907571876035) (lf 1080983770222166106) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 8559982879317617229832) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 1044942878038360132) (lf 3211559) (lf 3211559))) (node (node (lf 12953329823) (lf 7896107269240841109532) (lf 12953329823) (lf 12953329823)) (node (lf 1044945627757707400) (lf 8855491115348650704982) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13355938164705535475754) (lf 828747003226963980) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 119856096297000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 963870387358842924) (lf 97318390292621) (lf 97318390292621)) (node (lf 972894631594852500) (lf 1130494776270176282) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056419) (lf 6272613645666841002010) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 125357211607140) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1053958873251922004) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 1130534361507938372) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 972878685320429704) (lf 136347495743499) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 47834058006599) (lf 8855392028460266979400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1044961022799544484) (lf 8191102041038283653128) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309873) (lf 8560181070686570725444) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1026906483793362972) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 8855491123045232099428) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742821) (lf 7969759128750899150860) (lf 7315742821) (lf 7315742821)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 9150638988642703196188) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624713357) (lf 1117024657037197414) (lf 13624713357) (lf 13624713357)) (node (lf 16175177963) (lf 8560081960708442816524) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490069641) (lf 6845431819) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 1080963977670688812) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 1130512368456482842) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 7969732114849716273178) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 128655746220043) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 117659958820950) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 1130522267282505802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 6107127827) (lf 1117021358502264843) (lf 6107127827) (lf 6107127827)) (node (lf 98531217785703672605851654) (lf 9150548940839411433544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7969786148149640167432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8781695121958818873412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 12214648872) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 8781623033578455236620) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537279629) (lf 1026915279751708683) (lf 10537279629) (lf 10537279629)) (node (lf 62125695639569) (lf 8412670155297269645356) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068487) (lf 1130494776941264932) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 999900282681540634) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 963886877550231636) (lf 14295474325) (lf 14295474325)) (node (lf 141300197630113) (lf 1080992565644099690) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832803997) (lf 8190984947447971807240) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 999900283755282474) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521677) (lf 1116978477548240924) (lf 51129505521677) (lf 51129505521677)) (node (lf 5973286983) (lf 8855401042256591503444) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 8560181037701221892104) (lf 66528037642341) (lf 66528037642341)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 100066028249116) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929608) (lf 1053952271081603112) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 925713) (lf 1130512367516958732) (lf 925713) (lf 925713)) (node (lf 7584210993) (lf 8781442893991406600212) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302663) (lf 117659959091286) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 8855464070661142249516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056427) (lf 8560081971703559094304) (lf 2056427) (lf 2056427))) (node (node (lf 14429905047) (lf 117657073139798) (lf 14429905047) (lf 14429905047)) (node (lf 15235342531) (lf 1080980471687282772) (lf 15235342531) (lf 15235342531)) (node (lf 778329) (lf 7969669054559328321544) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 7969885249331675054128) (lf 3440925) (lf 3440925))) (node (node (lf 10805829787) (lf 1026920781068402716) (lf 10805829787) (lf 10805829787)) (node (lf 128106595147973) (lf 9150666041026793046100) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080077512) (lf 6493920523659648335884) (lf 136355080077512) (lf 136355080077512)) (lf 3277145))) (node (node (node (lf 73735) (lf 12214140939) (lf 73735) (lf 73735)) (node (lf 33538124898341) (lf 1053967664244621352) (lf 33538124898341) (lf 33538124898341)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 828759098526138390) (lf 958515) (lf 958515))) (node (node (lf 270353) (lf 109964048785480) (lf 270353) (lf 270353)) (node (lf 101717107859607) (lf 136352328237176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117012018962530504) (lf 1130534360165761072) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 909407) (lf 828759099465662500) (lf 909407) (lf 909407))) (node (node (lf 12416360585) (lf 1053967664244621323) (lf 12416360585) (lf 12416360585)) (node (lf 15369576645) (lf 1117018064799334500) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280644) (lf 7231844327605877866504) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457321) (lf 972888582535184458) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 954848889755303964) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8855464095949909688410) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 8781343810401557757964) (lf 131407411962059) (lf 131407411962059)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 900814488306286632) (lf 125905692565667) (lf 125905692565667)) (node (lf 129757137682628) (lf 137999447662624) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 999900281742016524) (lf 16175177957) (lf 16175177957))) (node (node (lf 221195) (lf 131950455947304) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 963875884916981804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 1130525562596212762) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 6494019610548032061466) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 136352327884920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 1026940574022533210) (lf 499755) (lf 499755)) (node (lf 9224371956382669815962) (lf 1130525566756962392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 1117024658312331376) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 118210990497987) (lf 8855464086054305038408) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214755541699262988326) (lf 909828288926007304) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 8191327255104513048646) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 100067236438150) (lf 109964048269352) (lf 100067236438150) (lf 100067236438150)) (node (lf 7449862223) (lf 1130522262853320712) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 7969669061156398088212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11611119757) (lf 1053936880133685292) (lf 11611119757) (lf 11611119757)) (node (lf 1369155862660448272) (lf 8043744281021662281772) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798002144061571270) (lf 1130512369127571492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988130267224) (lf 8781541976481743814682) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537312389) (lf 116555078336523) (lf 10537312389) (lf 10537312389)) (node (lf 140750441808032) (lf 963880284305670216) (lf 140750441808032) (lf 140750441808032)) (node (lf 778331) (lf 7231790284410349322248) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 8781541985277836836906) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 7895981168451274506268) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259986953) (lf 8634058127770183745620) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 8781559980984648679432) (lf 66527500738601) (lf 66527500738601)) (lf 3211601))) (node (node (node (lf 9463472261) (lf 963856091224653852) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 981901273039798312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363561) (lf 7969885233938512265236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1695903) (lf 125356540518500) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 1116987273641771052) (lf 1466515) (lf 1466515)) (node (lf 8120901705) (lf 1130512369530224682) (lf 8120901705) (lf 8120901705)) (node (lf 892989) (lf 999900283084193824) (lf 892989) (lf 892989))) (node (node (lf 10134659209) (lf 1117010364392734806) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 117660629909590) (lf 1613893) (lf 1613893)) (node (lf 1585318752055656480) (lf 5903651732698609958920) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3178785) (lf 8560262124484747264048) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 1116992773615976476) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147913) (lf 9150566962934502342742) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030211084363) (lf 7453151215494289850380) (lf 61030211084363) (lf 61030211084363)) (lf 3473755))) (node (node (node (lf 1122439) (lf 109960223064104) (lf 1122439) (lf 1122439)) (node (lf 33538393350157) (lf 136347495743528) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726248130400518164) (lf 1130512368188047382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811059) (lf 1071957876451164182) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 116561118134283) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675685277862) (lf 1026930678417883208) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232909905995) (lf 127555697811560) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248952513) (lf 999900283352629284) (lf 17248952513) (lf 17248952513))) (node (node (lf 14563942537) (lf 1080989264223535204) (lf 14563942537) (lf 14563942537)) (node (lf 15369674949) (lf 1080992566315188330) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304034852) (lf 8560009900915381501960) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326251) (lf 1044953873154637912) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 8043744272225569259548) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1117012562409209946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498250) (lf 8781370831999322030092) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 94564845453352) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970471896088716) (lf 1130480481410842632) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 7969876222341210996748) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 136348770959400) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1053947877464555564) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 1130494776672829472) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 8191120065332397817882) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039678052057092) (lf 981894679258415176) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 352283) (lf 1117012566570106970) (lf 352283) (lf 352283)) (node (lf 6241869853) (lf 1130534363252768862) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 7969885243834116915238) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 900805692213231644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 927851487757353094) (lf 1117002666804559944) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498697) (lf 7305793433487435923464) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 8191327257303536304202) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 125357211287592) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 666609718516678668) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913600174) (lf 8781343814799604269076) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 9150548925446248644652) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 1130534359360454692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 828752502127362080) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1252047976952643590) (lf 1117009263874179083) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5033730115) (lf 1053952276853243976) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 8559955857719852957704) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 891813893100847152) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 8633850931400998748188) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166948361) (lf 8634103163766457532500) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 8781650052977196253192) (lf 62129453998121) (lf 62129453998121)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 1053928084040663068) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1117009263874179112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 1130496974890811412) (lf 14698586323) (lf 14698586323)) (node (lf 141303419314353) (lf 8559982887014198624278) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140957193) (lf 128655075131403) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 109964049170504) (lf 12013838485) (lf 12013838485)) (node (lf 14564384981) (lf 1130531061228175402) (lf 14564384981) (lf 14564384981)) (node (lf 2056429) (lf 8560181050895361425440) (lf 2056429) (lf 2056429))) (node (node (lf 12416458903) (lf 119853613269003) (lf 12416458903) (lf 12416458903)) (node (lf 11953940559313576148996) (lf 1026940574693621850) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181492323) (lf 7305604282303086018568) (lf 7181492323) (lf 7181492323)) (node (lf 3195173) (lf 909834889216999492) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 1026926278626541596) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906121) (lf 1053959967663243350) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076604459) (lf 8781316788803793485836) (lf 61030076604459) (lf 61030076604459)) (lf 3408225))) (node (node (node (lf 1122313) (lf 117656804573224) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 105565331488812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510330671253) (lf 1130534358420930582) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 8560181045397803286550) (lf 2023651) (lf 2023651))) (node (node (lf 792721505079361672) (lf 119859653468250) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1107986125593821334) (lf 1117002670965456968) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955625000986) (lf 1130514570298343492) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 7453376408669798318116) (lf 3195139) (lf 3195139))) (node (node (lf 972865490509791368) (lf 128652189450342) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 1071984267011932264) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 981870487519576092) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 1053967664244637796) (lf 14698504387) (lf 14698504387)) (node (lf 9224444022773874507946) (lf 7453232280287582666764) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1324080283297005574) (lf 12886392872) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 647239) (lf 1130491476527284232) (lf 647239) (lf 647239)) (node (lf 7584211051) (lf 8781541968785162420236) (lf 7584211051) (lf 7584211051))) (node (node (lf 80999653353768227677749252) (lf 900814492534374444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 8633977040986658373676) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1130522264463933472) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 8191147086930162090010) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 1053952273296474184) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 1117018064128245860) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 5903588682303826657288) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8560289140584953397286) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1026906483658653724) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 8043744303011894837332) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 8560172030501967134728) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342663) (lf 8781695132953935151192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 12214919179) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 136352327729192) (lf 26940786647049) (lf 26940786647049)) (node (lf 647241) (lf 1130493675819008012) (lf 647241) (lf 647241)) (node (lf 1974385) (lf 7305649324896429572116) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 109963377696840) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 8855419034664868462636) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106603593) (lf 1130511269750145062) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315186360) (lf 7231916398394055458848) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 1026938369496236043) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 981901279884951636) (lf 14161584323) (lf 14161584323)) (node (lf 122610177917086) (lf 6493929528659879837704) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195163) (lf 1071957878195994672) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084564) (lf 900819991501799452) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047028745) (lf 1080980466318491732) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 5903624713299868942348) (lf 136904835899593) (lf 136904835899593)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1053962166686400552) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1130525562193559572) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837104) (lf 7305649325995941199894) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731785) (lf 131953610285168) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 125357211959396) (lf 101167016476820) (lf 101167016476820)) (node (lf 136903762026697) (lf 1130512369932877872) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 8781650066171335786528) (lf 1941725) (lf 1941725))) (node (node (lf 14564139159) (lf 1117012562409111563) (lf 14564139159) (lf 14564139159)) (node (lf 14295802051) (lf 1117012567241195610) (lf 14295802051) (lf 14295802051)) (node (lf 15772442819) (lf 8781343808202534502408) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 972886383511928902) (lf 3227943) (lf 3227943))) (node (node (lf 10805813393) (lf 900805694226759708) (lf 10805813393) (lf 10805813393)) (node (lf 8560262138234951729288) (lf 9150639020528540401750) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13355938164705535279146) (lf 7305604284502109274124) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375461))) (node (node (node (lf 9740205152082650513412) (lf 125353386082344) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577771) (lf 981884785868357676) (lf 130304007577771) (lf 130304007577771)) (node (lf 990909030104334484) (lf 1130496975293464602) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056403) (lf 828750302701420570) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 12886007910) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 1080980471016194132) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 1130514570432561222) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7305676356389798494246) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320413320) (lf 136348770959462) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 56630687899719) (lf 9150539933640156676168) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 7305676339897124077576) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3326257) (lf 7969903274725300846660) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 8634103132980131954716) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 9150639028225121796196) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 8191120057635816423436) (lf 7315742765) (lf 7315742765)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 9150666010240467468316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463885) (lf 9150666053121420951658) (lf 15906463885) (lf 15906463885)) (node (lf 15906726117) (lf 8781442889593360089100) (lf 15906726117) (lf 15906726117))) (node (node (lf 900799099506311300) (lf 9328967720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 1116992774689718316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 1130514567479771162) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126035161941164210) (lf 828753601236353050) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161207443) (lf 131954281152523) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 1053959972763549782) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675162) (lf 1130525565817438282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 10404368996933625331722) (lf 1117021359777448042) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217821735768226848774) (lf 8634058121173113978952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 8191147077034557440008) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7969903275824812474438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 128655075131432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 138001058430984) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 8781650055176219508748) (lf 7449960527) (lf 7449960527))) (node (node (lf 11611021453) (lf 94564845453323) (lf 11611021453) (lf 11611021453)) (node (lf 1369121227708629008) (lf 8634031084182186917932) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976533143) (lf 1130496975964553252) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 1044936278955327514) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220741) (lf 963886877818667092) (lf 1220741) (lf 1220741)) (node (lf 106115221553312) (lf 1117021362663129194) (lf 106115221553312) (lf 106115221553312)) (node (lf 1810589) (lf 8781280757807751200776) (lf 1810589) (lf 1810589)) (node (lf 3178773) (lf 1044936280029069354) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 819749700650762268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028807) (lf 9150548947436481200212) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 8781541966586139164680) (lf 62129454227529) (lf 62129454227529)) (lf 3293515))) (node (node (node (lf 2483200005) (lf 105563585478667) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1080973869248479272) (lf 1400875) (lf 1400875)) (node (lf 1513271052682723344) (lf 1130522263121756172) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 7584194665) (lf 891813891221798932) (lf 7584194665) (lf 7584194665))) (node (node (lf 1433735) (lf 117659959124054) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 1130500274902138922) (lf 5973385289) (lf 5973385289)) (node (lf 2056411) (lf 8781442900588476366880) (lf 2056411) (lf 2056411))) (node (node (lf 118209782145171) (lf 1053959969877868630) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 1117009268706312276) (lf 14161633475) (lf 14161633475)) (node (lf 6376071201) (lf 8191029983444245594120) (lf 6376071201) (lf 6376071201)) (node (lf 3473693) (lf 8191246178216592326704) (lf 3473693) (lf 3473693))) (node (node (lf 10805829783) (lf 100066027946012) (lf 10805829783) (lf 10805829783)) (node (lf 110514274869385) (lf 8412697199984778100822) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355549880520) (lf 828743704692031500) (lf 136355549880520) (lf 136355549880520)) (lf 3359067))) (node (node (node (lf 188423) (lf 12214951976) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1080989262411497512) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1130494776001740822) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 891813891356016662) (lf 974947) (lf 974947))) (node (node (lf 401425) (lf 109964048269323) (lf 401425) (lf 401425)) (node (lf 135802102669479) (lf 954873084379824200) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 138002266783818) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 7305703376888051138596) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 1053967666459263076) (lf 14563844233) (lf 14563844233)) (node (lf 13490495621) (lf 128655746220134) (lf 13490495621) (lf 13490495621)) (node (lf 107598678076773038304280612) (lf 7305631303900850290696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 999910180299456586) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 9150612001129799385178) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962027) (lf 828750301761896460) (lf 131407411962027) (lf 131407411962027)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 954857684640038952) (lf 15369281699) (lf 15369281699)) (node (lf 120959836651660) (lf 138000118751274) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974509) (lf 1044936278015803404) (lf 1974509) (lf 1974509))) (node (node (lf 352267) (lf 131950724382760) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 981890283426496556) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1130531060154433562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 828755800259641370) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 954873081225707592) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 119858982076506) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1130534362850115672) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1044936279760633894) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 774704900767809564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 118211393167559) (lf 9150611991234194735176) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 972878683709308936) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 8560262136579375169606) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 116561118134312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 8191029990041315360788) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6346382602072256233604) (lf 1080958476085461003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 8412679162496524402732) (lf 106114751783085) (lf 106114751783085)) (node (lf 8191327264458147414166) (lf 1130514568150859812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956299993) (lf 8191264180520473935898) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14295474325) (lf 1053958870366240852) (lf 14295474325) (lf 14295474325)) (node (lf 1153027619828400288) (lf 981894682815184968) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 778327) (lf 7305577260705321746440) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 8560199070791429079082) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682651) (lf 8043555121041219354652) (lf 121506840682651) (lf 121506840682651)) (node (lf 5973286981) (lf 8855419056655101018196) (lf 5973286981) (lf 5973286981)) (node (lf 57731139051561) (lf 8191327221019652587528) (lf 57731139051561) (lf 57731139051561)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 1026906486276390940) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1026937269984591912) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 8191246162823429537812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695919) (lf 12214919270) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8855491092258906521644) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495457864) (lf 1130514568553513002) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 761917) (lf 7305793446681575456800) (lf 761917) (lf 761917))) (node (node (lf 12416376981) (lf 1117010363385823243) (lf 12416376981) (lf 12416376981)) (node (lf 55531042054213) (lf 1053959973434638422) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 6125012661583527231496) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 8781623053369664536624) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 954868684588482588) (lf 14966579351) (lf 14966579351)) (node (lf 128107668906181) (lf 1026938369630568534) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084331) (lf 7969660049559096819724) (lf 61030211084331) (lf 61030211084331)) (lf 3490139))) (node (node (node (lf 1237127) (lf 109960491499560) (lf 1237127) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 1080992560946429992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311307530437) (lf 1130514567211335702) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 7305793441184017317910) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 117660629778443) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277846) (lf 109963377426504) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52232909840411) (lf 138004280049768) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889133760) (lf 1044936279626416164) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 14564139169) (lf 1117018059967332363) (lf 14564139169) (lf 14564139169)) (node (lf 14295801989) (lf 1117021363334217834) (lf 14295801989) (lf 14295801989)) (node (lf 128108474425509) (lf 828752500516749320) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375405) (lf 1071975470918910040) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 8412679153700431380508) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 8855491117547673960538) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023324234498218) (lf 7305649320498383061004) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 1053936877918584872) (lf 15369281669) (lf 15369281669)) (node (lf 129757137633420) (lf 1130484879457419272) (lf 129757137633420) (lf 129757137633420)) (node (lf 1941677) (lf 7453376395475658784780) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 100067101212683) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1080969475228827692) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 1130496975696117792) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 8560054946807259938842) (lf 974951) (lf 974951))) (node (node (lf 10537312403) (lf 109958008471563) (lf 10537312403) (lf 10537312403)) (node (lf 1414163271698956314) (lf 125356540215396) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 761941) (lf 1130534363923857512) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 8191246172719034187814) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 954848888546983964) (lf 1286173) (lf 1286173)) (node (lf 963880284776317062) (lf 8855491107652069310536) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273498665) (lf 7453367386077380771848) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 8560262138778398425162) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 12885737512) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 1130484879725854732) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913600174) (lf 828750302298767380) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187975) (lf 12886392967) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 8412697176895033917484) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 1130496976098770982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 828753601639006240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1252047976952643590) (lf 1117009265149542484) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5033746499) (lf 1080973874617516104) (lf 5033746499) (lf 5033746499)) (node (lf 122610177982670) (lf 5903633718300100444168) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277079) (lf 972878686393663536) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 8855211860285916020764) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 8855464092651374805076) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 8781695088973470040072) (lf 66527500509225) (lf 66527500509225)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 1080949679992307723) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438154) (lf 981902372551442472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295916739) (lf 1130500273425743892) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731837160) (lf 7305631311597431685142) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2214731789) (lf 128655075401834) (lf 2214731789) (lf 2214731789)) (node (lf 12416491669) (lf 116561118937172) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043081) (lf 1130534359763107882) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056413) (lf 8191327234213792120864) (lf 2056413) (lf 2056413))) (node (node (lf 14563942551) (lf 1053962168901124186) (lf 14563942551) (lf 14563942551)) (node (lf 11953940565910847266820) (lf 119859653165146) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15772459235) (lf 7969687068957837836296) (lf 15772459235) (lf 15772459235)) (node (lf 3309861) (lf 972885284000301124) (lf 3309861) (lf 3309861))) (node (node (lf 158331889221648) (lf 1116998271174115356) (lf 158331889221648) (lf 158331889221648)) (node (lf 1044953874296258756) (lf 1080981565830119510) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 58830516477995) (lf 8781325796003048243212) (lf 58830516477995) (lf 58830516477995)) (lf 3440993))) (node (node (node (lf 9740061023700435124228) (lf 117657073008680) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421238059478307602444) (lf 900819992575541292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217476) (lf 1130491477735243802) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 8191327228716233981974) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 125357211287559) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1026937275487649876) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955624935450) (lf 1130522266879852612) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3252619) (lf 7969885242734605287460) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320429716) (lf 131948912361483) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630279) (lf 954873079011115080) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 7305658325498614562824) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178801) (lf 7969885260326791331908) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 8855419025868775440412) (lf 12013854883) (lf 12013854883)) (node (lf 15772246211) (lf 1080989262411513956) (lf 15772246211) (lf 15772246211)) (node (lf 1941613) (lf 8191102043237306908684) (lf 1941613) (lf 1941613)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 116560447045672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 778319) (lf 1130493675550572552) (lf 778319) (lf 778319)) (node (lf 62129856929871) (lf 7969903243938975268876) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887580933094851559428) (lf 963864887317676076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055115281) (lf 9150485875051465343020) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804250415303) (lf 1130525562998865952) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 882806692369694746) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1080973871060746312) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288670369) (lf 128655075131494) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810651) (lf 828739306377019400) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 8781650069469870669862) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 85768752398364) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 8412679184486756958292) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 7453376393276635529224) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457353) (lf 8781695136252470034526) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 85770966990876) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 954873077803057192) (lf 57727112224777) (lf 57727112224777)) (node (lf 925775) (lf 1130494775330652172) (lf 925775) (lf 925775)) (node (lf 7584211053) (lf 828753600833699860) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302667) (lf 109963377729608) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 9150566939844758159404) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 1130512369261789222) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 7305703374689027883040) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642899) (lf 1026938372113596502) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 1026937276158738516) (lf 15235326147) (lf 15235326147)) (node (lf 122609909481630) (lf 828744803935240200) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244315) (lf 7305793455477668479024) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084556) (lf 954863187030343708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745161) (lf 1117009263874326612) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803273) (lf 6051198665889813790732) (lf 136905372803273) (lf 136905372803273)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 94567060045864) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1080983764853276712) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1130534358286712852) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 828753600967917590) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3288473609) (lf 136351656763512) (lf 3288473609) (lf 3288473609)) (node (lf 11946721428) (lf 12886392934) (lf 11946721428) (lf 11946721428)) (node (lf 14564368585) (lf 1130514568956166192) (lf 14564368585) (lf 14564368585)) (node (lf 140754267504860) (lf 8781695102167609573408) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10805747849) (lf 1117012563684425818) (lf 10805747849) (lf 10805747849)) (node (lf 15369543875) (lf 125357211304036) (lf 15369543875) (lf 15369543875)) (node (lf 15772442787) (lf 6051252706886319079432) (lf 15772442787) (lf 15772442787)) (node (lf 3260711) (lf 999907981276201030) (lf 3260711) (lf 3260711))) (node (node (lf 12953329821) (lf 7896161312436369653788) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296258696) (lf 9150666042126304673878) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13355929156955920744490) (lf 7453178237092054122508) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3391845))) (node (node (node (lf 9740205152083120300038) (lf 125351036780555) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 1026920782142144556) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573102740) (lf 1130500273828397082) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056371) (lf 7305631313796454940698) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 12885737483) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1117009268035223636) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 1130525565549002822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 8781415882289246978086) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 1080992562489983082) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 8043744296414825070664) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062977070777794724) (lf 8191120055436793167880) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391803) (lf 8560199085085080240196) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 8855464061865049227292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 9150666049822886068324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194661) (lf 8560054939110678544396) (lf 7584194661) (lf 7584194661)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p35747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x644626852d0076323429e8419086a32140709051875202cc8288078a27b44f436286c71622235488c8c1b20ae0714822908d183203dc60a852d184e30bc18f853d0a6e309420c848101b243aa89ecafb0cfe05ac16d513b803601340e18192a26f4464369911e95f71b1c89b809520ae04040c990450356073488c86d3065619cc33e8125061205a425886c70d8a2c4457d8b27160e14cc25f8d0ca2730ca40b0832ca26f44641818c80a26b1b4c0af8165065544ce0a7913182960caa380c7010f75411e1489046a25f40042a6512d8d221aa2895c30305b144a641987c9904a1f2240ac8171029449e39180b2a24b043c16d51238f861f6c41c47b5904a1ed2890c12305b5447e181832aa23b1b1454a511b80d21b1482c821d218a31f288cc6c515c1445e31e8630a22b18f43195113812a1b1412c8257005e032c822511182020652887c1c5211944362c98fbaa21706dc19750578396415a884c0950d8e04040d88192836f03ac0db510798fa17546435105887214f2881c337002943b6214842521d9440611e8ca48f2703a43c9504d817202fc82650ff85ae305a37cc6f921fb01a4390875f016618a411150fb8d8e1b146678ff7199943e6407875ca1ef04cc63450f581be036460a50f3846208dc60f50f18e9e1c1e4078706a1bf01a411b90dea1df175466050ed99823fdc65f50eb80ce43a605990a30275439e3638481091a150466150e581ce02ca871c33b082d438607180df1839437e01d8076a1bb33042c38cfca1b7207c38850d9a0a60aa27e0c6c70d8a31ec64385871fee3212404c6710da23f0440450698ace19c483487dca1af015c05750c3811e01a40f590c3049a1d6e3ad8767903e1d9a850d0a10eb9435603490c2a17310d485c50d3833602cc04f90d18e36207438747938126013405746f380721bec03d821f0e06004c379879307094266213842b19f91bf63ce80b30dfa1c9237dc7590ec21bcc37d87030f364262867c71f016543360739097199a308c21586f781661c6c38f86f30dee1c0c3cb9099a13201ea865c80f0f2d432613f8256a18f01a40358cbea18b079412d50c383d6087a860ccdd0b0e0cdc1c450bf866e12341c450b98d8e42e285ec02f04b542ee8468c98a173129c2a050b78d8e1b14213842b216b337c7fb8cdca0af025482b50b39fee33fa858cc851fee321a857c0fd215142b603b80030265426e84d80b2a13b108484e50aba14602ca854d09f0165429e4078734a14b1b145b6862316d1428e39a90a1901e1c7a84fc6f90e41427607380b30c8a426e39182ab0ef71bec3bd5099800e0e1284bc08d011e31f20dbc093036e413284ac81d0e61424e03b9091816641468288702a11f1d7c37cc6f90e6e04ca835d06b0eb142360d69076a117057c16d5089903a1d62843c81f0e794216146908383de096a840c4310a7941fe40e8792a0fb107403580b30e3e1bdc3cb852b070541ee40f871ca0f3075c05990510e9941de3639075812a0642839c0b9057541c639b87fb0ebd41be099807720db1cc4835c81d0e051ca640f8728a0d320c44044fdf81323f7a833c6fb0ec141960b58c32a0c720cc830c8250fe5417e3b080b30df61c8a82bc6c720ad417638986f70e56044282dc09520ad41660f5821ca0af040c0ca5055854e414e059877720a3207438d504f8d8e1b1407382a70eee1bcc38d80b308361074824504d80aa02ba825c6c70d8a10a421290499a063fdc685504783da089a402c2fb0d791bfe37f8804a08b1b1c821c095032941061b1852308ed40fe0fb81f90d0d1c06380881aa07b0514178503b8d26167c353503983ba070a81bc69b06fa123a81ac2c905b540ce34f82fb0d7d40c634f86eb05fe1afa817c145096540b60f88034a0571534346844b0fae1edc235502983de015c10c5027819e14fa812c30705b5408e3da88250fa9408622984d50a4a049423c501f860604ac16d46ab8d121aaa80ec51f0dbd406e34e84db20331bac80bc3050d7d1ede40b87b6a02b1ecc3e3c8310f8d404e3e388311021404607982baa01f16fc35d500d891e1ecc3dec8310f79402e15c82b301a1402633d8fc4a00f0a5412a50058a46184c1b6840ca007182428f83f90819400640a88170fad3ffe2bb86dd08ed3ff634684bd089611a27fcc4351ff13fee25384a302193fe624c8fda9fef0264217834107fd3fd67f883a71b413fce05c80bd0a793fc61dc83a51b493fbe03983949fdb1e647f5c7fb0e6d3fa60e4853c9fcf030c06480348adb1a2c2b68fe58da21f8440b882683e307c40f986869fc701cc21783949fc301cc21783929fbf10c41ff4fdd8d3a14da7edc1c90a713f6637586c29faf0cf419f82d50d0d3f5605b80c503c53f4e30b86de9fa3032c0f14fcf80da03c40434fcd80da0f4c0434fcb81e60c7c161453b8232082c01a44b5852618e2257c4b50cee12ba29bc53b019a14da7e4c45d08be1a1416c8fc7842e083c01a4fc58a4e1b7a7e1c6d10f8e3f0641888209f7f0a5c12b4fbd83ea094a7ddc6890d52159c7dcc8130fbf20943ef4fb78da21dcc40388289f6b144427a4fb3902220be418882e9f63130c2648ba49f5f1a242db84cd0d593eb622b845900693eae2fe8a6e9f5307d414a822e9f4f14442958fa5889e13ca7d1c4c3099a2cb27d0c4c3099a2ba2353c6890d4d) (ReplayFast.packedGroup 6 0xe7403d480b904a202c3384717811a032c05f80650d8a0c540c18cd304b6095c8b581e504ba312410e80d50072027438b8760a21f08dc1198ce31962455c876c31519a5423e03281c9229e1cdc3fd875f211e08dc1198c9399320c54649504d991a072463b47158c3e32540e48cc321da032c098867f0ce60bd46268c7b011a033405f80650d8e1b1438a8cc50c6e18f48268cb704b6095c019825d07fe330427790fd056a32e406f909aa1fb1b1c56d504d989a0c5463d47158c3e32540e486e5198518960328233007a01da30fc71521fa03740e980cb017e1b4c362906f046608ec30f8257209a03f48a481970336189419683151882435c653504d989a1b1406580bf04ae425c05c8065229631fc6478c7d057e07ac3278c91084217540598fc10e3e43e4111461f8e2a0374837823321fa04c433f867305ea313406680cb0d8a187c8a58c7f18f2455c63e8625056a18dc64885d51f821874590461f81ba41bc11981d3019a032c03286c70da61b1404680fd229e452439b87fb0c4a1c8419682b5016618dc18a81830ed22c4430f8b128e2b313406e80cb18f603f438a9149187e065c0cc8c53209a443c18a8cb6a21f0974032916b04fe32e4652823d007a0a9c03b87798e0e1de238acc4d18f6023406e80cb017e1b140cd81d70ea20c543fd8cb70e2a095c12e80390139438e848807e9967120429b462581ba313406680b9019602fc36b86c70daa1b1431290fd196631fc8a5910f18f2455c837823b0586323c3278c9121c6441a887c0dd046641ba659d0fd01ba0194046914f0e6e1fec3908cb3228543f606e8cbd846e41ba659c065229e1cdc3fd8731103a1c3c31280dd062a41bc06e80b9019608cc15d825d1966023406580bf0d8a0794002825b1882066c04e4cb3811a033406586c50c7643f43b4ccd722ae32d2312c0dd0172032c0328cbd011a453c39b87fb0e421d7c3b4910f046e08cc11d914322d60aec161914104ba329c65981eb0c9e093405982230c4a32d28a1c0cd01961b1405990b70c763392887c0dd20dd32f606e906f189a032c11b8233228631fa650c3a9007e01e2626c0cd019602fc36386c5039a07146508c4d22e6330c64a8cbd196e444c12d825d005e00cc0c983ff032e33040489179221e075c8a4875122be1fec62987152212027461f5173838a456c8b99185083e46028c2c08f2307152464b5181a2e6019407080b3189a019438f880f0e6a14bc09c517f85f20bba8b9d15b189a07140e68065193e334c06e808f22fe02cc38d871f103a203c3a6873522e545fe0e686c70d8a45f46838ff7083a33fa8bec0cd01961b14213863b1a2945ee2ea8d06997b3284876910f02fe452c06680cb00ca1b1404780b30e3e203c3cb8cbd1982175431d8cc4a2f300e401d8c3f2212314a65ecca121da313406680bf00ca1b1c3628ff707fe32fc198833b091a0e0c1d18cbca1db1b1c36290eca2eb032c062822c989b415c0e68c73189a431606680cb215b1b1431d4ca1839a415c06680cb0d8a3284639863b1899420e06580bf0d8a416410e90c518d132860e280751942420c06e90e11931420e650817f229607140e680cd0196019483782370466326465490830ff61cdc3a89172a11f032c05f86c520b208748628c96a0df019485687d30ec20874007800520dd32860e680cb017e01943628ca1211e45d485687d30ec2416410e90c519a542b6032870b0e7242b2847cca1038a032c03280dd01aa30ec884916b189e325c07c908f20b145d665080cd0196019436291750ff61c843af821d001602cc31d9177885a412a8bad17522ed42868508220a2ef328482b867f0ce6086c17a86c7144145d639b80650a5604e2650c0cb017245dc1618233047603840e68ca122ea32c465986e50c9e32d28bbc233047603840e680cd01961b146509175194e32c488982b50c6e1b9465a5175839a455c6698cd522ea193c8b35175a2ae033406586c50c6e459e3728cd69927325c8ab8c92994305fc8a581c5039a033406580650d8a420c3fd87370ea245cc64f8ca10dca459c6515173817e0194363813303ae03dc8b950e3a1c60ffa8b9c1970325420e0f5808f0d8a1c843af80b30446189431d904b1a291cfe853873ea0f70054059907b0de91dae3e9876a99531b146548cc7012e420a8b4c6c5062a1b946479169192145c6149863aa2df45b4648515783de455a8b6c31519ad1e36407878c8f3b1e143ce516b81261b1413d8256a2d30a4c8b3c64f0c6d459686880b2a2c71c7405951618526195a887c0dd01aa32548878c3ea2bf03ec07c8c7b20ae319a8aec315198d456e04b9136a2b303b415d51578d8a025c13c8258a2ab43c40eb515380ca03548a94c51807200ec6288c3721ae315a8a9c09d00f245463838712a29f03f4099514d8a22113c29584f4a08f01c48234243a25a090c3b28818a25b1a2489651378d8a44da8a5c191227e0be482b867f0ce60bba3bfc8250efd452603280dd03ae04cc853874ea28f1b1c29b51458f621e1438c47178fa61c5a8a1cc79228303b414082baa27f064417c8c80a1af024c076828121ad44f610082dea26f07d414a825a989b1b9463a42278522089a57dc6a911ab1b44409882510451d96403876491a712dc0ab84ac83232bec88c86c70d8a234c46a8b1111ae44dc89e81df03b6)) (q (ReplayFast.packedGroup 6 0x20743a986c504ae096c12e81e503de329401e823d040930f603280b30e3e203c3cb91c68303025c04680650166061409d86c5051e455c8b5825704b609740f28181187a473636391cb886a14f261ec71b103a1c3c04691ab18890606046806501661c7440f86f50e3620743878c3d007a47246608c3f066e06028e4c0650b0e08cc30f4c3d8e3a207c37a871b103a1c3c0468065195e30f419b80390303060404e51c5811a0194059871f101e1e5c09d86c7199e32dc8e38ccd217210d48e28c68a38f161c8d25137830a46f4685841b19ae025c89b8cc5011a04ec03286c701661c6c38f881d101e1c0c3cb876919ca08dc8648d03217210d463a91c58a8203f424090eaa1930cdc1d480970276019436386c5070601ec2408039007a15046258cb5019e43223b4c71b103a1c0c66b8097226e33143128768a37b1b1421c91bd23870a6431d51bd827610e48dc91bd238642e48e08cb7198e32f463451c3883a106c67e51bd827610e404680650d8a02cc38f880f0f2e46f48e191bf1999470e36384390a82120404690b9238233fc63451c18d8a46fe14b863aa37b1b1c09d84390a821204032919b066e46ee1d48382a37310e48dbc6c522e133fe07e90ea830b0c540c2852d1a2a1b1436391b71fee33fc2158099011a334c89b8cc30b0e038404c9137198646ec36286c71fee33fc8dc86f7046e338a8ddc6c50d8e3fdc1d48cfea3731b143638ff719fe026414783a9231d46de07091b6a2d70a3c8b551b78a5a341c29691b722b643b28dbc52d21da14b466181851a2a109c0468065016646dc67182372372109c059871d103e1e8c30e862107d2004c30f51b981661c6c40e8777055946de04b871b103a1c3c296808d0d8a0a3c8b58257189209748d54181830200528dac3a92366186c22351b3875201942958386a36302f416151af867603b420b51ad80ca33146818ce519f608dc01f83a300f546ae01c80a0a3531b9468551a58836019419b91a4a34f01948d2c3a907094676059919d0e35468e059871b103a1eac319863d088d463e03286c5226e096c66181ef231e32c28d0c0df01aa310a8b9d1730165467640e87ab088d450e11b861ea0fb10cc31d4185830a41f4881c08d0d8a0c546698097052e467c12d8d0703ca07bc658803d00ca1b14070841b01661c7431d881f086e1bd48818cfea0fb13bc18a907d22860a5c8ce919f812e1b1414b825b00661b1c21983fea33b1b1467e84370c7541f618a842909de023436386c520fa466e03286c5199e025c89b829701c2466a83ec09908660ffc198808d01c20ea483e519b84b60ea466081ef195e463e0598233007a45ce38f870700f504ee070813aa21f34542468c74989b465c685413b989a033406586c70d8a443c09d8c851fee42b48b9413b862a04ea88dc00700f104ee862813b221e466c0e7915b231e446a8cdd0c50276456c8ccc315231545ee372917a8e4b1c9405951978dca341a8cacd030dca33fa8c9cc75084e31ba8c8c3151999463e87d842719ad446e626813b22b6425c03280b30e3e203c39a911aa0931b1c3629048a28743ec2778cd2a21f450c887518da2de0c5482f518ba0be335a887d0c50276033406580c5017e1b1c3629173221e0ffa8a1cc4d0276456c84b841d00ca4314059871f101e1cd418a914319ad462664b819918a9461e1d48078a303019409a5143a286417a8b9c13b22b631348b4d14b220e32428afc5d507d94526189830f1011450e626813b22b631f403281cf2237453c634510f806608a2650cca1190542ce24090b181fa04d284cc7070f5d423e3728ce28def019437b508386be15f282fc6e519a5412e24690ea9957426468184231a151d8638d80b28277033406586c50c7604ea39cc6c70d8a109421490b08277038409d8c4d019602fc03286c50e7233146488d1520960234059871b103a1d4c3b08cd704b6095c0f281ef04ba32d41198c93807a08123b0cc4d062a324239cc0e1027631343728cc3191a1ce48764759a166341a39ccc4d191a023406680cb018a02fc03286c70d8a096c01981e503de0ffc6588d07046600f4213861f0166161c38d8cff103a1c0c8a14723819618ea30fd05f043d04ee09d8c4d039e3184633861f046e08cc6358c6522ae1c5238bc41b01651c5618a8c688c3f019409d81cf189a318463381c918c6037404680cd019602fc36386c521061d843e9872301660c54634825b00660ffc20d8c6e827719fc33981310c3e1c5417a8c930eb232ac847813a83a30c5464b413b8262074407e80cd019602fc03286c5062a04ec10e81e50c76096c8b3413b8ec21f4c39c852f0275074662681d119d6338c18f871721f932ae30f8715026219fc33982f519261d6403280df218a32ac847910f1a29423e649908f0eb1443e04690ed019a032c05f86c70d8a096c12b803304ba0ffc82a84271a0d32ae0328c93218a1d640468c4d019602fc37286c5209e45bc647c25d04ad1d6662680cd019602fc362904d22361d843ac87d3103a1c8c38587770dca324431b863d191e31fc06f82ac991f033436280cb0c6e3134032864f191e038420f83bd0166000403d4c93989a033411b82330476324c8268c7f18f2455c8b48c7c992708cc11b8c93046608dc0e4910f01960c546548cab063e14b487e4cab9992455c6555143872a) (q (ReplayFast.packedGroup 6 0x33128b7d08f19c91c5610291d1062a1c52881c23700fd1c5638a820507521b148df90a1811a0194059871f101e1d7438d881d0e0632dc11b807b000a087238ac6f7198e467c8de871519c508160c086f7040a456c850808d00ca02cc38f880f0f2e0c5436986d50cba1b1c3628cc719ae19145f786e50c46334c8d28431199d4336671848d18d5432603286c5234532a636386c517de188c5f54205862a1b5437b86c5019e030c0bf83a92142433412b825b03de0a3412e8377011a0194059871b0e3e207440787030f561e5c6549103087608146628d0b046e4322881c3a906ee10142238645235943361bb90cd19ad32a665c8ca919ca079c8e450a18872440a38ac3a9011a019485080b28def1bdc38a8419083a108420d91d12091314e0598c530e3942c62408065199a129c8588c688e2b1c548b786f722b604ec363853d21d945be8c786f722b605fc372916ea32b024c04c8412a31f1bdc14887152159457e19b915e8ed3123409a47158dee456c38a808d00ca02cc3b4918f0dca0c548a7ccd3086a33323b4c6f7011a01940598769062a456c66984310e3e203c3cb915b238e333a3b4c715011a019405983150dca1da238ac6f722b610dc8c8808d00ca02cc38a843919d610cc1d490a18a5e466a38ac08d00ca02cc37b829122b601c4032871f101e1cd411682e5229e1c52656d0a10165314615a8256989b1e5439ec81f0f451bde37b8419083a108420d91b720911bde39e813b0d8e1bdc29e4c45812e0a3c068438780ca0ea41c346f78e7a02340328435086202cc38f880f0f2e1bdc65f91c719811bde046806501661c7440f87a30e3620743878431086a033c06181810d8a1bdc1d491cb19fa0fac1f385d5000e311237bc08d00ca02cc38e881f0f461c6c40e8703087210d421881810dee33f462883e68def0c54046806501661c7c40787970ed247142c391570dee46941198cae8e7b313439e8c938d8e1b1420f841b0eb11cf639e8c4d236e465436286c71fee023403280b31926477c18a8caca3bf0e7403983310729324e64983150d8a1b1c7fb8cad8e3a207c3d18181011a32b43b44d0d80ca02cc38d881d0e0601ec002861e98cb0adc068473d883231340c0808d00ca1b1c3628c6501661c7440f87a3232a3fdc8c7873d195b1b941f38d068e7b3134032818118ca106404680b3231e465409d871d103e1cf465683bb073a03241988d0d23bb12041cb4d0d8832473c3728c731a1a12840ab91dea31f0c543b4518d99861b946624cad8d8a1b1c7fb871d103e1e8c6498cad0e3a207c3d18419030202341f39048995b106406780c303020234372918f1a0e457c6694c938e3620743818c9298cb106406780c3011a1b14219843719fa02cc38d871d103a207c38787a307ce001c18a8c45999a45ac12b8c4504ba0282628c065000e0c5403d8ccd0466455c6564c4d98a246dc20e808d02fe04ec03286c70d8a02cc63280f3189a02641ff802701a20a3c8c64c4d8e3e203c3cb871d103e1e8c1bb841d0302023462691a723ba0f9c86e51dd883a0604626871d103e1e8c04683e71a15313619b8c4c98cb46dc38f880f0f2e1c6c40e870318ca0ea420e8c93234e161c64accc30a923252632cd150a92328a1c3c37707060e1c198833723ae43746854c53903e1e8c1f34c518752107414e808d00ca478c059871b0e3a1c7c40e881f101e1c0c39e879723ca12046328c51029601e4003803b234e317c2c38c5298a303240c0817f0276019436b867f0ce647740a482ed029e01e40de803d18a1319604680cf018605fc362918d221e463c8ab825b091a31940f291c918cd479638f880f0f2e1c6c40e8703075210748ecc06523b1478e20e9103811a019405991e30752019438d881d0e0601e4001852f2205478e21983a9083a023403280b32337019438f880f0f2e466c1c151e1a2d6104a8efc0c90cfe19cc8ee814902ba0bb28eec0cf01860234362802f01ee03fc12d8187062a46228cdc08d066e0c548cd51db8126104a8ecc079000e0e0a8ebc6c70d8a475604c83fe840b0234032820519be330411b864521b143360328075198e32dc11b85872199329601c8337013e1c4c4078797194906060708180a3a701c414880d0a3871b1421091c32091060618a8180a3a31b148e151cf811a33fa8e5c4350872340a88dc645088d324e032911a8fe71fcc412818590661b9a0c0c1851926060289bc3e3083a43ea649c6c7027642020c0d13708420614046813b00ca1b1c059871f101e1e5c39a818122b6333c8e38ccd217210d46498c68a38f0cdc652c0650d8e0ea43a9ccb30705060689b8185238a06046528185011a0194059871f101e1cd43a990b3827601943638cbf217210d46338c93a16615023a9c09700ca02cc38f880f0e6a1c6c40e877702761b1c3628753019e15042408c93217246ec11b91c704b2097415351c78e3e203c3ae806503ca08728ddc065027231aa649c0970e3620743bb87030d8a337411b8c9304ba09640f786251959324e32282a88ea7025c09d86c70d8a095c12d825d03ca07bc8e5871b103a1d4c66e8cad046e324a652c08d00ca02cc38f880f0eba1c6c40e870306ee081466090dd19be08dc10f800500ed0816046806501661c7c407879702761b1c19b8c3d197208140678541090246ea102c0970e36) (ReplayFast.packedGroup 6 0x65408080f700ca07ac00a803b070e315a398c6c7012a04ec0ca8101198e315486f8cb68dfb108c37e47158de6060464391d1026e060463f818118f608dc211809101be019436280b30e36207431887770e291bce09d80650d8e030c20c843701c21bcc82b819501ee1cc467e8c6d191302448544731819e030c363813b0de6065401780c904521cc23afc0e100ca315401d91868e63033c36280c30d8e04ec09b86f3032a00bc12d810101ee415c070841900ca428c04780b30e362074381873119be330486f8c588e63106407080cf216d1bce0c0843901c210dc20c8065190e3234642809107520cdc059871f101e1e5c1c18545091a3224630815d190104de85e813b0dae1b1c36a86c50de604dc8ad829121de434404c83ff235e474a09bc6f3030204ec36386c5220e04dc04c8ff707fe32140188194826f441c85e86f30302452c09d80650d8e459c04a905720ee06548778197004600c407b8101051e45ec2a0848119f6343c2ea8cc119fa31bc62c81eb093200ec68281370e621cdc40e87fb0e4e1d7c089822308ce160c67a8395078a3422687d177199d33ee363813b0a82019462f8cd7198a340c01d84991986343c3988737103a1fec393875f02264164233823b19f60e541e28d16a2f70a3c87d86f922ef1b1c04a813b032a03dc82b81812296019404884270baa31a409987370ff61c8405980dd01aa325c8468c40a1f71b1c04a813b032a03dc82b806519ae3454661808f22ee1cdc3fd872121f602ca8b3c1810276321464891cd2321441e37986c7027614f485e86f3030204ec36386c5220e02641ff8031208a4662883d0bd06ee1bcc0c0914b027632ac8cd90ef051e462c047917b0d8e025409d819501ee415c63a910f21d643ee06e80d5189543be36b86c721dd43460c091688eb3023c87546f98dca1d62379c6f3217a038420c80cf018604ec03286c70d8a1be482b8195005e03dc12d90c907c63fdc87d8c6d011e42a2864c4190302452c03290a3011e02cc38f880f0e6a330c2ea813318dd330e0328cc2a147106406780c300ca432404880b3214643da37cc0e10832033c06181812296019436386c5190a32447fb9107190e455c8b58257012231e461c825d016600f486880a08de7033c06480c3217a04ec36386f3032a00bc11480a3819e1b1406186c702760654017825b01ee415c05184310df1324e2ea8c688df3038420c81812296019437c918d011e02cc38f880f0e6a324c0328587198704cc63a46f981c2106406780c300ca1bf46858cc121921be463740a3a0ae19cc1bb80cf0d8a030c363813b032a00bc12d80f720ee065c1d480e1083206048a580650cfa12dc66191672316023c059871b103a1c3c3d584470a92092405191ad0c36312e651908d189546b636391a38a5e2f22661c0651a2a334c6618c730df3023c0f586f8a2cf03840c0914b00ca459c8c6808f01661c6c38f881d101e1eac3cb91b50a5643ac63a518d99ae161c65b516781c201948b3808f23191bce0c0914b19221bcc8ad91a28de7060464883a901c210648a58c7b0b0e1bcc8d1d10708624642379c18100ca455c8b58c79187208cc379519b8302466664891918dca32328c6c0b30e3e203c3cb91b2a26f1b5c36a9194a20703dc84f50ef812a41dc0ca8023020243bc06850bd81c246dc21c84370866106406190bd011e0a4c03280b30e3e203c39a9103030204ec03286c7190a415c0ca8c6d01ee04ca881c1810276019436390b7190e341c82b819518de03dc3b450ef81da03cc0e150eda0fe1c0a85ed1b701c20a4c0618433086e42f48648419052642da85ec18102761b1c3628c85217a3332864c18102761b1c3628c87199e42f685e8194a16f02441d490c8a16b333c8ab8cae8dfb019404886fd234906060708180a167337c2128ce28eb31b1c3628758a16342dc67250a188324702847c4810a81324e8778cc48f47096412e90d88def0194059871f101e1d741c3c23720b1060636386c503021074210841b192641241c38ff7062a46f21c3c421083a106c8248cfd233e0c5489b42058d8e1b1485a4181840a023409d80650d8e440c0c0915b01661c7c4078735070e1b948768315216215021c3c3870302456c8b64181811a0194059871f101e1cd438d881d0eee423c10281810c8a1b9415682372166330a0c0c387011a0194059871b103a1c0c0c082050dee1b4c36a865d211e428403991032092331411b87a300f60e741dd83b31a1e33ec19c8393090212848e78c748f47023403280b30e3a207c3d18181000e0f9a881d10322b60e1c1029191086a4662881d08f030208141c386f70da61b5432e90a1086a033c06186c52206095c12e918d011a463e032823720a9440e1c39198a14332a4681508f8dee0e1c102808d00ca337467280b30e3e203c39a90a1211e04ec3638541094e12048dd50a18dee10d48474387840a0e1c8ad91d1086e46421c3c315040a0e1c88191c1199a4284039839d07660e5419c8ccaa207023403286c5019e10dc65f823701661c6c40e87770c661c5631e82ac870f1bdc66e843723824572102c715070e456c102813b062a1b1c66b86e50a7a334a1c3c6f70e2a08140c0808d00ca02cc36986d50cba0ea409d86c70e361c7c40e880f0e061e5c1c384810a8245bc8818ca98c8a32a2881c0652206)))) (q (q (ReplayFast.packedGroup 6 0xc5461147a387a610323b4c387019a46dc36b86d5062a47848c5475f870e03348db8cab218e023433f86730da6071c0e78731062a462c8ab815905da0cac87e84ef1962327c8b58c4901b6010c869473981e2009400e86e1879a021a189c313061e1b844044731814630cc396c6e5185d0e1e1c38717a2d61be636a86d708250e268b280a0870f0e2437c838922d219fc339838705ea1b1c6678c6919ae109c37b905f086a150424091cf0146308c078806d0dae1b5406d8c41009a10341e380868def335c60786c70d8a33348c68b0f163e1b8e189830f09e213ac37085d30b9a20221c4c67f0ce60e1c17a80a305260e246438c1b18fa01b407886e3086e1bda371cc61227e175c2e88c0b0d8e19cc33e91b9190a12dc646848d160213a6371830d062213a21c4c387062a0a4c33f867305ea028c36b86d51846333c03680f1071210dc8ed80d0871331a436386730cfa46e466684b719a612342778b00870f0e241c386f9862a45a21c3c38701461be40a98c1a8df30c541c446f7a26e03421c3c387236d1bce0728c9a87ff028c0728c1c8713028c611815307110e563208b208713333c1ca8cd7084e32dc0349097192e0ffc3798cd7084e32dc03486c70e3e203c3cb918b217215046668481066e46341c443ff992e333c66b8427196e01a41ff86f381ca02ca1ffccd7084e32dc03480a318461c7c40787970dca453c19b918d070a0e940ad8cd0872b028c6118153192e46e42a48cd2870f10e409d8315044331dc102c549191906062778cea8277460c669413782221fec39640a3826e0884051915b040a1b143638ff701320f8c0c0813b070e4124642819500620ffc21886f8870f1b143638099027601941c38395032a1cc4018810107fe1064218916f0de61bdc059808f0116334c620908d23091bde38d881d0f560ea488d46f380ca335c3b48c5e872b060409d80650d8e31fc63090971922037c21580b30e3e203c3cb839523ae0cc419d8c8307460e0c240848d0a8232321c3c18100ca415c63f90971922037c21580b30e362074381839523ae0cec650420588664742051c1370d8a1b1c1108ff707c606040518205190a32fc06f90570e71028e09b8221070e1b14363809902761bcc0ca803101460ffa379c38707c606040328c9118fe31ec7e0842b01be08dc1ca91d70676320c1d18d0d0df6002c10f43958862466a1c3c6c50d8e3fdc0c0813b00ca10cc8cf91d700620cec8228c8318fe321463d9097007e0e8c06f823700f61c0c40e871b083a02ca110c3950442456c86886c7012a04ec0ca80f7026e1cc482b838700ca1bcc6378ccf011e1bdc059841923851bde032909e8de70e54110915b21a21b1c04a813b032a040407b8031026e1cc482b838700ca024438b81812296456c38a80650e3e203c39a86f30baa43da379c71f101e1cd438d881d0e0601c40328c5f1a0600ec03c8135073a4772110c137072a0e1c379873120ae088467a820484430e5409b83870de6025482b87310d8e04ec0ca802f01ee1bdc3af841b2226097404886c7012a04ec0ca80f720ee065c398905700ca02cc38d871f103a203c38787030e6a330c3d1822122f2027461f807704fe4402110c09100ca02cc38f880f0eba1c6c40e877704ba06048a582370552186c11047a380ca04cc635475f8d8e025409d8195020203dc018802320ee065c82b917719f643ea379c1811922434463f8c8718f60244213823701be025c0c0914b00ca1b14059871f101e1d74656821d0c3607943d14387872a04dc1c3915b21a21cc486886c7012a04ec0ca810106ee32ac03286f30ebe333c62c8769811e00ec828475f80ca0244059871b103a1d34381818122961b1c04a813b032a040483b81970ebe32942ea81d718951bce86886c7012a04ec0ca80f720ae0ddc655818122960194379809101661c7c40787350e2a1da42ea910f02691da6032876919a51c566498c748de701946678c6f1a0e023c24690e8870f04dc1ca86f30d8e025409d819501ee00bc82b87310dee14f41ca81370de6025482b87310d8e04ec0ca802f01ee1bdc1bb8cab00ca30f4059871f101e1cd462a8395026e1bcc82b8c3d0d8e025409d819501ee1cc41bb8cab070e1c54889825d231d30f633e867306ee12dc0488d0b18de341c86e848d12851c5666f8c6b219a024487543878de6025482b87310d8e04ec0ca802f01ee1bdc1bb8cab00ca0e1c8c590fb19be023c0f590dd22851bde36280cf04b64322379c377195606046488c8718f602440c08c7f01be30f21cac6f323a21bcc363813b0a7a04dc37987150dee025482b813b0d8e0654011803119fa0e5465f4cfd826e1bcc38a86f7012a415c09d87310d8e065401180f7006233f411b8d0f072b1b141ca86309a1f41bc63643958ce61b4c36a867d072a0e6c25883c90cc133f609b8cdf19ba31ac859809121d612041cd4739997a31b237bc18102761b1c63f8c87190a31ec06f82370dee1504253906f18c11bde0c091c118fa024463f80df191a1ce437b44e989da13a440447158de64744379871520ae04dc39890ad052e0e1c66f8cf5998232f463747318276037406f90bb23410e1e19b842301221b1c04a813b032a03dc82b806501661c6c38e871f103a207c40787030dea1cd43ae8731070e315663390e702690e1e36380950276) (ReplayFast.packedGroup 6 0x312c822418182fe064404a80a30d8a3084615818118661754611828f04b600bc82281cd0e590606048806901461b1414983ff083602cc38f880f0eba060411181e503d6096c61141818526028c36286330c76193c21b8c310b0a30a209dc13b0302456c8b482990146306c102822118ed0816362863b08720812398c1ed0e2f0a64114c07104511bde148822c82770c5409d46e385de08b209dc1810276028c8ad8c2302d6332209dc18122b604ec61f41d183da086209dc181027607448ad86d3065a0c5436986d50cba1b1c3628cc719ae303c3228b6d0dc62d6a0e8c181053204ec369832d0dee456c03886d70daa1b148e880bd08721da402686330cc21e8c043413b827606048ad8c3e827706040e8813a89e30394651413b8302456c84b813b09e21bdc18a915b052201c436986d519ae109c3988ccd0e2e195c39c82288e2f03c4148915b0da60b0c38b832b0ea21fec39080b302b2019c634473181e21b1c035833701661c7c40787970ea6456c038839d073e021c0298cca8e2f456c64b80f105220b0c89a918903ad1bde8ad880889e3060414886c5027610e431d44eb81ca036c61d413b827606020e8d15b01ca07421c3c43723a104ee8ad813a844305ac64041818442060464080a302d6306a110c181190e0e1c63f86d3065a31dc11084eb19221bdc63f44eb98f6106c04884eb01c601a4362909b04ba13c463e85d3812e3efa278c249227d13ae21c86c5222d08860c08220862701b402880868303028c189871703020e1c36986d50626197433f86730e6213ac27885d305da191457145d3811a0e1c0c0831309d6109c3bb85d289e313c466d45d38626174c18a8cc889d713ac67947318da6023419484eb084e1cc43bbc4f102d6025c05186c51842039c03480b30c8a427438d825d103a09643bb81ef21e60ab2398c6d30652174e0b5880889e3028c0b58c2489d7028c832431383020e1c046867f0ce61b4c362832d0e6202fc06583131982337c6858c9b00d2038c8d48d07039e0bd488c83150c4e18746678c8f21350c4e39880cb017e1b4c1c3832d030219fc33986c51816073c17a85d304ae312413f84eb181a0c4c65144eb84ba19fc33982f521fa023427580e322320f942788c3918ce019c6084c39a23201a4608c61d213513c66628cb500d208c482a44eb8cfe19cc17a8c1119ca0c4e87e84eb09e20c4c88c45d38cfe19cc17a86d3065a45740e890fd09d613c4071911907ca1c548b685d50ba6173460791cf0d324522605c6d3070e0cb40518c4318723092398c3870302023436387311982337c6858c3f2352318468347318da60e1c19681810e62302c6218c5518a10c4e2e985cd0625315662a8cc50def1b4c36a865d0ded315604686c718aa318629e8069012e1b14067825704ba427262ac08d0d8e14f403480970d8a033c12b825d04fe413c1188cb498a31b1c62480cf0a79310e1c381810da60cb436a865d1886328c64f84ef1951310e36986d50cba1bdc2a48d1498171b4c196808d01461b1c6128cb9193242c46728c0b19c6310c02680e90a7a01a40518c2500da10d466e8395066e161c38f880f0f2e021c1ce8384988701a404686c71886035c059871f101e1e5c62480cf0a8212048e78c6b21724302624c0970daa1b148428256981719fc3398c0a8e631b4c1c3832d03021b548ae865d062a335c37bc645214906060518c510dee060438bcc4918551bde36286f7052e312a0c0c6d5070e1b1437b8097052e095c12d81ef051a31440758025011a42840688439086e431c3988c5502d6060438b4c55852e1b1404b825b03de095c12e80a31842039c879911521b1314637b82970d8a025c12d81ef04ae09741c3808d18a2330466f8caf193601a411880e321424152628c3870d8a1bdc14b8c4b0daa1b1404b829704ae096c0f7828d03ca009412e808d01464284628843901a203a462a8c2498a302346288c5501d2034421b90c7192a02341ca871f101e1d74369832d0cfe19cc63082f521fa13bc65882310439318604683950e3620743bb86c50c6618f463084ef02b21c5a630cc9f1962038c11882ac98ab028c61090e121e601a482a4c519932152467146f78d8a1bdc0658c4b819a18ea37bc6f7187d31260b58ce6987f0c546674731814630943988ce2987b1c840594c398cfe19cc6718c0b89de1c5c87e815905e91da636b81bf062a1b1c6208c9719a6066c27789d28def0e1c40486c70dee44143b44b01883643923b4c31519a61cc6277816b0e2f19fc33986d305da0ca487e46f78d8e441409d4395883602cc07380e519310e1e3628387017e032c1ca8c8718f6024403490c522d232448ab916b04ae109c63c8c3904ba010c1c480d70dca41321cac6f7070e032c05f80a30cfe19cc3628c3d0e2e30ac6608d0b0e620bd418a8ccf04b61ce4684858318160e5238bc717070e1da4398831516011cc61c381cf038e30f437b80b9019602fc36986d50d8a1cc409d825b02b21ce41958657058504ee18a813a987b43141c34c0b8d8a333c85a8257046a0ad450e4b0183921b1c64b8c690836039465991ce8ebf08d430f46f78ce60e1c06691b7019602fc33f86c50dee342c86e875f05ea2c7c18a861d199e2b7c6288b208ebf073c8cb46f7870e03348db86730cfe1d7c17a86f922d60c5437b48098146)) (q (ReplayFast.packedGroup 6 0xe0a111c0690445087e034821e826b019c09a413980ce04e21f3c09107cd0fae04883ea813f022c04f446d8d1a11b2235c68d08d50fb604883ec8d531a2435446ad8d121ab2234c68d08d1159634585648acf1a2c2b347db902e1fb23e0c8170f811e8640b87e08ed320943b44771904a1dc23a1c8250e851cae407872a8ec320743b046f1903a1bc23c3c81d0f411e0e3c387828eeb1e1c3ba474b8f0e1d2a3ecc7db0fb11f3e3ed87ce8f871f6c3e147bb8fb61eea3a4c7db0e911f8e40387f68fa7201c3f7479f900e1e7a3e2c8070fc51ec641887f08f5320c43f447858f0a1ffa3d1c7850f611e463c287908f2f1f4c3fe47578fa61d5a3c5c7fb0f891d463fd8750802b207c00a4777903e1e2a3aac81f0ea91b4641686d08ee720ac368476990461b423afc8210da11d7641486d08deb209c3684671901a19c200ac6f500291bc637880148dc7037403286e28ea703f4099c0670265089e03882268e9f025c80347398dd2403a2f7c6c50bdd08be038822e845701c4115422d80e208b212dc09704b5094e04b825284ab025c12a4257812e095a39bc0971f79096604b82588a0f1b1c28345f38d8a17ca284c6c70a11142e363850a8a0b1b1c282414980de0522057c093015d17c636285f08beb1b142fa45ed8d8a17b2043c06d010d063e04a818e831b02540c64193812a064a286c6c70a190e5e0398396873301cc1cc439380e60e4a39ac3e301651cb61a08fe08e4301447e7471f80e23ea2051c0a3185d1c760518c2c8e37028c6154715814630a2388c0a3183d1be60518c148def1d3c0eb46f38c261b7a371d15500ed1b562ae803489e3201c3b944eb81be437a274c617050d0ffe26b83e58d3a1aea0dbc25d036d0e6e30b840c872b01cc1cd43878a7a14fc22d850a8443182c14441958db60ca20c8c52f155906060a682da82771e143d440b382760ffc059820502761bcc03680b320ae1b5c36a81810172021c37c91090e5a05da0c0c13b0de601b40599057012a1b5c36386d520ee065408081c302ee03a439c40b3830204ec05180b302d630ac04881c520ee06ac0cb908d20ae028c6128c1921ea305460b80670082064404e8711103e1c745804191814609741319113184502ce0c0813b014602cc6158cdf1936059407181711a0a06440e685471a0d0646682905718de316407c8067193641dc0cb81d70e9e203c39a8135090212148a38d06816706040c8915b0da60cb409d80b302ca05c41108067072a07342758387189e327464f80f9090a13a21c3c3e501c60e1a275c42522f90e1e0338091012a1b1c1c38193032e41e21f2cce10a8e338a1c3c06701ee0e1c0994395827606041108067012a1b1c0ca80f708360e541f284e9870e04d21f2cc9d090212148a38c9e872b04ec83b81970442019c048839501c641e21cac0670302315c27583878e6e1fec3908394844302440c086d3065a04ec82b82210dc6108c8c9838718d908868ad86c500d6240c63683870e2902ce0489057014630948708c19183a019c1108c1701f202cc0e68c2f084a42a2059c0a320ae306403380910d8e41dc0cb81d70e9e1d4440787fb0e6a1c8409a80b3090210642128541185d08860518c23184a302436386d52212040460a8289208a098c88e8a8f039a17442eb84e9185d064605181911856326c0b8854b1a09064609d818120ae19fc33982f50da60cb487e817f03220f94278816502e2415c11080910dc60e5437b81cd213e03e462d854518b91bde82b8221012a1b1c8818194872b02441ca46e3a0ae318c63580e301661c6c40e874d03ae31c42a3819718e6073483b44f1a1fa05fc0c883e50122415c11080a3184230948708c190166287438f90f3101e1cd487f84eb81f204ca0c0c181052201c409d90570cfe19cc371818100e20be437b4181827606041ffc1c5211a1be2102c0a3184d060609d90570cfe19cc17a81810de603c4036817f0322025436b86c70d8a021c1ce820522d60a3c12d802f0326070c89a8165058618f41ff8ce6840b04ec82b867f0ce60bd40c0820502fe064436984f106561d4c33d867f03fe1d7436986d50cae13aa3aec06d01e21bcc0439057012a19ec33e86e107aa0f4c0bb834b020200d2379c04f0de513ae078806d20ae1b54162828b221201340bb808709c613aa3a9c18101e21b5c36986d500a21d7404a86c705861d4c06591108de7025436b86c7227513c60c081650cfe1da416f44eb844201343bb84eb1982333c3798d0b195e34240f5808f0842160c3af44eb8442024438a841b0f2e175462f84f101f213aa3cbccb7192e335c6538cd501ca160c11a8cac8eef03c403680870cf61b541e9857d0b811da636981810dae059407886d500a20c0c3a9875d8cae3f3420647538dae0b0c16280cb0502070c83b44eb8442024438a841b2151081636b86d523c208121ffc09109d50816149813b20ae19fc33982f5030203c403686d70da61b5410283ff06560aec1459109009a05dc39cc0870e5b0f4420643ff830219fc0b282de840b04ec82b867f0ce60bd40c080f105260814047817f03221b4c0288fcf073a0ffc19582c3228218f467384eb89d643f411083e523390ffe14986d70daa0c0c8a084128443019c0348c66840b415c6678cb7192e31a4048806908360394059871f101e1cd409986c501ee) (q (ReplayFast.packedGroup 6 0x41646238576a0b322144bd85b920b141c6442897b0cf641ae82b86de988f245c7ca892d098e4124442897b011634142028c4720c93416442897b01223414832c6df20bf1ba482cc44112ed415e37588fea0ab1a0c2be50518f761dca827c5f70c2e32b445387e306321d72826ccad0dbd41163e687e3209222144bd904d069a0d3c4b08cfb208a1f343f18091011e17746678972a09b144c3e587b7110a25ec7fe89430d3a0c1c35f5049811a02448248c9d2099405e34e9016a0934124826c51f12a941263e587b7098e143c36d86dd110a25ec2268469069a0d3c2208961208b25dc2dc85770cea1aea7cac52319422554048808b08fe11e422989430a66130429b8f95080a388a807c52d197314442a64ca18a3a115423c48859942204c8968cb9110a2582650ccb912c24184650897319c717ec64f4ccf8d8a1b7a650d061199e328467186c50dbe1bb447f4ce38f9202340488ce2999f1f240468091199e338e287851f19c5333e4bb87c9199e403c4968fff08fa0d8c2208916a01f32e44b085a50bfe1f2404680910a2e132464e89551fea401e3da87df0aca19ac2344fff811a0244224845508a625544a184fb8a6613ea7fac34d200517762fc85dc9fc3115423e4cfb8122023c2fb860d0c0e33ec4bb4d0b84260b7a66fc5bb0aed32e67f0834d012232e440987c9011a333c66f892d193a2554309851f1a160c644538d031fe302b420b4d0b9fc20d340488cb910261f240468ccf19be24b464e89550a2e1a243b48ff1114e17f46854ff1999e23fc1098fe386060b827f0c0911972204c3e4808d199e337c4968c9d12aa145c30984c9102220bc83087b50efe023c23484490cd619bc7a089730bbe1b3418b4f418a3e1a442ab83f90a0a3d042f64cdf811a02447f18cdf19c2255428e8fe09fc7143c288895508aa3f861b6847c997332e448b8691099a1aaa7e6c1451f831a8425b4fbf8d420bba65cc6911972333c34886ab0992130c496894306d2114c23d4fbd8a5e130c2a64fa98b6644b27a0c6190a521b9a70bc75d0fc6177a68bc45308f1345616482dc9a17400c4b948858b5a2212667cccf1a16145c4964d0b825e342c4284d0f86da15f2685c519199d342664f89729a0f1a840a282ee9a070c6c4284cfd863a048c4284cfb92e6177630e85dc99eb155c2f64cf38a3e0fe42824ceb86d23ffa673c55b0069333e667812b12593396092885099c72554670c52d09ed337e04680910892115427c8954999f043c2648cd7199e255266ec81b0d55335e0468091193a113466ac7cb19a71edc2354ccf821e13243488ccf011a0244047877f0f6a4184235846d0cd619bc1a683170d9a400c2ef897299a31a443554ccf90261aaa666c6ed0dbd332e3ea87d70f6a332640a846b0cd21aaa333c6670ac9331e2ad8559006933163d8875e99871324234834d082d330622a8504997f024404785f90bb931961588c64993b144c64e4cb989721aaa65bc12f05bd32862fb8ca0996b05a40de4cb391aa1a9a658c523125932be0f78254995b1824309897312c2327e048808f193d32ae13a8203110932a640a87f4994f328c3e54ca583a60caa651c8150d553286048808f0c1a18144b08973193f154c2ef4c9d889a13e264dc0690f36432c83390cf0016087a64cc09301d6034264bc51f0a15325619c83c3072519c62c587d30ce1324e19b83ad191f0e14876807a991b00fc06f8241076e01ea641c03f07460e14640d0ed00f131fe63f8f45076a3cfa63fc3a307563d0263cce210b0e385a29ac53508b6141263bc1cb0206063263ac617082931ce32085810c5531c6084818c98df3f640f14c6d820207140d5818c98d7086416582da98330ce42538c1898d3036c02280a0983f181c60f4c67831a41d4085850498c701441ea80868dab157c36a4c61812607021a1c34506861a1a62fd06b043d317619286de86430c8436f4c5b889a13ca62cc1e70c4a41ac10e4c5785920b6262ac2bf18a31bb41954c4f886a0e52625c3c51fdd312620f8760988700e41d98c2a987f183c61dc6550dbd194630786510dbd30e630485f29867067404f4c318aae15da608cc110e6530be14982ba985b0a4c32782be9857305403c4c298c1e1b7a613c5230dbd134626884532081309619983828c5b18b40684c2381fe0522610c80906e9307e2ab85f2983b1cac3894c1b8c0a17ca60cc4350725305e389809e982b1c14608d0db013d303e31e85c2981b148c23c4c0b85a61a1a604c13520e2088a580c135212a1c9a481c48d026920c623381128e7f04d439f8186905b1c1c03d482b886e20a619c8fee900f037c1dd8806904f0ccc1c24825886e0342411c5ff0ed1208630486de8ad73f942b5481f86ca184c8048576903b15d41ba48178e0e01fa407c33906e920363b5824c90130cfc19e8686900f191421084468fff1ba436142f3879a0c4a175c2eb0cf20bca1c4c08b0711187e034861e8df701ac37d47fd86823f8a29dc1270a751fee048915e8fef109485f47f18116454a3f7c58f1fe91b8603986e08fdb10748d347e9811646aa3f0c3bb1fe101ee032807a80ef019403b407d80ca01f203cc06500f101fe032807e8ad31a2c2b4456b8d1615aa10ec0690439028604580a0849b023c1264187811a061a1c2c06b07090276045809c87d302441f4438380d6) (ReplayFast.packedGroup 6 0x390c2ff85fb1305390e4b385f912d9212e85e8845109605440ae8e4302ae43ba425c84b1c8702fc014814921ba23226fdc093012e0c546fd819d1c85212e05f80290292438468b90bd01260254872815510964314705484b9096132479150e5817e00a40a490e11a2e42f442290c50306024c04a90e51c6543be0c190e98126025473e8ddb033e38c2873c721065d4396740819f1bc1433604c80970bfa180c86688d6a1c300a405f810f0292437485e812b108a230c464851903061134264846b0f661f1c86fc52d09e9437604c809521a7116c28550d1807201e48a887e8a19b307c46650c983be0caa862c4c911853c8e04b80951d460c5479150bd81260254862814b2179431604980952183048c0dd50bf8e0211aa85ec527038142ee34e86bea1730b1c16d50b7818202d415f50b58dfe1d72669ccd30de942ce828846899671a246594e498d3a136c37586be9bd706746f54e0b9c923a8c0ce8e0aa1630a540fa8228a15b41b409950ab85224282852c6d3214707ec0fe8686a14307b41144c4b8672312a84fd1d50a3e19f284ec2411e1d426609382e0a12f03cc846c1c901a142161d98f56a0f310dc1cc5077851e09e4838c1ef04a541ae2d585a5172541a62ff8954971b16642cf8593171941967dc86a8a0bf192c37f8818990332041c15059a25213d282bc039013d413e27783e6a09b1e143b6502ba132111a7ffd151013938be3ec87729c5b038420d90ea906301244184e2b8c1217ba70fc0f901fa36ea684c1092085340e00a870499f7017c01a41e983d2097c1264cf7885616041c2401d819e02f4114801d010d339632282ac995b1264655c4350731327e7168e2f093238aa162d0ab02710af616280bb0579271e29380ad03850c2e33c830b2049270621c84b492f71b3c496852f0f6625de41786e692c314bc652896086171a7c33c8851061625ce18d89ba92c31b3c25d902a86170c6c18549558aa2159a496c44b097611aa185c6eb060e0c2c19548858b161b263d487dc861719e44288307110a076c0f0816318de163c33c812b10a21a7c4df8679060e0b64428869f0d3a1a3c4e0844b063208044d38213138a0c2c36686c911ff154483448858d3e19e418d89c710a30c1c89047f98dd61b7a3c0c69f0b721bce37486bc8cfb116c2834665820206321ffc3ff10a20c6c332867d0ff119964aa86650cfb19f464f87c30f7622144bd84e109c6136c3c0892c8cfb1d243794665993e1994496868d0cfa25543b9467d8cca24b4656888512f6024404788ff0cfa32ac67286e912ee17742ff897319ee2582672c88512f633943614cab910a25ec2de85bf12c217fc4bb46f3993e0ffc428888512f6023404581a9021e1bcc48bc679204923fe3668c9f07fe2144442897b011a022c48b81a711fe311e0e989438dd6341248bcc9f110a25ec3a287b70f82138c26d8781922e250c297844b1c3e3ff2332c88512f61384332852319f6311c4b04665993e25543b987810cc9327e1ff851910a119964aa808d011e199418b495587fe340a3e6c6730dbd0ffe684867d19562554442897b011a0244047851119c21f2c3e687b70fc63ffc496844d195a327c4b085bd07fe1ba44bb85dd12e633de2ab83650aed0ffe442897b0cfa16f41ff86bb128619d425d8577069a11a264fccab12aa1444048808d19c21f343f18cad0a4e327a656c5f71959327e442897b193e17fc2fd8cf6993f02440468cab12aa144467087cd0fc622144bd8c9f12e61b148354fff9a1214940978ffe99f719f4442897b19f60da42de904988ee1a042bb4c478bfe17ec4bb89730d8a311a7ffc67d1f2b0d8c23f4e1f897222144bd8699091e0e7c27189169a1332ac4aa84b9110a25ec04680910a2214b467087cb0f6e1f0427084e309b624b448b8943089a3ff434c8cfd873e123a66bc455208132ae0918caa9963115423b44d389a63282655c88512f632ac28b892d09c23282655c5210d8e22144bd906b0c262584345904e988f22144bd88a78dd230a2379c88512f6406447f467d910a25ec48b905f122e19f48248cb08cfb335c442897b0de6229c623892d08ee19dc33e86bb0dbe185430885c2988f1bcc45389171c3e25543638fd28de733f466b8c47125a11dc655867d0de62582623ccfd188e043c48b868d1c3e3e5428b89551a121d74363834f0fc61b7c67d896099fb33f46234d05860a0caa655c4771ffe1f342788caa99cb2214183897a99af335c496836d12c2311c23a8ce5114e185c1a6888512f6341436f86c50ce625cc35d85fb0aa6327c2c790458aca1fd63d087f49a0b245c442905f12f5335e67288a70c2e0d34623810f122e22144bd8091011e412428b84c719ae11b468289550f720fe436387e312e61b7c37485dd12ed387e0468091208a3272672c917188e33944968f9519fa387a7cad049110a25ec2fb85fd0c0233da7bec6e90dbd387e48b834d188e043c684c68d0a2e131c828846c99cb22144bd847506da33944b090570c0632ac3b78e1f0f621b146844cab8c06022c0478caa9c3f1dbc3d8904c9c2b18343304ce5863a339267bc97712e6333e3748cce988f245c7ca892d098e4124442897b0122022c82c8961069e311c67b8f7d1c2a101c8324c47922e3e5449684c70122022c62384030816387a82cc9171f2a24b4824861320e2))))) (q (q (q (ReplayFast.packedGroup 6 0x407c46284bb1181352e037806d060e05ec0bc81231fa934f634f82fb2285236622088d899070ccc6414d3980e601c403683a5077635da3bcc7790551220e039806f00da350c69c8d4b1a7a161c11888829f3f1ddc1a94f1f81920314039806f0a7e14f434e845b09653c7629f8d909e2f3e7c78e8f170b023c7a7cfcf9f1f22160c7c94f9f8b0a161c7cf51559d3619e4375832b02c640928a9c07100de0baa8a7c2790575452e6b782311b053b9611b82331dc9452630a8213228f415416c514380e201bc16482f0a27f01cc0368d8b04663baa89dc07300da362c11b8f34a26f1c243cc83a923b144d637d821ea26714840e1511d86660e841c1482d905a1eba88cc41b07ce0d4c88bc78d0f4944567f38feea1bb10dc7f750c3852a07d413e874f0c0a0afa3d3c0bd017618ea3b6c3e90c561e5c3d3476780ce449a3b1c3490d0d197e05b80b50676017401a465b8cb61b6432f45358a3e0fc429a473f81fa066439f42a381d2021a14fc0910baa07ac14f861f043e430c3b182a30f0a18aa14fc29f049a1db43b3878522c60a94315429f85420a7c86e862aa22301c4114802b01a1443e40987df0ac944263508686a20f154c2b2510585f240d23f9c7f30bb1440e1fc8414a1d31a8425650458bfe18742a990450bb14396166812105bd4326288852d09e542f630d85550bb13a1630b80ad0511247e1ad836b0069235e2298877217a234486488cd11ae024c04b8e8520d1235e2298877123e42f486488cd0bfe234446b86eb0fbe200418190cd86520a7432550c9a1ea114a862c4e30b8542f64c188dc923f114c4c1891f21ea17024bacefb1e121754788491f88a6260c46e88e3217a21dc22989830606030c0608099012e247c7938f690d52204c3ef90c50c6a25d42ea8f74a18b02640498097183e182c2f989630516153c2ff82010acd247e43b80c108a6260c18180c30132025c8628635183e247c2ff88cca18b235c7ba491f91ae02640498097183e182c466828905160a74100864b20d2200e3d0880291af026404b86190c36235c30585f090ef114c4c183030b1e21dc74d891f1c1641464be859d1129247e44789790b42263243bc58f08a6260c1818877111e25e42d085a3131a414448f487790ee382e2d98599110d21de06083030186431444a88870d3a17d443b863b0c42382a862c58f060616d42ce897d123241462718fd89d371bac35e4e858402392630b828a98bf317c03d4e0b818602fc240852f0a7e3dca645c61306e917d606180c10132025c33a85f4919315e4463c68305b1230e18186eb21912266015822e8a1b030c05f8099012a19dc29f850c88a7114c1818099012a238c44c8319219a322c464884b11861a3428b87730f76406c4638e0b125a14a4087850d0d0a0b6a705d0cd0632145c34687730f76024c04a84bb089638bc0e9846b021e06ec422819921d1322e0498095191621148728e0a9c5f38bc2a64e0b991621142888899219a0c64049809511861a3472488c70a4e070408790511259322e0c18e490a22139c44c90cd0632030c05f80950a72231c8a6852b0f9e322c3b94dfb8f7611a245fc60d0dbd114e44c8453117d33262938412917f0c643448093012a433442290fb218a230c28b87730f76077c0df81bb0a42043c6fd445391320c643448303226e173404b80950a32332486688c30ebe212c3e388c9030645344638453117e13547058e930492235a705c4530126025c04a84d51bc23a4c13182671d363a1429190410c123174390817a917f12e42669041117d17d62f985f50c0a18e2664c89906320c0c88184c90a321a240498095219a23343b48cc91026043c35586ad1c161a542d588c709b222fa881c4c90a32219c8818099012e307c46b82491e4e1684468510386321a242c790cd22031da440986ac9c6f13642584e319c6e38c40cd8dc6a1eb024c04b861521e9260e0498097056a260a87fc6dd051143ee049809521cb149409781c0a1bb1e5c89350bd8d262342651cca30de93a4606180bf0132025486e853f0a11235634488d49d07154c2b348d591aa16cc3544cc98a2e1a2426487730dea1eec6644e35889a11aa6fdc46b089a2322425c099012a147422a850a8b9b22ec2e68029017e05246fd884b09b6238a6fdc6eb11c5212e05f80290292173442549838c220a22425d01711c51e0e3ae87c50ac917362e690bd1096211418d850f117643844c18783017e00a40a48099012a060c6fd47838d12026404b889910ce43343ae86d10f8a1e0c18b824911ae307c46688d10b26080c4aa45cf8fc6176a2e6c84b0b9a439445d45cd90961b7404b90bd108a0c6c28786890186030404c80950c7217c487d851f1192235c71a85cd1d22173c3b987cf0dca13da2e6c5cd0baa1dcc36887cf0f060c5c33786e509e938d604a8e831c6a053c7544e83812a024c6f2819f1d06055475450fb817e00a40a490bd1096211404c8095030643ec8708dfb919243fc6fd845b093a143287fc51d218943f614490f7818243da87dc84b01821b7404b8093051243de05a82c29927108c64950f584260a2a879c5550bfa0924662ccc50bb543be31c85f0a1cb1b740498097056a0a2285cc18304923a3a4c1c303217122c634182de915b22c44c18601115922c62fc85fd1161438636d91329e4716b42d2888e9c87) (ReplayFast.packedGroup 6 0x11c461d443d853e01cc037843d181639ca21ec43d053e25fc06480c500e6233c29f8e4e92d315d41408218919f10f41ce86b908860a7c467896909ca11940b783b3018a01cc011803b01f2302c7698f7908de11c460e8e1b18a6065c0cc8eab080a14140c74c538076044c37bc72b0ded30760cf8c1c981710f48b54989931239fc0ce8de89313067c0cc8ddc92d30eec06480c512d125fe21e80c9018a233c1dd816912d314fc78f49598bee183c4bf898912d2154c88786ac887b120446783b307760a7c21e8443073a01cc038806f004e005c012895918a6302c1ba8d2d1cde3c4c07c91810e663fac86d87090c4a13ac7798f3f193e0862629c0c900de01b426a8f1f02ea32847f44c0b8146314c24083b3077a0eec039807100de3ddc7bc8d2d1cde3dec789849b092a03e48c08feb0e121894779856f1815327e12e82810fd2384a629c481077a0eec051807300e201bc629915d1e3239d47c78e510936125407c91811fd61c243128ef90ae2302a629c48100e601c403785751a6605bc6298e611d72390401d80f923021ccc394806f00e601c473080f9018a008c0888197033206347444c538aea1584039806f18a6327c72e803b03ce08cc3128d358e0a1d541044c53890201cc0318c5304ba32243128e3d01f2460439990db0fd237bc20282c501223bd2629c0c7016e01cc62987030c4a38f42758ee705760bf489d4d3380e601c40378e711e2a393477b80f9215a1892693d0950265349634886e69a370fe42f64959919e0ecc1de83bb053e110c1ce86b9090201cc013801702d23e3c7bb8d1b12b20dd268dc06f00e639c40388f150aea3bdc3128c898e06314e84a813892b30db42e248cf853e1ae4039806d119e12e426684c70a9613044a689331ace148c0b08d16919f0a7c03680731b46233c21e8443019203146d081691a5e2564240853e92b301b4039806f1a8624c607c90ea919f01b403980c9018a02440468d9f1aaa220e280853c8e7f185c7f8429f8d720a7c39f839d0b8d1cfe35c8441053e26241d383a50d5a204c3da83a900da45746c9873f00da0e9c1d483a51a9636c239fc06d074e0e941d48db1073e10f4220839d0d72139449884810a2e11a439f844d12b10a7e1d483a7087a0324062806d053e45746c9916b090214f439fc3a7075201b41d28db102d234d46a4915d0e7e05bc6b6473f89ce03e439f81351ab61ccc280873d1ae236aa14fc39f07520e9421e844308820e7435c80c9018a01bc03680631a361b6c3268655053e220c29f8daf1b22366c6a384e508de05a42828d3301f242a4036808b080a3492441c443087a0e941d48d1b0dda193432a8441073e1b6c14f8883119e139c038806d00c635ec2808c531af1233e22d88cf0a023222467c07300de01b46da84b70b0e1a844674c8989ce32242c388fc991301b40318dad18a7024419b8c5291070e742208443087a0e941d4839f1a361b6c376864d0caa0a7c05186b9019203140368c890a7e0e1c69388831b1213546a04d27818a032429f848100de01b46a291cf1aad220e24084d500e201bc0368027002e0dd4202857511fa220c69d91cf1a9d220e03688830b0e349c6ae808b19fd32266d78d9b0a0e19f423784e4853f032406380c500e201b40318027004a14f46d78d911af6366c6da8d870b0e32246ac808d0e4a1e1431585cb23aa36a414f825b1afd322603680c9018a14f40378d4700c6008c0c7816902de070c699840501f232246d44d1b873e0ea41d2843d0d720324062806d1a3636646c48d9b1a8214f422a851d02d211f26a0c06d073e01bc1d48d41074a36641ce84e502de05a42408d651a5a03e409a87330e7a3534273873f1aa614046cb8d71866e0f9a6a6c0c9018a14f268dc3a908860e746a691570d7213942408027002e0dd42ba860f014601bc03691531b2235c46a3816f02d234cc02380f9026a1ccc86d86df018a01b401185270a3e10240c78d251a36027a8a9c60f014603240629152a2af183c1d280a30192031478f9153a03a14f26a6c60f074a028c6a68f1f01460324062853d2297147436f513b80c620f416240a38192031403686c70a7a028a6a6c60f2295346e68d8d1d033a353268dc19f0332346a6a5c4d522d5307604f8c1d022534f6036808b0122347c2028d8c8d73352c69e91770d72454c270913aa29711c436f513b873a031c05b807300e201b401380172296362c783916906ea16e48ab82c32275452e1ce80c7016e01c40368027002e0ea41cf8d751b120dd42dc91570aea0b0c8a5517ba2d2362a681cd0300f145e6039806d1b160e9c6c94c8f802600146474d4980e601bc0368d49074e350a6b6c07300da35b41d38d6692ff183c304897ea2ef454c8ae8d4b0192031426d853ea2a7352c183915322ed34f61828d3ca2ef138c45e516f8c1a15da8b6c03f00f20d543bb87049e3b0ad41974d3d9a963c7426d84e300e645ac7af83a91a7a22f28b5c0c9018a14fa78ecd4b0192031403684db1e3934b60398d2d07520ecc7254d2d80e601b4697839f1a5945a61d483b31ea5459e2ff8e2ea2bf1a7c17f8e9aa2bb01cc0368db31f220ef46d14db387520e9c6d94f1f80e601b46d783a91f19352e78f8d4aa2af16f42dc886d088222328a1c44b08d1352e6a583071ed5352e6a583050dd61afc33c90bb1a7a)) (q (ReplayFast.packedGroup 6 0x11c2328063083a05bc07c806d1a9a35a404880a30886412a031c71d004e03248eb84010806018c2328047002a05bc6958d4d1ad9018e38e8405008e119400a816f00da018c0458d4d1a39018e38e8405008e119400a816f013a05840368d4d1ac2347420e8d6d01ce010403680f9073a018c1bd83890e5209ac6bc8d5e8e4f14040c7432d8dda0cb21bdc73322c60dec09a471d88ca0054023816f1a9a34a2275c08b012237d214fc4e707cd011e04e83a9008d0a160cf81991bc1011e04e83a5008d05d640a912c808f0584087806f00da05d40368161021e005407c809d1a9210741cf8d9900da031405b829f03c613ac38e8063008e42a40738d85050a34aa275c08b011a348c0d68d56853f01b4031831f1b0a039c85482fd1079011e1ce807100de1b74645860f08f2236433b868505e9005604e816100de01b400b802508ca34fc07c839f083a45e46c480a3091a1c9c6c180150082011c68f89691add00563aa806d08ca0e740b0806f1a7e03e469d809d083a0e7c6c480a3091a13ac399917900e235d40318c1d053e35bc0f38015066e36342028d1f01b643aa60ec06f00e2135417588c48eab1194036809d073e34f46c4472780da01bc69f80e71a7a43aa275c46500da05840378cbd1a7d11961d4809c88133dcc7b385d51e4908260378178813b0274393816100de01cc73380f901c208247af841f00de01cc733807100c60bac41e90a8841314a4051409d813a1c9c03984091ace351c6b3839d18fe0584393803b00e6009c00b80df1a8203e46ac8d5d18a608dc27587050e161ca43aa877b1af230740f3846506ea15841044465816e005c232836d0226065c057825d181e0aa26aec073181535666a080f900e601c46ae8d59077e35ac78c4d5d9a8203e406f803b073a01cc62984eb0e061c1484a90db0e5235e46ae83bb1c31357669a8d5c9af30a7c23281149acf05bc04e4d5d80e601bc72e8cbd81f204ca63fc09d0e4e1024039807100de05bc63f80df1ab20ed47378cbd1e25356606f807300e201bc7388cbd1e291026204831f1ab126261d983bd1ef5102618f807300da1c541428d2b00e605bc6054285818a02dc29381e2813b1c9c0b080731a9a3b246bc8ebf013a2624142807300da1c541de8ed51a5610246bd498980e601b438a80c7016e005c0578527077a3b546958653057d0276039803b1bd203544c48d5d0e26027412e80c7016e359a6aec07300de395c07c8d5c9af70ecc767498980e603140118197031a26226bcc16100e601bc6a68e5701f201c475c87271ad742b42754d6786060aea6b2c51f0825337634a848f0f8633726a5c19f20ba3482393c06d00e605846c58d4b0e4e359c6a6c549014534860cf8d209a8709fc0574d2181ae027a393c07300da1c9c0b78da096031a8417a4727898e01b4039806f0972043c06280231ad61c9c6908b011aaa063c693c1ad02e92c060368073021e35ac3938d210e2a02dc00b8b01015e349c6a186170dbe0c8c7ea4d4380e601b420483af1b29349e036806f0972043c0ba4b0180da01cc0378d4301f204d43998729210e1c9c69081970226061c0248d95080a367c2778d4d1b451c9e036807300de350c07c87271aaa2c046b24727808201b4039806f1a8603e40628023031e065c0898d270e4d35ae25c807300de328449284af0a521ae426689329acb01040ce81129abb429c0994d5b8aee354e340847c9a9701b40398d8b098236840b78d670a9201cc03684810192031429f8da29a5301cc0368d65073e359a162c39f1b39058669482c500e601b40b08d311b1534b636c841682c30b140b081691a5934a61d98d289a6b09ac0504d2987520b140b080731ea605a472542c5858a05840b48d289a570c8461d8d349a5305841628d2b00da0ea4051854902de34a2695c2c502c2028c0398d2b0a9205bc71c4d2f83ce0872695c2c502d20582238c6210b110b160b0807300da0b142398d2b0752391a162c0a308e201b40b083a91a56058c6b180e500da01bc69f848d1a7a10a4036806f1a7e018c162447182c201cc723816300da01cc6c584711d9125fe34a86aa82c3028c0398d3b12fe05846978d4b077615247684d2f82c2354a4bfc07312fe0ea41dd8e4c92ff01cc036897f1a5d34ee0398d3b07520eec7ae4d4987520e946a44d598c1e34d26a9c3a9074a01b42a48d6a9a9701cc0368d670a9636826a4c07300da1fbc6d84c59846631626a3c3bb1e893506039806f077639c269dc07300da362c1d28d8e9a7308c430f4d35818e02dc1614735819201b401391d70e371cd438d4d338a2638d2238c027002e0e741ba856101ba01cc03883a9077a3d84783829f08e1322e0138017191534c61cf8d8892ef1a9c4bb8810993f36841d98f7698a701cc0388d391e2930761dd8ef698170eec1de8f8e92ff0e9469847018e021a9a4acc79921963fac86780090269233e2a985fb0acd20763408675096518962a88564887b148c68b429f804e005c40e40a3873a01cc038806d004e005c221829f087a362c78383bb077a45a47ae8f610146391c23983750ac215d4238d13f1dd600f431281e71a69028e21e8073053e01b46c583bb22d20ecc1de806f1cce110c220839d01461ae407c90ad00da01cc6c58f611eba01c47838027002e18942758eeb1e6a15d41ba89590b92) (q (ReplayFast.packedGroup 6 0x2ddc2cf85a1147d34e669c85f90bfa2aa25bbcb770b6e2942727c5270c2602a472751a9854245f28d3c2a104e146862638af4a33f1334595519b87e21032709c4310a7d2df6225901496e7384c5b98b7c9d9f144c7674ed99db215247cd51998a222ec25becba709822df28cbc5550c36176a651c6891945464e14780ed057d464605e853898c302546304e2d812238b28c7c69515b1463606780bd057d462e1478254a313187469250af80ce42ba8c3d18717de17f455e51878bf2180455d516ba2d617f42fc8ad2a30b149409284df08fd460e2978b48a2fb417c8965179886e0e4a8bbc52f098625da8b8c17f09f145ae603860115a12b3e28b851117592b0e56786010bfe2b0a567cbfb0c062b3a02ac055015d45864fe86031369457602a915b81da02ba8abc5110a3227e28a9c511133544fe28889d2a27744bc35551378a32275a89ac5fb0bfa26c283ec5fb20f944a6219865aa00318348004e518c2239424f0c5110a322782887c5fd20c541962fd9065220d418e7ff9063221d37ee30187688fcb0d3c8838dfb0fc93f067e086a6a233017c1ba510f8c461a5c3734fbb84063eea886c0eb015d41f62fe8a90a097412c83e51038866195a85ec5bf2167138c36150858a5e1b9a83dc2bb0cb541ae1be859f098a41ac35547a98f522042835c8190fa61622834c55120bb1a4c8864ce78afe15e41b88ce6a09745843305017a2e2198267ec7c30f761a64225852f19f90f9626d83e4a02b1a348594fe58d263f92809c6190cb91d8e1a38762a0031ba42dc86569fff155431185d89f6f3edc13a4ff19f721ab27f2c5930d5138be2978e2e9fab154c2fd8e299fca159a703ce070c9238a27e0c8130f923e9a7d9c5b70b3e298a7c7c54d20021a9a7bdc03123a9248600a892091cb0054472491b802a246a4a4c52f12913de6147825a9eef00bc018825b019e475279fc0cb019a3cfa78cc5ff1e31330e2648cc30d593d4e0138f529ecf07640684f538192475278ec34923a9330e29388130f6a330a405c5550d26202c78e4f4588660a5c79f4f4183fa07bc2bc4f3f84b600cc8ea4d4d8d2635346b44ca78d2213246538ed09e6b1664789817582ea20d278fc4330c6d3c7640986a89e3316948804f158a5a3b448948f138d2e18843734ef99922192c118858a9de73bcc5e04ef78d3a135c2564ef596da18845b34ef38c422eea75dcebb0a923ce2773c61d0c462e4a682c1db1a093b5606d83889da718743118bbc973b14b42978b9c96e7130c2668b729da311348644e75889a43243488e7499fb33f423447ef88be1a1a3f0c7ef0fc13b3e2268c9d202a11a275cc45f028e3f02744c0e723393a068428d8e9ceb404c3544c23984605ea739c025018e096a2f0c5550c461782738c52f0a992e5e6948b969cdf0d942be4e67898e12ec5c04e6186e208542be4e5d8b760d941ed4e57838a0342728c2b518a5393e1b884169c9b1da4725c8132259391e2c289769c830bf41754e3d8fea159a71cc5f917fd38d626384c91731386614782c2995332a42ee490f802a243a6f5c68b1bd5385e2608ba29c27131c26484bb170937be0e281e29bd717ec2a98e169bd31a446514de1980e17fc5fe476d884e1db26eec6091e8135660248d58910b1644442421f8b26087a238c69708e136d607091369b5b0cd488c4ce581ce33926d4c069219d25ee34c897a98e710ac63946fd81c21bf269ac0431a69368628f91029b37164c8354d9781b6027a6c3c1c90a7d13ee22784fa99c314446704d858c1e1982621c0db18850ab607182ac8ff7108c3fd47f780d61fda3f8c0390fe1347602f8d1c983b106c60e4883839a220a690c0411a411cfe293873e9aff1bb478e450d8d3a14326b4c5f9217932462c89068990f0a64117492d8a2e24b2642c4db202d31f607886e08fd303543f44c7b811a1b143638091190e3fdc642808f18fa456c63d919f1ad232426bdc6c7032600c43629075019a47540594cf58c0e33d26bcc12322090a8e02682a28e6f0a5439b4d6d8b0e34f26b5c439052e03426b4c58707fd325621a84991929359e0f6822e9ac313642574d5f8b2e080c30189549abb0a441164d5988ce04526abc1ed0455353665486aa9a93155c30385789a8f1a141784d45a0da01e2611cc2302f935062198d3f852e17a431a4d3d991e44d269dc1eb0445274618d89d09a732a9c3008bc0850b0a146f58e809a6f1a841cb4d238b4e348a695c3a9131134a6310861d1721302e60585990b66290a605ca490b3a2e523f7cc0b0fdd1f8660587e11b61302e1d48c0a9a4716d42d88a689a3f16442d385a517292e365c78b8d171125a601c89689007200c3254d1d84f215d4645c1ef043131fe0e6866492ef1a444bb4c538dda197260ec33507cd1d3e0fa874e92d303547ff80768217042c28190428097012c1d8856306a9220e2188882924b1ba446cc3070d7918ce304855d07ee17b2318c631019e18ca442c55120d21884442483d8cea19ec340903f0eab0a44114471d80b202ba232c08d01fa41ea10fc6930aa2443c354409d8992130c49240478b0e087a00ac09d008e00541d4806f00da0e946a2401580de01b40238015013a35341d4816f1a6d110e29381c28807148c23e437b835a063a0b0c513089a11a2051c6e71f661aaa031c1e71a71011e04e8161002a) (ReplayFast.packedGroup 6 0x183467a85f303de490a013c2770c1a009c290829a8ce70b24884429b87ea1032013c033170e183413b85590afa15dc0138d2709722dcc22e8527014a286c12c840d0ffa0fbc6d984ad095e43a43398d571f8a193432a8b7301260a6c0a180d09437156401983f7143630e2693c60d05462e1c13b85590aee00cc693852704b2163c20683e30ffa0fbc1a38db321e63e5c7e69183225a204c3e48daf1f1a3e0479883a3062a338459750f3953247cc5b7910f16d53e5e7e690e91f2d3f367e68f97996a25da6d9c53d1106072409181bc9a4f183413b852707ee103265ac52d15b52e1e5c38683042646fa5c3c60d04ee480a38dcf6b0dca3dba347cae709922bd22b8cfc7245a047416d42778e36097404980591b663e5c2b8820f06da101450d8c1f0d1e0804151809b170e0a7407682bb018e033c1af922d006a3fbc08e87e104ee2dcc22f813f1a4e043213bc27719a22ce213bc31910261dc413b85fd16692e1e38d825d012601646d98f970ae2083c1b684051436307c347834d054618f432d861906be43743f0919f06322e1a347c4b90126016438d825d1b663e5c1078571069a10142728a1b1af2307c059920f01da0aec063852706be48b401a912108be32d4343818b0d1e2b94355920b10261ed490990f3147d484e3728976a41f36cc32d8619080a0d34572920b8d221aac05188130a521ed4918921315ae43ce0b08b2f0b6e28ca7cbc60d0af249042ab80b7018e032431d907a970f2ce415186890d22028c355852910261ed47cb8a3f02c2145c3b484690bfa11249058b869f2f3e5c6d88f4d0122106c03280df233936ce1b6871b080a36cc60f920f168e2dac5b7868d0a2e0c6431190f2a4231ec42ed520fa33e163c2028c1f0aea0d340918d7905be25dc3428f918a52482c9094ee5867248b26d9c405245d286e3068259248633d2391d20f1ade3b94770471b80b20d3415180930c1a02b439180ed0576149c1b6835f018e032c0678fef0e3648b49208fc7023a0b6c6bc9247097232d40c5853d1b6629dc50d85b7247936ce9088a9f244236cc7c8449b874e0ef46c54495892a126c0f8471b85461c8c202871b0c1a19547e247ef8d421fba391c4050e4548f62cf8a148e4748f430680ad0cc21b6c369865b00b20d341518093113a4904107857124860db41af8fc721ba48b43918d79248a1394923c7e114ed4916918845f027e1a1c257868f097249149238a9f14372b342d18a1aa48f1aac51f88130f6a05845475245a4222a62921c5f30c5e094a920c5790d0615642ad82df247f047401a47238e4610e40e6818b0a7948f62ba80ad00b2024c44e835f247746fc916c2cb059a00d26f4c6891bd10b3e167922ca4732a7c2638aaaa46f073c0bd5235a46a05cc0a19042a42348445455235827e05ca917d22f015a09640fd92338aea46fa918c45b241548be30686c519ea19347e252218a5a2afa907d221241d48b61688034a4570054436472388721c8c1c340a38d22028a61dcc3b0af148a62978bcc9ecb3d947858f5d1b1e3dbc2c386fca44f062c285522586c20494911d0e505be0b2c01a497792ee2b843118adea44308f41188d74a43f364c90ecf3b046e3c3a90dc44f0a6640da08fc5251f5a00d408f847883b3070c0e081d9208548662948174a07b1a8481e5217815a332290ac12305c13f367e684e4a343468457f519fa33e2ce42638b46a33f13248cf521395ae484635688130f6a058456d520f9e023b946c146a38d461a1a0dcc1b90dbd47ce2968b5c9ecf1a448f941dd83ba3d9a902d2051e0208ec6c14c758a4e31d2906c6db0379482e2908504a4130c04176520785260b0a902c239048235d2901c2130af905d60ba8d24a4030a3c15f51ff889a144c27a489d802a22728fdc24723f547f61358968a3f70f8c2ef51f986720e5a2ecc5530bb147de2ca8c04a3eb16b451d44f589ea1d7a891c69922461b9a8f9c6991615416634c8533089e416437351f18aaa176a5cfc4c3173d47be3078363081947b61ae847ca3d700cc10c5123a2461242741c5530bf63a0a8f2c0e523393fc67f88566a17f145c5264fd5898613245504fbb8bf64792741c5ad1f75098630e85a904c1099685f86ac84c3180c34582610ed21d7c7ea88010f62192c12f91dc84c3098440087df20c23a0c13291dca3d316b450f4fb984063ee435651e78bf62aea553c6030bf62a9a8f2c6a71f733ee474151e3825a02a422151e18f4232425bec4bb16f9229e29388a68e731a7426b87389f6b016c0e84e3d8cd23ed2134c4d70d8109862a9864b04c209a471e91dc95872b0c2fc85fd0bf62b128efc52d0a5e2f2a8c1c52d230547762a985daa3b7145c2888baea3b3145c2888ba88b9f1d742a985cea3a3053c8e6c1550379472e1b19184a39310c429c51c788661d8c8ea482580e620923f2c4c70fc947161a18394a3871a2c7ea51c1817a14fa8dfc12305bd46f622e8fc6a37710e429c51a98c0246a28dcc3e3081946a62cc8621235146de1819120a36b0a8432551b388ba1a1a8d7c2fb206913d63e384f4a35b1f2c3db81608613138c1848fd8990b14bc7894b838dd612ec2638c8517053ff618086c0996b05bc65a41858ed20612380c6950e023ff266fc60d19bd462e0f7918aa35718342bf50df889a3ed2580c14516012dde22690de947f)))) (q (q (ReplayFast.packedGroup 6 0x24f617b90349017084c49e458986361da2276c2f718ad0a9630e86910d121554896817522fa204c40c82a520c21f4c65f8d690bb61624212806b066e1c94188813b101613b41f342878aa61f143f182870acd0cb615a832ca03b1b1c80e520b80be243a901c2f91a0d47ce41986410dcd173e34585cea30312fc8c08cd080eb01d4902921ca2e7161c2c18f60a237039c88d46f980ca45ca0c3c03b01f6066406e81870df201e288ec429223947be20e8487223947762118337070507f612b825303fa17b21d0c3330742119c1a951d78aae17ba8e8c70900f11e663cc8feb0269473607c84510921471e1f185ec9c8301c40378e40a37f145c28c8848a37b060c8a651b38896123a723c5871c8d43c606e81d721e201e249cc52f0a5a24e28d6c015122314bc48851a186d2337a8cfc52f118944ee28b84c9227532c626f8cb0a32301c403786830cea0bc28c1c48d19010a1e8838201048e0a1a72ec07300da39728c0c8131df31ed48a147db8aa217fc4198835106e1f7c3ed86ff1df1459e2d982a10c0245f2658c369196124ce240809d097624ca887d0a304b534163758d04910b1a5c4424db5883a36d2884c521221d31d60568c748bb317ec2ec51078bf64772863c52323dd278628b89e09cc3185c7304f458bd23d1269ac5fb220d343e3098d0e81b3036469a4da18c123682767c6151d9d32c628e8cb0a1531a2c8b3495980ce42a2208c06712b1103e20886dd081d421e1d9803f00f132066da83a91fd6460400880031901405e028902c9bf71a2c6fd501182920b3416d4fff8526425a7c8d0170cad3d4e06580cd0c6d3d06049809908293b560a382f09ce70b3c3f74d278ab20d842bb4a1b9666188c59a49778d4212ca388c6830cea0bba37cd0870e09047e7a991a0804f1834013811f04260a2c14690b1056e25dc1b8808704261834146852714360ac4145825d1ce6349c66491090caa1ff420c8fc50e22431c37c80431da93b3e2ad820d0af1349e7a0825a987707148214b878a5a48a250dc60d0d8a155c61d49778c1a0a2c146857d0562156c2ab825a92431a848d9491b85160a34158825a8ae3085c2b8464d8aea0d2a097d1ad1da1047e32684b90a4e246c0978d17023e248400a84c31221246e3269037233d23f6317911f0cb909c6124827091cb3bbc70782671e4d1936326903711ca047e3068527025e318447e889d004e047c0e148fd88fa1a0447e411f86e64894107857102de047a47ec89d08fa15f422c8fc6913b0d8422b847c8c9b149c013860d082e22743268921206e149c013860d1236104c30688fd21d2464248dc37106be149c013860d0aea104c04c923a913b19344908527004e183420b8527004e286c48d8371069a18342ab9037004e0f8c04c83f9245a48cc2bc8fc7023a07040bf8b471d9e2d72326c0270a4e4044326889d206e239447e891b8c1a104a3d3c7a70cb523f630691292321227601385270c1a227447e8575082923f644e858f0c9a40dc30691bf0d0a1a0c164857d12ee0d347c8489d8a4e009c306889d0aea105a44ec3e3206e163c356881320c2193430691bf0d060b2c166857d1c9e243c48d889d170e23f2487c0991ffd19362ab90110a4e009c3068cd110261ed432685791a4e026448783f30046047432d81c10c5e06240689039824640e2487c5570aee0d342bc809906760fe44878fc68c9b334440987b50a4e183436286df0aae009c32685ef19ea025c20b8e4f0c660fe41a68575121e48ea489c5171515243e487801502c2244a808c527206e009c306901121d2460c20991098c1a44248c8d1910ab20d7c2bb5191813247548878fc719cd460e05b80c70575443e08e818b0381442630686550dbe475c1af8416a203116c88450e9819e43a2808c527206e009c3068557223e404415d80b5016e104c1fb91010caa06fc0e1910f0af1447e14782930bdd443e0808fc6a2031b143068fc4a1e70a3c1294a3f899228fa839c0cb20e530be3d38c2ea1d302f415d4d97808a365a83dc1ef04b140de0ef8f1b8dda447a6d7cdaf1e3608dc7a54fff867600d27cbc30324293e0607c8134804f009c376860d0a4e1b7c33f91b684ef175412640278126183413b80270a4a04bc23e868108ae11642be88e51f8d3d4e266868e9e3b19cc3f791bc9d73363c79b82371e15384e08887290f5936ce05c9190814b384c2854027814a009c13b860d1f021484049805711ca3f1c916811d0316118c81b82da970f17f47ff4b2f886a3fba052cb8704ee183475c8527014a2cbc2bb86831e392cbe5c38eb91f2e083c01382770c1a163c29380570402024c04d840d07c61ff48ea8f531fbe3f9c916907b21e62cbc6d9912d102609243e48b591da22d0a83dcb73027e3f3281bd1cd02193c7633a867b081a3c748e380cf20f533fe2468cfe9f9b12e42578b729f2f09dc3068f818afa1a0c8df4f318d12440275cc027170e09dc049809b0c1a1b142ab857d0aee080402b858f1a4e0f8c3fe852707e6083c7e2864d1c56091c12980c7019648b47e3853d233e2cbc8f98b3916ba2dac5a3844d1da21f2c57287c11d7240dc5a94b2f823a0b6c896881310361dc43bf87c91b660c6413a86cb165e05fc8e88d79021a11248648ada965f0c6418b866f09f22b6c5978b3d1d7233f45a44db3951639d45474d278aae) (q (ReplayFast.packedGroup 6 0x2102010c0210b6e173c1c3928f017e24722e7c24910ce260c2298d7905fa174404b80951d1e060c2e7486b804216841c3859f017e21ba1c3c02110ee16b41c3886a90ef23ec1c3c01900560e1a433c0211c16223c2d0897890bb048c630479985f234521c3c877070e23322e8c0210ba21e62429c099012e306a402c4c90986249a3ccc79912a602fc48a85b710f51e6601085ad10f5173e01088410b42214a25fc44b097e11aa2d3c6130b4d0a161428e328b9b222c94788808b4f148c1b68f40870f00844c190f5070e22042d9896c870f3c8c010c387004110f626a812b08790e1e29187990132024c207900508260d8c4b8860f1246169c4c640bf8132024c1b2840e8043008406180bf013202542e786c5070e030c0168029003200ac402885d0cea44541ca8e37028a173242ec099012e30e2402c099012e1a0461c45cf8f32173c2e8c51f1d21173e4c380c3018202fc4af853d0b9e18dc49b852d0d1a026404a860f10ce2174402818306363abc2e891fe900b217404b809503063a522e7c93712be14b406180bf0a7a145c402818310ba219c2fb860f0c2e184c4c688b512e2187412483190b9d219e04c80931991201604c8097012a3a5475985d51d5d1e6601080c3005a00a400c802b0b1e44541ca876f860e09a2379c68d0309143630b8fc4851309c412492110edd092e2ff85f912e24a3c4c340758b1e0eb44c440218512163c1258805004201d434f80c1016a024c04b86f305f60b0c43386bc80eb14340108805018202d401582bb05f608a403a450d900a21aa010c307004202fc06180b5018222644028099005202542c788950d7a1a742fa850d0292150431d886b04763c3472f8f091d0e3c1c78885810f3101d62c78074912b163c06080b50dd20b0c03a886a900b163c8af88d6849700ac06082290512225411d8805130e2434125809712c6260c45a824905ee3bea125c0650186030405f8021016a02640498097012a22642e683031e1237cc7438f071df6397c06a803908460cdc1258464900b4a3c48489708e2b035486842898186030404b802b0e2a4a3c1448229100a23444c3897d21ea22d4124863b12ad2016144871512c6163c34f8d4f0db620126a7c6132329255e4ab85830b023bf24abcf2d0b0a3bfa144c28912ae43d438a4963a0a226324abc0c1016a235c15d42898e2a22ec049809708a6185414449199e0616147a447158e2a246447180b50032021c27183070132024c2c786c30db21b6c20949198e2a163c48c869f016a006404384e31ff924664b888951213165c4be48cd843213b238ac715119a258c4be88d112f216a444348d18d3e163c37948cd8e2a163c46685970b2222548af869f0de62422466c97122be23ea38ac715119a0304015822f012e02546b983151a9d23362c288d08fef11cc1ba479981fa12343cc87f690cf1b6414447159232255c38a88cd0b2e0c0443348cd8e2a0bec466495792e2165c44a4387870e251628f853c8e2b02546aa80971afa02646cf87150186030405f858f128a1af436c86db0dd218e41c385091b4e17c492d85d512ad251606180c1005617d434f863b045e369c2c18d769233030c05f858f12fa246418386c10d3a14fc4a2852f1b45246644389630b5e138c48c52a38186030431d4ce78c26339a7cac4dd1f294a8630e9166a53f19e416c529d8c2615da94dc6111ef9354e291836d1aa6343a94cc03108c2494664b92510a094a5e28c89cea52b145c4f552938a32145c4f15045882e104c1a683e3208944fe28c913ea5230d8c20b528f812e026460f528d8ab60834687528b863a14643b452899306114a943c5011fb543b687691dca50b1c0c03b47838aa21e0a4a6c0e1210d027604e894ca5073ffc32b43a180920e82829c0e720a54a0617d8780850f0a74143527f83ee0b6293ec4990e5913fe1a384ff23a949ee64b8c7f98fe1412138c31904e149e616582d8a4ef18542bc44778a460db423b4e739ce600d27ffc4391ffd40be350902ea2971b1c8a552718a5a3492806c33507d2445c1aa4e7da286112c8064de7a4e239f46f34d418c9e350293ac421223549ce309857ea4e3067c6f34e97811e023474b4d6d885635b2937c0d500f549b607287249c7b0a5c12d46e78a5a20bc3e38e3d0dcd49ae291847e9c771a3428d87689c67373c719819b1c75379e6f381991bb539f60ce8e7ca4cb499c9328a6914e616445365267a4ce49a4533859914c549a62c985a514d5499e2d085ad0b662fda932d26517fe16745fc52658b2e16a460248999132034292bc03d24ad498e120807ea4c300f403c525f81fa04d292ed0a304a5496e6d184ef1b3d4966273818ea4af08f403b5255866e108c1c25253807201e2928c1cd0319493e3bd82ac9bb3023c0468dd8a0a7414c67240438336010c04f524d8f221c62925cbb309922fe2924c42f06820e520e8c1d1248f0b2417b805b05b5326e64d8385001a004c30f5245852646c425a51d78c0e475a921c3f9192d490614c822c8ef3037c3bc807a997314ac65c523d8836111a134c69d04d148ee916803502320b6a859c3070dd242ca379c2fb0de5099622584bf04c948ce1649202a45f04ac26f847aa45318844aa87df219b2004866522585920bb2910c21b05d948763e98836a4270ff4282520f88be12ca65fc1df064d) (ReplayFast.packedGroup 6 0x41467fd841d1b953fee253904c999f22646674d738b96096c6e14ccf9baa04fc4c48d730062313c6e58dc7120237042c38069020636ec04690cf0e0e432c0ac8ccf230634626b9c105020610b421584271ba2372c6e68ffb249124066b989009c1700bc11447ef806200bc64385e505a21fbc8264901805e08ba251c3a91c16346224bc4330bca427a0fcc065083e226494241f79c3e30dc2518dd103ee07e424b89009c3f00cc1ca9249209a0e5c21a8dcd1baa374404890511b82387c0f68dbf1ba222646e992af1a3208fc01e921ea55f4abc6e85051886a374470f8dd320a24ad668c92af9aaa4aba828c58320a1387e1e489018a8a373a41ec5c124ca374a371c0f70006387c77e86e28efb019c44c92b5107a1c0c3839095027204cc2408009256637544808dcb083a3bbc3be483d913230dc8438dc9101201e41ce83a90776372c6e7883d092e0e5a95ac03d22894ace21090ce9e5b01a47968dc29a1b3554686511b81ba01e2116c3a9113210ac035808f187a1d843928feb0e061e7488d85871b8242ac6df803d00f608b46dc848d10f721ec481511b811e10ac03588990e4a1e743b087030752446a954c43105fe436637e8dcc85ff43646e082911aba0b0c15f888b0c2a170417f8dc6a1b3161c4e08dd499ef023c12f90d8882310441c143bf99ee34641df839d0172371c0b88dcf0b9e0ebc6e44cf7877e33dc6e580cd07660ef4953cdc922eb312c6e943bf913233dc6e591751b820efc210841f083637546e88dcd039e07341a08db91b764aa468c92a70ea608ec7f58dd30e1225e48438dc8a5530efc20d8dcd083e374467b8dcb2552373c1e5927ca5530efc20f8dd1039234326a2cd4502650efe44c83bea50b433c38390869aef12846dc489981c2039494243bf99ee372c1df8d191aaa36f444c83cb1c65226667b8dcb019a3fbc3fe8339081d0efe67b8dcb019a0efc7f783391aee37221dfccf71b9645d46e080cd1132373c6bb8dc91896374c11d83bf00024aa26bbd1751b8201a48438703212a1d8404680091b7604cc0e58db8913333dc6e591751b82033406583c90786374c6e4823b113200fc6ea86f9011e02446e18d771b994ac66e892af8a9236f28c1c079000e0e12612c39f184933de67b8db9038e36f40e785491ba133de20e92b11b7a039467b848d1ba207346dd8e1f230533de9588dbd083a03946408d19255e33da958c41d1aaa07140e48d191b763744070848d239d4abe20e84870a9636f46aa81c51a3236ec07091cea55b10a46e5842d084a37546e6834121b94aae836807e877f45d46e0823b077e01fc3838da8a55345d46e08069212602346dd81cb0f2d226611d8898a54f45d46e081cf0f2d487e1de921ea54b038c06f92859b7a355468c525b877a038490fc41f0df148463728dd4a2eb45d417c8dc6a40b18f425a5183811a25628a2d0ab1b7d446e03c80070fd9434613c82bea1731d840029284a0a308ec2178dcd077a03843cd504d886e0e52802c4311ba139264c48dd4845b0a44855822d1c9236fa7eec41b066a0fa27dfc3cd1ba50ede324923c84470e741db8fef06723722025c3350095003e0338c09219e43ac87c800f04453026004800b18113a263228e888e9b1d843a682e5062a36e46dd8959124603dc77e4f2d8e0e3bba791c08501e93c0e1e6801d1fdd3bfe03680f101a13bf60cb818c9ddf023c867415582aa371a757c145083a106c6e592491b9939261198dc705ca370267dc80919f538de0388c3724ae01dc6df803703da00fc01a88091b9138ce2a58dce9c6302ec05e86389bcf107403580e7087210cc6e88dcd0122433c8658de71c170e9467b4de7a3ba12342418db902b6373a6d3cdc5047a039c32290b10552097c6e14d7d81de34646be823d007a01f26d1c1f503da39226cfc31f1b8d35f61d483a51a3205b46e74d778bd218ea6b9c2e51b8d35be126904d0c5535b61e385ce9aab05ac6e34d4f99ca346468acdc702e205ac6e78d0d8a9636f2009c5870856432c87c83850026011a67bcdcf02e2371a672c0e7046e31ce1d48d6c98bf14047fb48998b062264000800b18bd1e6e048841b1a191e5e8378db88efb42c46e1474f847a36fa155c64501ce107403583a7055633dc006919c85571df467282391b82191407382ab04ba1074035879b21961e5c8678c73011e172c3a78dc28efb0e9c20e877d0f46446a66acdc7199f05640ae8d190756373a4c4c6e51ba125e61e290dc92db0e7c1d48d9892c7132453c44a59bce38c224bc49f092e1a1a251c4a3094a40fa4afc5451cb5255e2648ad6924703740eb491d89561a1a48ac2cf1f7d050e0a181789213149c206482d81c220b491e4901886e1c5c019839491f7121c09c48d1803e3fba466c0f912b122a691e85d50f5a1cf41f448998476343244ad145088d222e85890ab05152206875841110f700441c14235846a3bbc78782331b2508d643d823b046a35ba43dcee1047e35d243bcf0d1cbe3c1c6ba841f230521be902921e90d7113466a84f290cf145c28c8996908314f474880d08ba31ba436286050dbe174435d851f1fb917462e683878a3e0e1a162c3a707520b122e7c053010d173626d8536870f18146674021804221ac480402190d6219c4c188a910ce260c1c384531af20bf42b085d1012e025401085cd2172))) (q (ReplayFast.packedGroup 6 0x345468c8223085508fe68a87fb1a31088e1118021077e160c2c28dd51b960a4c41242238446345468c80711b8208ec03788990f2d088e0108d151a32003c1df8c3707da088c11d823f1b8236fc6e391d3208e07b4173841905c6226467d8dc90ce2320c6e546719baa175e21a89888447345468c822308571fec6e043ada07e08a2111c3ed1baa345468c83bf0bae31146e1889921aa422438182231b9610ac1d642239a2a34641118d1500fe34622ebcd151a32106444c83ad1b9610bc6e683bd0f350eb61d68d3c87db008468a8d19077e0a4c0688899077a10dc2198dcb1b9a46943ce870d0bae324c01e8dbf21560fb46e045d79a2a346411d823f228a37021f6cd1507da3462251c03506720d046e48dcd076248f200ec087003a2342245d0051b99122620e83a5090e1224006888089130e942438410862310741cf8826800b372c6e080051b7e0c446a78dd4800b01ac44c8419017a353c6ea8433087237346e88091066e128c64d91270ec2433c2c290670e06432c6e983830906373c0028c631a310c462198dcd0946024444c84191bce346401e86f883d337542198dcd087237442518337012201ac44c8419186a086c0f681f51b7e370c67b9127219e19243b590cb03d20e0c1c285d709161224188867083ef07dc11441038ff61b8c6e783bb086a37143a683950902129c6dc8c8902051d6644c82950532370c6ea808f25651d363718dcf0776226401983310682373420d90b10e2e370c6ea864511511b8e64a86e3093232b46e49249079200fc6e68dd30ff63714120864910590e8e1d18dc68dc70e7465643a387461d646e243a3848e023c06e807100ca003c1df829d0dc6090411e8dc71ba636fc3a681ed0832205c48e80790746372402f8900923b1064038800f006e00fc6e48901921e312c6e684231b950e8e1ce83a3076a4ab46e58dcf195a374240bc00f077e1c243a8831512463bf46dd46e39b8a4a9400783bf102e371c17282e705c636e471b86e32159205e6e18095062a36ea3fdcd5d0efb371c3acc2e505ce0b8c3be8db88c7708dc952881689ff10ac952863b1b86023c27f86e19b9e0eac6ab82e51b72121c440463ba16213fe6a78dc0890b155c2be4291891a05746dc4069867225e2009cd9f1b79003e0348dcb083a1b840078dd50c762264242400f89fe004c6dc82911b822264034800f1b951b8627f82911b8201a46e580131b7222643708dd5001f161c00746e189fe004c6dc80f7052e1d646e144ff913212043fd80131b7203dc4ac86e11ba213fc6dd802300520efc0488dcd086214046d980d08ff71b846e884ff1b760efc0678485012237342a0c5010a81121600984851b710a4670586e11ba20a546e182991baa023c1488dc5254a004c6dc80670e4a04ec3fd80cf01ee0efc84790ea8ff713fc6dd80691b96139c28087fb1b991fbe21892868dc322640348dcb01ee004c6dc8903214e1b846e0848d00ce43ac7778dc3052a18ec90846e180d2372c3708dd50b0e004c6dc848d01ee226460490ea8dc31b846e280131b7201a46e5848d01ee0a4c44c90eb0c7700bc04780911b8618ec6e646e1802636e40348dcb091a03dc95287ef1baa43ac01786e08fdf01a46a78dca8dc3023c0488dc31b9a0a5c31dc5e904b517962148cfe89ff004c6dc808d00d2372c07b8899083a2562255d1a51b99121607b8958855b107c6e841058c9240aa034c031020a0e5400984851a3222647f7839d090236e407b8135055a38b47f584211b9a1c246ea8069210e01fc6e08dc9047625e46e94485806204141ca84851ba212646868dce890b226420f92b5055b00c40828fef073a0e5424080131b7203dc09a90eb1fd600048e84105802636e407b8419085e3734048889921d622640098db900ce106421a8dd1085e373404887610e0600c42408485072e373c1e183cb1b92421c68c4103a54a421c93192a680d3004c0178c370842107c6ea8dd1190e1fbc1688c5f09fe0432002c07b000a0872031c435086e3922009c1031b7604140098dd5052e2472009c1031b7604140098dc5051e2472009c0131b82371c01782e50455004e08280bb0036004c11b8d4f047234646e586e11ba5004e9528105019e040c6dd808d0062004c6e8842d095634646a78dcb00c6160c7df8fee80c7353c6e58d551b7a01a495291270ef602ec0318dbf055a190c7df8312895701a40818dbb011a449c83384ab1b9642e402344ab80d2040c6dd808d219e1c1c08280cf006204fc03f839d0725004e21092a500d2040c6dd808d219e041406780310956372c66a80128957129c1ca44a98bca4a1224bc4311b990fb611d807e820b24046e08069020636ec046802f199e22640828419086e10e421987251b9637446e6813b09de0cdc18a8d7307d9041e1df82390476371477f8d18820b333c0818dbb005e04146e6905104b62472082c031199e12ac7fd8dcb1132040c6dd808d120237040348105020e125c392813b066e18ec1df8c370b960fb427384a90d0e179c48e44a989521502255cccf1132040c6dd808d120237040348031020a041c24b8725027600bc61b8dd1255e373427783151b86096c2f385cb0d0e0fb419b8dcb09564132957cdbb20a24a168ea851f0a0d41462f4891d862a370a24bcc3720a2374421484251b96373482684971239) (q (ReplayFast.packedGroup 6 0xdc6e08d151a3208dc9528065011e433c383807b1b920ce403e90dd20a6375203ecd151a32004c01b8dc1073a18ea03dc03f076601f2023c013006e370468a8d19046e4a943cb80051b96003c1df8eaf0292129c156400586ee004c01b8dc11a2a346411b92a5077e339400283a9083a375403d8dc3012e0a5c068883b008d079e27e818e80f700dc6e0808f083a345468c83a9002608dc952804780ca438a01bcd151a32004c95280470532375414a8dc3006e372c1d4807b1b7e10840478d57074636f46e3816f0dc100de01b8047052a370c14c8dd5019e004c9528d151a32079c6258dc90ffa0a446e641e7806e011c14c8dd50026191414e8d151a32374c32d8241077a291a01bc04705323754009864508420a546e1808f018201c49528d151a320e7403d8dbf03da079c0f48dcb03ee374c0818d151a320194007921f0ec200dc3d584a283d30e7421092a51a2a34641558dd30df2355c68a8d19007e37241e784ff2069079e68a8d190026011c14a8dc3011e03041208dd303ee372c0f381e883ef345468c81f90207040c6e841e99b92345468c80131b8e4a9402382991baa0a546e1839d00f636fc21080cf00ca0ccc6ab83a305ca36f46dc875921960e0c240848d1b0e374203dc03d047a097c03d870b0ef60a9a0f3c0711a2a34640078c37047a36fc6e381ed1aae0b9c1698cfa808f07dc6e58013053a345468c83bf214236fc01e823d00c21c2c3bd8da7045207a488840139a2a34646e2842b1b8a011c03983bf040e004c210841b1baa3734149809901a1004e6e2801303ce0bfc6e1420783ce370c0f58d151a3222646e28047002601940678419085e10dc6e68dd50baa023c39291270f0a1dac31582770c7a097415f41e79a2a34640f38dc7046636fc6e2804700e60efc6228207086a0c7c95841e791323714023807300260efc13e8c45044610642178dbf1b9a079c048861e84fb22646e2804700e6004c68a8d1900ca0efc6e1808f21aa43e4833827d110e034420c912684fb370c04788991a2a3464032829325663752111cdc5008e01cc1118dd31a2a34641df8c4504fa3474217863d1b923734116c03f076620b2023cdcb0026345468c90d9045a011c1df809923a637046e58013057637541908d3f1b850c8620e82ff9a2a346444c80651dde43e469d42bb883a345468c83a91132004c0328395046636fc13e8dc31e5a3bbc865918284fb0a3c868422d9b96088c6e986530caa30dc36f8d151a32107444c80130802320c6e44207851e453a023cdcb0026088c6e980cf008e1b7413e82ff040e0b0c6ea863d045a222c6e0422d84ba106468a8d19072a08cc6df82791b8608b40f582ba85ff09f420c80131a2a346417f8dc11b3e36f406e83ed1baa10cc1908dcd219602446d443ed9a2a34641ca82331b7e09e46e1822d0dfa122a1cacd151a32226463943219a2a346421984aa85ff09f436e888a84fb088c0098dd3185a375468a8d190dfa37342188988808f088c0678dd3186e011c13e82bf21d2194c17f427d8446033c6e98d151a320c84329827d0506370c6df82331b82371c7e58dbd0746368c11343218446033c6e98c3706410aee6b78dd10baa125a023c2230026372c6e98d151a3230dc0238c2d040e10cc6e691a50f3a1c34030803d1b7e0a0c17f40478832372c68a8d19002622641d486fb191e088c0678dd3186e37540238dc1057637342188dd1045a370c86183218dbe195416182ff8642371a15dcdcb1a2a34641118dd3186e0f8c21d8c3f255101861d4807c8027088c6e98013040e375411f8dc10b0e372c03087fd1b9a109c0488d151a32019444c82ff051e0aec13c8dbf046600f484942ff9132088c6e98013040e375411f8dc10b0e372c03087fd1b9a109c0488d151a32370c0f582911b920ce46258397165e43a46e8825d04ee15143b58dcf0ece35da148c5d5084e00fc1d98335201a22a42b08c0e80c30e741118dd30026081c6ea83c51b920a4403042078c9e481a030c3bf00e6311468a8d19007e226411f8dc108423cb403c4013847e37041118dd31a2a34641df80610c9e0acc6ea85871b9601cc10383c51b9200fc1488c4500250a4621a842f1ba2373404881f8840f0efc2eb83ec80c308fc6e082231ba6345468c8061185a0afc6ea80cf051e161c6e18dcb1896372401f80130b863fbc3fe8c1f066237342138d151a3222641d98d291151004e68a8d19073a22642108f2d2236004a030c23f1b82088c6e98d151a3201941df82af113219c41038dcb00e60f146e4803f00c2370c04781eb03f2374421a80d1012a00b404c8dbb072a3734253841b066a11946dc41f9878a372468a81f91a3101861118dd3078a01cc68a800f077e09e4622806107160e3c70f8fe6840f19c41ce8223047e370444c825d1ba6345468c8587083a0bfc6ea8dd1040e20f41488dc31a8209e46e68dbf046600f403d870320fe477424184e31b9d0a4644c8d151a32019404781eb0c62449c2e5880c840f10741bb839d113209741118dd31a2a34642b082071b7e15d413c8dc907b2370c199808f1b52432c6e38291070519c6111823f1b820abc12e8dd31a2a34642e185610ce2372c2c383a91baa081c6df8279096a18c42198c1e840f08cc0f3803d00fa081c3ab870a8ce30efc03183ed80e603440168fee8447) (ReplayFast.packedGroup 6 0x1d6225ec4bd104d12260728488986b1a64842486b8a2621aa138c3f52531035e2fe82708087035c02140df81be498a618c237213930962118d70886f1bb421b42dd86020b7260dc41d1849303e30b901c88cb18342324c0984f6464a5c6c27f20512dfe29191ec96ef148c7ca4b7581aa494a580c03924dd2ad6241911c95431474660440183561002549c607186129ee0458dd88397072c82d498980da405a48dc61112351f9628b87e492ff1a54835429b8a3e0a6a4bcc6c7220123f630288fc92db147c8cd49238a262dda2d5c5ab1f6524762978b7e8483140412041e780b640b2031c28100c506ce0e681010366079a480c5011fbd234614b85e9195d22c633b8d46915322a41d2896c9153327c1d783bb1b292266309888b86ca103237ec6eb0df9221e27983e3121121962b085c08cc318342dd8660907b074c41dd12f12fd1bde0f78e3c8d571a5426485170d5644ec40988110f6a1ef425f9143239a012408880e50ded20b626e8cd6826f04dc61e48278a2e33f23edc6210fb63c4a412c68d19a513d628a818309e9205e82f86a8901b1a24726422f8dda08ba401c601234d1fee7948e1104c63cf23fbc79b180a188c603479b8c3a188460147978bf6180c54a478585f248ec093903485cb0a84172477d8d161a345ba476b8aae009c3b3c36519bd1d662a88f13243a11c231cc5f30bda0a5c31c4757a50619823a7c05d0fed1d3630685788e4b0bec62b46fd860a0b6433c86be8df70b2478e46e38a3226aa338c12302f9121630384848cab195433884c909761b8c55a9233150d1b8e25d84b90dc62a348188a7a8df3080489546e3a0362a4c80d858f151216f45488a0b0d2e18843ed86e18a8a3c4a338c4b9151619c48188a788ce32aac7ea923314f1195626384cd073a48e42608aa120362a2a31dcfb518ad18b620e84468c5701141a9924d013d187e31191f08baf136c85d41cf839e14fa27fc6d5183513f620e8c8089ab11541fc927b08f905562ab815d0c2612146d081ef00ae09fc0aa44ab86ca49ca251c3191351125e0398ee4891701646104475882e147c8ea840e88cb16ec2bc443b884a413a103c249040d10de308914a885f31fc869442b998e084c0fb418f8202063a200c101038a063a10ec6dd043a415416f43ed88c611847e343bf85260a3c71543958be6101414540098012348c1ca85ab0b3e2fda1cacd23072a2ffa1d1c6091a350e562b08d2323ed0c86019825304b20a5c31942ff8abe0572173c02f00360862172c5a90c0218844018d5e85c70c6c65142dd89c61a7c36042bb8dda184415a8660855b18bc31642aba45a0b7a153c8b10af50a661b78402852b1b6c20b4291a48e13b2144c2c905f2049c16e427d85f2315a13bc2c91601097e04c84312119011e0238e051be2097c6ff4241839a472211fc6770d0a0bba11ec7170bdd08be15a83288447135468b421d86c20dcc23a9222840f17e48cb41f986c649aa0fbc6150af9044e395811283eb0d3439f41e9a41a0cba0aec3f91871055605780bb20060952083c5192529040e28b919881eb1b6c36c840c80fb1a348ff407b8c2e485a03bc6010c361554144406381da435c2939141199a0afa023c0471e42099c774404784d6098c77140138db6070a007c0e51891002e20786171fee147c20b4009971a366c68f8b9a800b18c431c84330be50006009800501a6345468c80010012002c3cb8dc08013003c6e28d151a3208dc6e0800f1b8a345468c80090e9d003e00080131b72001406980bd017602d468a8d19084237540058dc120de041c6e9864f0969002e20e8dcb1a2a346420f8102801307b40028003817608a2000c0131b72001406980bd1a2a346403280011b8a00246e0906f047631646e980031b7d0026000823f1b8900060048d151a32000411e823700c636fc0f68dc0800300140698d151a32004c6dc800120de3702000c0091a2a3464000803d1b7e07b400280bb045d000668a8d1900ca001406990930012001405d808f0002002c6e1800f1b7e07bc03180470e06422410e8d671b81018e00280bb1a2a346411b822f1b81011e00280d31a2a01dc68c400f8012345468c823d10c900260238dc100f601f46e4800f011e370c0fa80911b9a001405b920b1b7e00240098db901a6345468c80631b8a04cc836925680fb01ec0048001002636e400280d31a2a34641d98d4480f7001406980bb1a2a346403287610e06018c03e8dc51b9201ec11e90a11b7d01f668a8d1900ca001406987610e0602f405b80b5001e30dc0318dc501ea371c17182e700fa36fc01e823d1afa1be46e583bd22e901f60f68cfa80c734543be8d18808f004c6dc800501a602f468a8d1900ca41bc62c823b046e36fc6e98dc50007011c3b089590e06000c84380791b920ea46258dca808f00140098db901a6345468c808f0012370c0998d1d1fd6372438490868027001400980f31b7a371c0ae8e32806f130c2648b3a8027371468a8005053a055407a4005808e004c01b8dc11a2a346411b92a5000a372401f83b300f61be4381800b21120872002c1e91b86025c02380051b9601cc0098d151a324a9403283bf0672018c86780911b9a10bc06882971baa00146e580911b9a10bc01b8dc118960ffc2c18dd280c700146e5807d1fde00140318dca83d3011c0028dcb0026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb410985c0850722dc181873500e201b400b8025109a1b7c141886f0ae6185c10c4283818e02dc141860f057d2136421873500e201b45ca82351fa622dc39a80c7016e0afc3298c5c908722dc181884290932164424884d0d5a347c40987b5125a00ec8784843926625dc6bb8d63018a032429f8877046e3aec06280c90a7e01c403790d705d6366c0628023031a35544214d9b80de01c4175919e90ef01c475b80dd00e601bc03688769afb01cc038806f00da35f41198eb701ba21da6beceb50a923bb26b1c0c9018a01c4011853f05b20634342850712723c341198eec926724cc4bb88b701920314036853f060634ae6b185491b2124ce4bb89331aee0324062806d0046058c0b782db031a1a1429f850712723642499c977013a01b445b83031b1d0276499809c971f0c0c0b94977971e22c645b807100de0bf44588976971f2e3c6be88b70e6a0c0c62e8d2a9afb22dc038806d09b20c0c75c88df099223025c7c8b7018e02dc36c860f0c2e0afc18183288ce722dc39a807100de0bdc4588672863f22dc5c7831f1ed535de45b83031a4535ce3078ccc9ae30c0c45b4d6f863638ea691c8b700de01b40ef8d228c4b165c3124d6b9266450a28ec51d1fc1356e36d865c9a971a1423e4d478b820f7241dc4c31075350605686170519227e44f8603127525de039806f09b225da69ec4df02560822695c06f00da13640bd4d23824605ca68fc8812275321e28d9180981b21d441f88710a3612fa4dcc9b91dd52e56038806d0e4526e62c38ef0916f01bc4dc807105d622da5c7c07100da36ba2b2c5510b2215924dcc2f9116d220634a88c48feb0c6418d89b88b472204606901f059a1a143fa812b1fc60c0c291847d00be00d444e8c6a8b2b16542d18bf90b5e2e522d1c5a30b2e2e3a2caca4914d216545364881981a407c16686850fea04ac7f18211110130360958303206a235a55ad01f0d0a04ac606420980da08224acc05f18d523ee2f685f3052e4972162cd2b058a3692440cb7f00691fd6165901e8f3b184c1b685231ab51aee1b2929c89bb16f41b484dd0d761b6436d90488eab19d433b84dd19d517663fa85d88e77013c04347178c8219247a74643812a395a2a3c289010d1226272841196e63db206bc77501ad04e605e8fee80070144001808701764282042cf8d074e3e6a001c547000602142448d3d1a96057c68f839d03da1d5411480cb0822107c321848d001a04e407380e50e763b043ce8ebc8c87190c0738d228c87107c32185491cfd10460918664801b220400684108cb7022c0488dde8c87023485744899aae190c8558547000634f40b28d4b02be02140988d1f00a207b485882290e2e030406580cf047e321c32d8f6f01ce059455a88fb0202410c2808edd09123e4a47dc0e71a8223ec20e8f6291f7019c4ac90cf01fa429c47d8eac9a83023c0468e98956b0594098871100da0d2c6a3803501ee04044ac853f1569196e32d8f4e9a47039475f4ab5811e023474a46439a9634f40b28d57010a04c42a3800303da08a464380cf019642c43aa815f073a019c29f864319fe023c79246439e8e3d2c2448ec28a8f34f40b28d5703da08a408c80cb0246063416a9203019e057c29f87172162151c3aa8d411a462ad43218eba9a4734f46a581651a8207b43aa87171aae04ac16a92030a8e348a55acf29062a3aa2321c3270c851e763ce8ab49aab3b34706819b1d49352e0b38d3c9a8b1ccc3bb835496d31a2c3468bb892432484739465b9a8a3b1a2f2c08d0bc902166b5808503da196c3aa8d57216208a438b82dd019634f40af81651af219947368b691cc60c5472a4b69864e3994321c64316d235545b84c6381260264207465b810a151e0f687172156196a042c08503da318c6ab82290196033c6b58d6f0cf21a8429f8d4b0a8e396c2a58e769adf35ac4af8d569ad7355c6b3c14d2209257e17c82c905dd151e2948d670a8e257a231c6c708c5359e2a48e5888c71a1c230c46308c200d26aec4c914a535562d08a3a9a9f0c0c1934d4b82d6422a6a3c41d0842106c7c54d4589123d226a0c2dd1aad34fe5b191f516e130ce0208c329a7b44146ab4d239e763dd47b686450499347e6ab91050232014403681ed045203041ac8034993f16f464f4d1d8aae18e2126cfb117be12ec5e241eb83d6093268dc60b0abe09442f74d19a55604d268bc5bd04d12bee3448afa803b118c0864003879a3c0c019800300390ede07383b1076d345604b8d6a9a1b3e1479585d51efd33fe2108e8898ab032c05c81c718aa41ca67ec0f90082352a60bc1110e56305a672cce5037530a66388c29018a147c138922c99ef0d6414d4ce5a266072a626cc25189a477210ac6150b760854767891e8e3b104c38e840c83ff09440ff41f989be07e266bc4df19ad33566a483650b8d333e34585ff0b1133060e6907498ff31fc4094c9f86ca2a4a64dc4c91a65324e077831293bb1a4c2d086a8932b27742d08994842b08542bb4c8f849e17c2644c5fb1019321e3508c86842b331c10a857e990f08fc259491581822452640c42721d531fe3da8d3298e719243208ec698bf145c94b4c599682188c5a14c49963617ec5924c3f8bd61a1a61bc679096519f624e8c770cf930a60848192904f113c299848e8253148c614411b823604a401a47598b22) (ReplayFast.packedGroup 6 0x18ec16d447f82a20bba1b7c52308ae213408d836f08fd142e29f81cd0a15122e206848b0825079e0f3847c9487169469f41938202064a068c439052603424acc12b03f11aae29786aa923f043c882401d83160072323c52f0d1247cc323876889ab148c1b184d4814714bc26180a28a770b2488282f90a760b6241ec5170a322762347c21100690cb657a81e983d22b541968aed0b461a444de86ed15ce146c08f868f05c6180c41e432d95aa168c196468f99a22044417881315d6247c938891d0c32394453b432d95aa07a45768ae70d1e334428b8813123a29dc0ef832c923b0c646fd48498a5a24723ddc0ad21811ae63778fc48a4b02b429241e983d2168c56a41e995ea00240f486b9023e2bb457386ad10262bcc3dd89bc83d300240f48521109212e456a81df02460c0c0e182a302f9212635c8aed15e62b9c2ff85171e611ae642486b892931874143484990920c6454f8b390e6b077c39a4849801207a408f8aed15ce1ab440987df06321b3c3669007069a29dc0568da110922bc20f4caf5001207a408f894883d307a435cc31b137907a60048af50d722b54521830303d125265798aed12922562521c77d15e62bb44a48f1883d312e40ef8123242a05f40bb8721039607a235cc6b915e925de100810f1fc51ae6896881315da047c3e487b50d9e1b345738aeb200e0c642268d330a4e0d3453b810f0d7125662ff8f3092932b9c2898aea928b428c12c494186863fba49dc20320d124e628c8afa92670be448a49218b422e2248fc51115d5246e3018ca2922b04ac81a4911821a0a6401a490f88fa210c22c84570422082c01a48df81763f42292c525194211e422c81d885a70b4c4ac4015802a3452231c01508c5118600a84609193005449045a3802a168a0f3c01503cd046e00a811a842b005410a48c5802a24523c2c0150f091d5e00a875689ff005427f42ab802a0aaa1f6c01507d910ae00a842a84bf005412f421d802a0872156c0150559230600a8cfa917f005490548bd802a331a420c015108122de00a923a916300547ff41dd802a077244fc015121d15c600a85708df7005437d4891802a48b2446c01524450b3e00a82ce91030054673487d802a247a43bc015188921d600a909690e30054632486d802a3262431c015201514ee00a853a90bf00547e34859802a3f22068c01501a100d600a8034909b00547d6484983ea34d241fcc670a1120f66078a768fcf40543348ca28e6b048c4e346d58c2e1fe235cc0ad18ea07041f191708ce7180c2fd8a9c81af035c46746438c2e02b414542878dfe17fc143864a81af035c3f343f184021c92160c5ad0b26290a15bd11f01da0b02141c01508c2484c01a42098d0e049600a86d4818f182480e40c582563282039c03f01ba340a038c015025a48fa037c015015a350415882b70a4e271c0e0864300f60fcc1f8891b005e30ea011c0f31c31005600a8071004622dc27186fc804722dc00a8305004501b62c892288047005401184e3116e406c00a91ad0d71008e00a86b9116e406c7ec806d0a5e008a036c0150d7201cc03685bd0aea22a44884023916e005480d89411fb2163c37586b91272080449d8c0f0a3e227c39a92291291005e1998352802b008c45b806f00da005c2c78283018a21d434a84c30d4e204c3da801503be2e3c0878125125a21c200ac283002e163c062802310ea130c34a86a710261ed400a810f0256303200ac283002e03140118875098620f445b830300de01b40bc801509be21b2062c0230412218a05bc44b1049005e0118891002e01b403980b70fc2212205bc07300da0f7a00bc673004622dc06380b709720c0c69180c51a7a13648df887110ea112c34a80171cba0afc012c2130c2a232200bc8b70606348c011883f0d1219cc00b802510fa213444682b510be086418e86031fc6043c669484d8b4a1a9c66788129093008c43647bb8bfe38ea339c06d00e6031433983df0506008c3dd8871099220f445888628f772ad445b4673916e0c0c06284d9004621d41418695018a21241e7834d0972008c69184df10ce21c46b587bb10361a9c1b288b70ce621f2424c4b905060314039806d07b6137c26c883d916e163c011887110ea1a5435388130f6a24b4087893d10c51cd645b87351ae5082645b82f7041119ce2d2888d0dda361218fcf5d1e16161c7b742838046224211dc6db065d08268c8867281931a1461b40c5804648aa04ec6e51e19008e0118071916e005472088bc804722dc72080c5004622dc1818d23031a027426c80c90a7e2314297809d0412058c14186db116e0c0c197809d09b212e469e8d23073a01c40368f0d1b22213411d90d71aaa2122104c09d11be12e445b83030506143c037806d107a05ca04ec8b7060634f4104809d00e601bc6b08283019203144a24209916e0c0c036806f02f60a0c06480c5041222c429f831f0a3e24e2104c8df116e0c0c104810f00da01bc0bd81d31a7a0a0c287807310b23584294854d1996230242cc88103a601cc038806f00da3d747858d8f1cd208ec7c7848d118921360368d7d1a550a0e6b88d3d0505210e6a582de864b1bb445f428380da01c445b884305060c8c192886f1aee25dc4998d63002e009442682190aea02dc0578d2c909b01b403888b710860a0c191832510de25dc6bb89331ac6)) (q (ReplayFast.packedGroup 6 0xd348328d2a9ae300746b88dc98bf62b726e3c12b144a1b342a990651fe20d3410085231085085687a82149b8b171c4404dc386be2242440cb7f10be22026e0c5c724e5330e0568cc294df16ec2554a6594ca17fc5374dbf8bfa3ee26d3cda7132136f610985949b77224416c40239a82008c3214db985163de41464daf8b76009a44fc73f113e01ea6d3c5191e6136962fe85f9152d366e3778c0e9aa72a2c5a282071681343e3188f6e98cb08041a68d9a971f17f494545959a1e169c5c78d5285331a1414c41e98d4a07a2160c2c10b2930ce06d8c32904f1a6441347db8d2e1f6a1a4c681069113f606e84fc854b17e4152488196fe22022b2c5ff0ac91d562de875484e3147c1384b7f8ab2319232dc08d0cb52da63448b6888af115c5bf48878a22221a661c5171985368e03290929b3f148c94847db8b521f6a217c45b085d12a6071876086930d242544c498a3e49ea152c5a105491f962fd87e4885743d421545718ae204b258ccc490bfe17e458c4d9b8c8647ec63a49df8992130c4ef4d9586360c644d549b586320c6c4da4d8f86322a2a6bec9bb063a29d26bbcadd0c0629d26b8cfa1196535ae1008fba9ac7145c57e4d618a32279a6aec5110a3227ca695c51913a933ae28b8af699c714644d342998596046c14c8890908b1464422423984723cda4d8c319063626c24f1caa5063a278a665c31b063226da512c31b13a90076144801d0b3216cc5124b218c3a30d200ec01d164113d64c08ce312d511ee1b4847b19d6156408d444f889e14cc27a467d8a3e19f2622c5170a322792590c289164228a261bc289163616b45144b9f8a2e14644f44b8b8d2a2c0a590c5a116412be60be80ff02f5222e26484c317450486181822e803b007409080211116085610a821302e2046416f488b803a34ac61b467b83c20ae479144758a2e2cfa1edc4c9173d0f5e29691a282e31a0c16582cd022f21f466f401d95f211d430681210042163c29383650ece393c445867b0d0619d445e8117224205c41f083d702b200747fb417189b205c41ed4af988ea40dc61b447588ea048457c91a106d21a0491749b386320c6c4d94af9986e11d4090858f0dda183c66590c68f3b132457c44758f3a04842c78b8b08ea2e525c5c79d0242163c5c5847588ea1e9c2554b8b8f3a128c3488c5f17151e9e02b87a6972b31143528b949aab199416d479d8dda04842c7860f1b0a195c7c882b908661c74287879d09560d94504d0d7081d1e76504879c825b0b64170812d1121352e03882de9a0701c444882da94130c645044ca3863229d25c5c995194526fe28b8519137d29165228a7f0bf62a0a522c5fd0c062c624cac79720fa2d823cec79d141226542fe8a4495df44d48b04aa78dda0ca254dc127112129162648de8947f2a9c55285fd1769283628c89c494130a2453f85ad1411265614491e915ed1e761448b190b5a289a090ca4b0d4a2a6c09041e795e217f453b41218512079c5c582c102422bbc34985a1107a28344ca8a45147e0c7468141e78042163c16082131d9e49dc8d586830ab2342c02e811900690486291860f0b1e0db43ce91ab0242079a4cfc31d133d2e4601888b69717167c2db8b8a948b29142d08b9097170a245124a9b804e0b02339c61924e1116622c885e874f19cc54d85fd171501d603a83a707623652111c11b044534fe18c8a849a7b0c0c45b4d2d86360c644c74d2b8b1e0aea431c6ed06520cac0ed886282d3058c0b4832a98cf1854109857e8e2303fc3884c6586be4a720eecc650b422ef20e1c1dd038529ae6338a6a88eb18343b383650ab211d2693c36d2539191e28c864687b70f6c92491c51212103c05e80ae9a4b0e9c73e4d038bfa328a633c5f90c022b22632ca510b32294a61dcc651aba166461d4c658b6616842648bbc9727083c10b884d245d2e3e2ac8c6485130a245258b8f06ca0a245258b8f0b1e2e4c2554c0b8a2e2942600c51714a528667d58a189727163c5c7929d0ab2340a535cc010bfa2b2a525ca4b0d4a302c52385a11725292e2db85b10b3e29aa2bbc4c9149511f608d847c83cf163c69380210aee1a0433d867503cd0a265c7828918cd34567118eb103363b5a11ed0b104790a2630680210b1e0be41448217041e34548b7835b116d0a2617c858f0af20a2468a4d2386d2461268fc2fd02820baa68ac0210e2204f445e4d038042331a23ac40f08ea43a489447a7815e435c3d34cfba492103a673c5a309c9334e07f82de9997412c32b4ca188ea440c2074c6785f200845c78ca106be0dc416792330d4a183463384e519a6332c09e885e9997183401082cf19a6332c08c885e99a700842c78579110219d409e82ee999705e46498176998f083c3c24ca1971e163c30685770cea1a0c0108ca1117a04f48bf4ca1971e163c10b9272993325b429f4c678042163c693836d0f3a15dc632c55b02353176573871c971f2e3c61bcc370b2616b451b4b9589922e549254c458b2616b461dc4c914a130de5af85a11469128e18d84a2981b00cc00f8218972b16845274b8fa4ce0bf4376822f14830bdc276893d12430cac0e885ab82960baa160c5ab058216ac4908a4083fb07f42f84b8985920bdc27681d105d92bae17b822e95cf02e48e04ab59df220ca54fc3670156103a525c4c314952a765ce8d248c77) (q (ReplayFast.packedGroup 6 0xbc481990190cf2409402d812104322e6c01983970652163c14e88a914710bc618583030dda0ca418585b912c60c0c4bd8c6b003e0e5c81282d30d660bc4100858f053a209451cca7701ae2bb24bdc30b0dda05a24b1c303045e0c2a222c73b05c10c2e18587e1088a328c2728c5506062b843f0872106262e0c05d80bd180e18dc38b47e1860625ea2cdca390b910c2e62a844519460c2c4b186310b3600745ed8f9d23f21f845cb459b980e166c5cc4c558616171a611d01102f10c2e22286a506152f6e3188f9d171e2e5a5e8c2130b85258e4b184e4973747ac1ba4963897211144b1444f8636113a178c303127a0b240e8815105e12e3e7c18b85876636c25c1c303003a1a942444af38e42324c6a74af182c6104251cc303147111162228af117060c0c5794a0d941a0c9a5c1c4450d4a171a5bdc4e516e62c1e1818f6c95e70074352841095e3111435284e484f309e48c54ae185c2013c0af808714db03c46a74a3985b20b2c1708c57024e370428e835f08a622da506c17b18aa308a45fc8bf0676083c1ba497b8dd625ec2eccc9321cd0b162ec88ce800300ec01c800080eb01d416249db80ba017c170497b8dfa059c17045d59b5636042ea8db692a7456c20747e58fca0ef41d88d888fcb364c1d98f5a8cab2f4c2998be68937126c32a459b8fee18c42e3859b1f391c5e38b8f9d0c8a3d3232acd9307523d82326c683069516d608d82da8b3716d42cd8a6c8bcb146c28989f8897b0c0c28e4445860611145b984e5097a17945c2861d0a5e3dbc7b58f53087214fa2f2c441097b13945b98ce9020e2e6c5038bdf178a14bc34c84bd0bca2ffc578851d0ee60c7456945e588961f941a78d24888b0c0c37584450dfa406433c82db021e18c47ec858f0bca17e4220883d1a523dbc67885c30426195489c829d0c9620045c7876913b625ec4ec45e586061bac37e90190cf20b6c51c8fd90bca2dec7738b831edd179618185e51d0215d42e145e5898e13045d244458dd6283431886eb060619344a98d0502d2250c194888d05b60b840ab81e10cf21af42e18213057e033c2208445073234a47368ea91ec617947b949538dd60c0c57086eb06061af42e1894302c605b40f082e10aea084c5798329057e033c1cc8825a2f645a4698464d8dd60c0c6568d0502d2250c29f82db0186033c33c86bd0b860c0c0b181e105b60b8412f86850d060b34326885e8617254c1858c648adb3d8c78885851ee90c2e2b688250616330a2b6c5a3104a0c2c5e184bb17b90c2e2d1901b06162f6c25d8bc086170c242de901b0b460c2c2ff8b0686170c0c25c85a31ac2406433c82db0dfa080418485bd0b1e406c3758b0712860ca40af90d7061615b41a68cfb07b12c1e5da84bb17a120964128b07198748cc5934825960e2f742d18b071786112c5028303198611645788ad1063a335c2d18bc30a362092661cb070606378466b8cc31409335e0879035164d330e2d18bc30896146c18d8824960f0c2427185bd0b46358418186eb0d7e33a4819901b0656074c1858b07163238ba632c9530b46319465b8e35178532de2d1901b1947328c5c084bb16f1328e7338e1698cb258c5cc8441180d2cd608c888095e314748b549638dd60c0c4b18fd91d362b8633c816905b5258e375830312c6406437e86310cf23dbc16d85c30aea28e47408b969473057c87349618896258441249638dd628344b18af0941b05a449e496388822c924abc6eb02d1254e5b78b6d12a6255c1838b670c623bd44b18b4f097614bc5a18f7319ae14da4b1cd1716c228e42a287da92af254c59a84c709822d0c21e8b4e92a7254c18384e31dea343a4a9cb3508822db23d4c7a90d51243e4e785151679212e425884f0a2a254a422c271059d0a3e6a08643051e443a3d0c695098632ca333c6f515f61e84333479d840215a20b7c16f15c110ae87a889d023237120b7c16f0856100c334c51715ad07d628b8a7882df05bc334895682df0074215816f03ea33ac28b8a791b7e287a0fac01d0d5a204c215816f0d961b3c0fa8a0d19c636fc6d341f58256115c3ef90fb053232dc10088cf15b905be0b78669137e33ac34881f48cd310f409581f91f4105be28786ad0cd2204c095816f0fbe28344228d35069a243a334c6ad102641843ef86cb137e33ac2a98ff118ca34d228ec89d21ea084c8a482d9024e370a215c01d0a3a100c2158ca30cd21e743498afb0bfa258a334c01d0a3a10ac6518f310bfa29d2215c4030d4a22740878119024e10ac1a68365023e1ab440987b508da2b5a28eccc30a3a00743348c891b9519a628e801d0cd1330e28e801d087a04ac0fc8fa10cd33724798451d803a328c28e8ad712e6185c661866903ea2b7228ec43d02de14726e6c6930f3914768c789590a39372e2648af69ac3145c6b044038b4e04ac2014dc7812e024c87e4d71803a20326aac123113934ae04b809305152276109861705be22743419082913b084c87a82df05561a0c73044778a3611da446cc711aa907d60fa9064908709fc20745258d060b34165857d06be0dc401a4373913a210c1b9888c82df43ec0958457053244844e3816f0a4911de28989d288b3084c87a914905b20d6c1b5889086df169c946836f08ed100e1b6859508ae1164201451d803a04ac28e8fa31b8e35c228ed13f0a3a) (ReplayFast.packedGroup 6 0x17642d186d90db62e6c20b401995c2002600c8d790011006600c873500110096096820b0422340a00cc0090606009400c80f5004e16e403a40f5804a406c2298009060600642b880311b89006600491b70032114c0048303004a077c09192150bea05cc1978013093a1b6c02b81bd112248d41fa92308033006481b80088033002400c91b680eb1a7474d401980320b5416986790fc20c0c2e18e9b00e900667cb8009804a406c00492330049002618180090dda0ca4004828306060ad422987fd01ea0b8416d90d7003103d600482b50c1e1bb414185a322ba03d402d87fd081e0bc42da40f580120ad48ae82830ffa114c18182d90033125c20740098506168c1818019044e1ff407a82e105b608043418497081e015c44882710b8e355c94e886f001231ac3278b8d0c2e194c2f988be81eb171c18182b91aae21bc02d87fd044e03d419c880f041e22da07ac05b0606103c11d821301ea0fea11dc23b0c9d0ae62e387fd044e0c0c16c8683092e4a74093832d04770ee443b81630475089e04b809308a643fc41e40198506168c1818019044e0b8416d90d7092e1ff420742278b460a0c00c87fd044e435c02d82b9081d006600c80930132114c20790f5101d0ae619c880f1fde084c8c642278b8e1ff4181802505b2089c34182cd0596125c4408127116e00243278391081e302461c84b5144e34341d985d485070c0c14186ed0652168c2e482830dda183c181802505660ae43be90d706561d3412f8757081e230e2ba85c48efb009417082d90d0a19e43be832a8507168c2e485c70606230c16d82cd11020a0a45fc9e1117e289c34883731f7632cc18d899c9187168c2e485c7166a0a0a45fc44114e50a0e2e383030505172600c802d08a64a2487a85c906ea01d243bc40d081e1b6430b8953221520f622986172329089e16c82350596089a3f0d18d181a3fba3bec163029612ca3a6c74d05b61a1433c88d28e9b052c0b184ae892f276c24b46719a16084c34192768b6b0ce44158fef0cae46321dcc671077216d2359c7fd21ba33d2338c5b50ca70ebc1dd8d9c86e717ec2fc8a66843b08741b9464f83d22922012c02502460c0c327802505c21c8465f464f804a230c67380250beb0c0c0ef86708b6b1d341d88b84804b168c012459b8e5a41e467a45838e3e49048eb43a9875235d22c0d0ab06510fee86b910a8507126c19641e1912216d20bdc5371079021604285830b0a3d8a042cf070b023c42012c025010a1bb40b4c30302f5021601281690606078457087e106061764649805106261b6c05a8ae709ca2dcc76c80091526083c45b803106720a0c41e808523be16c45c341e1804a1f842e341db9eba0e7c7ab4025804a0c0c1fd86b3004a0fec3298119024e0c0c0b486050bea07840ed822f0b360ab4015928f043117d678d80248b37258c04b888119150fee1818169004a0fec276912b1fc60b341658127251222dc2cd81e103b60ab4319459b8dda18146bf832f0c9e43cc4b143fb8b360c0c3768f1b03c2076c272877d00b6046419483030c0a0ad43278963012e07bc6458877116e0fec67a459b860618142cd912b1fc61bf434182cb02c624946bf864f21e617ba2cdc3030dda181478d81e103b622fc0b186bf0cea17d42cd48bf8c0a24f481292890d06166e15685ef20ee314a244cc8b12c500960128169060622fc2cd8d49001212222cdc0250b3622fe0128fe312ae1bf21d4c3a91e0d001600285ee804b0c0c012483d90923daa012c83d128625ec272816903b61df402d8119141200941078a93117e307c67a8a0d852e094a504c83d128600245bd497b860625ec41e894302d22be45b98a0900122c1a504d28f110126f64b184b5000a15747f3497b907a250c27249638bde17c404c812480eb01d41964943860a45547ec42e38c020b8a41ec5c7107a250c18286eb0651250e0b4907701e62f4461691d70b85249618286eb065d20f64a185c68e9b3e0c1de8d9886170c1494f8e9a83cf01741ba416986160c0c0b48ae106061bb42ec416982d20c0c18581e70d6713b416c8679124a1acc18182d90ca61a0c3a68679124a0b0457846b39afe139450641e7861605a40f3865386061bb416d8679124a1aca0f3c16906060c2c376805b0232079c0ed81e102c6052c6378b73045e0ca485582eb251222045cd82c1171e0cb21d3c02111020b020f3c30318a20c2a0b4c30306161bb40b4817b8bb22b820b4c30306161bb41948303074e0c2c276928905c2049c16c82cb116e19fc0b4858f056a194c3278227199a438441e817b03ce2dcc4b18497228e17124b1c8a906763d9241ec16909c91df681a8c22874f0c0c1d38aa706150e9e0b4830306161bb41d386b3a06a0cac27281db1845079e0a581e6874f0c2c18186ed22620c2c15a83a7215605a42c7830303cf20f41758af514ee26f457481e7063a1e821d3c30b056a016c17883a70e5a28221d3c30b056a016c178830310490bc62ba8b9a82d30c0c18586ed05e20b840b486fc84cf3b846f982671df50bc618583030dda0ca41788d61196e0c2c2dc8303056a1acc8128c6b136a0b4c00f8943072e074c4128b810efa0e9c71746b386160ad41788d61196e16e418186ed021e016c10c8b9b00660e5c3598b8116f20e9c4b046b38dda05a445442f184020c2c2dc83030dda)))) (q (q (ReplayFast.packedGroup 6 0x46e2b0811b0b4a30dc08d801d0d8a16b42c9858f0ac21bb43aa82bb025227843488b950e02267c48d4195a2562a6c7f1411b8b46065408d8121225a206430b894903fa44b440985fb0d162e7c2c441fd832a046c090912d1032185c4a489ca8237046c0ca8299225a2044417856105660c6c0fe42b38eaa39443398b108533046c4e441fd963214644064195823615840ca8ac303fa44b4409868b0a3216220fec11b134e27243488e831321065608d912d10261a2c2b08755032a23745228588832b1d54896881311ba24744d3411b832a0c6c0ca86cd225a204c3ef86f9032a1b34004811b03fa44b4408882f10261f2430489c324e218642f683e3061e33820fed12d10261f7c1fc851f1d2209c40fe889105321a042a7927b227a159a14cc15d1582094423041fd81560d9c6d0411ba25a06540fe800908a6046c18e86cd102220bc40987c90fbe29f437c8298823744b43668811105e204c3e487b50fbe266c93886190c660a642a786830abe159c10082df021e046c64d8d94853349c430c86330c121b143528a790566112426882990d4507f60fe81950d9a0c6c89688130fbe1be456083a308b6186405189f1135a459c4cc41fd832a44b4408882f0eaa07f47288619063649c44e146f98a9e1a0c37c8566856729e42268d9483fb44b43aa81950d8a18243768c270d9a0c6c408882f10261f243ef899b24e2186462982b3154243241f181fc954319ac22685671356080c4cb499b935e266c6af89f494f349c425e90c8832b00240ca8a7911bb146446e4a79937e11561fc860908aa13441b18aa12486073464c4195832a2bb4111c80d0bfe44b440987c90f6a1a4453c8b131396088c2968afd2276437c0cc8c9a95db20342ff912d10261f7c3ce8ac10746116c30c80a316111e761fc86810a9e1a0c624900305be0d343ce4ae98a32454a4fbc5110a3227da570c5110a3226ba46ec5111385088e291912d102220bc40987c9162623744e592710c3218cc68d8223237a2c2253cd12d102637ec40685ff15090656362912d102635cc2878dfb14f20ad40ca4a79a25a204c3da87c910361f643aa86c51ae6148c4d38a7914fa1324563cc9b124606648074ac1874633cc30c9218933f267c3804a97869e2a5a553c2891019284e13e816e922331fc35646678d12199a47dc5a314a521de3038a128eab1b1c43b434988660d2203ac55d00e913763aa84dc8c8f1a64323445788ae2442039c06500e50b5636288fa80db17fc03641c398c2070a169c2d505a529de889925c9427033c68e483f812a30a22edd0610bb51d6e80992708e03284c2c98a148997132c3804583828e0bba25ec619238d0f7615289b2844b05140bb4005844a00121b8c24723ad03361fc83a30a3e18e421c80cd107d07fe56c8ad506fa2b7a0bec17d02f2071c0a441f7815243d40ff868303ee0d7c1b841ff87ba160c16c84bd01520b640ff84848b0729bc00444bd85f205ba0ffc35f05f2155c16f90f50b0607fc51c43dd815212f413e816f0aae1a943ad40a987ba35e4091921506062a4416f816f0cfe02a22cac6830ab2156c6a543dd84fa184c1ee800906ca0c0c8a343dd82de12141b2834d0b2a29dc56b83dd09962b521eed12d15ae204441788130f6a05840b783dd08d211246ee8ada952f132c0b04a91a51e114c0b74a778b1e352400e42098d8a0822532c5bb23550e56128839492f725ec51e437386e62992536c15f07bd2926947885f0909289e2d48a068eb7184c513857883d71d6c0f5497b92f62dc251cc119024e00d2513ce6f0b8d28363008a09854209ca4edca55177216a45e249bd9e62373457d497b85422a624abc6010bfe284a4a9c68107da15f2492c203065106561818194921f08ac6ab927891a72bfc25d8b0a917f33542424881841e045a2bbc031022d12262bb8a5b0976295208bc8bd022d0b9e1738488902f0a8440b48778a3e35ca41ec58f15260072410c51914091f8618d89d6859b37842fd8e3883b32f0c28d8a0481530b7c30485270d0a19e434182cd051a23ec05483f903b11e4e2c783288f072e9c8de8bb08efb478437a43718c261a0c44883710af915ae345856a87fb0ff401a406197b212ec5df403d807a01823abc2ad0bdd0ff623083fc8643049419080348e9b48844424721a3723532329c5510b15172621c8638865f1724197464f97ee1804560464d8c9a18043018b628c9b2a5c2ff8a908beb1a2c3c145f39ab610322f2c60f1b3d17662908d088bab26ec56b8ad9190e2b922e4c02f24a1004e0098ad30bfe2b1a2dac527065516ae18c8a98896b145c24bced31de511e6342864c850f164414344778aba0c86190807487fb0ff41a5438b86820e2c31c43dd9376146c56b43b98bca2ec428a89ea872311dc487432f8c1230e450685ec865b138423c86db0d7d0cae3628820851b2244190828c86531a2c71442b99fde43743fe80cf03f90a36341807511210a0e138851f1d2200d211dc7f71ee5089e4028937097625420b4d077137903d61298004814b16ac193407587ee30e2027c38d07b900660528506802718043018bfe80130c0c00480190546077c0b4812300250066004801915e600240b486d905c2451c0af8a6d0b9d0066004801902d21b64027872119260c9a027c2a305c20a340278fce803300243c9801900a2) (ReplayFast.packedGroup 6 0x160628789e10d8e184c3fc8c5e897b1a7c17d86bd218a40ca197c21324ed0ca62de800885cf2dac030c061164509e62ab851f07f2116c19741c38a5a3b4425e818480c335e4501831b04f218242c08bf90d1613b4148851900c22b34645821905ce180c17f86190ebe2fb40c186e680c309e42768201127a043c50186090a320a4417b858117f20c6c4be81c300c2301493285ff24660ca2030c2f7052213b413c897d0c12070c5df893d021e1d549198d7f17da01840e989ca8b0309e44be85570c12002449e82f709da1d9c4a34279927a0bdc27682790b021fda13cc4ed05ee24f413c8c0315922b341248f290c62160637685810cd52b2611782130c6217049328f7484f324f417b84ed216209e4052416b9926057c0b582e08c8f1c1c5ba463f8c8e18fa237c68d15ad0dd62378374956b19042234aa1917a4a7254dc4e70a6d1c76304871c8efb32448ef423d89b608f2196c12b0efa0cb254bc601236924561838914844b136c1124953842607da471c009166d21de0048b3090cb080413e483580122cb23bec6852049000600080788cb301ac0488423219d08c61188d2e89671c643d187130f1a0ccc31683550c7a219214ac6d9052912be25984af08b63fca328c53502dd18be6c68d9109de3542302c1ef04a641dc83d862f0c0a19622e4c4c31f8115962ff877c818f145c57f407780ee2ca40638ae480ef18f42e48565139a194403b8a868ca318f42e48565139a0fe403d4639889619422e4cae507f2015c004456596522c742e49003069a159459145c98bfe1a2c28c87c506361d72066c60901990aee60f887720e10a1e30d828680af0d9424285570ece184c31c8c1f017a0aec20780571a85165622586970a2e14bc25d8c350dc6448c41988350f6a1f04496848f009232f41bf8d4480ef2b940048a2b0d8e0ff4594859500ee2c741728b2280ef28ac59482a111c6184c1b28953164601dc2e48b268b2b238c1008a79163a16543098e6e952b1cb48fc840c94f3080c515458d8b2e15442c64a45902620443e4882f14f108f634e86c0800b42c4002823c945b0024516487b89063b32316c39f0c5910a684a907f091a10a443d42c3819602e4161498d8a3242a24b8c0cf236124fe07982c2925701940358d8a847718c429b8b870475212e010893f125625c44258264909f092c4c6484b909e146c425892a948740d402d820f0b061bea513cc731dbe191476243fd8a4e35ca1c5c38b07f9251e10b8119117a083c51389470296353a513c97f05d528661098c56913f227c81a414786d60d6c0a3887c918b02ac6dc45838ab20b3a168c5bd22bd0b3e35082cf0b0600d20a3c14705a2231411449f18c2a156c106857c8f430a8c207463f8f4218fc8bb49ed8d8e147c36a49cba01e408c69942d18d420b422e4c5570b9127262a18f1285ab116c16a49ad8a3e0fe492849a78aaa331216ac55705a926961a68886933f186425a899b8aae0e8a4c8c6010b3a18844c842dd8b7a0b724ccc601132342d48da497f83da08f24b9cda5152a18045b64949943218042fc8a16928f447c0b4492586b2103a491c6310fee3d4248ec22f03a119ae89882ea86531a2c19486f50cd615443db8bbf00c211aa48dca271349242628b8bc491ff145c5e148dd8a2e2952097c73f00f60d341f1812e8a23144485f489f8d3e1ba435f815112bd210e818884189c600223cecca51c5d0b461688ed48eaf18241c583f706951c0631181848df31a2c2ff867283bf077c8f146e3956a30d2339c69b0c4219ca351c4c70d2e0df42978e7c85ab0fe416a46738a5e0612333c4e12061197e67983a302ba490c57381cd002917263048cf307f21722328c68b11fd190e0cc914c8bab145c371455f8a32144426189ec882b145c2af41e18c0a1d5a0e1c20b038607821aec359056301d41fb8842853309fc27f424f823a227a0f4c265128d070e291807506ba0fdc13f841480df046c0f480ad0baa149c29a816f0d8a01ec04c83f307ee093c15886511a36070c038806e849f01ec1fb83f3013202b42938d411d0a093c0e1c20b00e2070a0f4c2990a6a07a214cc535053117262e485ec8bab14d40b786090d8a046c35286b8882f0fdc01a41bf815a182429380230c8635044e381bf049e094408082c31992197c20b455f8a222cf229ac11b09a3158421e44c586322b2221ec1230606077c90a91e3138e31aa15dc60907e62422159cf7b20850ab678f807a8447183c376900883f3180c49241298306248a063c6ed018d046e3528561023604a452182ad023605bc36286a502521bbc7e9850f181e04a408d816f12e6088a094c129023607a62d68a1c82531a443548811105e204c3e482b303d204a408d816f15b626ec45d8cb524e218643198d1b147207e40c190df15ad04a634886a903d220443de88130f6a046c56d8ad5152e04a421e8ad68567046c25181e90d221aa4409811b227e37ec53a41e98d4a046c0b781e908aa400c1a682b303fa1752159c11b02de400c1a68455023615846be89bf1aee199a0f4c11b02de0ab40fe856103d21a4435488130fbe046c56c8adf0aa2046c0b783f90c1225fc30c879d0bd90ab608d82998d221aa440987df15be29d46af8a1c83fb0fe428f8e910c12116c29a90d319e6073420980a710820ab4647412995be2b641be84c5104d)) (q (ReplayFast.packedGroup 6 0x3c5ba87150e061c3412e826b04c61e1c3d18ee11df6201c6578f110b9617a47ee8f08820b02d405e83710176066c75b88751e0203b46ba803d1e16003c5ba87150e1a097413582630f463b8477d880700be322c6578f110aea17a4082841b1e11066e01e818f8a963c2a076c03d1e1603bc06cc54b1d6d029e0748df301de3adc6908e3f01a602e404f80ed032e066c273818f1d0d00f619080a71be608b4783841d06e2003c05e80b9017602d465d8d7503463adc43a8f01020a00f406c8f05034a3c246c3853d0902139c62640d9840202d405e80bb1d6e21d4780841d020a163c01c84b90a52003c069833301b22c0413687130e32432c3c687a318360c441aa9275088e1a6c32986c9192109b605a80bd017621d478080d30fd20a8431687af2196361c2408c1a81b300e4382870d21b61ddc3d187e9013e0d54223826d131900f67808ee1007a454406c41a586760f3c02f857522321d3c1ba8d871106127424a8456834737cc6ba8039082a134438987a51b66139c076c0d30172348404f8c250559005e5ba87050eee1c0c83f8039083a310c6348c1b1a42111c00b81a3034a180405b40a7845a3c1c1b8800f01a603a40768d751e020e247828059095200f403c80df00763c3c71f83cf08e6029c17844a9845a3c1c20e800f01a61c0c38687a30952111a268c481093a13f472f44a986e208b407583891e0a3adc0768f011e0e1074035800f0c923c3c1e784a9064e239a1c4c0ed1e0203a46ba8f07083a01ac00780d3017a02ec01f80790e061c3438387870f460e2431e86451e2218d42e58eef1fba3bec2f48f08871341fc60d848101d63adc0768f01083a01ac00780d3247a3c241208e87011a12a2116c371192a3c141c48f0f045a37cc07480ed01d635d44378f011d6e3234324924f0e1508b605e837107123c3c24c800f01a608b478080f11aea134424f8f1124923c24902923c893f108455a422d86e2325478283891e1e126414e864919560f2c6ba886f045a4924784438989320f246554371817a02e405d8cbb1e1a107c2a485451d6e3c2c077886d01e635d46f98f0107123c1c08283c907320f2424f8940820b003c0698f0f020a0dc21c4cf0d09d23c2405c80bb017a152475b886d1be6022c0778d7500ca03cc780800f0712097413582631dc23bec46884eb99fe3c421c4c0b9017602f42a48eb710da37cc0778d750072019420f80d3071113a62a48eb701e63c0405c80bb017a21b46f980ef1aea107c007833709d21fa4389870f21961e1c8ee852b07cd13a600780d30176097413582631dc23bec65785cb07d21e943c387070f562c04150844689a31ebc20ac00f0c8d0ec63818b74807b35d4391803d1dc10dc66188b00801f02f41ce800f1e160ebc1d28f0510523c1a156ce3f055a3c22007c371001e3c3c1de83b11aea3c140778325992a041e75b809d8a923c32007c371073a02f404e90790942126408387fd1cbe3c3407480ef09d6019c6f98eb7064a003c387409d9e22105404e44b58dca3c4204ec09d1e2110562108371073a034c64a927d1e0a3c241d980911aea05b4074815b1d6e37cc72f832500ce45921b8c32107510cae0ad8e5e864b34840b38e3e864303a46f980ef1d6e059c0ad8e3f19fa397a16acc8b1df50ab60cb819b1d0e040439341f58e2a036412e82631dc2234477d41dd82a2397a083cd7507520ecc6258f0482071a2c2ff875e81af02b482240c78d8a229c3b54061882a018433440a987f20aea030c1070152035c06384e9018e01841448c0118161a4c3548811105e2722063c0c7087a041a06bc6c707f9031e28780a90d8e0c94063899f0c2607d412e80610d96145c0ee8bbd22ee2e946b186a105aa44b406b8813049215542ed40c78152143c3638325133e01848b381f480c3040c03082f7018d018605481030eaa2424030850f1d2223740fa825d020e167431082e5152e1af4400857120c211dc10388fe8207041c28780a90d8e1fe4309843c81af145c5e040a983ea09742878511055a13b406b8321020614d405491d886430c143fc867f05b1035e0fa86090c1e184c56791db23b20a8410180d6855b14440fa8201055a18243078613159e476c8ec82a101af16a406b42ad8a22041c28782ad0b1e0c8408185b30b5a00748ed876b23b10c8637583050f9a3a6a156c2010a2200240fa81070d961b3c15691d90642040c896869110261dc419586ed23b6205c401861906e212d2195c10700120c8408183650a2207d4287832b20122b3c66f92a123b50c8637585bd103d0ab6268810683eb0ab40838735082a07d20f7c32103de0bfa23ac54323110ab623a82ad082a2b9223ac91308ea10540374475820e355423a46bd8a2e2ee22eac461244e00d2156c2ad122510566bc8106855b0ab420a45818d3e4822156c1070a1e3a44156866889d3145c50f42ad815a4424363869f0e4a0b2417d820b118200941fa8c74850f0a1c14982ac850f350437b8e84843f0a742744107937e2784363850f020e183c6668c5e820f1604083821f25261af4433421f928e175430b8c45173e1b2c2c0810705121a4c354881913c2087c143834d200635824a3c581020e31145cf862122ce219a35ecb9f13c231141528d610aae03322c0c8670b024a4c5cf89e10d8e143c35e85d50daa317a35ec2e51889) (q (ReplayFast.packedGroup 6 0x1c4c85391f901db005c71f848109423e0472f407f9aea3b84780872323f900e624080171c7e00e403984a11cbe3e043998feb21b61c245ba8d7502da03c201cc03900fe35d201cc0ed0072041475b4039802e38fc0cf8038820b120478380a11b6a3fac00b8f811c7d01fe2028df301b603b4783841d090201fc785810502a60362082c481020901fe00b8e3f02da056c75b8e5f1a4201fc38740ed89023c1c00b8e3f074a0ea4785840502da37cc75b815b1a42397c38990a71f0101ce1ce800f023e03b4039411f9e1a0e743968481001e10146f980db083e047c72f85cf0079047e0458017126238fa078cd211d6d03b61ce927d07763c2a075c0e303ad03a61c984351e1a45e425a40df82da35d2058c4350a81029e6ba894d0e0a1ca46ac403f807e446a039c5cf1ae901566b68d74807b35d41dd83a909423c2a015cb7501aa305200bc0171e16152c75b814b00aa3c1400b8f0b00560e7472f803d012602640108df31e123c3c1e983c51aea03c4783403d9cbe005c78580731e1a0154782802b073a00f4783848701620f4c6ba80a71b6a139c7f5925f1d0e140407540b19cbe005c785803d0056152c5368eb6807b00ac02a8f05002e3c2c2a58eb7007a01cc786843501d212046c3403d873a02c4210841d083610fc01e8f111e0e3c2478083c5078e3c3c4378d7501be1c1438590db0ef607d415481b71be503ae6268f0881d30154782802b078e35d407091cf18da3a1a03fd07f212a0e0c00881348073039401c8c2a80e7005c0214055802e3c2c02a80638a8a3c3202ac0551d6e057c00b80551d6e052c72f8d75129a1c0c84a878701d23a1c92f8481035501560c78017805613640b1816702a23adc6ba8e5f002e3c1c1e18f05129a1c0c3c385491e1a018c02a8e8680c710d412081cd1e1203ac29c4055929a1c0c84a8752802f058c75b81511cbe059c6ba806501ca00ac26c839d083a13f42468f0d002e0f3c02a8e87011a433c003cf0f06ee35d465d90cb0e0e2dd403c807f1be6001c43782350fda102c042829300c501566ba802b073a090478486590e0e2dd403f8df310de08d40d890d6802f054472f81631d6e059c6ba84fd091a3c34072802b09b212e41ce800f1e0a253438187050e1a425486d87a3002e37cc3a98e87036206cc120839b00a900ae08f81dd0336047c0a88e5f01da136c41a802b1e0a12040398333034501ce08f848102ce35d40158f05007e037403c87030f0e01cc783872d1e1206944248425053d06967838cad1e1901ce08f81671aea00ac782803f01ba01e4381878701da10a478685cd09ce147c6128e911e1209041fa8e871472023407e81e500e503b608f812b09ca058c0b38eb71aea03b404e419b823e00ac0cd8f04823f04ac0d28f0b16e609dc08f41a580563c14007805d034a1cec0d5c53709ce35d44a687030f0e307478484311b0e48dc29f41a580ba3c2c0158f05001e120485d86eb045a35d44a6870320fe425460d8f070a96129c75b8e5f0392497c0f181ab1d0d017678680438a8a3c2a015c04300ba3c2c0158f07074a20d42438e5f02960362021c12b00ba058c75b81511cbe059c6ba80dd09ca00ac78383a9083a13f42468f0d0086079c19e833f0676173478484e7192e197c61281cd0f0e14fc3d58439088e34a478840439e0e037427281a511c6096c2ba8ee124c21c1438390db0cb23c2420282411be6010c743425b9e1e19243208f0113823c420d2c60d0b7240042e886e908723e4202ec05d02ce06946ba41dd82c63ada0d2c05d090200ac78381a51d6e13f40ee41a582c60176240802b1e0e3c2c02e8d751b6a3fac2a58eb7001e09ac0d2405d80ba003c043402b80ba04ac40782ad1d0e00ac01780ff1cbe0ce43fe83971fde2cbc41586b31e12120406784191e1a497c27787330e7a0fac12d8974805700ac02e826d101d00ae02e8339005600a488a42ad825601744078101012a09b619c889110be0b62135c1ab001237ba116c00f0e75029e6da80a71fd63adc92f84011d0d07ee2a585451d6e3c3421a8fda834b3a1c0a5925f1cbd068e78383350e5a3c220cdc3b302ce35d2079c94d066a3e7c38240f1890e43b45ba40d381b6225404f40a182ae397a01ec421083e3c444588f0c801f003c786803d0a923ada01ec03d017a02e405d886d01e637cc78080a104ba098c77d81fb04a502860788713017202ec05e886d1be603bc6ba803901a60282078c0b9017602f44368df301de10546ba40eb89ce3072053c48709f9003e5738481001e3c140538d75129a1c0c83f90950f0e306c7838499094e3c2c72f925f1d0e3e0471f854b1d6e03a620084e70a02307478440a781de029c75b8f070932063a053c00f1e0a03a46f980450902306c3ca873d21b6029a007c48101d6108420e8f111e0e01a464a84a71e16397c175819b001e03c407783c7064e2b520cdcf0f007a19e4342800f01a602f405c80bb016a35d42a58eb710da21d46f98f0110de00e43248d190ef203f412e82631d0e29dc77d40eb81d637cc0cd8eb701de35d4032808b001e034c3b083b08337120400780d30a963c2c24c849d020b3c1c006c00d1cbd03ae07480eb1aea3adc0c780ed89321344783403d807a3c2c0768df301d60362076c1051e0a02d405e83710176066c75b88751e0203b46ba803d1e16) (ReplayFast.packedGroup 6 0x10e0038eb702a6004678380071d6e397c0088043090e05b478540438022397c0008f091e0e010c8ee80071d6e05b41d28f0a8087005c0218e3e8023397c78380011e12005c71f80110752010c8ee40119aea397c7838481091a3c341d480071d6e072400b8e3f007600047848f07066e108c07080790e061c3483f87870f46495461283e90022111a01fc0071d6e07240008f090846253407087030e1a320c3c387a31fba307491e80118c36139c8dd8f10800f1524003818e801b01941da80dd212200fa003cf0d001a001c008804b07520a8c6f9401180223c32025c01700a638fa008c0011e1200347838423066e0044025806b012203948b1404b8e7a00047848a9b07cd005639e804a8023003478380011e12005c00a8e3e800f003478380011e12005c71f839d000e004400ac481093a47740218e5e800f0e740008f09001a3c1c19b842300d6005c71f800f07a20f3c6ba8f0f01ca00ec03c80070e0641fc1c280851dde3bec00a81cd1d0e066487840119e0a0004784800d00220f546ba894d0e061e1c025ca9b1839004678280011e1203941ce8f071e1e004474381cd007a18b43d787ad21961cf41888c1d010a139c8dd403d8042003c32486411e020344788401180023c2407280171c7e012419b842300d6024407d8199002237cc02a83b7093e00f47808f111dc20a4c02585630f12403418a86f10b963bec0f2827b04a901560cc80fb0092384a01ec0011e12003c31683b7093e18f47808f1105260a0415f400d83a600047848091002e38fc64a8f0500920cd4072841b001a0e741e583c91aea3c3c4a6916d0e1a1e8c91e85a91b45003624c84350726007c00640398a1614da006c017001e021c0e78172800300e475b809d00023c1c01c8eb7007a005c71f927d093200341ce83cb1d0e35d454d8186801b12640e680b0800300e475b80171c7e0004782800d1d0e023407d819900a9018e2f485d280ab107403580e5009204da006c05500023c141cf841d00723adc072803d0482120424e800c80ab00e408340439fda3e0201cc039008649247834043807a028420e803d007201340008f05008635d44a68703212a1c1c070806512063c341208e87011a433a026c0171c7e03e4050404382da00f201cc0011e0a00f401c8703129a037a01cc48100023c1401e907f212a306c0768f06800300f400b8e3f080a37cc01c81051e0e004406d819f033a3adc743816d1aea0ea4000870302ae397c21487ef1e1900f602e80171c7e00f46f98f0b080a3c140218d75129a1c143bb83a11e0e05e425381aa808700f46f984051e0a3c2c00b8e3f00863c1c1d0878920fe47bc2a580731cbd010e01e8df3009a02ac05680171c7e3c2c2028f0508ce01241d7926b080e010c74380fb0682015477080631062276439783cd0f223c3c2b1835680c73c1478583af011a005c71f81991d6e07240a98e5f00ce018c1e68c7d21ba13ac7804063802e38fc0cc8eb71dc23c2c782846724d6003c787857f18de158c5dc801d0306400c5d44055807a37cc02680ad002e38fc78584051e0a119c93580431d0e003c86b82f31e023c3c324805503323adc12f81c918de237c1178c3b17890156780803d1be63c3c324804d015a005c71f8f0b080a3c14233926b001e063c4f48eb7045e237c12f404d802e38fc785803d1be61014782846700920ebc0218e8701f6003c02680af032e20c4397879106ae15846358017007a37cc2028f05001e38fc0218e8701f6013405781971e1620c402483af08ce1cbc3c8835306620264096404d802e38fc785804d014d010e785803d1be6010c7868501198206b406c403d802e38fc01e8eb700a7067c0084041801e35b201ecf0b002e38fc008819d1d0e018c28084311fd100ae87680788023005c71f80550022010407d8e87012a014c02f807f1aea00ac780803d1e1e21bc1de864912d2268c523825d18d60d6c2b8403d80563c0403f8d750022014c02f80171c7e010407c8e5f0aea00f43f8825d04c60b5201ec39d075200f48fc402b80fe005c71f804101f2397c008805501360974015839d075200f419c918d072500ae03f802b1ae901fe008805300be005c04f8e3e80a7005c71f801100fe014c04fc04101f2397c007808702a60f440c78eb680ff015403f809b9aea005c71f804101f2397c07d8e8701361fc41dd8f0b02ae339463b407f84ba026c007807f2402099a039c1531d6d010600b8e3f01b6010460b4011802e38fc0208f051886365c6ba87130e5600441d7807280233c146cb87130e56310c6ba80171c7e010400880739e16044400b8e3f01f20caa008cd970e261cac06d846710620044315405581b6005c71f8041013e3c2c02a8f05075e119c6cb862b0e2600440894055813e3c2c31e80171c7e0104078833900aa3c2420d80d3073a15145978f0c80ab03c4039800f00aa00ae00b8e3f008200aa078c09f1e1618f400b8e3f00823c1c1d2841d01a5027e06d80171c7e0104078809f0902056c72f8c111f01027e07880db002e38fc020811f1e0e027c387878702c605b4192416387961cb47848f05183a139c29b8f0d0a9204d60b68eb6823f18f400b8e3f0082107408f8f05073e034a08fc0f1001e0f442e740f1802e38fc0208d7501e200aa082c3c30e5903c66ba8c431e0a036c1ce83a920ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc3b4803987c6344c4b68038825b0c245b3411189ce18f464f86310c3a3bd41688110822b043408984dd193e18f418d85190a5e1a6408a812d0306416430e8ef505a22c7a096cbe91756047e2fc861d0de5045624085370c7a04340898c9f0c6213741ce8561063614642978621190a344c419882f0ebe1f242fc91bd0b2a2eb2089c10d06ca0e742b0831b020a18f424082e70c42321441988370f921bfc8de8595022618c48018a930f06163c53084df06de2a5c55f4113863604141738c8510661f248de8113063604141738c8510661f248de86210a3214bc24081150a6e2d7417e8f72822b0b9c310899b19622f0c5a385f905fa33c43394113962a32c457f4111961e266c58f410d88820c6c082856100122ce456a891516662cac3108594820f138c81841058a3218fa07ec68b104503ee3218cb881f30aec0fb40f784261c92079c3f9007233ca078c6950d4e206c3ec8811105e39c48bb8c850c524792076c01d2259038651480e114e6210c51d40e994860b62070ca3b1452028440987b501c2296449e810f125a23ea070c88f1476002418185a32466294c29a8a6703ee083c42c8217116e15641c6835b069620f41f18e7507ea297a06fc6130a490376180822481b31a542e440d790a6078206ac51318b5034e87a8a9081a3085c44040b78c1e17ca058cd7900dd029e261883481430a24896409f85f6227a04ec36d0a46213423e409b8c021dca043c93d05ee1bb448e866a810b0c1c90a4083860e1ffa03fc307065901e6310859922f901de2a9856a80e7155c8d0406b8b7a1dba034c5b91b5d019e0338425085a3e2a033cf89084e3e4a032c5fd1019017633a88d880b315642be40559d4e0c547934053846626e2028c5270c2e035a027c0771629001e255820f000e21f4027885e809b1a64297844b09761a3471780b70ee6061407287c308422334248404b8d360e048d94047869a20f2021c44d148901062308ac0807f1a7c7fe403d8d261ea42c5403b913e1a7c50c803b0b861b0201dd03505921a7c23f402b921e0002014c329061500562ab8766802312ac00382051486001c24080950112024c04c80211c1e364c7b48ea701aa05140088e6b1eea03f46404011a51e4a8a003c76f000e07dc0148011012e024c00a8615051500560108093012e42dc02388b48023001c008801506d60d6c0b282aa802b001c0088165054d00460038011118e15ea008c76f000e07dc01582e7002200a46a483c70c620052015c007010600ac93f8147045500ae2bd855b0b0608aa014c00714ca11941e3836b07a21a0c40e802919a622f2014c00714ca0f4423283c7103a18340fb876f012e024c010828b116a0564472400780061dbc015802906b6001c42f40298ede00a4001802b842609dc46b8a91121900a600380511541001e1b28006801f0c0c0074015a2e615b2003c00700a2003e0188029005e22da003c4d905f204fc22f800f0962001c1c78a93006200543068cdf1f221a0c36d82d7021a240444c401584262a4c318845f005200bc3b782d708f6005417387f706060af44bd89231e9e3d0c7228467002f2f142ce8a54802b0c0c0b7400f8cea4a72003ca9308be000c3b78165027e40bc907881d0cf245bc685863106060af40b782e712f61fdc48c8922800300446ba8015073a005c71f803b001e00fc78280e100f21c343d180011e12106c1e28f0f00563c2c0038eb7088e151478681c9007900fe0158f0b002a0e7400b8e3f002235d401d80011e12119c079402b802a0e7400b8e3f002235d401d800f000e3adc0008f0901220f241e18f0f1e0a03844a6833522da1c0c38687870f46307491e84e70b523fe492d8f0c802b00446ba802b1e0a0ecc00a802b1e0a00446ba800f007e03b47f58709129900fe00a8017005638fc7828f0b08ce00440bc813f02860004784803f1e1a109419a8d750076001c75b83530f121e443c3870d07ce10ec5ba84e71d0e0dec6f9403f802a00440078017094e12640bc401580023c240158f05002235d44a687030e0a1e1c00a8c1d0a5a3c32015c00f067200ac24080e8805700fc008800f005601a4788801700823c2c2a28f0d094e05e2020c0111aea03840008f0900ca003c04880ed214e4aca01fc0111aea001c75b80011e1220d41dd8f0b009a055c7168e5e80573c3c0088d75001e0ef441a802b1cbe3064250805c805700446ba8f0f077a005c71f803b01c201e438190951f010046007804100223c2c00780011e12005c71f8f0500920cd41d7846706a636b43c4878f09ce1e1c3c58fdd0b9600ac1e68f0f003a133c24081fa805700043d04011800e04d2007c00f00223c1c0038eb700023c2400b8e3f02a635d41d4803b01c200aa007cf0700963c2c00880071d6e054c6ba83ab002e38fc01d81c70902038403c84bb0e0a1ca4007814901ee0452007cf0700963c2c00880071d6e010c0a98d750756000478480171c7e00ec07080790e061c1486d87870846130c2418f0d090200fc782800f038e078c19b813d2062014c6f98059221a30941f4822f09ce172c11d4053800e3adc00881c71e0e000478480171c7e30cc74392591849012e0038eb702ae0042021c0071d6e00440ab80430902005c029801b009605f2029c481000e3adc00881c70096052401780290062340a025c0172069) (ReplayFast.packedGroup 6 0x2b401180630116151426d8e24815b008c2f181b900c6444c04585450a9238946f681af038a1b7c7be810b0d6a1abc05690a521e6381a0dcc0230bd6178c0319113036a06b40d986df056e02b42a48189944e151435a8eda815b14bc4a54025804600940318023004a1cdc04680ad04ae09640678033213e0ffc92481890a5e23ba0c4ceb31d16161c75540ad804a008c046808b0bc617ac0c48de31d6606cc15b80ad1d3906ce374865d11fa45620c4c0250bd614b41d188f2804b0094047808d1d3231ec01188a7057a3a34056c645120d0096046808f1d2a008c2198349004a1ba40c486370a8a0a4c05641898dd21b6453d808d011e0adc2a280ad9d1a3a4c35a8e970c92241a012ca7b18f6023404785491cf6101c0dc402380f6008c0568433004a07041f981a4815b008c0568189004a29ec0d9808b011e31040448e85038e229c16141c7a08621c4080893f138d06ce065829304420aca012c0ad004a06ca0c4c025004602b40458f4503121a7434f83ff24921c7c0e081ab0396071a0c4c0231e8a06240e08d09021606943628c3e83830094056808d0116378c3728de48313008c7a280ad01123cfc68d85270c66062403881c083131b1445386331a3602b404481c50312110c01a805b037d071e477808b0dca38742468dd6804b00940e681c90f75009601180ad2102196c821802f0a7a022c04880cf087210d401283fe836f022c04783011bf106ce045808f1c021b946fe402598f208a46fa40238d8e148494d80ad0046009430b83f91991008e29080890f76070432d802307ea06ca012c0890d8e148494d8287221214340db850307ea0094358828f03e21a3a0dbc09101163884482861d120d06ce16b8024835737dc71385871c35069679f8f772085068e83d825905960b7a0cfcd7b18f5066e048808d033606744ae85a3126a32743e587b711c224f4919810f125a253a0cdc19b033b2104036419b9126066c42d8091011e168c3aa893500c2262c346819d130a04d42ee87e30eba067c4b78d55063222ca0cfc2610b520144459419d8336216c00483f900ae10f20cdc091011e065c28c8893033622cc3aa898b033a25bc2d4819f130a0fe41ff85c1019a188479785e71f31067e0ce896f0122023c18d8dea833b002422c82f711c1066e0cd86010eaa262a0cdc31d0a320234045808f0b4624d434686d10e961dd40d4897704e906662768291127a082c127418f8a6e0f5c7b8418792be054481a417d8c261b143b586b882f3260c04c416589861ab440887bd22ee209c06c921b08820de43b6416380de24cc0a7415b851201ba0acc5ad24d1055e164815389da0bdc0e8903c829f01bc18c828900c2180c40641478b0a3d7204cc0970132030406190ee8287026420b41378aa2165c0fc4135859a35548b5406d860a1bac361806d0b7e0022096c3590ead01b637e8201026e1bac0a1806d0d8600242de812d0d7e19dc85d9031160604d48208af68287168c0a1812d206204d457e41438dd642ec8188b08827f1da48664137827e04dc37586bf0cf219dc36180090b7e41045de88510072279209fc1370dd642ec2d18ba0826f1bac85d9031160a04b409ac92d0f6a1f5428b84bb0a5e311c2a6412d8dd61afc33c9124823f12ec7b5411586b214ea053c115014e1a9400e888b100a2dcc244811f02de19441ed895303ee085c7ea800f25420344126411f9af209f405089df0402204c18e87df1faa233c4a983da814f029c00e811f12a604544458c8907b5047e08a80a7003a222c0328fd4822b04ac2d1910502dd044e6bc816e818b2eb428a89e6814f029c2af806109720312053c0a723960182053c4cd014d04462d282e6821b28b447182a11511026e18c809a820f084c16c41059cf23db40a78e528073044c086831b020a0b9c08380390c7a14642978699022220b409b868b0bfe061430e8b1f0cce3bd2089c10d07fe041c01c831b0a3214bc34c81131766047c5fa41138c7a0c6c28c852f0d321a2c2ff8185009a125a088c10d063604141738107007204544198b21025a04d45fa4107821a00e418d8519032e0444089813f025a04d45af8107162d04fe304863d0902147c1fc8455200603341a6868119e631744f68b5f168217fc5be41138222044c0868039025a04d409bc44110ed04d61ff831b0a321a2c2ff844f009a2eaa096c12d0d1617fc2278b570cce2c3a096cb5f0cce2c5a08ac10d00720c6c28c87c901fa46f45f041138c121b1401c863d032e120428f83f9019a1a04341867519e626b40798ae708721c746b2848b0be209fc8724111821a0c6c08282e6821b00e418d81050c7a14640cb8621190a1be4220883310ee1f248de8595021a04445dc84d517cd04460888ba902562dda088c19708aa033433a84e320322cfa086c441190a20cc28c831b0df218842ca87c9237a418401c8877020a18f40cb852f090218c408685f9040e418c3398d13182614dc28f82711d22313c680837f184a1e943c6835119f20d8c5dc8aa50a761b54237410d976a2f8c4168bfc807318f418d85190ac2184c086839d06ca044c64f85bd09ba18c435d8681022a0444310859500720c245a140398c42147c29784810bf2418c01c86728223147c2de86bb0a9e1a0431e8c9f0c620d94309831b0a3214bc34c8481022230d4419812d0bf2)) (q (ReplayFast.packedGroup 6 0xce469b895e803f030c1a2801f059200b40198341016623241cc80bd011241e41a1869f00120be43f2815d0b8a041c87480b681870be406181390111030e10287e50312066416485c5072e3fbc06180e8833334dc16486e920660e5c25082ee83131f9410281890b860e5c7f780c30317290c39241898b8e1f920aec69f0b8d053e05c91210bb240e208ec10b1b76082c45b411788ba0e3477b410b84224262084c3f700ad01fe03f812b122d006e00d800e81f31ba485e40ed829e479a06ecaa302c62ea206dc59d152d02b6271806c813716fc859402b860e00aa022cf591c1a3d7c634804501b612ca048c5a702560da45c9821c811f281c30e8a04811b032c85082ea81170c7409b40898626151a043c5310c5205d2039c5fd0c3d010637d81f6804b17e43b44023804a0104011808700e6010401183ff13ba21fa039c0230082022c03980e10d221aa42db883d06ca238a039c0730082008c4ee83fe80e702240208023012221e48968cd1194e0074266887300e628b2045c0230082022c354859907fd022e3488022811300943aa8041004603b404680890136236a044c08b004a0024011808910fe07dc2ab8607041e085c0078303011d026e01180411f51023e45b887d0715023602080a10045022e02080250046021e05085348083009440987df0e861f248308041011e022c011808709da0232043c023010e023629a88ca8117023404884f5011633844ad408b804625ac29a84ed05220224045802f041607ba045c02312d614d449e810f09da0a44046808b0432026c36686cb0352066442b408f8046204c05682890f921dfc3b8808d0122022c04780090522254c276893d0402083c06e88af06320c5c13a866f0d9617f427c89810152256a06ec0890dda045c2dd81010c0a3a5a056c02312a61dc4011800903ee080444b808b011e0c64137829d11b6018e37686608083009403180230a6a232c011895310264184048808f0bba008c29a88130ee202b44b288ab0c02008c0fb888904020102056c0230a6a02b445281f710261f24046809101ba338445140dd8aae266c0ae829720e102b640987710116023c30080dd040202b206ec0230a6a07dc4654063804a204c3ef80630bfe026e011828909da08044aa83fe80c718f440990610f921dc40118089011a024403182f712a613b410080dd013622ac3628a4301f2228427d810b11450376045808f0c0202b618c827480c71dc4045808f09da21fc1008a0d01362594362893d021e13b416482f705220224452820b00c6202c464855d059d018e3da892d0b4624a2020c08b011e2822012c0230116023c01289071172018c44d860110d20a8405088130ee209cc10082030081018e01188b9051200944838063108e0c6c4a988f90d2217fc49c409b804602440478ca90141018e0118025120e254c47c85ff00c6080483483fe80c700944838091011e008c45c80a1102641842ee81bf120901060fb88f8804b00944238091011e01044828063102641842f083fe80c7008c00e86ad0992029c81088ec8083008c02088f900de00946bc8846808300940638846804b21a40118089011a024401288f903ee254c10782170402226c18e851900c617f448285570ece239c7d785b710261f24670804111e5018e01186890116023c7db4025832e008c08d806310ca0092031c023032e046c05088130e86023404586cd0d96247c0d440258046065c08d80a110261dfc3ef88690b5a023404785670cda0c6c18b4023833622e408e819b0046226c18e8025011a022c180851900c6069c0d481d3021e037447788690072241c3c083ff026e23e2031c7410f8e1d1c3f187450f6e1d2c08e819b0a32008c44d831d011a024467080ad11e62414031819b004a2454476868d0e8e13c43a4811d0a320c04011889b063a022c04787990402026c13a89070c061e0447c4063821e066c0128089122a0b24093811911da0494496897911dd008e08e831b0a32008c012819b011a024404588f319c21f443a581a9021e018a011c0250046067c0cd8189108e14640c589070a3e0fe418d803911de1a7422d842f21a633cc4d684d3021214a447686870d1a155c1ff88f90c421a5c2ff8184831706241c380248313047428c819b004a02440478905063637ac45c80f711f10476011819b108d00960cd890a8047008c6bc88e08047066c45c82fb1172008c0468091011638240128ea0804722e40c4802311061a7c63d8089011a022c8d7811d05f60b243928ddb0ec6217c5c641898046220c046808f11720c04747410b8122023c2ee83f9115502b6048808f0bfa177c33186d0804b06c48d74023804a008c0d88063a35e22e2011c023036e22e2011c0250046022c889873700c602b412b81a50196062c28189450d3a1a7c0a4924907fe042c0d586e51c3a375c2468ad88217008c0d881a2815b009401180630e6e178c2f580ad031206bc0d682b7021606cc1ff8f172492135c4838a270a961c5a0d9c3ff0ffa3c5a085d1130bc606d436f80630bd61ad435b810a835f008c03185e30bd602b40c4808b1c4e241c32282bd1c05062639b808b0dd223f432b81b307fe094c2df81ab00660ae2056c6e50159042e0d681b102ee0e8c0e540ad8bd6178c0118063004a444c05681b5035a06cc36f82b70a92062448340ad804a) (q (ReplayFast.packedGroup 6 0x180c5f281f7041e155c5ad897f01ea0bdc49e83bf0149043630480990d8a043404e81050d2200a446a85ff0c022adc0fb855715723cd453e86fb0321043604e8105005203845088601154e288204ecae9020a043404e807913ed02766ae81f7041e085c0828477251e0274030410d820a058c5704107802a05ba082c953020a046c586410592a61a240508813020a27cc6ae8589006a2d52082c03b0512254c014893300c220342fd803516b223d429d827d00ea0fdc1ac8b8d081d01e631e918701b60a84950807917d103de004803b15b500a618d80290d9a274c4f980f713f2046c276820120d227d207bc843138500a607b895304260c6c4e9802913f103de18c831b135d01962e5801d0632019206dcabb15720a94508402185f217dc6958201006a371c04f80c1206a043c85080210d961b3413b89331096470c49781e9130d00d6276821301ee00d44c18e42806b13b4109884304160bdc49e8291059200ec00d803501b619d419f834505de05340a581511afe351a06dc4ed04160a4400d803501ee084c17b8271045e210c276820105ee0a4416482cd0c6249942e080a11eea33bc40988c90fbe14dc0c78f710efa036a07bc5f7000b05e4276820b05ee24f4148822f01ee001417580a501fe0abc0b440f78e220492078c2b50dda3614728858f0c3205d42968b0c81d71a2c3468a6914aa024401d40e98b220442073c4d9205d036e311862117f5030e0b3816d0546129205dc03b00122b52059c009007605ba011c4c300450226226852d134a0582016c953001200b2041c089010502be2a8855517f9013e0278b268137132469c40958b1e1aec52540839d9e084c33885790ab228e2016c02d02de2a4c1a6855700ba009c0418a2d132628dc28c84cd0b3e40ec6938813007a1ed42658161146209e45194083805a2b5402e85b7225a204c3da8027005a13340b78a93069a155c4dd85191a4e00f48c0816115b209e456d405d80ba16e44a1405d813e025402e86e90b7218340418c2f0cad020e2dc8a93069a1ba404184e107ca026c05740838b72020a057cad900c22b5456b86a315bd02562dc86e91c290176374808900ba0cbc044c5bb0b72018c4a9803b15c9018e00482b500c5021e0f58d3a80ab2d340ce85a300aa2f3c17386891742018426489531562334440988150f6a2c1449e810f063234cc37a8bc90c021d545eb405585ce01545d08061099201bc05088130f6a1f7c14484ed127a08040878911119e11b45e48ff517a90156499806e807b2d0401b8b450c4200f459f8ad700aa2d1c07b8037168a2a2c0438b431aa6418440080db145d021e56b8055168e1a7c01b803d167e181c2ab8005010d015656b80a110321bfc01b8b45051201545458a97145d015602a803d806e2d1456b803d168e02241f8888481132b5c34f821b010f0bec912403d8c4216442a885ff014200f403c9069103208c43e990f908e210740738088806f03a45a380370176021c2ab8ad70ece00ea043c037151603a45a38061168617f46c78d70806f03a45a380370402021a01bc0370a5e2cec2968b3d01d22d1c0fe80f118b22d0c0748b470d1201845a08fe5102641842fd9107061a1da201bcad7246600da043c0c300ab254c59f403781d22d1c5a08a2f0b4205d462c89dd10321d9431180870c220974030863d11d62cec01b883b01ca0254057805502761c1c85380eb073a02cc723824324c20912059cb47145e277440887bd19ba02cc228813281e307dc59f40eb81d22d1c01b8b3b16822cac272816506fa2cf41f5851f07f22a547c340e9813e2b5a061cad7168215440618b430bf6027c82e8b468187030c04f8b4681872d042a885610b2602ec05088130fbe1f242b4834d20061cfc59e89cf237a48cc59d40bb967e2a2c3018b41127628ba02dc0eb0ea2016a059c6950925007e1ce801e8047008c078400d80460032026c023009902be01192b2812b008c9364089804636a202fc0232339016e0118c3c80ab008c84d403f8d8a0b2410b820f0ade4a3c464403b85f20b2416c803b00b640d201dc03f03da00b4398801f007600242e385c5215608a48588027042615cc2b780bb0bde02bc5448a1b0ff500fe13b9035003e002401f803b1af2015459c81f710ee058c5444055803e016c01d802d023204ac2728b7302f617141078282807f00ec0168a190b8900ee01d803f0d3e0b2431d82ec807f007c00488e9003e0024940810d057a336c0c5800925020af400f810d05920b64016869f003e0b2410b820f0ade118c29b88491e7100b616482f905b248cc016803f05f224cc20882f905920b6c08c802d007e0e9a016c02d05f2061a016c02d05f20b2416d82f902a20baa016c6a10d3e35e417c800900060ba485080bb0196139409581e302e5007e17c802d003e209462b800300aa0b242c040558112315c001827715ce0b24016801f05b605340b3812b1f9a076a016c27d00aa0be40168131003e0b2402f8d67040a4414087812b02a2308434f85c50582025202ac02d05f20b240c0802d028a0be4098801f0592081402a836110121a7c174800105b609f408781511186025414482e716e6051a04acf611b260eac082405585f209f46638575012a025c0108054805b0be4175895f0d3e007c16482d91186000c24d401f803e00b40a291f8805b) (ReplayFast.packedGroup 6 0x1f9a037c061001601bc5318a51020e1a4426482e280df002c3498599127218040378a4f12a6283a037c6930b321aa440987c90c7a002c037895706e602b40888a2280df18f40cb80ad12a60d944a481550252003a022c09d005900de3b380e08043085c0fb400b812e02b44ac803700de028440987df051215846bc827d0402233c005853b10aa24bc0108d6e801701bc14480a110261f7c01b827d0402233c882810f1af2025c05689590c2e0d6400592330536029c40987b5001e34cc06280448167303c06e86ee808b279c6678bc0801702b41ac9105021e09f417c8d7912b20b240508811105e204c3da861719ee003c00590d7008a02dc30c8d07014e34cc54e4045801e043c4ac80a110261f243da8ff7068e039c0538d3313ce46f45d1400b815a185c67b800f06b2441408782f912b20e7405088130f6a09743528295081e002c1f7834701ce3e4405385371a6601142958ba2812f00dc037809718c609f4158853a812f01bc91980ad06b20d9c01b895900de046c04b851f07f202cc74885d501e5046e402853a812f02b401b806f06b20d3405088130f6a003c0b0811b07c62564408882f012e186454e4097815a00dc0378367069a0b2405088130fbe0a2430b85ed0be21a042a78675012e42c4104856904020b7c07f82f4823702b44ac800f0142204c3e48fa7124e14ea088c617013209f41ae853a81e7147c362884508c2490c32f80f318ee19d406783ad05e902ce12882fe816319d406640878dda290201bc037010e1bb429a85611481021e01b85350142204c3ef8289010e02c446740878166058c01b85350142204c3ef82890ac21a94276829105ee08040e88c8b1922000404385c11e4d02ce0b180370a6a24f408782891af226dc2d18aa90a3648cc1328ab2816308042764037806e056405681110ac21934059880c806f02c40b189a9016202b408d80a110261f2435286890a3216243cb8959006e04a40079003069a321c91980a4823f14b4007411180de35e4251410d92b202b2083c9531429041608d8adc81ef04145b28b1d127a0bdc07b8655001e35e45008193030614dc75240f7820a2f4c07b8a0116ca00e43aa8bfe820b48cc58e40f7887a2d9207ac755001d03b64998bb681bb006c14140db841644aa06bcf591eaa13bc74f40d391520f6405d40bf814a027c56c40b392b20182052cb53017e02b451880a5151a02cc5a581f7042e083c4788b4f02de4a84663857716a102fe0568a31014a2a340598b4b0aae02cc5a5876700aa46a45a840b382b602fc72540a58d22254c5a5815b225a02945a78a13014e35aa052c0b316a218444a98b4b015a23c403789590a7600f42ae8cf7014902ce4a98b4b0bfe01bc43280b2817f1f7c6af8054816741a402a40ad807600b2052c043001d024628f800e80d72444007402d80d600b42018090805b01ac05d858f0b6e16c401680e0812344b4408882f00d6034c05986070aae0024036800f008600f203cc043141d01b60fb83ed1bb901ae037805180122b72007c00f01222b6a007c00900f2029426b806d16ae003c03c80a509ae01b40358b55015a28cc39c8b5b05ca2a3c3ed8529022e16a447a805116b206fc1058071235d02b603c80a509ae01b456d406b80f201ac052c0790a6e02945a4852f00fe0c1c271811f00790296056807981222b6c00480a5001e02fc06b807901b644b4409928f0ed6042400786891a4615c403082f701ba1da453e86011625037618c8a7c81b720f41b2800880f302fc03c80a5003a44b4409906101ae036c0078027804e01a63768069103d036e55e8bef049201cc5f54079814a035c06d807914b9036e052801d225a204441780d70c3a036c508847500c9036e052801d225a206437f80d7152e036a06bc953014902fe21e800e814b2c54048cd79001d00a61a780ba801f003c07b80ad15b600a40078843013e0bec164869f0e4a08045ad874d16ad00a60078091161a210c5aa400f801e455c0488be714c200a40528abf026e0b9a052c00f16ba029401a8b14814b003c8ab8b5d0052168c5d880a5009a2f32052c00f24662c52048c0911b7a024487a8615001e029405f808317e502fe05f803b014a017458940bf8122116418380a50122003c10a8bf2814b0244109800f005218f405284ab06ca163c2de848507722ec417387f717e21a3401285f9134e2004123821f0c950296048821321ea037c16c863d060e10aa048c00f0052029405f80d7157e29845f9809107722ec4346899105cd035e05f80a5005216f426e806b193e461c030853701ae03743468a4d17562e742ce8d1081bb037402a8a5713222ab206ec769106619cc5908be881af01845d78bcb17de2fac8ef868d0d321c0205fc009001e035c05f839100fe2d7206bc009146502fe0528009001e00a45478b5b16ba01fc01e868d13222d5a052c00f00ba027401d8b14813b16ec3068a6f0ece0d945bf85570f4e0a54650400f813a003c01d80a503ee16ec05f8b7f198d029608280a516aa058c54740a5801e028440987b500760274082802905ee24f4276829103a21bb408783fb191608642f281f32466347c33d806101ba035c55384bf01da2f1a007c11b161a02740fb821701a603dc068800f020d02760828029013a02948c38d70814b02740828029021a2c4c55e8609154e)))) (q (q (ReplayFast.packedGroup 6 0x246a053c00b13b5029600587e08147002c89b40138016004a050c00b0b55026e00587f48133002c3cd40978016092a04ac00b168d0236005916a8117002c4a84089801624da03cc00b17bd01c60058b0a80df002c5b8406d8016281a035c00b16dd01a60058ae480cb002c57f406380162aaa02fc00b15a5016e0058a9880b3002c543405180162ca2023c00b13ad01160058a5a8087002c51e4041801628aa01bc00b139900ce0058a548063002c4f5402d80162f1200ec02d003a002c0188aeb164d00760058c07001200c400e821309da2c9a018c00b006203dc01685a303b228145388ad101160b9a018c00b0b462f0c346802d03b2006c538800915a20c644c382e713222c9c60380d109d900b60058d79164d0076005801d12b22f0a00ec00b1042281418d803917ba03dc07e883302061f1c094800f005a1fac17380e9015e3c4c2388b2706ee1524350801c805b002c37082e6803b116c8548529095a19f425b40198c260d7c02c400b8032254c00e800b1af200c456e4019806600b400e80190d8a002c01b8b1b07fa2b7201bc037006600b40058a7e806f00b401b800b006646a458b4033803a0064352928f0aae00cc3b581f705760f8c2938477012a02a42da912d001e204c3e4820f0ae201c419181bd02fe3382019c019003a1a940be4031887a0072016cd7900390096071805a8043083c3c2801f80620344606401d815a007c4ac801d0032002c35282f90042254c882810b04fa043c08c92330416212c0a184ff147209fc4924021803e007417c80ad013a25640308289073a48cc010802389da24f437689208043002c5a58b5f11ee008a00fc0ad003a006408880190c1202640568959003a0284408882f1026002c344801f136601843b4802100da193a010c01f003a02b44ac80190c12026400780250aae0082012c00b1766011c4fd4021801e02b44ac80610142204c3e480190d8a07dc02b86fb07c601541eb8fa4803f00643048099003a0284408882f1026002c344801f019a01b41fc851f01621a0428285291e6a2b144ff928b1712193200fc01f023e3cd200fc00f015a256400c800b003e155c01289fe803f003c00c8609013202b44ac801d0d8a002c010801f07c6015c012c047176d007e00782890016011c06c8bb700822e9200ec0ad0032007400f83650212006c5244021806e277400c804313d246a44d5401f95be00744a9801f006e29d48d48ae2803f025c00ec00b15ba006400e801f0042182c0bc86a500490086005800f0a5a3cd40788b1a803f002c58b401d80162c5c00580ad12b200dc53f89c515ee46a40238b1b01ea041200cc0510b4600640308051003e007401b802d0066008453589bd098a011418c8aca808b4a84540402d8032014400f803712a600840168a83054a2a12016c69100c20074016831915f61804592402d80c217f41528d3f137900860168069008900666bc8051003e0bdc49e810f03ee083c010895300be028440987b500c200dc34480630ed222b404d8d391a6611ac007844904e2147c14182cf020203fc046801880c726d41ee8cca80bf014400f8063015a0b248db809c80a3007c4a980ad02de028440986890226256404e8061094625cc3b4403392a6007e056895900ca007c0198061001600744d8880c8067007c0328aef158628fc019805102dd00ce00f80330592054c4ca4033803e019401980610016029c00e805f13623cc202fca3f1586029c00e8995127a1d54087806a8067029c00f8065003a002c0b78b8b0d4e204c3da8061006620345778ac3147e01463aa8047001d00ce00589e300660c740378aae8067002c35589ee804b303c3768032803f019400586a5003e259c4fe802500a22ed4023800f181e1bbc019c3030216047401980b280a3002c499895900a1009600f800b00be2bac5b0401f804a007c02fc16f056a1bb4308801d225a2044417875b203a003a00fc02500f248cc31e801d15d644b440d87d90d4a029428c800b01463ef431381d511ee007c02f407980ca002c4e2806500f2002c01a89d480f3002c0328025003a01e44068aeb144901e600592931aba10dc4ea4025803a44b4408882f00ca002c01280790bf22c8423a8089246627ba044d12d10261a242c4407980ca009400e800b0d4a27fc03c8047001e366c00589ff0a3244b44098689006a162203cc065001603b4012c01d225a2044417800b02de009400792710c3a27fc02385a3176d00960058025163501be28c852f1076068425f402582de00748968811105e204c8308689231211d4294802500de0f8c18685dc80df185c28f91951aca142428280ab107e036c23040659af210f40b740478992334440d87d910261f243da8ac6806f0434005806f006e2674005843d146900de037803712a6011c18c8a0f141613246688811105e204c3e487b512a6218405686130a4e0d940448a15001e1d5403680e10e42285a023c69112a607dc05680610c260d9441e8afb225a011c0708949015218042ab8079001d011e3098527015a0d947a081f7041e16ec063876716fe088c3c2816e806f254c0568061132e34b44c784c900ca011c4d086010aae00da037c31b001601bc07080b70992031466888130f9204a400787551469031603780e1032e025a05bc1970016293c04bc0ad12a60272023cf31008e) (q (ReplayFast.packedGroup 6 0x31b411f800e8017006c00a800905ee002c0588005003a026c003863d0026163c2ce801700220134022400b802a006c2768201000a007404d800700c2002c07380b0803702c400386210035007600a8005000e35e48db81df08a60a3405880990037001c03080050082167402c806506321a344cc400f8a5a003a00cc0cb204d001600a80050d1a2da410984ed00c9001600a80db001200141f1801901da2a7c00d801d04fe01d469e401d802a002400283e300322a7c06d80ed003e103a00dc015003203b4003863d032a002407086852255006600e8093002a036c00d8019012200141f180090736007e1ac8d3c803b006400283e30225006e30b82111189006600e8007003218f4009801b0402084c005801f0152029c0c1831b0a5a01f200fc0070c3a006405188cf238603643ee401b800a0f8c00a80db0c2e00240038d2b1b7202ac00d80df1122002c1ac847906ee14b43ac80b0803744ac00a4005800e00640518013003e001400e831b0eba1f8c6b480b0800b005430b801b0b960014027401f802a185c00c801f000a00da00fc0070c7a005400e808f006e13b41008213001602a4162401b8032006c01880070a5a3b443e788391e2602c200dc0190146004c296831b1f86035200cc7350029001e00a80190dda004c013800700360b84087801f006612240748044803f0054004812109da114c16c817100160b1c0038f67002602c42cb806500e2016405686388037006401380150012048400d8453003e00841078217116d008600c80270036001c0388019002a009c0108b690dda018409080130f3a10f404d40218036001c062401b802a0484011801500120484003893d021e008400a86ed0026022411380e90115001e00a80090036136401685bb000e0044944402d802a002426c812102ae114c0168fe3225606541c680c902963142016c0150242055c229843d0136002c00484d9003601840098201181a00b4342867f0cf20b4c4c480b10aa21e4c1f0402d802a0024090843d05b6055c229809b09b231440af802d071e218a016c00b00c20054004801307be034c03580b080330064016831b00d900b600a801906321cd402f40278606005200cc02d0026013403c923300a1005600a806f012a006410080268033042c05280a3003202c407380690222002a013c27d00d10066346804300b62644058401580d235e40238019002a2da401380a50026028c04a875f0f8e04a2013c019002a002c0138094802b184400a402780d2006401d8027014a00f4293885d0229009e01a868d00320184009875d0f8a1844086834d004e02c201ac019006a0d34034861101223d0420680f10a7500f639f80a4806b01a401a8d79014900d6030801310ca01da013c62500850066050860f0026016c01e868d0032002c03087730ebe1f3c3d8802701621a5c01a801d0aae070c0864035849201ca013c36501a10066021805b0142018409b80b0802b02cc041401380320054005860300260164043805a8033004c09080690026048400a800b0bf600742fb910504fa0464093820b028602fc8ca82990825004e013801900a200540098019005a002c2fd801d049a00d409780f300f500d600c8015002600d40374027803248cc0288027246604840344027a4660054005860300b1005600a802700ae033200ac01900de00640578015025600241b2808d117e2a4c01f8050804f00646aa8049004e02bc05b84770ae20bdc028404980323554037805b0ed617f400e40158bee005400e85fd0092012c059808300b5015e1b2809d0b76319a025c049024200243b382230139012600c8015003a17f402f80af0256006403740158032005403c802d0bee01240798cf50c3204341a680dc8093005400c824d005a01e422585cb0ac21b2c2fb852b012e0d94058869b01f6012c247837f0092450c3d987c709e60f8c02b40498a56112c07287d50f6a1f2449684f300920fa488b810881cb153407281070f5e1eb43c6873d02123f74024886a81f714ac22587bf0f821ed43e487d7125a221c07d806c812f006400a824d005a1b2c27280ff0b36041404b40ff80f214ac07f40978a5a2a6c7c64015802a033200cc5f7012e17fc2fc800b003a049408f8018824b17fc00585f9003a180403181250012015c05883e31e2a03ca095c0db00310496300805a8033084c44e80191471047e2ab89f1041a0e5208dc53300a9044e30b809108250446109827c821b0244079840c80ef01dc00e40ff81621a6c07f8e7c81ab035427b8183006102fe29380430dae1b6c36e8c27008e024404a80b10a5a04a43ed87cb00d201bc3db891f125a48cc05f410b9af201a2084c39d06a9041e1ce844681770f0405d4105873e02ea081c3b3017504062d780ba81ff0df405d40fd898202ea07bc4c70175003e283800e81eb142400740f387f2003a078c3f5001d036e16580da81bb12ec06e40ed8c1605e2075c53f21a614f2074c51712c1013628b804c81cf1a2c2b240e3813e12f2070c55d0259037628b86e281b30c3c37340a380c2256400480a281a300ec03440cd80760024034406b8b1e0d342fa401d803a01aa005c00b01ed031e00580ea809f002c02740c58016234a047c00b011d02de00581348167002c48640178016005a058c00b05cd02be005884e815b002c53c40a98016) (ReplayFast.packedGroup 4 0x2b6434d80fd03fe1544080806115ae00a422584690f721f143cf87d30ad202ec119858c801f001450e8add0016040403f823d15ae07fc0148f6123f23d6a005c00515ba287400585bf15be004456c88bb002614a408b811d001e29d2009c7db15c50046002800b15be16fc50e848100fe138c56b84bb0022355c0098eb91e6e0f341e98009063e29d4318860b0a5e3dac54d810c8027001427182c312e2491429f871a8023485400889ba801700141348ad9001601fc2718ad709763db2008c00501f200e4571400b80162b7a007c2e515c500261508ae2800f001c00282a300120214091816b0626053c0dd400980120c4c2224009800a01fc15180b901de003c26d85d70db6223400980050172223434e80ef0546002405e803b01d61ff4257814d15ae26ec07b8284801f2b9c002800f01de02e403f82a300221994009c03b00122b5c4dd80f71a2a1524765401181de003c04080b9016a00ec0bb8149005e2e42007c0b902ce0b6c63880090076030c4dd400b95ba165c50e4007860e0016003800512b20342003c5a3000b005400280070c7a006c17b80b10c42002c007868d018e33c467680631c6230b41508cd8801f002c003801b002a0bdc05886210d2e24f4002801d013601840098769030a04fc40085290db6192c14e83270296))) (q (ReplayFast.packedGroup 3 0x3f5c8e289630ec624ac07a862f01ae0024005800f0022003479b8ecb1d46060c012400d801a21ea008cf5d001a3b22007c38100cd002e5a88b4b13a2039a004c055023610247b584bb1775001e00282dd0075000600280070012002c02e8a1d15be000487b82bd248a0474109914900560ce40294001943a002c00380110012003c48780010e4608dc2ba81031e650046002805d08b216f415e800f921e21ba003c00500fe2b5c005805d143a001c22c8d170b7a138c15e8ad9121e12ec00082391ed90026005851d000a002c02e8a1d057a29d40048d8280172b7c002800b001e170c37485d7000a002c56e8a1d00fe) (q (ReplayFast.packedGroup 1 0xbbc003809f05da00ec85881451af201fc0a084e3027a063403080e30e4a1b6436986db0402000c85581ed21421cc48d780c1019e237c00c81271472) (ReplayFast.packedGroup 0 0x141838005033a001400082c90d3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35747 : (runProg 6 (evenMask 217) (s35747,get4 s35747 0) p35747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h102 h104 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35747 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨(R u102 Z1955 102),(R Z5863 u115 115),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u62 Z2787 62),Z6981,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4168 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1114,(R (R Z5217 u27 27) u115 115),Z1114,Z1114⟩,⟨Z2189,(R Z6256 u28 28),Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z7303,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4452 u32 32) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),(R Z5473 u27 27),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,Z6649,Z2336,Z2336⟩,⟨Z3337,(R Z7578 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z606,Z4711,Z606,Z606⟩,⟨Z1782,Z5676,Z1782,Z1782⟩,⟨Z2619,Z6827,Z2619,Z2619⟩,⟨Z3595,Z7812,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z942 u23 23) u27 27),(R (R Z5094 u27 27) u84 84),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5980,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u63 Z2830 63),Z7026,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4219,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1195,Z5268,Z1195,Z1195⟩,⟨Z2224,Z6344,Z2224,Z2224⟩,⟨(R u121 Z3060 121),(R Z7356 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4506,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1650,(R (R Z5500 u27 27) u115 115),Z1650,Z1650⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z7641,Z3386,Z3386⟩⟩,⟨⟨Z664,(R Z4917 u84 84),Z664,Z664⟩,⟨Z1820,(R Z5756 u115 115),Z1820,Z1820⟩,⟨Z2675,Z6865,Z2675,Z2675⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z5132 u84 84),Z989,Z989⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6056,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u40 Z2884 40),Z7100,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4330 u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R Z5298 u115 115),Z1232,Z1232⟩,⟨(R u48 Z2247 48),Z6428,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3121 u122 122),Z7440,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4602 u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1698 65),(R (R Z5612 u32 32) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u127 127),Z6756,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3451,Z7708,Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R Z4957 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1842,Z5783,Z1842,Z1842⟩,⟨(R (R Z2714 u84 84) u115 115),Z6888,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,Z3719⟩⟩,⟨⟨⟨Z87,(R Z4124 u84 84),Z87,Z87⟩,⟨Z1078,(R Z5170 u84 84),Z1078,Z1078⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2930 u104 104),Z7220,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4363 u27 27),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5439 u27 27) u32 32),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),Z6520,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7491 u28 28),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4675 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1746,(R Z5639 u32 32),Z1746,Z1746⟩,⟨Z2560,Z6782,Z2560,Z2560⟩,⟨Z3505,(R Z7752 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z801 76),Z5013,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1870 u104 104),(R Z5823 u115 115),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2745 u61 61),Z6928,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),(R (R Z5058 u27 27) u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1968 102),Z5874,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6995 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z194,(R Z4175 u84 84),Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5235 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2200,Z6280,Z2200,Z2200⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7325,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4460 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z5478 u27 27),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,Z6668,Z2345,Z2345⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z626,Z4722,Z626,Z626⟩,⟨Z1791,(R Z5693 u115 115),Z1791,Z1791⟩,⟨Z2634,(R Z6840 u28 28),Z2634,Z2634⟩,⟨Z3632,Z7820,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5099 u27 27) u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2842 63),Z7036,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4236 u115 115),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1205 u23 23),Z5274,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2234,Z6360,Z2234,Z2234⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7361 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4567,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5506 u27 27),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3413,(R Z7651 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z677,(R Z4924 u32 32),Z677,Z677⟩,⟨(R u40 Z1825 40),Z5762,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2679,Z6871,Z2679,Z2679⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1032 29),(R Z5136 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R u40 Z2897 40),(R Z7133 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4340 u27 27),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5303 u115 115),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2254 48),(R Z6456 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u62 Z3190 62),(R Z7446 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z545,Z4610,Z545,Z545⟩,⟨(R u65 Z1704 65),(R Z5617 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6762,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3456,Z7717,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R Z4962 u27 27),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1852,(R Z5791 u115 115),Z1852,Z1852⟩,⟨(R Z2718 u84 84),Z6893,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4139 u32 32) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1087,(R Z5181 u84 84),Z1087,Z1087⟩,⟨Z2157,Z6188,Z2157,Z2157⟩,⟨(R u57 Z2940 57),(R Z7253 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4424 u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R Z5445 u27 27),Z1387,Z1387⟩,⟨Z2297,(R Z6553 u28 28),Z2297,Z2297⟩,⟨(R u126 Z3301 126),Z7520,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4682,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1752,(R (R Z5644 u32 32) u115 115),Z1752,Z1752⟩,⟨Z2584,Z6787,Z2584,Z2584⟩,⟨Z3522,(R Z7757 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),Z5018,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),(R Z5828 u115 115),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2761,Z6939,Z2761,Z2761⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R Z5065 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5910,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u126 Z2813 126),(R Z7000 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5241 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7337,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4478,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 (R u29 Z1458 29) 31),(R Z5484 u27 27),(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6701,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4906 u27 27) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1802,(R Z5698 u115 115),Z1802,Z1802⟩,⟨Z2667,(R Z6845 u28 28),Z2667,Z2667⟩,⟨Z3641,Z7830,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R Z5118 u32 32) u84 84),Z971,Z971⟩,⟨(R u71 Z2018 71),Z6024,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7058 u28 28),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4244,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,(R Z5280 u115 115),Z1212,Z1212⟩,⟨Z2238,Z6392,Z2238,Z2238⟩,⟨Z3104,Z7392,Z3104,Z3104⟩⟩,⟨⟨Z493,Z4578,Z493,Z493⟩,⟨Z1659,(R Z5592 u32 32),Z1659,Z1659⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6744,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3422,Z7682,Z3422,Z3422⟩⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨(R u40 Z1830 40),Z5766,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2683,Z6879,Z2683,Z2683⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4103 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R Z5152 u84 84) u115 115),Z1056,Z1056⟩,⟨(R u57 Z2099 57),Z6116,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2913,Z7156,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4352 u27 27) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5308,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,Z6480,Z2270,Z2270⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7470,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4616,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1733 u38 38),(R Z5622 u32 32),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u57 Z2509 57),(R Z6769 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z7732,Z3472,Z3472⟩⟩,⟨⟨(R Z754 u95 95),(R Z4982 u32 32),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1859,Z5803,Z1859,Z1859⟩,⟨Z2729,Z6898,Z2729,Z2729⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,(R Z5188 u84 84),Z1098,Z1098⟩,⟨Z2173,Z6220,Z2173,Z2173⟩,⟨(R (R u57 Z2948 57) u61 61),Z7274,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4436 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R Z5450 u27 27),Z1391,Z1391⟩,⟨Z2313,(R Z6565 u28 28),Z2313,Z2313⟩,⟨Z3317,(R Z7530 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z592 76),Z4688,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1757 102),(R Z5650 u32 32),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2596,Z6803,Z2596,Z2596⟩,⟨Z3528,(R Z7766 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),Z5026,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2769,Z6957,Z2769,Z2769⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5070 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,⟨Z2825,Z7018,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4196 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5245 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,Z6308,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7342,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4496 u115 115),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5495 u27 27),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6713,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3380,Z7616,Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4912 u84 84),Z653,Z653⟩,⟨(R Z1816 u115 115),Z5703,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2671,Z6859,Z2671,Z2671⟩,⟨Z3647,Z7842,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R (R Z5123 u32 32) u84 84),Z977,Z977⟩,⟨(R u71 Z2023 71),Z6040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7075,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4319 u27 27) u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R Z5287 u115 115),Z1228,Z1228⟩,⟨Z2242,Z6408,Z2242,Z2242⟩,⟨Z3117,Z7416,Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z4590,(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨(R u65 Z1689 65),(R Z5596 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u112 112),Z6750,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3428,(R Z7694 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨(R u40 Z1835 40),Z5777,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2703,Z6884,Z2703,Z2703⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u93 93),(R Z5162 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2119 121),Z6148,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2926,Z7198,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z337 7),(R Z4358 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5434 u27 27) u32 32),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),(R Z6493 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3201 126),Z7484,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4638,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u102 Z1739 102),(R Z5628 u32 32),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2541 121),Z6776,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3498,(R Z7745 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z785 76),Z4992,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1866 u104 104),(R Z5809 u115 115),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2740 u61 61),Z6920,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4159 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R Z5212 u27 27),Z1103,Z1103⟩,⟨(R Z2185 u122 122),Z6240,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2957 121),Z7288,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4447 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5468 u27 27) u115 115),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2320 u61 61),Z6625,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3324,Z7550,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z596 76),(R Z4700 u115 115),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1767,Z5668,Z1767,Z1767⟩,⟨(R Z2608 u122 122),Z6812,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3547,Z7800,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),Z5034,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1905 102),(R Z5855 u115 115),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 Z2774 62),(R Z6972 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5049 u115 115),Z877,Z877⟩,⟨(R u102 Z1956 102),(R Z5864 u115 115),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u62 Z2790 62),Z6989,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4170 u84 84) u115 115),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1115,(R Z5218 u27 27),Z1115,Z1115⟩,⟨Z2194,Z6264,Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z7306,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4453 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5475 u27 27),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2339,Z6652,Z2339,Z2339⟩,⟨Z3351,Z7587,Z3351,Z3351⟩⟩,⟨⟨(R u29 Z609 29),Z4712,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1787,Z5677,Z1787,Z1787⟩,⟨Z2620,(R Z6829 u28 28),Z2620,Z2620⟩,⟨Z3596,Z7813,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z943 u23 23) u27 27),(R (R Z5096 u27 27) u84 84),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2836 63),Z7031,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z271 u38 38),Z4223,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1198,Z5269,Z1198,Z1198⟩,⟨Z2226,Z6348,Z2226,Z2226⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z7358 u28 28),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4508,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1651,(R (R Z5501 u27 27) u115 115),Z1651,Z1651⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6727,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3388,(R Z7648 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z666,(R Z4918 u84 84),Z666,Z666⟩,⟨Z1822,Z5757,Z1822,Z1822⟩,⟨Z2676,Z6866,Z2676,Z2676⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4062 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R (R Z5133 u84 84) u115 115),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6060,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2885,Z7114,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z326 71),(R Z4332 u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),Z5299,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u48 Z2248 48),Z6440,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3123 u122 122),Z7441,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4603 u115 115),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1700 65),(R Z5613 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 (R u40 Z2456 40) 48),Z6757,(R u48 (R u40 Z2456 40) 48),(R u48 (R u40 Z2456 40) 48)⟩,⟨Z3452,Z7711,Z3452,Z3452⟩⟩,⟨⟨(R Z704 u94 94),(R Z4958 u27 27),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1846,Z5784,Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u115 115),Z6889,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R (R Z4130 u27 27) u84 84),Z88,Z88⟩,⟨Z1079,(R (R Z5178 u84 84) u115 115),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),Z7236,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4364 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5440 u27 27) u32 32),Z1369,Z1369⟩,⟨(R u76 Z2288 76),Z6524,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7510,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4676 u115 115),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1749 102),(R Z5640 u32 32),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2576,(R Z6783 u28 28),Z2576,Z2576⟩,⟨Z3506,(R Z7753 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z808 u112 112),Z5015,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨Z2755,Z6929,Z2755,Z2755⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R (R Z5060 u32 32) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1969 102),Z5890,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2807 126),(R Z6997 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5237 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2206,Z6281,Z2206,Z2206⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7329,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4463 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 (R u29 Z1448 29) 31),(R Z5479 u27 27),(R u31 (R u29 Z1448 29) 31),(R u31 (R u29 Z1448 29) 31)⟩,⟨Z2346,Z6672,Z2346,Z2346⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z632,Z4723,Z632,Z632⟩,⟨Z1792,Z5694,Z1792,Z1792⟩,⟨Z2635,(R Z6841 u28 28),Z2635,Z2635⟩,⟨Z3633,Z7822,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5100 u27 27) u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u7 Z1996 7),Z6008,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u23 23),Z7046,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u102 Z292 102),Z4239,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5275,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2235,(R Z6364 u28 28),Z2235,Z2235⟩,⟨(R (R Z3094 u28 28) u64 64),Z7380,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4568,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5588 u32 32),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u48 Z2402 48),(R Z6738 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3415,Z7665,Z3415,Z3415⟩⟩,⟨⟨Z679,Z4927,Z679,Z679⟩,⟨Z1827,(R Z5763 u115 115),Z1827,Z1827⟩,⟨Z2680,Z6872,Z2680,Z2680⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1041 29),(R Z5148 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2900 u64 64),Z7145,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4347 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5304 u115 115),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2256,Z6464,Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z7449 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4611,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1706,(R Z5619 u32 32),Z1706,Z1706⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6763,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3458,Z7727,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R Z4963 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1853,Z5793,Z1853,Z1853⟩,⟨Z2719,Z6894,Z2719,Z2719⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4140 u32 32) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5184 u84 84) u115 115),Z1088,Z1088⟩,⟨Z2159,Z6192,Z2159,Z2159⟩,⟨(R u57 Z2945 57),(R Z7255 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4429 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1388 u95 95),(R Z5446 u27 27),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2304,(R Z6560 u28 28),Z2304,Z2304⟩,⟨(R u126 Z3303 126),(R Z7524 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4683,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1754,(R (R Z5645 u32 32) u115 115),Z1754,Z1754⟩,⟨Z2585,Z6789,Z2585,Z2585⟩,⟨Z3524,(R Z7763 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u38 38),(R Z5829 u115 115),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2764,Z6942,Z2764,Z2764⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R Z5067 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5950,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7009,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5242 u32 32) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2214,Z6296,Z2214,Z2214⟩,⟨(R u57 Z3020 57),Z7339,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4482,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u31 (R u29 Z1459 29) 31),(R Z5485 u27 27),(R u31 (R u29 Z1459 29) 31),(R u31 (R u29 Z1459 29) 31)⟩,⟨(R u62 Z2354 62),Z6705,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z7605,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4908 u32 32) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1813,(R Z5699 u115 115),Z1813,Z1813⟩,⟨Z2668,(R Z6846 u28 28),Z2668,Z2668⟩,⟨Z3642,Z7831,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R (R Z5119 u32 32) u84 84),Z973,Z973⟩,⟨(R u71 Z2019 71),Z6028,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2873 u115 115) u127 127),Z7064,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z4247,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1217,Z5282,Z1217,Z1217⟩,⟨Z2239,Z6396,Z2239,Z2239⟩,⟨Z3105,Z7396,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z4582,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5593 u32 32) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2413 63),Z6745,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z685,(R Z4932 u115 115),Z685,Z685⟩,⟨(R u40 Z1831 40),(R Z5774 u115 115),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2684,Z6881,Z2684,Z2684⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4104 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R Z5154 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2112 121),Z6120,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2917,Z7168,Z2917,Z2917⟩⟩,⟨⟨Z334,(R Z4353 u27 27),Z334,Z334⟩,⟨(R u90 Z1316 90),Z5310,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2271,Z6484,Z2271,Z2271⟩,⟨(R u126 Z3195 126),Z7471,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4628,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1734 u38 38),(R Z5623 u32 32),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2512 57),Z6771,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3488,(R Z7741 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z4983 u32 32),Z758,Z758⟩,⟨Z1860,Z5805,Z1860,Z1860⟩,⟨Z2731,Z6899,Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1099,(R Z5190 u84 84),Z1099,Z1099⟩,⟨Z2177,Z6224,Z2177,Z2177⟩,⟨(R u121 Z2954 121),Z7275,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4439 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1392 u95 95),(R Z5451 u27 27),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2316 u61 61),(R Z6568 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3318,Z7539,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z593 76),(R Z4695 u115 115),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1758,Z5663,Z1758,Z1758⟩,⟨Z2599,Z6806,Z2599,Z2599⟩,⟨Z3531,(R Z7767 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1900 102),Z5835,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2770,(R Z6961 u28 28),Z2770,Z2770⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5071 u84 84),Z917,Z917⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5968,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2826,Z7019,Z2826,Z2826⟩⟩,⟨⟨Z247,(R Z4203 u32 32),Z247,Z247⟩,⟨(R Z1177 u95 95),Z5252,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2221,Z6328,Z2221,Z2221⟩,⟨(R u57 Z3032 57),Z7349,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4498,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5496 u27 27),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 Z2367 62),Z6715,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,Z7627,Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4913 u84 84),Z654,Z654⟩,⟨(R Z1817 u115 115),Z5705,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2672,Z6860,Z2672,Z2672⟩,⟨Z3649,Z7849,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3903 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R (R Z5124 u32 32) u84 84),Z980,Z980⟩,⟨(R Z2024 u104 104),Z6044,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7078,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4320 u27 27) u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5288,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2243 48),(R Z6412 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3118 u122 122),(R Z7434 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4598,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u65 Z1692 65),(R Z5608 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6751,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3430,(R Z7695 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4953 u27 27) u32 32),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u40 Z1836 40),(R Z5779 u115 115),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2704,Z6885,Z2704,Z2704⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u93 93),(R Z5163 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2121 121),Z6156,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2927 u104 104),Z7199,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4359 u27 27),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5435 u27 27) u32 32),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2278 76),(R Z6496 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3202 126),Z7485,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4639,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1741,(R Z5629 u32 32),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6777,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,(R Z7746 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z790 76),Z4993,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1867 u104 104),Z5811,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2741 u61 61),(R Z6922 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4160 u84 84),Z164,Z164⟩,⟨Z1105,(R Z5213 u27 27),Z1105,Z1105⟩,⟨(R Z2186 u122 122),Z6244,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2958 121),Z7295,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4448 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R Z5469 u27 27),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2321 u61 61),Z6628,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z597 76),(R Z4703 u115 115),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1770,Z5669,Z1770,Z1770⟩,⟨(R Z2610 u122 122),Z6815,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3550,Z7801,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z5042 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,Z5857,Z1909,Z1909⟩,⟨(R u62 Z2777 62),Z6978,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z5052,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1957 102),(R Z5866 u115 115),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2800 126),Z6990,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4171 u84 84) u115 115),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1118,(R Z5219 u27 27),Z1118,Z1118⟩,⟨Z2196,Z6268,Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z7316,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),(R (R Z5476 u27 27) u115 115),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2342,Z6660,Z2342,Z2342⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z618 29),Z4715,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1788,Z5678,Z1788,Z1788⟩,⟨Z2623,Z6835,Z2623,Z2623⟩,⟨Z3613,Z7817,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R (R Z5097 u27 27) u84 84) u115 115),Z954,Z954⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z7033,Z2837,Z2837⟩⟩,⟨⟨(R u102 Z288 102),Z4231,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1201,Z5271,Z1201,Z1201⟩,⟨Z2232,Z6352,Z2232,Z2232⟩,⟨Z3071,(R Z7359 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z479 76),Z4554,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1652,(R Z5503 u27 27),Z1652,Z1652⟩,⟨(R u126 Z2393 126),Z6728,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R Z7649 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z667,(R Z4919 u84 84),Z667,Z667⟩,⟨(R u40 Z1823 40),Z5758,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2677,Z6867,Z2677,Z2677⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4064 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u28 28),(R Z5134 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6076,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u40 Z2888 40),Z7127,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4334 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),Z5300,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7442,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4604 u115 115),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1701 65),(R Z5614 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6760,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3454,Z7714,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z733 71),(R Z4960 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1847,Z5786,Z1847,Z1847⟩,⟨(R (R Z2716 u84 84) u115 115),Z6890,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4131 u27 27) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1081,(R Z5179 u84 84),Z1081,Z1081⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨(R u57 Z2937 57),(R Z7238 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4422 u32 32),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1375,(R (R Z5441 u27 27) u32 32),Z1375,Z1375⟩,⟨(R Z2289 u112 112),Z6532,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7512 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z586 76),Z4679,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u102 Z1750 102),(R Z5641 u32 32),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2581,Z6785,Z2581,Z2581⟩,⟨Z3512,(R Z7755 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z5016 u115 115),Z811,Z811⟩,⟨Z1885,Z5825,Z1885,Z1885⟩,⟨Z2757,Z6931,Z2757,Z2757⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5061 u84 84),Z897,Z897⟩,⟨(R (R u102 Z1971 102) u104 104),Z5894,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u126 Z2809 126),(R Z6998 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4178 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5238 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z6284,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7332,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R Z4464 u32 32),Z436,Z436⟩,⟨(R u31 (R u29 Z1449 29) 31),(R Z5482 u27 27),(R u31 (R u29 Z1449 29) 31),(R u31 (R u29 Z1449 29) 31)⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),Z4724,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1793,Z5695,Z1793,Z1793⟩,⟨Z2637,(R Z6842 u28 28),Z2637,Z2637⟩,⟨Z3635,Z7827,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5115 u32 32) u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u7 Z1997 7),Z6016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,Z7049,Z2854,Z2854⟩⟩,⟨⟨(R u102 Z293 102),Z4240,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5277,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2236,Z6376,Z2236,Z2236⟩,⟨(R (R Z3097 u28 28) u64 64),Z7382,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4571 u115 115),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5589 u32 32),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6740,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3417,Z7672,Z3417,Z3417⟩⟩,⟨⟨Z680,Z4928,Z680,Z680⟩,⟨Z1828,Z5764,Z1828,Z1828⟩,⟨Z2681,Z6873,Z2681,Z2681⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u23 23),(R Z5149 u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2909,Z7154,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z331 71),(R Z4348 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5305 u115 115),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u48 Z2259 48),Z6468,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u62 Z3192 62),(R Z7450 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4614,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1712,(R (R Z5620 u32 32) u115 115),Z1712,Z1712⟩,⟨(R (R u48 Z2477 48) u64 64),Z6764,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3469,Z7728,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4964 u27 27),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1854,Z5794,Z1854,Z1854⟩,⟨Z2722,Z6895,Z2722,Z2722⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1090,(R (R Z5185 u84 84) u115 115),Z1090,Z1090⟩,⟨Z2162,Z6208,Z2162,Z2162⟩,⟨(R u57 Z2946 57),(R Z7256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4431 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u95 95),(R Z5448 u27 27),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2306,(R Z6561 u28 28),Z2306,Z2306⟩,⟨(R u126 Z3305 126),(R Z7528 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4684,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1755 102),(R Z5647 u32 32),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2586,Z6791,Z2586,Z2586⟩,⟨Z3525,(R Z7764 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),Z5021,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5830 u115 115),Z1897,Z1897⟩,⟨Z2766,Z6945,Z2766,Z2766⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5068 u84 84) u115 115),Z909,Z909⟩,⟨(R u102 Z1975 102),Z5956,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 Z2816 126),Z7012,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5243 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,Z6300,Z2216,Z2216⟩,⟨(R u57 Z3021 57),Z7340,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4484,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R Z5486 u27 27),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨(R u62 Z2358 62),Z6708,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3376,Z7614,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R Z4909 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1814 u115 115),(R Z5700 u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2669,Z6856,Z2669,Z2669⟩,⟨Z3644,Z7837,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R (R Z5121 u32 32) u84 84),Z974,Z974⟩,⟨(R u71 Z2021 71),Z6029,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2874 u115 115),Z7067,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,Z5283,Z1223,Z1223⟩,⟨Z2240,Z6400,Z2240,Z2240⟩,⟨Z3114,(R Z7401 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4583,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u1 Z1666 1),(R Z5594 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,Z6746,Z2438,Z2438⟩,⟨Z3425,(R Z7690 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z687,Z4933,Z687,Z687⟩,⟨Z1833,Z5775,Z1833,Z1833⟩,⟨Z2685,Z6882,Z2685,Z2685⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5155 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z6124,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2922,Z7186,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z335 7),(R Z4355 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),(R (R Z5431 u27 27) u32 32),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u76 Z2272 76),Z6488,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3197 126),Z7472,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4631 u115 115),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1735 u38 38),(R Z5626 u32 32),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2518 57),Z6772,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3489,(R Z7742 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u48 Z773 48),(R Z4985 u32 32),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1864,(R Z5807 u115 115),Z1864,Z1864⟩,⟨Z2735,Z6900,Z2735,Z2735⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z4154 u84 84),Z141,Z141⟩,⟨Z1101,(R (R Z5209 u27 27) u32 32),Z1101,Z1101⟩,⟨Z2180,Z6232,Z2180,Z2180⟩,⟨(R u121 Z2955 121),Z7276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4440 u32 32),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1393 u95 95),(R Z5452 u27 27),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2318 u61 61),Z6608,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,Z7546,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z594 76),(R Z4696 u115 115),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,⟨Z3534,(R Z7768 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R Z5031 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1902 102),(R Z5853 u115 115),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2771,Z6965,Z2771,Z2771⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5089 u27 27) u32 32) u84 84),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5972,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u63 Z2827 63),Z7021,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z268,Z4206,Z268,Z268⟩,⟨Z1182,Z5254,Z1182,Z1182⟩,⟨Z2222,Z6336,Z2222,Z2222⟩,⟨(R u121 Z3047 121),Z7350,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4500,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1520 62),(R Z5497 u27 27),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),Z6716,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7630,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4915 u84 84),Z657,Z657⟩,⟨Z1818,Z5753,Z1818,Z1818⟩,⟨Z2673,Z6861,Z2673,Z2673⟩,⟨Z3651,Z7851,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3915 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R (R Z5125 u32 32) u84 84),Z982,Z982⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6048,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2878,Z7088,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4322 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),Z5289,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2244,Z6420,Z2244,Z2244⟩,⟨(R Z3119 u122 122),Z7436,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4599,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),(R Z5609 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6753,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3443,(R Z7696 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z701 u94 94),(R Z4954 u27 27),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u40 Z1837 40),(R Z5780 u115 115),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2706,Z6886,Z2706,Z2706⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5168 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z6160,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2928 u104 104),Z7208,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4360 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5437 u27 27) u32 32),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2282,Z6508,Z2282,Z2282⟩,⟨(R u126 Z3207 126),Z7487,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4643,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1743 102),(R Z5630 u32 32),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2550 121),Z6778,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,(R Z7750 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z795 76),(R Z4997 u115 115),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1868,Z5812,Z1868,Z1868⟩,⟨(R Z2743 u61 61),Z6925,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4166 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1106,(R Z5214 u27 27),Z1106,Z1106⟩,⟨(R Z2187 u122 122),Z6248,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2959 121),(R Z7297 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4450 u32 32) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),(R Z5470 u27 27),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2325,Z6632,Z2325,Z2325⟩,⟨Z3328,Z7571,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z598 76),(R Z4704 u115 115),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1773,Z5670,Z1773,Z1773⟩,⟨(R Z2611 u122 122),Z6822,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3551,Z7804,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),Z5043,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5858,Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z6979,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,Z5054,Z887,Z887⟩,⟨(R u102 Z1960 102),Z5869,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2803 126),Z6991,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4172 u84 84) u115 115),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u94 94),(R Z5220 u27 27),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7322 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4459 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5477 u27 27),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2344,Z6664,Z2344,Z2344⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z621 u15 15),Z4716,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1790,Z5683,Z1790,Z1790⟩,⟨Z2632,Z6836,Z2632,Z2632⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z5098 u27 27) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5992 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2839 63),Z7035,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4235 u115 115),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5273,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2233,Z6356,Z2233,Z2233⟩,⟨(R Z3092 u64 64),(R Z7360 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4556,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5504 u27 27),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6730,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3412,(R Z7650 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z676,(R Z4922 u27 27),Z676,Z676⟩,⟨(R u40 Z1824 40),Z5759,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2678,Z6868,Z2678,Z2678⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4071 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5135 u84 84),Z1023,Z1023⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6088,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u40 Z2890 40),(R Z7130 u28 28),(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4336 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨(R u48 Z2253 48),Z6452,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7443,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z535,Z4608,Z535,Z535⟩,⟨(R u65 Z1703 65),(R Z5615 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2461 48),Z6761,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,Z7715,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4961 u27 27) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1848,Z5790,Z1848,Z1848⟩,⟨(R (R Z2717 u84 84) u115 115),(R Z6891 u28 28),(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4132 u27 27) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5180 u84 84),Z1082,Z1082⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R u57 Z2939 57),(R Z7250 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4423 u32 32),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1376,(R Z5444 u27 27),Z1376,Z1376⟩,⟨Z2295,(R Z6548 u28 28),Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4680,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u102 Z1751 102),(R (R Z5643 u32 32) u115 115),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2582,Z6786,Z2582,Z2582⟩,⟨Z3519,(R Z7756 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z5826,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2758,(R Z6936 u28 28),Z2758,Z2758⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R Z5063 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5906,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6999 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5239 u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z6288,Z2210,Z2210⟩,⟨Z3018,(R Z7333 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4474,Z440,Z440⟩,⟨(R u31 (R u29 Z1450 29) 31),(R (R Z5483 u27 27) u115 115),(R u31 (R u29 Z1450 29) 31),(R u31 (R u29 Z1450 29) 31)⟩,⟨Z2348,Z6700,Z2348,Z2348⟩,⟨Z3372,(R Z7595 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z647,(R Z4904 u84 84),Z647,Z647⟩,⟨Z1796,Z5696,Z1796,Z1796⟩,⟨Z2666,(R Z6844 u28 28),Z2666,Z2666⟩,⟨Z3637,Z7828,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u115 115),(R (R Z5117 u32 32) u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,Z7050,Z2855,Z2855⟩⟩,⟨⟨Z294,Z4243,Z294,Z294⟩,⟨Z1210,Z5279,Z1210,Z1210⟩,⟨Z2237,Z6380,Z2237,Z2237⟩,⟨Z3103,Z7385,Z3103,Z3103⟩⟩,⟨⟨(R u90 Z485 90),Z4576,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1658 u94 94),(R Z5590 u32 32),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6741,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3420,Z7676,Z3420,Z3420⟩⟩,⟨⟨Z682,Z4929,Z682,Z682⟩,⟨(R u40 Z1829 40),Z5765,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2682,Z6878,Z2682,Z2682⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5151 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2911,Z7155,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4350 u27 27) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5307,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u12 12),Z6472,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u62 Z3193 62),Z7461,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4615,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1726,(R Z5621 u32 32),Z1726,Z1726⟩,⟨Z2507,Z6766,Z2507,Z2507⟩,⟨Z3471,Z7729,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4981 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1858,(R Z5802 u115 115),Z1858,Z1858⟩,⟨Z2723,Z6897,Z2723,Z2723⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1097,(R Z5187 u84 84),Z1097,Z1097⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4435 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1390 u95 95),(R (R Z5449 u27 27) u115 115),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2310,(R Z6564 u28 28),Z2310,Z2310⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7529 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u76 Z591 76),Z4687,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u102 Z1756 102),(R Z5648 u32 32),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2590,(R Z6796 u28 28),Z2590,Z2590⟩,⟨Z3527,(R Z7765 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),Z5023,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1898 102),Z5832,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2767,Z6952,Z2767,Z2767⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R Z5069 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5960,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7016,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4195 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5244 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,Z6304,Z2217,Z2217⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7341,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4495 u115 115),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5494 u27 27) u115 115),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6712,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩,⟨⟨Z652,(R Z4911 u84 84),Z652,Z652⟩,⟨(R Z1815 u115 115),Z5702,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2670,Z6857,Z2670,Z2670⟩,⟨Z3645,Z7838,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z976,(R (R (R Z5122 u32 32) u84 84) u115 115),Z976,Z976⟩,⟨(R u71 Z2022 71),Z6032,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2875 u127 127),(R Z7072 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4318 u27 27) u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z5286,Z1224,Z1224⟩,⟨Z2241,Z6404,Z2241,Z2241⟩,⟨Z3115,(R Z7413 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4584,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u1 Z1672 1),(R Z5595 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6749,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3427,(R Z7693 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z689,Z4934,Z689,Z689⟩,⟨Z1834,Z5776,Z1834,Z1834⟩,⟨Z2686,Z6883,Z2686,Z2686⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4111,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u93 93),(R Z5157 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2117 121),Z6128,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2925 u104 104),Z7195,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4356 u27 27),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),(R (R Z5433 u27 27) u32 32),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2276,Z6492,Z2276,Z2276⟩,⟨(R u126 Z3198 126),Z7483,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4636,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1738 u38 38),(R (R Z5627 u32 32) u115 115),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2538 121),Z6775,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3495,(R Z7744 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z4989 u32 32),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R Z1865 u104 104),(R Z5808 u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2738,Z6916,Z2738,Z2738⟩,Z3760⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4156 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1102,(R Z5210 u27 27),Z1102,Z1102⟩,⟨(R Z2183 u122 122),Z6236,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2956 121),Z7287,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4445 u32 32),Z387,Z387⟩,⟨(R u90 Z1421 90),(R Z5467 u27 27),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2319 u61 61),Z6616,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3322,Z7548,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z595 76),(R Z4699 u115 115),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1765,(R Z5667 u115 115),Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6811,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3545,Z7799,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),Z5033,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1903 102),(R Z5854 u115 115),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2772,Z6968,Z2772,Z2772⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u23 23),(R (R Z5092 u27 27) u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5976,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2828,Z7023,Z2828,Z2828⟩⟩,⟨⟨(R Z269 u38 38),Z4218,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨Z2223,Z6340,Z2223,Z2223⟩,⟨(R u121 Z3048 121),(R Z7354 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4504,Z473,Z473⟩,⟨Z1649,(R (R Z5499 u27 27) u115 115),Z1649,Z1649⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6721 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3385,Z7631,Z3385,Z3385⟩⟩,⟨⟨Z663,(R (R Z4916 u84 84) u115 115),Z663,Z663⟩,⟨(R u40 Z1819 40),Z5755,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2674,Z6863,Z2674,Z2674⟩,⟨Z3656,Z7852,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4050 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R Z5128 u84 84),Z986,Z986⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6052,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u40 Z2881 40),(R Z7097 u28 28),(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4324 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),Z5290,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2245,Z6424,Z2245,Z2245⟩,⟨(R Z3120 u122 122),Z7437,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z523 76),Z4600,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1695 65),(R Z5611 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6754 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3445,Z7705,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u94 94),(R Z4956 u27 27),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1838,(R Z5781 u115 115),Z1838,Z1838⟩,⟨Z2709,Z6887,Z2709,Z2709⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4122 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5169 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z6168,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2929 u104 104),(R Z7217 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4362 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5438 u27 27) u32 32) u115 115),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),Z6512,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7488,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4644,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u102 Z1744 102),(R (R Z5638 u32 32) u115 115),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2551 121),Z6779,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3503,(R Z7751 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z796 76),Z5012,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1869 u104 104),Z5814,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2744 u61 61),Z6926,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4167 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1108,(R Z5216 u27 27),Z1108,Z1108⟩,⟨(R Z2188 u122 122),Z6252,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2960 121),Z7300,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4451 u32 32) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,(R Z5471 u27 27),Z1427,Z1427⟩,⟨Z2332,Z6644,Z2332,Z2332⟩,⟨Z3335,Z7577,Z3335,Z3335⟩⟩,⟨⟨Z599,Z4710,Z599,Z599⟩,⟨Z1779,Z5672,Z1779,Z1779⟩,⟨(R Z2612 u122 122),Z6826,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3591,Z7806,Z3591,Z3591⟩⟩,⟨⟨Z859,Z5044,Z859,Z859⟩,⟨Z1923,Z5860,Z1923,Z1923⟩,⟨(R u62 Z2783 62),Z6980,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35747 ok35747)
