import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s38322 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 891813891624452122) (lf 90117)) (node (lf 123708011454609) (lf 981894678989979720) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751483038) (lf 9371783759039157452854) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862815) (lf 108863999754248) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1663115) (lf 3408225) (lf 104465954013220) (lf 1663115)) (node (lf 127555161342116) (lf 1144037459715145824) (lf 127555161342116) (lf 127555161342116)) (node (lf 56630687883331) (lf 7822320312737077985344) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266164902) (lf 8191048000041778364428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 1008892087498440732) (lf 909835988728627270) (lf 46732801187861)) (node (lf 1369155863667154990) (lf 1116978477548617756) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5436465227) (lf 9372062998708729348180) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 7305631310497920057364) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 1144013269854748683) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 8265123224305089069100) (lf 12953526455) (lf 12953526455)) (node (lf 65427317907479) (lf 738672804676943880) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 8560009908611962896406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 3375425) (lf 8781650062872800903194) (lf 1138823)) (node (lf 801734203301724323) (lf 116554004594699) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 141300197744801) (lf 954863184077553718) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321425) (lf 1044942872669356040) (lf 15101321425) (lf 15101321425))) (node (node (lf 385055) (lf 3359091) (lf 999900283486847014) (lf 385055)) (node (lf 6862972516324592599178) (lf 7379472334386467536924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874311) (lf 1116998268757917760) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040681643) (lf 7305658327697637818380) (lf 16040681643) (lf 16040681643))) (node (node (lf 99516339626117) (lf 864785695515344940) (lf 1044949475510779984) (lf 99516339626117)) (node (lf 12282405043) (lf 6862999537914772619308) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 1008926170815397978) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 7305676346494193844244) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103914386137229) (lf 1035927976698888203) (lf 103914386137229) (lf 103914386137229)) (node (lf 172627285393434) (lf 7379535397975390371892) (lf 172627285393434) (lf 172627285393434)) (node (lf 52232909905995) (lf 104463939616776) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 882806692101259286) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 828755800662294560) (lf 1409392645)) (node (lf 1351813) (lf 1144030862041055243) (lf 1351813) (lf 1351813)) (node (lf 6644359235) (lf 9150620988537844842550) (lf 6644359235) (lf 6644359235)) (node (lf 1900740) (lf 6051198665889813790732) (lf 1900740) (lf 1900740))) (node (node (lf 1695903) (lf 3416479) (lf 891813892698193962) (lf 1695903)) (node (lf 103915460059277) (lf 8264961085922410414108) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 1117002666804428872) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 891817189219811340) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237141) (lf 1116987274648551468) (lf 1237141) (lf 1237141)) (node (lf 103915996881045) (lf 9150404810258172526636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 1144050653250650224) (lf 14027399313) (lf 14027399313)) (node (lf 141304358953199) (lf 8191237155624174780436) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805829783) (lf 1008908580172857402) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 9150485879449511854132) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 999887084514967560) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3490133) (lf 909831589071503392) (lf 581639)) (node (lf 15503581351) (lf 1035947770123173978) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 8486457139288823463994) (lf 1614019) (lf 1614019)) (node (lf 108203214755541699262988326) (lf 828744804203675660) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5570224147) (lf 9060614155) (lf 7674728336952530599984) (lf 5570224147)) (node (lf 11879702699) (lf 8265042150715703230492) (lf 11879702699) (lf 11879702699)) (node (lf 14698504387) (lf 1035944469373567060) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 7231799298206673846292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120407194837147) (lf 98961818288139) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 8043681230626878980140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 693635708220506120) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 828747003898052630) (lf 17249067233) (lf 17249067233))) (node (node (lf 1297089473536073758) (lf 981890280943468608) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 140200686117051) (lf 9371927873127721943092) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701911) (lf 101166478606344) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 6272640667264605274138) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 1071957876719599642) (lf 155659)) (node (lf 2885984291) (lf 1008916274136809483) (lf 2885984291) (lf 2885984291)) (node (lf 21475369008) (lf 7822320307239519846454) (lf 21475369008) (lf 21475369008)) (node (lf 1008928926708908190) (lf 127555697704968) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1206988890263601156) (lf 3539297) (lf 7674737337554715590692) (lf 1206988890263601156)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 9150485886046581620800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 828750301761896460) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981059645083369476) (lf 85770967580700) (lf 1071965575314260038) (lf 10182981059645083369476)) (node (lf 12953460909) (lf 9150566931048665137180) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 1117012562409111638) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 6125057704176870785044) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305635340) (lf 864791188308672523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622839) (lf 9371927868729675431980) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419007622332438) (lf 101165136265224) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3522881) (lf 855774099891585056) (lf 1204363)) (node (lf 1315075282931302404) (lf 1008922871206674439) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 141300197630113) (lf 1008906378532274230) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 1071965570347876360) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187979) (lf 3506547) (lf 999903582021730342) (lf 1187979)) (node (lf 3288703019) (lf 8264916049926136627228) (lf 3288703019) (lf 3288703019)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 1654954) (lf 8560036924712169029644) (lf 1654954) (lf 1654954))) (node (node (lf 1237015) (lf 954857684640038919) (lf 8560199085085080240196) (lf 1237015)) (node (lf 12550856883) (lf 810742496698466348) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 9150621008329054142554) (lf 16040845519) (lf 16040845519)) (node (lf 17249018089) (lf 7453277320681902964756) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414157133615939732) (lf 1116992771199516683) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559987) (lf 837768494254080052) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558297154224209946) (lf 936833390257324040) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 999900282413105174) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 7674638256163890004000) (lf 4630683653)) (node (lf 1368103) (lf 123151745466379) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 15570862244) (lf 828743704692031500) (lf 15570862244) (lf 15570862244))) (node (node (lf 11879456909) (lf 3441023) (lf 909831589742592042) (lf 11879456909)) (node (lf 846773498580123812) (lf 8043618171436002656284) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15638077641) (lf 9150566955237920948296) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 7674737324360576057356) (lf 17114718383) (lf 17114718383))) (node (node (lf 1319061) (lf 819754097288069172) (lf 1319061) (lf 1319061)) (node (lf 846776247694688404) (lf 8043618180232095678508) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839167571) (lf 720652908340805640) (lf 5839167571) (lf 5839167571)) (node (lf 141304358887615) (lf 8191246162823429537812) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819095707) (lf 1116994971229945914) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 8486457135990288580660) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 936838887815544840) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 8560226081394077073430) (lf 3326235) (lf 3326235)))) (node (node (node (lf 145136138895364) (lf 3424599) (lf 7305793446681575456800) (lf 145136138895364)) (node (lf 11879637157) (lf 1117012563415990362) (lf 11879637157) (lf 11879637157)) (node (lf 14295834821) (lf 981886979388653626) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 7453160222693544607756) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 810733698323546123) (lf 7674755358550294872112) (lf 14161191059)) (node (lf 11745452199) (lf 9371846795140289593372) (lf 11745452199) (lf 11745452199)) (node (lf 14832722117) (lf 8486484175180238897236) (lf 14832722117) (lf 14832722117)) (node (lf 974899) (lf 6051225691885624573972) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 1008905281637974068) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841239) (lf 9150485875051465343020) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 792714901499052040) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 7674539171474529533974) (lf 17248821441) (lf 17248821441))) (node (node (lf 123705863954589) (lf 1008911876090232843) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117039) (lf 9371954894725486215220) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909938767) (lf 1044928579017981960) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7674593216869081333786) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 8560172040397571784730) (lf 548883)) (node (lf 3422871587) (lf 109960223391816) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 8486403093894271664182) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144036915530023070) (lf 111063425695752) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11611021453) (lf 3309929) (lf 828759099599880230) (lf 11611021453)) (node (lf 102816082665643) (lf 1144040757645852683) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 8265096213702441074752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 8191075021639542636556) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626131) (lf 1116978478823964700) (lf 999913478834339920) (lf 99516339626131)) (node (lf 864788446912544912) (lf 9150593952646429409308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 8191093040436098662420) (lf 17114800375) (lf 17114800375))) (node (node (lf 103914654638235) (lf 954863185889493046) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515701) (lf 1116987273641852972) (lf 1515701) (lf 1515701)) (node (lf 1745097) (lf 909809593067159560) (lf 1745097) (lf 1745097)) (node (lf 3260681) (lf 8191102048734865047574) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3227973) (lf 6494001599448057430048) (lf 1597587)) (node (lf 1351843) (lf 1035944471588290644) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595480224) (lf 1144014369366655030) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821457) (lf 999913472794427400) (lf 17248821457) (lf 17248821457))) (node (node (lf 1695889) (lf 3408249) (lf 8191246172719034187814) (lf 1695889)) (node (lf 3288703013) (lf 8043591149838238384156) (lf 3288703013) (lf 3288703013)) (node (lf 12101532526851584983048) (lf 8486457146985404858440) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826572574823) (lf 7305703363693911605260) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777031044682629126) (lf 94563771711499) (lf 8191264204709729747014) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 810742498443296812) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 9372063002007264231514) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105533) (lf 936849887495585812) (lf 2105533) (lf 2105533))) (node (node (lf 1302559) (lf 900822189115768890) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 864790090273521716) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 765699900402040840) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 999903580947988502) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 882806692772347936) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 7516897291) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 900822185827434554) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 102263641554955) (lf 8560181056392919564330) (lf 14027202705)) (node (lf 846773498580074636) (lf 7822284264148849655836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360290619402) (lf 9371954905720602493000) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584211025) (lf 8560226075896518934540) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 864790093561856052) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 7379562415175108132908) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 101164465094664) (lf 5839151171) (lf 5839151171)) (node (lf 140204310257855) (lf 8191264177221939052564) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966841503) (lf 900825487650652224) (lf 14966841503) (lf 14966841503)) (node (lf 12953559197) (lf 1035926877187522612) (lf 12953559197) (lf 12953559197)) (node (lf 1810645) (lf 104464745021448) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3391835) (lf 7674737335355692335136) (lf 1138699)) (node (lf 15637815463) (lf 1144034160575987723) (lf 15637815463) (lf 15637815463)) (node (lf 1613957) (lf 981886980865081402) (lf 1613957) (lf 1613957)) (node (lf 135805726941383) (lf 8781325796003048243212) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 864776894657298443) (lf 111063426596938) (lf 12013756563)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 14027366541) (lf 8486511196778003169364) (lf 14027366541) (lf 14027366541)) (node (lf 1666396739890462770) (lf 7305604288900155785236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6862900449933387776138) (lf 98963563118599) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 8265096202707324796972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804037) (lf 891794094777597960) (lf 14832804037) (lf 14832804037)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 105560632983563) (lf 12953329821) (lf 12953329821)) (node (lf 140200551866551) (lf 1116991671688364084) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418591) (lf 891809487940616200) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326247) (lf 7305676349792728727578) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8560181047596826542106) (lf 1138821)) (node (lf 12013838499) (lf 1117002668079775816) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 954863182332723254) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 891820483057057800) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 882806693175001126) (lf 6346382602072256233604)) (node (lf 12550774955) (lf 1144050653854679160) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9371900858127027437632) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 7674584201973245181964) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295474325) (lf 810742494416699403) (lf 909835989131280454) (lf 14295474325)) (node (lf 3557187619) (lf 1116978477548830748) (lf 3557187619) (lf 3557187619)) (node (lf 14027448519) (lf 1144040757645852758) (lf 14027448519) (lf 14027448519)) (node (lf 17114783927) (lf 7305658332095684329492) (lf 17114783927) (lf 17114783927))) (node (node (lf 103914386186381) (lf 981884780365135883) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 8043600170231632674868) (lf 16711688377) (lf 16711688377)) (node (lf 2040033) (lf 720660604922314760) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3260743) (lf 7305658338692754096160) (lf 872488965)) (node (lf 11611185285) (lf 116555749425163) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 9371927874227233570870) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 1071978764487606280) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1302663) (lf 3506553) (lf 8560226090190170095654) (lf 1302663)) (node (lf 103915728511147) (lf 6863008536317934354460) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 981894675970048072) (lf 13490512069) (lf 13490512069)) (node (lf 13503521126143398363182) (lf 891813890684928012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282159251) (lf 1008900880973791243) (lf 8781650087062056714310) (lf 12282159251)) (node (lf 169328347856916) (lf 7379517379178834346028) (lf 169328347856916) (lf 169328347856916)) (node (lf 1513271053890756686) (lf 1144037459111051360) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1720444884563640414) (lf 936853186030469140) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 102263641784378) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 900818887292551220) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 882793492458504200) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 8191237156723686408214) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3375445) (lf 999900283084193824) (lf 1105927)) (node (lf 11745419427) (lf 139646433148939) (lf 11745419427) (lf 11745419427)) (node (lf 1459205866317692932) (lf 9150485882748046737466) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 56631493189671) (lf 8781316788803793485836) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812111379) (lf 9060401163) (lf 999900284157935664) (lf 1812111379)) (node (lf 7449485359) (lf 9150449837458353291292) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 1117002666804641864) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 6051207677487115059220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85231410240267290920763402) (lf 900818890849321012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512780695877238806) (lf 9150449846254446313516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916691) (lf 936825693675814920) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708849987774) (lf 8781587009179482718228) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 53330676293663) (lf 954868683447631936) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 8265123228703135580212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690034775) (lf 936839987327189000) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 7305631313796454940698) (lf 3244321) (lf 3244321)))) (node (node (node (lf 614411) (lf 3211615) (lf 8191291205416773091360) (lf 614411)) (node (lf 15637880997) (lf 123154362925152) (lf 15637880997) (lf 15637880997)) (node (lf 56629748359235) (lf 9150620990736868098106) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365787996358) (lf 828747003226963980) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 29139004465171) (lf 85770967367708) (lf 891820490707484740) (lf 29139004465171)) (node (lf 62126769446959) (lf 981870486714236956) (lf 62126769446959) (lf 62126769446959)) (node (lf 120960239353996) (lf 1035944470044786772) (lf 120960239353996) (lf 120960239353996)) (node (lf 16510501042) (lf 6051252713483388846100) (lf 16510501042) (lf 16510501042))) (node (node (lf 8043618172539877081226) (lf 1116991672695062580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 9371900847131911159852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470487) (lf 1044916484389896200) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 7305631311597431685142) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454621) (lf 1144019866924613643) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551833759) (lf 7822257256844736544822) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195727) (lf 1044931877552914440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 828759098794573850) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 909828290133966874) (lf 155653)) (node (lf 8265006124671624773776) (lf 981894675969933323) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588483047582) (lf 7379562420672666271798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612367) (lf 111063023042568) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1155085) (lf 3440993) (lf 891813892295540772) (lf 1155085)) (node (lf 127555698213028) (lf 1144037459110920203) (lf 127555698213028) (lf 127555698213028)) (node (lf 56630687948871) (lf 900825484362317888) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 6051252709085342334988) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46732801122309) (lf 1008892084880637963) (lf 936857586492899398) (lf 46732801122309)) (node (lf 11879702701) (lf 1144000075715493916) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 1008926169741606998) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 837769595309211702) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 8486484153190006341676) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 747680004065902600) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3408193) (lf 6125057710773940551712) (lf 1204359)) (node (lf 1351717) (lf 981901276059746388) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 9150539923744552026166) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821471) (lf 936857579513495560) (lf 17248821471) (lf 17248821471))) (node (node (lf 647199) (lf 3391859) (lf 1044936279760633894) (lf 647199)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8265123235300205346880) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949898) (lf 7453232280287582666764) (lf 1949898) (lf 1949898))) (node (node (lf 117108525670533) (lf 864785690750451723) (lf 8191246189211708604484) (lf 117108525670533)) (node (lf 12550840499) (lf 7084360466799689891884) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 7674611227969055965204) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 121506572181645) (lf 100064618741814) (lf 121506572181645) (lf 121506572181645)) (node (lf 172627285327898) (lf 7822257255745224917044) (lf 172627285327898) (lf 172627285327898)) (node (lf 52232909840411) (lf 882790193923571720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 7305676353091263610912) (lf 2483134469)) (node (lf 12148121765) (lf 119855827861590) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 1116992771199991862) (lf 13356277955) (lf 13356277955)) (node (lf 1900708) (lf 6124985642184786214924) (lf 1900708) (lf 1900708))) (node (node (lf 1695919) (lf 3359103) (lf 909828291207708714) (lf 1695919)) (node (lf 97318390243469) (lf 8486322014807327686684) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 1144024264971305032) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 909831587729326092) (lf 16040911055) (lf 16040911055))) (node (node (lf 1319063) (lf 1116987273641295883) (lf 1319063) (lf 1319063)) (node (lf 846777897163571364) (lf 9371765739143089799212) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101206673) (lf 666609712007053320) (lf 15101206673) (lf 15101206673)) (node (lf 141304358953183) (lf 8560172037099036901396) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819112095) (lf 1035930177937129530) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 9371846808334429126708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 1044923081459761160) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 8560181045397803286550) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3539285) (lf 936853186835775520) (lf 1237127)) (node (lf 15503646887) (lf 1035947767908483083) (lf 15503646887) (lf 15503646887)) (node (lf 14295802051) (lf 954865383100809274) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118569510) (lf 855766401967898636) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10134659219) (lf 136348502523915) (lf 8191237171017337569328) (lf 10134659219)) (node (lf 11879702695) (lf 8486403079600620503068) (lf 11879702695) (lf 11879702695)) (node (lf 14027415749) (lf 116555749441620) (lf 14027415749) (lf 14027415749)) (node (lf 13577312605488242360368) (lf 7305586274501646270484) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 102814874558611) (lf 981883683873701940) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505339063) (lf 8265042159511796252716) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922681647172) (lf 720657306387382280) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067201) (lf 855768601662275606) (lf 17249067201) (lf 17249067201))) (node (node (lf 1297089473536073756) (lf 981890277923356683) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 106115691372719) (lf 8486511179185817124916) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001951) (lf 882798990016725000) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 828753601236353050) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 999903581216423962) (lf 286731)) (node (lf 3422855203) (lf 1035937874518523976) (lf 3422855203) (lf 3422855203)) (node (lf 21475368992) (lf 900819986804178998) (lf 21475368992) (lf 21475368992)) (node (lf 1144037465621479582) (lf 130854232637448) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 86321394720901) (lf 3359079) (lf 8560181053094384680996) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 1117019159478976523) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768159698950) (lf 9371846814931498893376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 855771899526119436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10537312403) (lf 85769423388683) (lf 936859785516154954) (lf 10537312403)) (node (lf 11879686289) (lf 9371927859933582409756) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 1144034160575987798) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 6493992585651732906004) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279038238836817932) (lf 900819990092513334) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622839) (lf 8486511174787770613804) (lf 16711622839) (lf 16711622839)) (node (lf 15101239497) (lf 104463671148552) (lf 15101239497) (lf 15101239497)) (node (lf 3178761) (lf 7231871356900223533078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7305649331493499338784) (lf 1335435)) (node (lf 1315079680977813508) (lf 1008922873824018516) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7121298999747529801888) (lf 1035927976699150390) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101305041) (lf 936859778536783880) (lf 15101305041) (lf 15101305041))) (node (node (lf 1187975) (lf 3539315) (lf 7674728331454972461094) (lf 1187975)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 9150620994035402981440) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973564586) (lf 828755799320117260) (lf 15973564586) (lf 15973564586))) (node (node (lf 47832446984211) (lf 954857688062918700) (lf 8191291225207982391364) (lf 47832446984211)) (node (lf 12282388643) (lf 8043591158634331406380) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 9371981937213971415130) (lf 1712209) (lf 1712209)) (node (lf 16712016057) (lf 7674638249566820237332) (lf 16712016057) (lf 16712016057))) (node (node (lf 8117414157133615939724) (lf 1144014369970962486) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559979) (lf 9150422829054728552500) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558295504352788506) (lf 1044919782924828680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 1044936278686892054) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 8191147090228696973344) (lf 4630814725)) (node (lf 30239724199971) (lf 126452897726550) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161600707) (lf 8043645209526441345082) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 855765302456254476) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3506559) (lf 999903582290165802) (lf 14026940557)) (node (lf 792728653582860428) (lf 8264979100320919928860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044949476249747652) (lf 9371927884122838220872) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 8191246158425383026700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1515669) (lf 819754091852234763) (lf 1515669) (lf 1515669)) (node (lf 846777897163456660) (lf 8264979109117012951084) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 747674506507681800) (lf 6107603027) (lf 6107603027)) (node (lf 141304358756543) (lf 8560181044298291658772) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966579355) (lf 1116994970222805003) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 954862084565925940) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 765703198936973320) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8560289131788860375062) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188989884648439812) (lf 3473751) (lf 7674728328156437577760) (lf 1188989884648439812)) (node (lf 12416508069) (lf 1117012562409111563) (lf 12416508069) (lf 12416508069)) (node (lf 13490495621) (lf 1035930175722405946) (lf 13490495621) (lf 13490495621)) (node (lf 135805324288199) (lf 7674521151578461880332) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 819740903148535836) (lf 8191291214212866113584) (lf 10403111059)) (node (lf 12819226795) (lf 954848888681562140) (lf 12819226795) (lf 12819226795)) (node (lf 13624713357) (lf 981901274516242516) (lf 13624713357) (lf 13624713357)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 1008905281906409524) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 9371846803936382615596) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681532436) (lf 101165002031112) (lf 186922681532436) (lf 186922681532436)) (node (lf 1157564758855778496) (lf 8191048005539336503318) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12953329823) (lf 1035933476472012864) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 1035926877858742324) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 101166881308680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 6494019610548032061466) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 7453376403172240179226) (lf 548899)) (node (lf 6644097059) (lf 109958679560203) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 900819988549009462) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 114361960628232) (lf 1843297) (lf 1843297))) (node (node (lf 10537246853) (lf 3162479) (lf 7674638259462424887334) (lf 10537246853)) (node (lf 11745468587) (lf 136348502524016) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 8486457142587358347328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 8560009903114404757516) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 1144000076319801372) (lf 1044949475108126800) (lf 117108525670547)) (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 1144037459110920278) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 6494001592850987663380) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 100064618528822) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 2040021) (lf 936831191234035720) (lf 2040021) (lf 2040021)) (node (lf 3293449) (lf 8560036930209727168534) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3162439) (lf 828753601639006240) (lf 1597603)) (node (lf 11611185315) (lf 1035944469373550603) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933327044768) (lf 8265123229802647207990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101206689) (lf 1044949469739221000) (lf 15101206689) (lf 15101206689))) (node (node (lf 1302667) (lf 3424633) (lf 8560181054193896308774) (lf 1302667)) (node (lf 3288702989) (lf 8264952078723155656732) (lf 3288702989) (lf 3288702989)) (node (lf 12101532530700077023240) (lf 954873079682203720) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129856897071) (lf 7674638245168773726220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777044239291965446) (lf 981879282806915083) (lf 8560199086184591867974) (lf 10256777044239291965446)) (node (lf 6863008549520194945170) (lf 9150395803058917769260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 9150621011627589025888) (lf 62128917192777) (lf 62128917192777)) (node (lf 1810621) (lf 999900282278887444) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 900822184887795723) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 8043645206227906461748) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 792721498568917000) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 1044939577221775382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 891813892027105312) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 136348502523990) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734143692867) (lf 8043681238323460374586) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 7674512144379207122956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 936845490254913676) (lf 105562176487435) (lf 8560226092389193351210) (lf 936845490254913676)) (node (lf 1433647) (lf 864776896133988380) (lf 1433647) (lf 1433647)) (node (lf 12175256455500754599946) (lf 1035937872975020104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210993) (lf 8781587004781436207116) (lf 7584210993) (lf 7584210993))) (node (node (lf 50031738724379) (lf 864790088797028363) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396146124410372118) (lf 7822284272944942678060) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 5839151123) (lf 882782497342062600) (lf 5839151123) (lf 5839151123)) (node (lf 140203773386943) (lf 8560199058696801173524) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140627843104918) (lf 900825487919087680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 98963563397172) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 882796790993436680) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 6272613645666841002010) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106507) (lf 3440987) (lf 8191246169420499304480) (lf 106507)) (node (lf 15637880999) (lf 1144034161448697946) (lf 15637880999) (lf 15637880999)) (node (lf 14295801989) (lf 9150566947541339553850) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 6051225687487578062860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161240211) (lf 900805696441352220) (lf 114361961480272) (lf 14161240211)) (node (lf 16040583343) (lf 954848890426392604) (lf 16040583343) (lf 16040583343)) (node (lf 14832771213) (lf 1008922872280514644) (lf 14832771213) (lf 14832771213)) (node (lf 2023635) (lf 7674539170375017906196) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 98965107114036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 8486457131592242069548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295802005) (lf 909808493555515400) (lf 14295802005) (lf 14295802005)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 15100813469) (lf 1116998269764829248) (lf 15100813469) (lf 15100813469)) (node (lf 140200551866543) (lf 1144013269855240244) (lf 140200551866543) (lf 140200551866543)) (node (lf 105784551419033653416149022) (lf 909823886718533640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7453250302382673575962) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560199061995336056858) (lf 1204357)) (node (lf 11476983971) (lf 1144024265575612488) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744825) (lf 8043735279319965663286) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556703776) (lf 909834881834975240) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 253963) (lf 3342703) (lf 891813892429758502) (lf 253963)) (node (lf 11745452195) (lf 1144050653250650123) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453701) (lf 981890277923536960) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 828753600296828940) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147925125) (lf 819749699241558060) (lf 936857586895552582) (lf 12147925125)) (node (lf 3557187603) (lf 1144000075715706908) (lf 3557187603) (lf 3557187603)) (node (lf 14966989007) (lf 136347495825494) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 7674593213570546450452) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 1008906381149601846) (lf 121506572230797) (lf 121506572230797)) (node (lf 2039993) (lf 8486322028001467220020) (lf 2039993) (lf 2039993)) (node (lf 2040009) (lf 747682203089190920) (lf 2040009) (lf 2040009)) (node (lf 3244301) (lf 7674638250666331865110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7674593220167616217120) (lf 1409359877)) (node (lf 1417381) (lf 1117009264881107028) (lf 1417381) (lf 1417381)) (node (lf 5033730115) (lf 8486511180285328752694) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 3539321) (lf 8560289140584953397286) (lf 1433735)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 1008916274136924232) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503584177088541343790) (lf 909828289194442764) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12282224791) (lf 1035922479140667403) (lf 8560226109981379395658) (lf 12282224791)) (node (lf 1387137825643986964) (lf 7822239236948668891180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396716473473078771784) (lf 1117019159479058534) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 210015244697710) (lf 1044939577087557652) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6375596059) (lf 102260353220619) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221098) (lf 8043681235024925491252) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 891800691847462920) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3391829) (lf 1044936279357980704) (lf 73735)) (node (lf 12282290339) (lf 1008926172358901850) (lf 12282290339) (lf 12282290339)) (node (lf 13490495683) (lf 9371846811632964010042) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 5903633720499123699724) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422724115) (lf 119855827861515) (lf 891817191635730480) (lf 3422724115)) (node (lf 3154468903) (lf 7822320292945868685340) (lf 3154468903) (lf 3154468903)) (node (lf 1663171) (lf 1144024264971518024) (lf 1663171) (lf 1663171)) (node (lf 7584161873) (lf 6124994653782087483412) (lf 7584161873) (lf 7584161873))) (node (node (lf 85232590831888008332066826) (lf 954862086109429812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1396180759362191382) (lf 9371810775139363586092) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 14698569923) (lf 999876089398525960) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708313116862) (lf 8560289130689348747284) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 53330676293661) (lf 105562176667712) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405495) (lf 8486484157588052852788) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034767) (lf 999890383049900040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 7453205266386399789082) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155211) (lf 3318163) (lf 8560226086891635212320) (lf 1155211)) (node (lf 15637881009) (lf 123152819290123) (lf 15637881009) (lf 15637881009)) (node (lf 47834058006599) (lf 1116994970223247418) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787996326) (lf 855768600991186956) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 46732801122323) (lf 85767678558219) (lf 936856486981271620) (lf 46732801122323)) (node (lf 62126769446957) (lf 1008892084881113116) (lf 62126769446957) (lf 62126769446957)) (node (lf 120959836651660) (lf 9150621005030519259220) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023543) (lf 6125039689778361270292) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1116991671687872523) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 981879282807259180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1071938082556772360) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 7453205264187376533526) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 954873081225707592) (lf 12953329809) (lf 12953329809)) (node (lf 7084410014100092207262) (lf 8043618185729653817398) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202833862875) (lf 1071953475719790600) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 7305703371390492999706) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 936849887898239002) (lf 286725)) (node (lf 1335331) (lf 981894679258415176) (lf 1335331) (lf 1335331)) (node (lf 9371806279240076607646) (lf 7822284278442500816950) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699612319) (lf 114361557975048) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 936849888569327652) (lf 9887652997285959254020)) (node (lf 127555698294950) (lf 126452897808486) (lf 127555698294950) (lf 127555698294950)) (node (lf 98530627489893313900199942) (lf 8265042170506912530496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 6125039685380314759180) (lf 1908841) (lf 1908841))) (node (node (lf 10182836931262867980292) (lf 1035913685262712860) (lf 999907981276201030) (lf 10182836931262867980292)) (node (lf 106114751783085) (lf 8265123215508996046876) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 1035947767908483158) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 10477894764999764770828) (lf 837769590141796363) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136902151184567) (lf 981879284283686956) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856248672326) (lf 765694402843820040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3440961) (lf 6272631663363885400096) (lf 1335431)) (node (lf 29140078338083) (lf 981901273039798283) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557105825) (lf 9371900852629469298742) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 999907975236206600) (lf 15101321377) (lf 15101321377))) (node (node (lf 647215) (lf 3424627) (lf 1071957877524906022) (lf 647215)) (node (lf 26941055131685) (lf 774704903586414620) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 8486484164185122619456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1949866) (lf 7674593209172499939340) (lf 1949866) (lf 1949866))) (node (node (lf 117110136348821) (lf 900814492534374444) (lf 8560181070686570725444) (lf 117110136348821)) (node (lf 12148170915) (lf 7379508371979579588652) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 9371954915616207143002) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 7231916391796985692180) (lf 25233924214) (lf 25233924214))) (node (node (lf 6936696433977169445004) (lf 100063074762763) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414162721943142426) (lf 8043618184630142189620) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 891797393312530440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 909828289865531414) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 8560054950105794822176) (lf 4630618117)) (node (lf 11611185285) (lf 119852807929867) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 1144014369366868022) (lf 13624713411) (lf 13624713411)) (node (lf 15570862244) (lf 6272559594774731063308) (lf 15570862244) (lf 15570862244))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 936849888971980842) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 819740901605031964) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 8265123239698251857992) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911023) (lf 936853185493598220) (lf 16040911023) (lf 16040911023))) (node (node (lf 1515671) (lf 1116987274916986924) (lf 1515671) (lf 1515671)) (node (lf 846777897163571348) (lf 7379535393577343860780) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008921229322158224) (lf 675616911396012040) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141304358953151) (lf 7453376399873705295892) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14966595743) (lf 1035930175722176523) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 954862082821095476) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 101166075904008) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7674755344256643710998) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3359063) (lf 1044939577892864032) (lf 1368199)) (node (lf 127005875298467) (lf 119854284357639) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295834821) (lf 9150539925943575281722) (lf 14295834821) (lf 14295834821)) (node (lf 135805726957799) (lf 7231799293808627335180) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403094675) (lf 774704900767711243) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 12819243183) (lf 900805694897848348) (lf 12819243183) (lf 12819243183)) (node (lf 14832771275) (lf 1117009263874195540) (lf 14832771275) (lf 14832771275)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 120407060603027) (lf 981883680853491723) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 8486403088396713525292) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647124) (lf 738671705165299720) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018081) (lf 7231817313704694988822) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829789) (lf 981890281211904064) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372703) (lf 1008905280094470196) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701903) (lf 891806189405683720) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309861) (lf 7305658335394219212826) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 7305793443383040573466) (lf 548875)) (node (lf 6644080675) (lf 1035937872303685643) (lf 6644080675) (lf 6644080675)) (node (lf 175926222913568) (lf 8043681236124437119030) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 107764890763272) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 95118293082253) (lf 3457383) (lf 8560226089090658467876) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 1117019160754192486) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127007486173379) (lf 954868679890862144) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642313) (lf 7305631306099873546252) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925139) (lf 1116978478555529244) (lf 1044946176573243466) (lf 12147925139)) (node (lf 106114751766673) (lf 8486511165991677591580) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 1035951066443415638) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7305649324896429572116) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 900819990360948790) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 882787994900283400) (lf 1843413) (lf 1843413)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7674584212968361459744) (lf 1597579)) (node (lf 11611185315) (lf 1008922871206674443) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545776) (lf 100063075024950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101304993) (lf 999910174259494920) (lf 15101304993) (lf 15101304993))) (node (node (lf 1302673) (lf 3252619) (lf 8191237165519779430438) (lf 1302673)) (node (lf 3020251173) (lf 9150359765465805717532) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874249) (lf 954873077937373256) (lf 57729796874249) (lf 57729796874249)) (node (lf 925741) (lf 7305676342096147333132) (lf 925741) (lf 925741))) (node (node (lf 47832447049751) (lf 954857684640038923) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 12282388627) (lf 8264952087519248678956) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1117012562409291866) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058410315186360) (lf 8560081965106489327636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414155484147122316) (lf 1144014369366392843) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 7379562419573154644020) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765570287405265141786) (lf 738678302235164680) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 891817189890899990) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 8560081971703559094304) (lf 10000375941)) (node (lf 56628540137507) (lf 126450683002891) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161633475) (lf 9150449853951027707962) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 7231790286609372577804) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11879587985) (lf 3539327) (lf 7453376411968333201450) (lf 11879587985)) (node (lf 846773498580123788) (lf 9150422815860589019164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1663051) (lf 1008916275210747976) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 8560181039900245147660) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1515681) (lf 837768495797583924) (lf 1515681) (lf 1515681)) (node (lf 1499191) (lf 9150422824656682041388) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 765688905285599240) (lf 5704933443) (lf 5704933443)) (node (lf 140204310388959) (lf 8781541973183208931348) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095703) (lf 1144016568994218042) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 9371900851529957670964) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 792724797103849480) (lf 1843421) (lf 1843421)) (node (lf 3391773) (lf 8781695096670051434518) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989884648439812) (lf 3490135) (lf 8191237162221244547104) (lf 1188989884648439812)) (node (lf 15637733541) (lf 1117012563684425818) (lf 15637733541) (lf 15637733541)) (node (lf 1745093) (lf 102262098280506) (lf 1745093) (lf 1745093)) (node (lf 135805324288167) (lf 8191029985643268849676) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013723795) (lf 819740897712504843) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 16040452267) (lf 8043735265026314502172) (lf 16040452267) (lf 16040452267)) (node (lf 14832722061) (lf 9150566961834990714964) (lf 14832722061) (lf 14832722061)) (node (lf 811059) (lf 828747003763834900) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 1035926879402246196) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 954857684774584364) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916741) (lf 104463536914440) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 6051252714582900473878) (lf 3162371) (lf 3162371))) (node (node (lf 15100813471) (lf 1035933474257109003) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309487) (lf 9150620987438333214772) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938719) (lf 104465416192008) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7674737332057157451802) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 109960491827272) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 9150485880549023481910) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 122058542137352) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11610988677) (lf 3244399) (lf 8191147093527231856678) (lf 11610988677)) (node (lf 102815948431523) (lf 136347495825419) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177416278150) (lf 954868681635692608) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1908967) (lf 8781370831999322030092) (lf 1908967) (lf 1908967))) (node (node (lf 10537312389) (lf 1144000075715018763) (lf 1044957171689521246) (lf 10537312389)) (node (lf 3691421747) (lf 1035913683719208988) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 126451354222678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130743) (lf 828753600833699860) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 100061329932299) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581241) (lf 6863008549512073887796) (lf 1581241) (lf 1581241)) (node (lf 16711950537) (lf 999881586956746760) (lf 16711950537) (lf 16711950537)) (node (lf 3326217) (lf 7305676347593705472022) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 855775199403229216) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 116555749425159) (lf 12148056227) (lf 12148056227)) (node (lf 9445602263833815416992) (lf 981884781841825846) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248821409) (lf 1071971067906097160) (lf 17248821409) (lf 17248821409))) (node (node (lf 1433739) (lf 3449251) (lf 7674755353052736733222) (lf 1433739)) (node (lf 3020201997) (lf 810733702350274588) (lf 3020201997) (lf 3020201997)) (node (lf 12101532530700077006856) (lf 9150539933640156676168) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826572574799) (lf 8191147079233580695564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84023517546408279781031942) (lf 981879286095626284) (lf 8560226107782356140102) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 9371756731943835041836) (lf 1482805) (lf 1482805)) (node (lf 1513262256791076936) (lf 9371981940512506298464) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17181671612) (lf 1044936278552674324) (lf 17181671612) (lf 17181671612))) (node (node (lf 2214846487) (lf 954865384644313146) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 864790092018352180) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 101165807435784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 909828290536620064) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 136347495612427) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734143692805) (lf 8265042167208377647162) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029808365639) (lf 8191020978444014092300) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1204243) (lf 109960223064075) (lf 882806693846089776) (lf 1204243)) (node (lf 3288719403) (lf 8043645193033766928412) (lf 3288719403) (lf 3288719403)) (node (lf 14698537163) (lf 9150620998433449492552) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913489) (lf 8560289126291302236172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738740763) (lf 900818890580885556) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396180759362289702) (lf 864785692227010604) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14698586323) (lf 891789696731021320) (lf 14698586323) (lf 14698586323)) (node (lf 1153061708850118878) (lf 8191291198819703324692) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1318945) (lf 954868683179196480) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 1116991671688151092) (lf 12685058205) (lf 12685058205)) (node (lf 1810589) (lf 891803990382395400) (lf 1810589) (lf 1810589)) (node (lf 3178785) (lf 828750302701420570) (lf 3178785) (lf 3178785)))) (node (node (node (lf 221195) (lf 3490139) (lf 8560181050895361425440) (lf 221195)) (node (lf 12416589989) (lf 1035951068658057312) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 1008908578629353530) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 6125012663782550487052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 954848891969896476) (lf 122058542874718) (lf 7748434236364146507923)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 14832672909) (lf 9150593983432754987092) (lf 14832672909) (lf 14832672909)) (node (lf 2023603) (lf 8191048004439824875540) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539944263818) (lf 98963563118603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925142) (lf 954857686519414828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 936830091722391560) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3252619) (lf 855771900197208086) (lf 3252619) (lf 3252619))) (node (node (lf 106113677893777) (lf 1116998268757737483) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866527) (lf 9372062981116543303732) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424395685918) (lf 936845484885409800) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 7674611231267590848538) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 8191291202118238208026) (lf 1335429)) (node (lf 12013854883) (lf 1144024264971190283) (lf 12013854883) (lf 12013854883)) (node (lf 106115691323553) (lf 8265096208204882935862) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321437) (lf 936856480001851400) (lf 15101321437) (lf 15101321437))) (node (node (lf 385035) (lf 3457393) (lf 909828290939273254) (lf 385035)) (node (lf 12550791339) (lf 6641602571436743295004) (lf 12550791339) (lf 12550791339)) (node (lf 57729259987013) (lf 1035933474257289280) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040041) (lf 855775198061051916) (lf 2040041) (lf 2040041))) (node (node (lf 14295408773) (lf 819749693805658123) (lf 999907981678854214) (lf 14295408773)) (node (lf 3959873587) (lf 9372062967922403770396) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 139646433362006) (lf 16040730831) (lf 16040730831)) (node (lf 1144050661371723958) (lf 8191102047635353419796) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 88521223348365) (lf 1008906378532012043) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 819754095744565300) (lf 1531963) (lf 1531963)) (node (lf 136354475966664) (lf 765696601867108360) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293453) (lf 8560081966206000955414) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 8191102054232423186464) (lf 2483101701)) (node (lf 12148056197) (lf 1117009263874179083) (lf 12148056197) (lf 12148056197)) (node (lf 5033746499) (lf 1008906379606097974) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695879) (lf 3187075) (lf 8781650069469870669862) (lf 1695879)) (node (lf 103915460059301) (lf 7822239228152575868956) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 1035937872303800392) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 936849886958714892) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 819742003734659206) (lf 94565516541963) (lf 8560289163674697580624) (lf 819742003734659206)) (node (lf 169328347742228) (lf 819749695953223724) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101206735) (lf 1144040757645934694) (lf 15101206735) (lf 15101206735)) (node (lf 210015244697694) (lf 7305793440084505690132) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 6375596055) (lf 981886982408585274) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221082) (lf 8486403092794760036404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 909815090625380360) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 7453376400973216923670) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3424597) (lf 1071957877122252832) (lf 188423)) (node (lf 15503515811) (lf 1008926169741606923) (lf 15503515811) (lf 15503515811)) (node (lf 13490495683) (lf 8043735281518988918842) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 6124994649384040972300) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5570207763) (lf 123154362793995) (lf 909831590145245232) (lf 5570207763)) (node (lf 7449468971) (lf 900805693153017884) (lf 7449468971) (lf 7449468971)) (node (lf 1794251) (lf 9372062992111659581512) (lf 1794251) (lf 1794251)) (node (lf 7584161841) (lf 6493929535256949604372) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590957989897410068490) (lf 954862082686615563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 7822320301741961707564) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 1044912086343319560) (lf 14698569875) (lf 14698569875)) (node (lf 1148553160883421374) (lf 5903651740395191353366) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1297071879269629980) (lf 105558888153099) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115691405487) (lf 981883682330198068) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 1044926379994693640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 8560009910810986151962) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1269899) (lf 3342687) (lf 828753601907441700) (lf 1269899)) (node (lf 101166882275492) (lf 1117015861950873696) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630151028807) (lf 1144016568390123578) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166769830) (lf 7305604284502109274124) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 29139004465157) (lf 981870486713761803) (lf 999906881764573252) (lf 29139004465157)) (node (lf 1369129474381430828) (lf 1035913683047989276) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 120960239304844) (lf 1117009263874408532) (lf 120960239304844) (lf 120960239304844)) (node (lf 8523817079) (lf 828750302298767380) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 1116991672963498036) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 1035922479141011500) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907527) (lf 693636807732150280) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326211) (lf 7674566193072293806102) (lf 3326211) (lf 3326211))) (node (node (lf 15100813457) (lf 109960223178824) (lf 15100813457) (lf 15100813457)) (node (lf 9371810785588751548590) (lf 837769593765707830) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025195679) (lf 12752191496) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 8191147086930162090010) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 999900282681540634) (lf 548869)) (node (lf 2617548835) (lf 1008916276754251848) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 8043645207327418089526) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 122058139484168) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 936853187104210980) (lf 1206980094170578948)) (node (lf 127555698294948) (lf 126451354222603) (lf 127555698294948) (lf 127555698294948)) (node (lf 98531217785703672605851654) (lf 900825486107148352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 6493974566855176880140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182981046450943836164) (lf 1035913683047514123) (lf 1044943977549987910) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 981870488190664732) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 119854284357718) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 8560009907512451268628) (lf 8523800663) (lf 8523800663))) (node (node (lf 1279039888305635348) (lf 864791193073483830) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515703) (lf 9150566939844758159404) (lf 1515703) (lf 1515703)) (node (lf 12618104422856248672278) (lf 792716001010696200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 8191093041535610290198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3506497) (lf 6493992592248802672672) (lf 1597575)) (node (lf 29140078338053) (lf 981901276328181844) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197695665) (lf 981884780365398070) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 1044943972181000200) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9961593105864873558022) (lf 3473779) (lf 891817190964641830) (lf 9961593105864873558022)) (node (lf 26941055131661) (lf 8043555121041219354652) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 981890279399964736) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973564586) (lf 8191102043237306908684) (lf 15973564586) (lf 15973564586))) (node (node (lf 7822230220957683957892) (lf 900814488306286603) (lf 7674755369545411149892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 1035947768579670106) (lf 16040714439) (lf 16040714439)) (node (lf 25233924200) (lf 7305703368091958116372) (lf 25233924200) (lf 25233924200))) (node (node (lf 8117288054694580748428) (lf 1116992772206690358) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414162721943142426) (lf 8264979113515059462196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 909811792090447880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 7305703374689027883040) (lf 2483200005)) (node (lf 12148056197) (lf 123154362794070) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 7379562422871689527354) (lf 14161584323) (lf 14161584323)) (node (lf 1605796) (lf 6493920523659648335884) (lf 1605796) (lf 1605796))) (node (node (lf 10805715085) (lf 3408255) (lf 999900283755282474) (lf 10805715085)) (node (lf 103915460010125) (lf 7379535384781250838556) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 981894677446475848) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 999903580276899852) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458901) (lf 1144008871808172043) (lf 12416458901) (lf 12416458901)) (node (lf 828761849185206420) (lf 7822257251347178405932) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728595) (lf 693631310173929480) (lf 1728595) (lf 1728595)) (node (lf 141304358887647) (lf 7674737328758622568468) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671579287) (lf 102262098051083) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 8265096207105371308084) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 104464610787336) (lf 1810651) (lf 1810651)) (node (lf 3277083) (lf 8191291199919214952470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1071961175657136160) (lf 1630343)) (node (lf 8486322024707295297670) (lf 119854284357643) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646789) (lf 9371900854828492554298) (lf 1646789) (lf 1646789)) (node (lf 131407277777095) (lf 7305586270103599759372) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 810733703893778460) (lf 8560181059691454447664) (lf 12013707411)) (node (lf 16040468655) (lf 9150485866255372320796) (lf 16040468655) (lf 16040468655)) (node (lf 14027415693) (lf 8265123246295321624660) (lf 14027415693) (lf 14027415693)) (node (lf 974931) (lf 8559964871516177481748) (lf 974931) (lf 974931))) (node (node (lf 120409073885339) (lf 981883684142137396) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 900814490990870572) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531270608053633044) (lf 747678904554258440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 7305604289999667413014) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677910173) (lf 1008911878707740736) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117047) (lf 9150593965840568942644) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701855) (lf 936842186350477320) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 7453232287984164061210) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 7674728324857902694426) (lf 286739)) (node (lf 2886000675) (lf 109958679560199) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 8265042165009354391606) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621381278) (lf 108864402407432) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 10537279629) (lf 3228009) (lf 828755801064947750) (lf 10537279629)) (node (lf 10994520702000933650442) (lf 1144040758250029158) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 927851487757353094) (lf 8043735284817523802176) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621357445551800392) (lf 7674566187574735667212) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14295408787) (lf 1116978477548142603) (lf 1071967774337515594) (lf 14295408787)) (node (lf 12953460881) (lf 1008892085954936860) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 123152819290198) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 7674584206371291693076) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 954863185621057590) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 9150620983040286703660) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 891795194289242120) (lf 16711852233) (lf 16711852233)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8560027928508030550048) (lf 1335443)) (node (lf 12148056227) (lf 1008922874092453972) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545760) (lf 1116992771199778870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890896033) (lf 1044946171204288520) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433745) (lf 3375481) (lf 7674737338654227218470) (lf 1433745)) (node (lf 26941055082509) (lf 9371720694350722990108) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532530700077023300) (lf 8043735289215570313288) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 10256632915856606773254) (lf 94567060389932) (lf 8560289157077627813956) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 8486313016404165951532) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434569) (lf 1144034160576168026) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105565) (lf 891813891221798932) (lf 2105565) (lf 2105565))) (node (node (lf 8117414157133615890572) (lf 864793387331960843) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399648923) (lf 7822284277342989189172) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350171) (lf 747685501624123400) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 936853186164686870) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 104465953980448) (lf 11074117765)) (node (lf 56628540203047) (lf 9060614230) (lf 56628540203047) (lf 56628540203047)) (node (lf 945866985711370435) (lf 7822320309438543102010) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 61029942616135) (lf 7305577262904345001996) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027071633) (lf 85770966892555) (lf 7674737340853250474026) (lf 14027071633)) (node (lf 846771849111306380) (lf 7379562406379015110684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1486230763019452426) (lf 9150593976835685220424) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7584211049) (lf 8191291194421656813580) (lf 7584211049) (lf 7584211049))) (node (node (lf 101165808402580) (lf 837768490630152203) (lf 101165808402580) (lf 101165808402580)) (node (lf 30239992635415) (lf 9371783753541599313964) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 792710503452475400) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388927) (lf 7674755343157132083220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966579351) (lf 1144016568389681163) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 981883680853770292) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 101166210138120) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 6051252716781923729434) (lf 3440925) (lf 3440925)))) (node (node (node (lf 145140366778374) (lf 3359067) (lf 7453376406470775062560) (lf 145140366778374)) (node (lf 12416589991) (lf 1144034161180262490) (lf 12416589991) (lf 12416589991)) (node (lf 14295801989) (lf 1116994970223034426) (lf 14295801989) (lf 14295801989)) (node (lf 128108608413863) (lf 8559964867118130970636) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 837755296490422283) (lf 108864403341382) (lf 14161207443)) (node (lf 12819226791) (lf 8265096193911231774748) (lf 12819226791) (lf 12819226791)) (node (lf 14832771269) (lf 9371927890719907987540) (lf 14832771269) (lf 14832771269)) (node (lf 679987) (lf 855768601528057876) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 1035926877187244043) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 8043735273822407524396) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 882786895388639240) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 6125039690877872898070) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 105562176880704) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309471) (lf 9371981916323250487348) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 882802288551657480) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 855777398023864346) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 8191246166121964421146) (lf 1106053)) (node (lf 11476967587) (lf 1117002667811340360) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 9371846809433940754486) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 127556100358152) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11611119757) (lf 3285391) (lf 104465954029606) (lf 11611119757)) (node (lf 11611234467) (lf 139646433361931) (lf 11611234467) (lf 11611234467)) (node (lf 1035941177349128326) (lf 9150539929242110165056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915977) (lf 6125057699778824273932) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12147990677) (lf 810742499986800684) (lf 891820491110137924) (lf 12147990677)) (node (lf 3959857203) (lf 9150620974244193681436) (lf 3959857203) (lf 3959857203)) (node (lf 14027448523) (lf 1117019159478976598) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 7231871355800711905300) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506572230805) (lf 981884783385329718) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711688377) (lf 7379517383576880857140) (lf 16711688377) (lf 16711688377)) (node (lf 1843401) (lf 1044917583901540360) (lf 1843401) (lf 1843401)) (node (lf 3178765) (lf 7231916392896497319958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3227975) (lf 7231871362397781671968) (lf 1089541)) (node (lf 12148121765) (lf 116557293158484) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 1044957166320730120) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695883) (lf 3473785) (lf 8191291208715307974694) (lf 1695883)) (node (lf 97318390292645) (lf 9150395794262824747036) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 9371900862525073948744) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574767) (lf 104465953816588) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546515) (lf 1008900883591462956) (lf 8560289158177139441734) (lf 10671546515)) (node (lf 169328347856932) (lf 6863008545114027376684) (lf 169328347856932) (lf 169328347856932)) (node (lf 1513271052884099144) (lf 1117015860944175200) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2089087) (lf 891817189756682260) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 954865381221548043) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 9150449850652492824628) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 104464342319112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7674728322658879438870) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 936849888300892192) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 139647037456470) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953868501719538221060) (lf 900822187572265018) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365607) (lf 8559955859918876213260) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1543675923) (lf 116557292929035) (lf 891813893100847152) (lf 1543675923)) (node (lf 3288719399) (lf 8265006121918684200988) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 9371981927318366765128) (lf 1695947) (lf 1695947)) (node (lf 62129856913457) (lf 5903633724897170210836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738707987) (lf 900818886352863243) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396180759362289686) (lf 8043645201829859950636) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14295916739) (lf 909804095508938760) (lf 14295916739) (lf 14295916739)) (node (lf 1153061708850118846) (lf 8560226080294565445652) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 35736342749213) (lf 954868679756480523) (lf 35736342749213) (lf 35736342749213)) (node (lf 12684992669) (lf 1144013269855027252) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 909818389160312840) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 855771900465643546) (lf 3211553) (lf 3211553)))) (node (node (node (lf 352267) (lf 3539291) (lf 7674755349754201849888) (lf 352267)) (node (lf 15637815461) (lf 1035951066443415563) (lf 15637815461) (lf 15637815461)) (node (lf 47833655337027) (lf 9150593969139103825978) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 954848888546885643) (lf 127556101013608) (lf 1220629)) (node (lf 35737416622125) (lf 9371900838335818137628) (lf 35737416622125) (lf 35737416622125)) (node (lf 120960239354052) (lf 9371954912317672259668) (lf 120960239354052) (lf 120960239354052)) (node (lf 1728691) (lf 8559982885914686996500) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 98965375549492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076626847213796245654) (lf 9150539918246993887276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 999880487445102600) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 7231844335302459260950) (lf 3260675) (lf 3260675))) (node (node (lf 123705863938193) (lf 1144019867529101376) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833775) (lf 7379535399074901999670) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 999895880608120840) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 8191120065332397817882) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8560226083593100328986) (lf 1597573)) (node (lf 12013887651) (lf 116557292945492) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744817) (lf 8486457137089800208438) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 999906875724562440) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 647179) (lf 3482023) (lf 936849888703545382) (lf 647179)) (node (lf 12550758563) (lf 6715389547731715719196) (lf 12550758563) (lf 12550758563)) (node (lf 40136939708425) (lf 105560633163840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908937) (lf 7231871351402665394188) (lf 1908937) (lf 1908937))) (node (node (lf 14295670933) (lf 837764092583575563) (lf 999913479236993104) (lf 14295670933)) (node (lf 3691405347) (lf 6715425585324827770924) (lf 3691405347) (lf 3691405347)) (node (lf 13893198023) (lf 8486511200076538052698) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 8560036929110215540756) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638221) (lf 1035927978913873974) (lf 103914654638221) (lf 103914654638221)) (node (lf 172627285393450) (lf 9371765743541136310324) (lf 172627285393450) (lf 172627285393450)) (node (lf 1794139) (lf 101165404733448) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 104465953898518) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 8560036935707285307424) (lf 4630585349)) (node (lf 1482917) (lf 1144030862645379156) (lf 1482917) (lf 1482917)) (node (lf 5570617411) (lf 1035927977370370102) (lf 5570617411) (lf 5570617411)) (node (lf 15637979301) (lf 5903624713299868942348) (lf 15637979301) (lf 15637979301))) (node (node (lf 1433759) (lf 3219847) (lf 7305703380186586021930) (lf 1433759)) (node (lf 95119232770189) (lf 8043600157037493141532) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 109958679674952) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538181550126) (lf 999900281742016524) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805764245) (lf 1116987273641295879) (lf 8781695136252470034526) (lf 10805764245)) (node (lf 103915996995733) (lf 8043600165833586163756) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101206729) (lf 9372063008604333998182) (lf 15101206729) (lf 15101206729)) (node (lf 210015244632158) (lf 7674728321559367811092) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10805829787) (lf 981886979388424203) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 900818889037381684) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 936836688792256520) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 7674737329858134196246) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3473749) (lf 891817190561988640) (lf 319495)) (node (lf 12282355879) (lf 1008926172627337306) (lf 12282355879) (lf 12282355879)) (node (lf 14295802051) (lf 8265096210403906191418) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 6493929530858903093260) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 126452897726475) (lf 7305793455477668479024) (lf 1812127763)) (node (lf 7449468967) (lf 8043681221830785957916) (lf 7449468967) (lf 7449468967)) (node (lf 14698537163) (lf 981901273039814740) (lf 14698537163) (lf 14698537163)) (node (lf 7583965233) (lf 828744804740546580) (lf 7583965233) (lf 7583965233))) (node (node (lf 102815008792731) (lf 98965106901044) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 900814489246040108) (lf 105015777091751) (lf 105015777091751)) (node (lf 981901281160872082) (lf 675621309442588680) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17249067257) (lf 6272586621870053474326) (lf 17249067257) (lf 17249067257))) (node (node (lf 1297089471455674396) (lf 105562445103168) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 106115691405471) (lf 9150566944242804670516) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 1071947978161569800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178789) (lf 7305649328194964455450) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1400971) (lf 3375457) (lf 7674638258362913259556) (lf 1400971)) (node (lf 1044936280432230564) (lf 1117015860944044043) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 56630687899719) (lf 9372062984415078187066) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108013067185733798) (lf 7453178237092054122508) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 46731190509573) (lf 981870490002604060) (lf 1044942878038360132) (lf 46731190509573)) (node (lf 1369155862660497452) (lf 85769423863836) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1695823) (lf 1144030862041284692) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 855771900062990356) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 1144013270459334708) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 1116987273641639980) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 720658405899026440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 8191075027137100775446) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 109960491614280) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751548574) (lf 9150422830154240180278) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862863) (lf 107764488110088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 882806692369694746) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p38322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ae21987310855213640f884c8f8322f43e052b98a3a13e295bc0d7025d47ee03e81cb2565029e05386d923f5094e02f82528f4f1e9c05352b581a2146406252b381a24ac628d80c48eff1dfc04452af860e03123d9c8970f654ab625186d90a6d4aae419878aa553000c953c05b00d14a963c5927ea4cf499c0f052a3887a134a910d221014d480616d9200a54303443d04847917e211a3d0c07f05c20312036c05b014e1e8445e878b00da0014901528d80b64a32911c0a7244604c2946d28d09094a4605387a1117a4a4294fc06505c6031294ec4a90a694a6e01c8088a53349043fb52978a124a1a949c50100b610f4949529580b64a4e2518486a523214429b528f8c661512946c00700d51eae3d580a6a517016c0985289a482214a943c4a50eeb016c3ba52858f42029a8fdd1fb0601480e90182529147230445186f0a50712f42a2527b80b649ea940d2410ffd01be90b806ea4ff016c037527d829606a293dc03d00d149e616b87eea49f016c90c522780b6493a906c6150a751fbe02d922710f61fbc128800f000a4832913c05b0f261ef49135221a442095a908c015014e48443b847f990f61fe293bc0c30a8920c64568830907b207c41e477f8efe029a3d1c7a3014d49d6931840ea4e7490c0ee527180b60214035926fa4821e6a936c54f0bb2169a935c2e508010a2e03b828aa4d3231c40bc8c1102d499e3dc87d88f3b1fe443d879ca4cb1bf42ee8812a46701ec06482c32465498e45988248ef71dec42b489d814e227403547858f0a2182930d1990c31497e37e8722a4bb231c438c8c110e122ce45a88b28f531ea4053525b90da221c465485b9182216a92cc3170671475e1c38372902b10248eb8814a4af479c19b52558e0e178439e5253862e0cda928c1c90809493e255803f00d9493637e924b901620ac45d8724a4930c741d048c3918a230c8f547af8f5e22fc3c65247862e0e8440a88c5115e1c8a922c51d018948f618b923c8feb0a3405392110fe91fce45e87f28fd722b43f552438fb24906456878ea46f017c91b523f80ba029c9118134a47b0cdc8e183a0a477231440a5239a3ce1c8a3fec7f50ffa0bfa91bc03b00d148d618b91e9a3d21c8a3ccc8bf0f3147f68fe82fea467013c04c522b80ee017c107922b051a48c63f4922f917e1fd2910d2210fd548760fc8434906f017c91547e7836605fc05380870eff1e8445e87968ef7029c3bf87aa8edf1f9c3f7876f0ef61e2c41d921c8f4b1e940534775814e1e843d2876f0eea1e2c41b921da43a01b2916c8ad106d48ae1078252a45310f42bf848aa44f01a4001812e8ffb22fc3fe52258102145e28b80c4a43f487c05347b9915a1ee2911c7b9244322b43d2521f8f4e461409748018ef6200290ec007090d1ed645e87b4a437017401e921980d2485e053889d913a1e2a3e3c8970f8d482690487e6a42b06e40975213917a1f9a3e1c8bf0f8520ce45e8832a42322fc3d1520f883a1002425c7c7112e212a3f6c7d503bd05d603e81748f771eec44b87eca41b04bc034920b8f6a482645e878aa40f22fc3d752058ef61fba901c7ef014e1dec3d4417980fa05e2900c20f04a105e60758178a3ff0bf48fec0a723f71fec44ec8bd0f411e0e3c1889ca3f34564390518f847e463a8aec07d02f10ffe37e915c87fb0ffc05f83fc902714cc346919c8f0f1e1c40951c3a38620528d3c3d10baa469a8fbc56523eb218439287858f0a22e28f9c6fd23d61e263c488c2a3e30e8437785a6a3df023c27e418782a6061a8f6c861062e1e144048338a3d71bf439e51b3a36620528f4c33923cf22c4402c8c11009479645887248f0322cc3c088250811219643287898f1222bc39251e38a9215928f0c70b08fe16128efc6ef0671477637e8724a3b745ec01a51d983b618628ebc7891041475642e8564a3a7209c3c288850c3147464428785239f209c20551cd8e121cf2406c8c510190e4e19183930689472e30b91c990b6230444051c783b6102a403c80708161e0441251c59186470e4628802a3830c5419c51bf8b8e1cd2452c8a50de146f63e7885d916a2172437c86f118a1f2a8ddc7110ead46e643a8887103546de42c91b5918a21ba8d9c8c5115d46c62c28859235f231443251ad8f9e46ae45a8806a353175404781f70355469e0fa808f035546961e88734a3470bac15051a18ba211b427b519f8b8e137427b519d8e42466e30b9199916622d444151978ebe1cb28cac70906a9464e2a48562857b085c15e82a0a3230f841de518f871a0f341a1518d87920f028c5c76323130f3c39a448f80ce123a8c3c839230b225c3dd51838922460633586f8a2ff0f1c1918342a2fb02dc05e8034a2f7086437c517980ce147c24751778a5203128bac0e90abd45ce2e684f8a2e30714304516f8a0214e28b6c5cd09f945ae05580b9040518a631486378a361512317c0cd0621189e17386cc8c3f18dc31787348c17189c30f87348c0f146403384b708861242123c60b0182181a11ac247046a00d28b4c3d70e69459e1e891658baa1cd28b1c21b054145862e68734a2bf19d48a3515d8e46456e39d9159915e455e46288c2a2ab1c04392515381e605ca8a8c7030e49453e2ab855900694536392914b8dd20cda8a4c31d073d451e10d82e904cd45162ec91438a9e16928a0c47f095d) (ReplayFast.packedGroup 6 0x4e043e591b50b52171c53153818e6601d4039818b03120754217838f12de04042e88a32a6fb4e144e29381120e01d403b873526fa24ec1e9918b12de27b418b936b074a4e1e91d87caa70b1cd41e4937ea7070a6435253818e6a0f5c9bfc93b26fb1ab4543537b874a27129bcc07500ee0e8c1f089c4a6ef0a641dd5375938a25bc9b9c31707494dc6184842ca6df1d441de536b80ea01cc9b543a7949a1c445458719134201d403c807300ee0e9c4f6915111621f3440b8871229245144e28a6326e21cd42e4936ea6e301d403983cb26df241c9b5c1db03110e9e526871115161c6437d86f500ea4dac1d38a6326db49b49b48872874f26845268079074e27141e291910e6a16c40b385c5120e28cc2a490f10e4a22c442d856502020e3c4b743a780ea01dc1d3536b8e222a2c38c89a10df601d403b83e1138a0e9e18e83a710324da64598724a6cf0c741d353658a9616aa928c2eb076e49429b1c05f107648b490293618f4a002c129535f80f21434443535d80f6031c06251a78baa469c1e880c500f606aa9adc5c70b7d4d6622184b9091d213e446884ea6af10f4252934ca6ab14940df93070b6a07dc30452b1838a033c95853538f6a1e5a9a8c5cf035d4d3e01f849f269b121c9a5d2ab00d54d260e380eb02e14c1e2da9152a4431b5432786b88a9b021498381de8213488416d820f00b601dc01d923701ae1e2c3c6876d24261fcc9039201106e0a3c386834f0c7648f41d0810910321534449534782e205d407985b88ffb0a9410487fca68b00f403546718ce21be29a1c5d30e694d0622586f8a67f0f541a1533da412094a212c429084a1cd299dc51909214ce625e848ea66f104c188533584f638ba999c54b0b494cc62ec81dea65f081c93d920904a14cb61908342a657149424b532989761242993c505110d4c9603181cd01894c8e2118734a64300e4254931f80d649bc043531d85ce0c4298dc2a306211fb63da87eca627100420183cb26254b5e16d820f00ee017c3d287a90fd61fe496b53198f2e021a98bc5d10e694c5606482c306214c4e19483c0a6230f7c06252b385ca0744959517783a245da3f1c209051a1f8c114530f88721212986c81f0fe1038e071813ca4e707340319272a617077c984c087260f1e643eb5305807205fc03452f98a524be2981c36f06d21be2980c2d70ca21b5c35c517785e645da97fc7b10f354bf69448534a5f7490c0ef52f98ea64b8a3cec2ab0f394bde18b839ea5eb0d341fd52f380724a9a978c519091d4bbe19b92ed900a208c2044777a30a1dda975c81b10ea1692974c2c70e69106e20d8734a5cf15fc09a52e5910e1fb2971c2f30d994b863108544a5bf05ec09352dd8e961cd296dc87b0d754b3e96783faa5b3110c24b52d784a20a3c1a692d5873a0fea969c39d02b14b46920806aa59f0bcc3aa52cd8872121a965c2f32593149c06247fd85aa1ff414652c785e61d2420052c590a214d2961c75305e6100a960c4670c814afe0238228a57b21b445052b78f6a485295ac39d080e0fea951d21b0f354a6e920927ea52f06cc0be803b00d11e760218209010a1e741465295a4164a9a945c82908154a1622386f8a4f30a8c04c52718376221a923c03b24574a9c9059214a4530bcc3a48402a4430b5401e82a504120a343fbc7f72437490495347e38fc61fda1bcc8850c2d0dc61b886f506f11dfe039877ea407017c901520d80be48828c1c703248d23160339182918301e494b476f80c21dba45fc1b5243522f6282920c916b01e495148ad8a1648a2455c07324e122a60da92b6914f019c95a48a5836a4a2a44fc1b524f1226e2819294913301cc94d489785b648aa035c05b00d5056603a815884a3017c128408980e60222146c0770519056e03a815a82bb01d40ae448780c2121a042c0730109133e03c84ce890b0184242448b80c2122a244c0610911095602f825484af017c12b413580ba04d2098c05d026104ce02e8132825f017409744d180f21342043c073010d0a3e03b828e89a701e42694893916a2292434c8b510d1204645a88108f9b23043e64773915a1dca447c8ad111d1f8e45687e28f6322b43d84887917a4a123b6c8bd0ed9211645e8892905722f44224829905620a240ec82b1039202e415880a8fa720ac3e94515910e1452442c887110921d6443887490db221c4364861910e2182421c88710851f4644387d0911b227c4464841913e21023bec8c50ef9222e462888a903f207c44d487d903e21f242bc81f10ad21ee43d8898912321ec44847e590f61f923edc8970fb51dc645f8770905f22fc41747e1917e1f82378c8ab0de1228645486f0909f229c378477d91421bc228ac84f0a2900563be80148ef31de400a47778eee00523b9c77300291dc63b880148edb1db400a406980b601a2900c05f2401485606f805d24291e3e0d9878e87270f1c1c951a380fe468a15ec07f057918a60678628a2bf01948af426780ca099a150c07f0541458e03f91628923019c248413d80c604f204cc07b0131454e03e915282e701f40b9417180fa05c20bbc07d02ed124e0338492892b019c24a5179889245e28a3c065228d4aee3b08734a4e70bcc9224069a4e601a23c7c07501b205f40ac41a78f1e22b43ff82fd0d5a0c020d2c1a70e66069224bc067092d10ce39787330859)) (q (ReplayFast.packedGroup 6 0xd4c374835aa7df00e404353ed8b46134a9f5c67504cd4fa63b2873482b306e406f8158a7cf4a2429b53e5905221da9f1c07f05d603129f0c0d701be38f29efc0f122b94f763b8878ca7b700ec953522380ba488a94cd29905154f6615393d7841e0a2a9eac05700694f4e3b08754a7a31c6c37c53cf861a0f3c04882cca79b0b5410482a505194f2e288864f090d4f260e380eb02794f1e2928494a6f3147c9bc53c586420f541a253c383920edc17583faa7830edc8d153bfa35620929dec3db06520eea9ddc5d5012e06ba9dac5290c4d4ec60ea8618949b1524526537f8bc22a4692a8a8b8c3229de44288ca949b49542b2885d119128ce1848434941b172c39a43a781ca05c2092ca4d110a21b4430812515160e9c54893b514ee164c5068a32949b232c0928a8b149a4ec28dec549031646f42b24a4d874e4dfc5484a0d949a17842a49193141a185a9dcc641276f11442b14a0d824a2a2c1d38a910e0e161424d859b14194ed6092859915154ec62cc8a76a75f0bac201539185da0af29bfd25514994de62248490a6eb025c1684a638d3a190a4f6c863138b0c5440583369343177430c45ad8bd616b2483c54910b6158a092c125074e2a444d088b1115e216c4389157120e29dc9bc89c514c627b4519937b09ba151c35486a305da1b3428e939d0ac527b69c893ac938b01d403c93650b5628cc2a393ac92df15542ba4907a6fe01e44d088b110e201d409293af14664d9453185c71172221442d88170f9a01dc9ba896f120e025c9d89395273227124b7c07500e64dac0c589ed020225bc12193b3871e0d2a9d8c5c7012e059c0d6537b8b8e1bf426e85b926f61a8a9d7c3a7152201d403c9391273e298c2e293ad88da15d29d4c23f068d4e8e2f08618a7030f3411f834aa6f71abc2eb873892770f3439a454186420d1a0c2c46d0c8d049607b807500e6061453b85410316241c092896f12762714543d3a3103246ac92c493b8b9e237c038807500e601dc1e58735150e1ab49bd893a8a831f2c03a854114c601e48da93651466061453b87cf11660e9c54886fd27022a1a092c54114c603dc09291d514654df614c918c8a8303dc1d38a910dfa15042a385551466159442c886122ae22e4390873b0d9e2a1a2a0c18514ee170c07b854126f94e9e42e88188a830e9c54885d70dfa150446387390d5e170c9d385b70d454e9e26e85be8a8317e42fe807500e61f3440288170316241c9d189c502ce15029d1c07500ee0e8a3a1c1f9085d150646f8071079615041de83c105d646a4062454186260c8c3a14185a74628cc07b854101ee06149d18a33274e475453186170bae268445887cd102e216c2b286ef27514eae2e3937ca75301d4039807703160e9448389c5273717249cd53a7874e2a442a38565149a216c2f093a4a74706141d38a91274615549c88a6310e217749d2c8810c2d4e8e07b807500e64e8c483818b0f9e22cc4d053a3830a03dc1d38a910dfa174c092896f0e4a22c445c8805110a496430b89c50bae1774531939b82ce16ea0c2c3a715221bf49d18721116222bc8ab873d273628cc4389391100a1f3407b83a7152201d403985d70bba185453181850b8a16ec483812502ce25bc92c89c4a7474e6c519857327431a14320539f8bba16a29c8c07500f2151c2aa9390a73b11448cf539b81ee4e6c2b2854914994e6e1d38a910dfa47d28eac07500f24d942a591d510e54e6637783a4a72f0bac20045419102220c42d88b30aca1b9c39243a7874e1d8c4f6876114ee150440d87d126d6241c543872f11be01c403a807900e61ab449d8097272e298c26e86a909f639fc14b846108e2059401a5397874e1d8c4f6876114ee150440d87d126d6241c43a881923561cbc03a8079272e16ac9b286ef146611b42ba80f7024a1d0a9bdc0970e620a6435482cf1cee136c122823302c600d23a1c33912dd15061d3876114ee4dec45c88850ebe2a2c2a0874314c6293438085d7150e204c30b8a0d0a56119c8cf537b874e1d7c54589a1a2aa29323a1c3a70a821d0c3a38a8700ea01dc9cb86ad12761be4352831305324dea2a0c54114c64e6445889a0a7330e9c3b08a7700ea21c49368a4c934315045319397074e1d7c545915113421c6437c807500ee0c4c194937aa72f0e9c3b08a77150e1d8c4f687310e5e01d403c85470b5621cc43b887110ba1f4c440936b0d5a241c49d8097272a28cc2368a4d09fa17642958616a72b15942b180f708a206bc27e81d50a56186a2a0c3a70ebe2a2c3b08a770ec627b439788df00e24e542aa8a4d0e0213742de86a90d460bb436393970f9e4dac4838161018a023c27c85410b394e5e1d3875f26d22a2a9cac3a70e5e4df626e85b8874f2a1c9be8877103a0e9c53b85cd0d5a24ec39a937580ea01dc1e483d326e94e4e1e48734a72316ac531538f8e024e36392938ba4c6102a9c2c1f703d203129c0d3810e454df61d38a7726f24df49c28a62a71304040c55385950e0e9c53b85fb0d5a24ec26e87350b7a16e41eb83c9268e1bcc0e48758a7031a342c58a0ca6fb01d403c85ab0a9e29329bcc07500f2170c2e59378874f01d403c937d074e206c43a9380874f4df41d385d5120d0e9e9be807500f20e9c4f6936b0f9646d49c0c5c70ba24de6531936514650e9e9be83a700ea01e49bc87590bae) (q (ReplayFast.packedGroup 6 0x2a3c299814b0b3a15840a684ad0a5602f405c86090c1e15542e2857529d653fc7ec8735010613ac3b1935b15262424a7081510e4e076c45887cd031153fe01d817b0f5d53ae2aa85c50aea02ac00b94ff1fb213ac04c83c929d53f6626e84f89cfb39f47ec81811d1939f60c1817d1cf953fe1e594eb0b6e13ac0d254fd8f0a464aa7dc6ef0dd216129d6c5d1275953d637e87389c53137435148e18a661a040338e2511c2018c6c7852d017a02e402c814d1b7606d4307873729ea1eac40f8e0f0ea61aec71454f580ca019c6ea82df1c521d4c70753b1812e13f2340c533151e128424d8a930e4e22c442d8681146e464c527513780c6053a340c6812762174424d84a3029611b405e80b91c3e15d42aa8608950b081ca4f46818a6644dc2508065094602f405c8067149e183c23f8a850e2e53d434054f9893253de547859ca9eb1d4c70b54f387961002a0ac1b9282953c605c802302e652148ae54ef8a96158c42c91b52476169c1cf878ea9db049c0a754eb8b8e02e4011935b09f206640b854e9817602e42088402a897512c3934d61a9ce358c6a1817f1ac1539ea738d4903023662a73c18302fa351a9d8c4a3093637fc2b986850a662a3c54987271172221403193b1029d4bfe04392ff020d539603980791aa213ac70154e3a9963802a70c9e70a6627ba547c69d151d537e9ee806aa9bb019c70084a11c11536e0338d79094235c2a60d19729814d3600980052699536603380631b2e12846c754c780ce370c2508dba951f2a3c05e80bb01720e6c8cb94c10806183c87a51978e22465aa5dc1d5029d44561e594ba951f0e5c3b38a8f0d3a1cb43899139226e5364a638065222a4282a6cc59b1415535e01f94d580d6534e22c882f0f1953462a491e0a99f27ec08088f2a99b019ca6684a309523cf2a66c0671ae2126c6b754cb894612a487c51158ca64452a64c715070a515a89bc067299244dc2568e24a993128c2508e36a95349ec3c5824f110d4d3e18a92eea27f10e49a75139817a02e4388860ea17b44e485d90b10c9e42f289cd13f226e194489c513f8ca6196c89f4a8f951e1caca5780bd0172166c30794a8951f0e6ca5794c1017202f430780bb151e100c87a54c58e2619fa547c0b9295e02f430794c70b36515c38994c9151e11fc52b94c5148d2a3e54794c514e9532650d94c5140d531e0339104a98b1beca61c73d06f30de446554c1817602e4032806306e21c541bb945706521002a5fd1cd297b102441488cca7770f5c9dd54bb8b92059c0d454b9900a0ce2a5bd41b06a91ebe08387af254d52d62e4873486f7019403183f106520deaa59c2430c8d52c6032806306420ddaa57c39b295552b603380650cfd52ae388869d232d52a688894a7817a02ac2a254a580ca018c1f38370a51b1e4441c84a32519528e3508678a943482c099549f85ae480a3b7c76f04a5527637b8220a937081ca4cc2df04a5525e29a92d1a5a2214aa4ac8311091524e2938490a92340e4251903aa91f1b0c33c548d819a10743128202a9171c643ab54898b6a4572a43c099290b0f2c8b254838b460572a40c07700ea379c1db8da8a8ff01740de87a8a8fb03bc09e547b83260e9aa23d4470d7151e69c58726a8ef06541d3547390ba2092a19c2010a8618e2636c7610dfe1c0437d8d1518da341c2fd9432a5d707f431c4c6d8dfe1c0468a8703185a51cc1f88c6d28ee175c3a986e90dce4baaa3bc7610df650caa3ad38528d14bae35186a5099a0a24975839ea8e71c0437d86ff1a2a1d843608756a77b0f149de547190de0622a37c3c50e6951b638b8754a8d71bfc39051898ed24622a1cc6e70dd250e2a34c5cf0c714f161bf93c4a8471c641f39422a8cf070c9f15465872e515a9c8c6a927221a8aa31c4dd09f5518614986a4a8bf1cbc26b84f8a8bb17742d2446b87ae025c166445d88ba11ac01a545b9b9e426424f909aa8b31c4ca2bc7670e593a2e03d807f1d154cf699e806aa8ab1a4c32054538baa0f44a28c7670e69513e040807d0b9216f2982c1b3260950be05b80a9010201eca1747778eee22a221ac1ff0869228645088610ac551362ea84f89ddb3bf4776817f1c9151062e19440a89722c44029258a893492c19c543f87a201ec03e943ea88f21ec3d454459df205fc7205443916220149295441810201f42fd85bca87f173c0fc81aaa87b152c2b2543b901221848f154398aca50de19c94359016218aa19c6c10ea9508e3b18758a6af14249ab4e8b846e0b3a73dce8b1cf53bfe38194329d17508c77f81811d1539ee73d8fd6a8670d5c3928787117550c6040807f0d5150be2a284f8a85b17742d3542b807201aca14d26f1131509e0f8842ea84b224c4644a33879e28ca777c733086939ee77781831cf5508e0be817f1c951bae905812e8dcb1b943758584a843087c37c541f80ee0b543d4541d8c4a183aa0dc05f040e1db2994c44326515066286843d0cb6122aa0bc65b0911505606f9222a82701e42858886a82307241db8170a81f1c1439d540d819a502e0e180c4a8130334a03c1c5018950162938494a8070b8415b9401842e0a829ffd05321ae43bc9fec1c305ca10741fd48c3918622ba9fdd3e3018a01f41e053f98f0622da9fbd38b22a14fd69a58484a7e749742d353f1819e031c729435b8a06128c9a5848886a7) (ReplayFast.packedGroup 6 0x2364954c2d7110e488c3c592a8a9f30d441ff54e98d5a24baa70d1c11325536e1079202906f0b6c41b533793aa0bec51b52df95260bec4f952a3855e4a8c44c48c39186497a871cda521070f240b84f5585ae081c1578f549e9b02ac00b8f4c9eab1dfc044847d0f363c163f582529b97019416b82d51b953bd63818ebfa47247022b3cef50ace3afc78286211ea93c1675f85671e0a3d560a58e069e0b159c77a8ebf1e0a3d5405d80ab00ca018c312861d0c46420c0a5858d1b9e36246da873511c2367c06f90e305b60b5c6f08dfd1bd60ae499b50e3893637fca7280651b9e382431f8dc5040e018c6c481b50a06488c23f9202a107159c75f9508a0d7059c19483bc9eab1284a844f059d7e3c1279cc71906f53c86372865c9d7f3bd42b38ebf093e12a422880671e42188479c4f2180ce3c8275fcef50ace540c033806500c6016475f86210c4a18743118f5502961634835873511c241e48818fa7200a427c252807501be444c31f9085007a081c93d878b0f6a1db423b88a4a0f3005c033806500c6008c25184ad1f46441c84d81b50c7e420c01e820724f61e343c887e10fb608ac0ef833525bd41aea6590fa9eb7492c92c4f5580ce052c82b84a320a53d4683484a320d53afe75f814b0292416275fc0671d7e3ce60a591049d7f128c79c862b0c62163475f4f4184f6438a75fcebf029643f275fc4f10e6a052c47090071ad23afa79cc14b22213c8e83c84a320e53c0e87d862121f93bd6a818ef51e0629d423f8a469e07159ca818ef50d2a3c8c5478a7d02963c0c7044f23893202f405584a3094a1a540a5854522253c860a595009e23019c03286c10d053bce77987269deb3c142b38ef5093202f405580670296532c2a295009e1f0f5c49b4f058ace019c0a58e009e071a3453c4ef58ace15cca7c4d77916220148e045678ace019c6bb8f471e5e3bd4a66846d00ce35c42568f4b0e5612642ce4ef58ace019c6b88d771e8e12b47a594cd1e92018c77180651e32540c05580170c4a18743118f01036a18fc7868735007a081c93d878d0f221f843ed822b0452077c0f08335054605ec20383d90132393c0bf82ab1de20ec47904ef39162216c2b54d7780ce159c7a48621202d159e24c80bd0156159c25184a51aee3d5c9708f5a9aef159c25184991aee529c7aa84a31e623d641ca827b1e723caa6bbc567093e128ca8180ab00ca018c00b8d770c423b9478d8f3f0c4a18743118f03036a18fc7878735007a081c93d878d0f221f843ed822b0452077c0f08335054605ec203809907b2394c0bf82ab1de60ec47914d779eaa3d0431986311e0a138c6bb8f511dea142421e94f10b3e134c424863f248249ec7884d7789e239546b4c17f29c1110690588a4887f01946b382d704f635a2108c21304221df21a8c65b05be1e94916848b0022110421f923f06a20d3c390877d115d35b60a68d628acf01946b38d7700c6357c6b580672a1e187431086230b3216346ba84a109361cd4a6d8d7b0cb6159c34187170e3653a46b654db80c618846ba858d29b6126c25085991abe546c23f86950acd546e3578a531ada0ffc3a98a568acf2a245188a4b0af6160c2b395198f0a1c82a87c0651aee540c05e80b900ce291c307847f14ea1c5c34187531ad9540e24c80bd0156184c0c495032a1e545e2a28d74aa1f184ca875515893a38726e4c2791b91543ea818499017a02ac2a2950eaa27210c45c5511921a076c4f9550f831254260a58e048fcf01d43f35503aa12052ca81550d8a8a3d5aa85c805067954260c48499017a02ac03395090a8a3d1aa84c1890932127ca538f3f08da53e27acc2791e1d3ce60328f1b05ae081c0318ee501720534781889f24f60d343c58f3924264b0c129865b1eb1541e13d8f2aaa07062424c80bd0156540c2a28f30aa071264547859d0ae6540aa82d5050956127c8835505a1f2129487f550380ce12640c494a72a03440ca46c49f21f5405e24c94a69e9b068404c48e18172008c00b819528ee0f1c093418989322a3c033868103123804a6588e11e5e15cc2ce48e18312019c3408e01299644140318fa30a5a14cc24c8a8f017203dc01d80d711c21e2c3c687930f32481c40090ef1e9a3ae480b814f291a05eca7fc107216315842ce501780c6019c7d180f700ca426c0558059002e435c16b82ff05460264275910100f2221c0dc814f031e40027a6c0671c0200ec05c8025010e22640bd818303020a8c82990012782523486082a721ad238603393db1c010626340852d017a02e4033806311c2052c7a68ee31f8200ec30481890b3e004406c8f670b6e53fc7de4f4d89322a3c299868111c2052c2ce814d095a14b429580bd0172019c80b94cd1e923d2c78085710c12183c2cf90b11e9a004400180df1de216dc7a294ff89a653ae90d88489e9b019c7808f4d24f609e47864f4d8b3e06d403280671e3202e402c878b0f221ed43e087db025e056c0ee8f37069a3bc420392c30b6e3d347a282df26bd538601c92ffa546021a858c06702f6076c8588e4f02fe3bc42db84f8a16302ac00b8099231627ba80bc499151e1a04470859d0ac2053425480b900ce008c01d80d7031241cc891856d0ae23f6476590b102f605f480b84eb0b7205ca858c06500ce42c401d81070f661e4491b4fd983064bfa0c4c8e10932)))) (q (q (ReplayFast.packedGroup 6 0xd0632982d726c6122c0068013293d04ce1a0813300ce35bc7008dff093638126b7c13306823b726b3c0671b7236fc24d8dba9ac7019c6b18e191c46129c7134d639dc2388424d8e329aa7126c6ec45679ab2126c6a943519bde126c6fa4147868204cc03383510ace358c6dd81471ae1358e6b18d6f028e36e26b2c27b1b65358e6b286330296358a6b2c49b1ace051c6df456786a20d0409980671c0237fc6da849b0c6638121a8c3510c260d04099856700ce06dc6b28d6b1c0237fc287849b087238143158ee71bc235447728f4d03420f4c7794de18f3e01640118073008a1eac16d8dfd1bc2021c0bd817f2822367a773c0671c02018c6c4857f0a1e02f405d883d10fa122c2fa864b0cb61cdc3668e0a9acb0d040338d65029635c2772c6310e693b8e0318d8d0936364a770c4a12a29359609983411ac93b760a58d67a99a35d26b2cd67093a35926b3c64704f2052c6bc4d65829635ba1a8c34100ca373c0a58d668683019c03283510682426c0a58f188683359401f84ab06a2159c05c80671dba3b84309862b0c6618c477281b71dc63cbc39a8ee71de60d048bf83d328ee3d3476c900102fe3ae2779c023002e16340934ee380ce3b8c0a58f4a9dcf05ec76c4ee38c6218ac30980bb0172019c031814b1dc61cd47738ef704f63c9c44f8ed91e6e0d340bd83fb078e3bca77bc4111e6d3bce03380ab002e026472783d91db205fc79b83ad1de13b9e03380631dc602ec05c9189079209ec793889f069a0fec79b4ee580ce3c040a590529dc3405c76ecd6509520d44033910302963d1a76cd2fb254d35ce3c592a69adb0abc0444d6580ce04cc1a890f902963cf21a8c4a50946127c2b38133093202f405580671aca35b4a80854500ca42642bf81bd0a1e01642cc8a4f11b2540c52983510e4e4fe43714d6d8ace04cc24f84a51aca01940a58f171e8609eca818f249ad309ec8704d6580c63e840a58ee0887f09e432341338266052c21f4d5f80c606dc0de8d7e887f159c779850f0266175c05d80b90156019402c843f1ada17346af81bd0afe35946b984a51eae3c7c27184f10c6618c47a98e571e0e1cd403c8d6925523bdc7968f3b075a109c18893bb268d35ce287806500b235d46b38d7909c6194c6b988ad087a20d46bdc847099d35962b38ef3026610fc6b68d5f0afe184c28784510d0a1cac76c8f0d096a210445b8727152635ec31f8d649db304cc2b38ef3087e35b46af857f037a143c032827b1db23b7427884eb1e363cac83c8f4e9dbb019402c8e531c86391c2718e5100f24aa276cc50f1abe06f413d857f00ca01640398ed909c609e47728f131e163b7493d94a929413b9601c807300ca016495492a71e121e34157879901113b7602c8f291e1622b4955927a9db33d647954d5f80c6357c77284a509e218cc7738e3b1dae06dc76c827b1db93b660318d5f0072129477380651db601647aa82791db135b621f8ef30932159c0318d6d0afe529c7724d6d887e159c779850f0266126403280631ada12947a294a71dca3c6c0de90571ca613ac7a7827b1e5641e603c80592551415e24c94a71eb2541a213c42726453d6601c80651e3601647aa8f589e8b02f4055950c9adb02f40559516887f159c779850f0266018c25184a11abe35e42bf8d6d1e1a18fc6b2843f00c6357c0de80591af61dee3bd85389e1b01cc03c8d4309d635ca6bdc0651ace081c21f80631abe06f402c87ab10fa17d49018737017a02ec32586b10d9a35ea6b6c6151ad93bce099856700ce3bcc82b8f4700ce35c42568f4b20f2018c77181bd0a0a01647a287a5248218fc93d8f0ca0f301940338f1905ae09ec7934f4580ce01cc03c8e4f09d63d1282bc14b02653cc6358940e9de704cc2b39017029618ac03386310e6a18cc7798f009dfb02e4011915d079605ca779c0671ae2018c77181bd0c26175c05c84e309e2393c01c8d691de23bcc9a3817b26153bce03383ad1e6d2386a8984ae8267126405e80ab00ce547c0998efd09e23bcc7978eb90a8a019c70086330c62414c39a88e11ad24002779c13309323bf4271951f0ace175c0318ef31ad63624701857f294e18c439a88e11b3e16f4a8e4ef38ace04cc24c8efd017a02ac03184a51e623eac2bf8ef30a893cc679884a50266126477e84e32a3e159c2eb8063294e18c4779873508fe15fc4708fa51ec216f42d1869514c13bce2288599143e3bcc5294f318266126405e80ab00c61514319814e9dfb04cc24c80bd015615cc798928f1df93cc603194ba8267019c09985731ad63cbc2518f308267159c032806300b241e428794f91e6238147d3909f094a06f42bf91130c7e05248429057007a4a9c3c588330f6a04cc4528009002252a424554f98ace41e4287951f0bae019403184a3094253746b58dcf1b1253940a481bd0afe36d430a95210c721ca43b0805914a653e452b552180c636242bf8a46a0f3159c0338f2f22060524829861500ce380483c9052aa3f159c033872f0b9a13bc2e384e929e25484a8f8f2f2206440480085a30292296c30a9052aa431cbc2e394f109d213bc2e68e051ad6380c6cf85a30292296c30a8db4aa3f1cbc2e394f109d213bc2b3806309463e9c88590050afe54762d18a42aa371e142b1550f83b6186aa84c0bb01721da43b08402aa07143c02c81bd0afe) (q (ReplayFast.packedGroup 6 0xbec1144865887e04cc01d849900ce01940318ea1220642bc7df80d710ca48da750c43f026600ec6f08ed892d3042421f81330076019c03189691bc23a847708fa29d4325a46f0843f095a0424099803b1dc23a826f0c6131bc13a86033806304f63f0a4b4c1090b0210fc09980672206018c0338fbf036a035c01d8499254e219676c878d0c26481c083856107361672296c1b501ae00ec02c878b0f1a1e443da8887240e1f6c452810703be158430985df29ed04262c0843f026602e4055806700ca008c00b817b030605f408490af1d92405404c817105460e74296923305764224867927b040e0b6c94c452d804602e40b8839d00ce01948578f07246e1e2c88d87f328224f5c86741098266060c0bd843f00ce02ac032806300b2005c25484ad12d204247d18f8d1cce3ed47e1809909d60a8c13d8fbd1f323c1c03c8501246e1e2c3c988871002075c17e4109804605ec05c8133087e12a4256896902e2060c43280670156019400b810921363a8485980990a5a0edc853452d84f609e41644109826605ec011843f095212b44b4817d0306019c2968eb91d9a09ec7588ec128220424756452f8b8e13e2296c0b9004605cc432843f026603dc0558063002e026429692330576053c25684a900ce3b9478584eb04f614bc84590d100f23c22785c4ad0952019c13d91249dcb019c28285010a5e13ac2db91228a5f019c13d91328a5b14b478380b9004605cc2e384a900ce13ac2db90df22461cd444f86150a0a0d3477291172a122372296cf070172008c0b985c702e2019c39a8f0b1dca141429685010a5e44c43118a789e1701dc03c90cd076e4462783c06700460b5c16d90db282242fa772c1b50076016490c496982fa019c032806300b239f47f290011ece403480c81b509d6404c13d80790a023fec49bd23705ae485a432c581087e04cc03380ab00ca018c00b87310e6624dc31c88651dca05ec0be8f07095225a473e8fe5201a026427582c1058e404c7f88fdf00f214047b38f0985b622fa783c0671d923b7480a4ee5887e04cc49b85810e661cc431c86130076019c0318969254e1e443ed81df036a06cc7b349699dfa3b744b448658b021ccc39889370c72175c09980f70172008c041818310ca0f2c0d2915d12d316dc8b948658b1a166447a88f9121a152438088650b0924de2c0843f026600ec05d80b900ce3b9c77289690106060c49b8ee11bc240541ca8387254e1e2c3e0911b25aa05624cdcde1120125a62c08ee71dca10fc099803b017602e4033806300b24a9c3c587910f6a1f043ed8f0712d23efc80a88a902fa056494b834d073a101c1fd911a92d310fc09984ad1bc20e441c3839b12d2266c53e83151dfe00ec0558017036a3b640bd817d01320f248c189c09e0f16047738ee50266019c49b8e7d1d9206d46f081de9dcb10fc03380651dba24dc7728ec91d4212b4766827b1d62227c1a683951d823bde05d80b9075a0fea773c13301ee44da772c13303063b7449b843f007602e403380231dc237847728171075a446a772c06500ce42bc0da80bb017200941e583d707a20a8486782db0fde4bd488d4ee1836a3b6249bc13300ce018c7d18fbf1cce378449b4edd817202ac01180170332420c04c49378176019c0318025030624041e583d7054224dc7ca82a705563e6413a8f828b03126405e80bb017202ac03380630b0206d40d981b71f463d9c7d68fc11dba3bf420883ad080217ec2a24edd8b0206d40318067036e3f0430590168b03126405e80ab0b0215126f8c03b2435379693792368b0310fc099803b0b02486c3ec45818c2610fc09980b900ce008c0ef817b0306160473e81711bca0eb47604de5817205ec0118067026610fc2c08e7d02e6170c77245818b9a13c427385811dc91ef62e68ee48b0302ac0bd8017013205f401d80b900ce0194031805900460b0416383c902e2404c7ef8ff1201a3f947b3843b24f6035c6b8878c887f019c0998e01087e05346dd87bd1bca388c31586130b023b926f2c61300ce018c6c781b501ae04c43dc87d90f7e21f405c802303be16040bd817d1b4a05cc2e6859f0e6a188c71285050be51ef603380631b1e04cc700843f029a36ec0da80d702621ee43ec8499294e388c6f081df02f6060c3de8d549bc318540c447bd80ce018c6c781b501ae04c43de8801230a01946ea80ab00b2005c04c82a31dba37946f082bb0a6614bc6f888dd05ae1e9a76ec06700c6363c0da80d702621ee43ec87b7245e01946ea80b9004601dc16d820f24460a2c296839d03be05c40be8da49bc302ac00b8099054601940338dd5057637c416b82fe9b73060c0434d7180ee083c3b84d6f8082021a0c8c0b9004606441d68170887f019c21f8e01029a35c42e68d6e9ae310fc0338e01070e54247074d6f8266019c700843f0c2636ec39a858180ce018c6c781b5017602e402c858103be1f643eb87b90f8622a41a68e0f08220fec1ce83ad0f1e36922c0c0670306355405c80ab00ce008c00b817b02fa438c04c44b183064c2a21fc499017a02ac2a280671c020e6c0338e231c02018c6c7814d1b7635bc30a858114fa12c4228843f1ac535be033813301ee126405e80b91c4a2a3c0c486090b3a29f42aa85c50e0215d422884b194f21a340a3c7212a2612c2099c499017a02ac0a385450265) (ReplayFast.packedGroup 6 0x128c01d80591d323a9475892a71ad23ac402c8e99094600ec06b878b0f6a229423b84eb04f643a483f807928353ac625284a3093e00ec06b8059225a423495382070f161e343da84eb114a44ec23b80790ee13a9602c8e990946129413c827521d93a660da80d7246e0b5c3c592410f6a484c452847f08f64d82296c4a3094a3a6429682791da114b625284a300ca14b413c90b88a5b088c01d84990a593a6625284a30076035c03280591d323ac485c8ead21193a6625180bd017201947528e9924f61e2c3da92130c5a2294767847f1d8a183ca4d87531da53ac639584990076035c0c192a70f1a481ca7f452da54e060c03981b50076035c02c878b0f1a1e4429687b5240e1f6c16b88a9020a07741a792ee9d5b01cc7564e8f893e128c252803b01ae019c03280591ea240ec83d8eb11d1e01cc13c902d1d5b081c756927b08ee4f72758ceb104f240b2758c065207600ec02c820709d641dc03c843d27ba48da756c20700e649ec3c587b52426506c09884790142094a1d4c7270a96546a013c5cd0c26127c25184a5029a009c1d48ead04f644b2756c4a3094a02ac032801704f642e483d8ead02f6060c76884eb013209d489d82bb211a01e42848f0921a53ab60da803b1db13a8650f847f146137164af847f12d90ea601d80ab00ca005c82490ed21c2424c0da863f20fe49ec1038ed90f1a05ec0c187e11d6649e41144027872a184c25284a30076053406b8065254e1e2c3da862d004e42e483d913d036a227c76c86230e6a44841a6817d1dee407a013c58d029a09e406b803b254e1e2c3da862d0f1a1e6490986130946019c0328027292242dc0da8ed91b72188c0be8ea50e6a3b747f440278c5a128c16b8dc50c461cd41d48027069a227c997902c8753128c8319087114a081c23f8252804f02ec05c80270046100c1fd85fb0ea20ea46f8c55f0df1371603386391e46447c44f834d2a11279e1c389a68d03221430d4581881e186c44288268323042409980630322362406b85811c0a126c28194dd1bfe1a040de857f1be237ac4f38ead032204cc0318d8901ae160470281090a06126c6ff8681037a15fc6f88deb1d421edc3cc8ee729ba01946e780bb0156016431f8dc5040e1dc421e8e0309d213ac2128d5126360222756c19102121604702849b29ca37fa6f8c0631b1201946e782d729ca488a340cee7032204242c08e050942381c3128681151e29f470380651b9e019c6f88dfc9d433b9c0c881090b023814250813300c6362406b80651b9e019c6fe862d1c0e18943408a8f14fa37c64618a810ea61d44705865b0d0629d24f3c04704ee37124b4c04100e6035c0da8db90f361e5c3dc8773110e092c09747f78fca08a20c8c13300764a9c08484a50946019c3c5882b0322541488984e3221a1ebe284840d887a133a0c8c78b0f6a1e3408484a30266018c0c88ee70b023e9c06b90f30f5e1034312862d22211036099810909461e6401d80b9004613a42758ebd010e05ec0c0916b200a108420647af8266042425180631f4e035c032909f0f1600ec8858079087a506c31f90848b031604773462d837a10fe2bf813083231e2c3da81090946127c099806321f63e8406b81910c663c0c828857f11490646084849f0946405c87d4109893202f40558067087e04243fb8191299618b20c8c43f00ce1fdc0848499017a02ac0c89107095a18b69479102881b51bc0b84191826610fc01d8d730fee04cc03180671f46035c24c81090556440c2068625220a06f428289690c6a18b40ea80ab002e1ed43e0812f069a1ebc9ff839d0e6a06441e583c9200202640ac81811d711ebe03380652136016401282f505ae279a206c43f0fee019c24c81330212018c7d182ab2206019484d8059004a103488281bd0a0a25a43d790d705ae48dc3c589e7910e01dc039807521823ae4800827d057e4f023d7c7f7087e04cc03180671f46035c24c803b021225a405c80ab083a080c0bd89e70ac21eba4f3c69d0b3925a603390ee881b1fdc033849902120aac88186850bae2a3c0c48a7d12d2019c86b81d521de10744f3840d24c61c9a4b4c7f700ca0bd431f827c810b0abc0424865837a04ba3fbc14d0211160624c82ab817a02ac9474109887e04cc033810920a6160482382ab00ce25a413d90748557019c01d8e8d055637c43cd80868557019c746803b02f639f482f8023017205c41ce80672822410c3fb82ab04ea40aa3fbc06500ce40e410782db0fee0a2a2c0c13300ce0424032903920a610fc05c8023246e0b5c3c587f320be16040bd88651d1a39f4a08817120860e749ec4865826610fc084806720a616040bd8065207248dc3c687e1007602ac00b809910ca41d44b4c4ad095641c4278906890cb0194033903910ca09e481548658546081c114458180ce018c7bc80d701ee019481c92370f16417c3c687e1240e1e6401d81070b0241c443290690956114c83a80871d1a09e4815941b00f2139c837486580ce13c40438e8c8b0301940339039017602ac00b80250a5612a42568f5120ea18fc8158207010e08a474682a3054a13d404c904305424f041e581a8821304cc21f803b00ce01940318581021225a443280a3036a3e347df8f99095212b46f092371f6a3f0c3c687910f2a1f843ed885703c6018c03380651f1a18fc7c182070a72))) (q (ReplayFast.packedGroup 6 0x36f416b843d1a9206f46b44d4980b225a4020808300e6035c011847b0f3235c46db80871b6205eca0894e692d3010403980d7036a25a46dc48df829a035c05e80b900ca016446f84f11aae35246a580790a1210f40da820b1a9e0b5c6b3847b0afe211c6ad84d30c4235362cf860891bf12640a680d700ca38ac6ec8dbf1ab2142421e81b511be37d46a681310f7e20f4245865304f638ca6a6c57f1c6235345478d5d88da16726a6c4f5017602e43118735084e37241c383fb1c25237e24c84f5036a38ac284807900ca376406b805905ae359c3f6921f0afe0d347188e1311be184ca8481df03c205f420387351dee36a246fc4f5017a02e43048a8f0c1e16743a5856d0b7e1dfe76e87348c630d4427180270322053409980d70212019402c84eb0c62237c3bf8d4d1bb236fc0da81831ade25a63cd87990f7211ec09880a508ee25a26a6c1330082009c0c8814d04f6531c0da8de109611dfe01381910efe042246fc0730eff3564250827b1ab918c61a884eb09c6009c084863100e635642508d5d11b211fc34a88de8c630d4427584e909c6009c0c8814d021204cc07b80b9004618c46df8db31a92140ca63877f037a06e46e08d990b6e3bf40d781728eff01040328daf05ae01643bf82af1b8d18c61a884eb09c6009c0c8814d0266035c08480b900ca016401181b50c6235646a58d4f0a06378416b8d670fda15fc0ef8d5b02f6539c6a3c5b702e518c60da80270266035c084806500b201040c18d6f09621e646f0847b1bb20b5c6fa4351804e064409981090c620d446a39017029a35346f680d70c2618846e98439009206d42738d630a1e12c46ad4d6380ca01646b18dcd12d2353a6b1c1b501ae01942588d4b1ac6356a6e9c1b500ca374c6f78e1f05ae379a6f6c0d7093201946d78db305ae529c3108dc1037a379e2878de38afe488a6b4cdc10c42529a6a3c109004e0d446a68631032205340998d471c22142421e8e0d1ad236da6e3c2791b5935a66f6849d009201946e881b501ae016416b87a50ee6081c70b82791b8d0af61d582bc9a8f064405d80b91a8e10446b48e871b931cc405580170792521a6b4c73309f5359e0da92229a8f351c1a84d63837a15fc16b92229aa701946fc82d71bb935362968d47893202f405585678f7a1512296c07500e601dc05d80b9004600942968d471a9a0ec415083d702e114b603a80791dba139c6d34351804e04246a9835100e601d42b38edd1b52126c6d143518212009c296863106a20b5c0c8814d1ace06d46b1813301ae01643f6847b1b9206440a680271ace04240da85031bc235a40f04dc980b2387421c80490ee2081c6e4447b8f6e11ec3d14d538212009c296863106a20b5c0c8814d1ace06d409980d700b2378c6a98de103c21fb41ca88d29aa714b416b8e1d009210e40a68d670a5a384c1ca81b501ae016446987ed03c207743098e911aa6379c6b887a29bc7009c0848d690a06143c7098e311aa6188c30e87349ad3009c318810906a206440a68d67080e35a42b3852d05ae06d409980b90156016401180171c6a126c6f08e0d1d2e077c0bd817d0132368c151817128220e746f1820f05161fe4a0f4e97836a035c02c87d90fda1ee403b80751152378c6d18e8f869a4f0a71ac14d1ace14b416b8d630e5606d406b849900b23874709843900923a3c3f687a31ae2379c74881df0c2638d2748c02302f605f4a088da89d1f101c05d80b929023a1e1c383fa9c6b035c44387ad29fd35a608480270a5a18c41a882d7032205346b381b50266035c02c807303061fb40ef86131bc23874709843912d2354e05e80b90a22143c71a8e310ea6183a3f6c7d90faa1ee4443847b88f604c2318c02703220424099820b04f6358a296c0651aa6374a105c49904f6053405e80ab0a8a18ac31086310b32082a106c0bb01560e54188420b817602e40558023084e1cd418883d7058a0f240b894e7121a23e4484857f0d1a38da013c191029a04240998499093e009c105820d00ca13c481b80d7017a02ac91b878b0f6a18b4970906c841b082c08484a5026600ec0c8814d00ca083481f8e8504f2408c13d92a3206108361058109026600ec0c880d7041a12940a6805904f63a4c7568275205d08361058027032204240998499029a035c05e80ab0a5a48dc3c587b50c5a08349708e90841b48dc3c6879900760834044452d894a00ec06b80591d0e41347568279204d083615180d7246e1e343cc84a50076016401180251d5a021c153817b0302083413c8fdd20ca4f04822420da0524094a088fce8417009c08484a5093e04cc0c88499017a02ac02c820b1d3215140da803b01ae184c310820d09624a543168ed504f63ad2106c4f1252a18b47a0912e8417009c08484a5093e04cc01d80d709320194a5386210b32082c94a862d09e242b2105c6210c2606d409980d7021201941058e9f215a060c3f6862c8417188430981b50266035c084806500b2138c2968d690c7e12c47518ea71d2e142421e857f0c5a294c3db87bf0e4e211c3b8883d1162134c106820b115a168437f88a29ad3035c75490bb1b724d4c316452d80e601e47514027821204cc01d8191029a009c747852d1ad24a9c251849f00ca42ac06b80bd01721e2c3da882b0c5a229485b847708f613ac30490b51d4b167c2694d69893e) (q (ReplayFast.packedGroup 6 0x11e427a84f30ae111e624c80bd0156151425284a300c602f405c806500b215c47c78fc909d609ec39a8fc51f3601e4284843d05ae48dc3c5882b110e134c0db859f1f5e3f1c3a5860c868317540d7419f804e018c07f8191202e364ca6c8de104f6361c36f8a78810b03fc0138109093202f4055808508a2127c2a28ee2810b064407f814d00c6009c0848133010a35fc6c6819f1b2613c42718d451b220104284843d1b721e5c109c82b099d067e013806300ca360c0c881090266140ca6c8de104f23604023820704f6361c16b82131a8a3b740cf8d7d07ae05f448042139bc204cc0c182af1e1e266a042c14d00c600ec25184a5202e3f2413c8f851efa49ec3c5878d0f3218c4909806300ca3e3c10382d704a611e40428e6b1dba3da403a80d9283502160c1808481ff009c0c88109026603fc10987bd094a188431980bb017201940318341014215340d981b71f963dac7d88f9104f20eb420883fb0a5a3e1a2a6c0a100c602ec05c80651ede3e047bf827903763db47ae8f75075a10441fd852d869a4cba1a0c4a5093e00ec310863300c6019402c83411eee3dbc7c08f7f09e209ec2878e5b1ee201cc213c2d724310d06252849f0c42019403180590682109c7dc8f8b1f763994287827b1dba3e5c7b282d7246e01d490b442780c6019402c84f109c639bc72e8e6d1cd209ec2878079126e397a1a0c03b0c26060c76c421381fe18843198063004e04240998d7f1b2a357c3de83410a5a084c6a243418a1e018c2788edd1b1a139c6be84391b2203640be85a309a6212c0ad421380c6009c07f8109032218cc3108d951abe143c6bf862b0c2604cc02081830efe365c10982a30a99084e013806300ca360c08486530a1e064405d80ab042636045428d87084e0c42109c02700c601946c181090ca6143c0c882751b0e0d0416b949f0afa15dc906831f04261bc43c383568eff018c0328d8300b209ec6c382d70f461e6404282791b0103fe03180270efe364c0c881090ae203fc099419f8f1202ac0318059002e3b7404c8d7d09d6067c06c8d911afe10f40d992108f1302ec031802500ee01cc03a8d851a8a35f416083b1054103fea6c861300c605342c68d7f0c7e360407f827b1b0d03fe03180651b06081c023850305ae1f7490980ff0f111f7603180651b06081c02380ab002e1e5c3ea87df10a236e411485391a8a0a8c17d809902f6078a3c4c0592426094c325847f1d4223643b6839101f637123bfc109004e15c40318191026600ec25184a51f9205347be863f1f0a49ec3c5878d10561e646dc8e6b09d61ebc7e2463184f63e6a2b8c0631dc6127c2518fb6896317442ba447b8a96158a1bdc85b1102186a1a8c6811171092e3c487388417010425841898fd2094207fc47904a5009e09980d703220424032814d004e0d44318820b01fe01cc04180410312092c39785cd0b8e18fca7885d529ce266c0438daf1b7a36b43cb843d2835092e09981090322009c3188351041603fc041852b09f10626250806500b2531c4b48ddc81ff04240998191004e0d44318820b0942140c0a6806501fe36bc6eb8d4b1bba378403c818904f637320c4c065029a36bc0da80d70046062409892230f72372c3ec8dd103be05ec0be94111b35062627a8065029a36bc05e80bb017215fc6ed818905b237446ef87530c1e188c39a8dc9082210020c4c1b501ae02ec05c806500b21fb490f81e103be0d34203817d1ba2366c2018ef725b903fe09981090322009c1a88631041605341bd8351031204cc0848191004e18c4105852b0b9a13e42cc86130942140c06b857108ee15fc2bd80ff049611ec03c80751c5a369c311877e88f706d428180590dbe1dea125c1330212064401383510c62082c0da84a10a06035c02c824b00f211ec3f6884703c2077c269817d08124f942d3424ba66a37ca07fc1090266035c0c8802706a218c41058503094206242cc858d0ae215ec2c18477036a1734309845100b2027416b88dd0f7e1f7445481df0496005407f80fd0722256a46ec10908ee14ac27c86130942140c42688570a7223743568941099e1aa415d8df291bb1c8445888bb10b620a435684090ac624ac8c489d48ae306d430988d914a604c43dc92230fb20b5c0f0856d8f021c9a1bdc50301ae01646de94c700f210f431f8dad008e081c00a884d099d062608481330322009c1a886310416140c0a680d706f636f4a6380790ada06240de857f24460b5c6b2456d832205340138109017a02e4523847f0afe29d46e0860f0e2e3c421bdc1330212064401383510c62082c24c8de1148e11fc2bf85830af62a3c2ce81090266064401383510c62082c2508de1151e29f439088bb105222c443888170ada15c453a88dd036a140c06b805906f6296c3bd86df11bd296e5478a7d05ae0b7c6a988c31bf62a043328f1086f704cc0848191004e0d44318820b1bc22a3c53e88dd0942053406b80f700b20bd446f88c315021c5c1bd899b277608321bdc2db02fa0e8c2d389c114b60dec2df827b072a385c9e18de891bf06d43f6840903c1082e0a6806500b2237c1058dd912d236fa105c8df08a20534105804100e6035c03280591a9236bc6e68dd7036a060c6dc8509087a3f643cd87970f621ee43b987c11056221c082862d0632134c16a94ee9a93126402c89691b66) (ReplayFast.packedGroup 6 0x42b60a6927ca157097433f482d905a1162849c5d70eb142362eb94f4a073169481c85aaa1170e540c850898bae1692843c70323ea11ea842d19b0e49420e2a5942ca0ff11843234c1f8e061bfc60f507b88ce408a83cc1f1085541c618a870306a941b632d949ea0d3119c2ce402180fa008481d5063a05e0eea82bc9170d5a25ca826c0cf1f4d412611886469e1f49b42ec8f0ea08b14842918f76a073054481c50438c2e21fc2d4503f838606a2786d25f1e1940ee1de83bf00fe40ba81cc5d71ea540de03e807f077d40c60588608a05f0cbc1988034a05b01f403d81ac9ea73d4c813502b87c210ba814c0cb0a89409e3b183e10eb1409637b86f307e20dd2811c69f0c8140662ec8f0f2289405e13b864686f317841bc94f4a02b1c6c13186950cf5403618983369ff752f439d4d4987b635226a2c5eb1a893fc62f594f49fd319fc33d8fe58a4e123a7efd4bd1e0d3f762f0877e9fb311a4a2a4fcb8bd61ce2793c54f1e4d1cb634c872c9f931a64a2c4fc786520fc41de4fc586520fc41dd4e698a9639a27c7c86910e53dde3af8f769b9b0f146e687631f1d3f0e026809888df1744049846f09f93efe93087249f7b08c43214fbb80ae014c2ba4fb986521c5437c4fb78a9e2db23c0c7810e453ed68cd925e9f5f0ca41e14fad85ea3df2684c5491a113e9e2ea91ee9e5b3cb43904fa1862a228c8f24f6984c63da27ccc289059d3e5e06380989f2b15fc72a4f8f87c2352a7c6d4370ad53e2e2f0873886e71c541c283729f0f11fc3458725116e223432e4f8583aa102a7c1c3150e1a1df25cdc6ff17353e060ed840e9cd7221443688610e0e15242f08e6a9eff088c3214eb38a923acc8e04f439e8645426a4c3811a913df60ea840e9ef30e243964f778e221d527b7c315066d356e2e483cb1ab5113622686f89edb0f14a284f6b878a0ca41ed83bc9ed31c6c6a44f6782023ad27b2c3151eb13ad6a1c8eb49ebb0404a1c8e869eb3088c19b4f558aba05bc2dd4f538dea36026fcc1011bf13d461f887190eb13d3e94588cc9e9b08ec1644d4b9a961d627a2c027140d3d0e18a92569e8302541664f3da7124e1c6ac4f3b8202475279bc10123793cb6458887122893a1e74387249e571b4c2044f29a3ce1c9a793c5eb0b493c961e794509e47076c78fc5330c353c6e3af8dc89e33009c50d4f17804e285a4e8c02713a13c4e0a993729e230bac0e484009e1f21c49d24f0da8d62fba6ecc3d7012e3762785d2750e493c2637783369e0f1c2439d4f0383ca0312773c3f11dcd3bf62ea88b11172216c44293949def21d446587389dcf1c643ae4ee5a3864bda771d25f23664bda770d1b926c93b7692c91e724bd3b6638c83729dab1c5c3414ed3842e190a6f9c6871d2237cc4644ed188a2379a767c68728d53b368e2873a9d931a343904ec588ce5152760c6b10d0e0ffa75ec1c701d605ca75ac7251b7f22c4402885b1b7d3acea1a85649d63088c756c4510c8d3aa68a291b723c53a9e27e80cf0a893a8e34a86789d43088c74fd2570e4d3a6634a86409b9b0f846e64e8b8d223a2a74bc6910c8137661848dd89d231c1435887389d171c4c33c4e87aa1622c2736c54b28b939ae2b185850936185a732c54b1cca4d92734d45d1ccb46dc2b14e5f8bba230a72dd3bf081d21fe8da887e9c6b46ac4394e0d8a9238326e6c7631b9938ce30d91990e4d38b69b991c324a5387643485849c2f04048f1437b8202076c1bd91e28d2f1a5c33d4e1388ce191a708c6950c85383638091f69bf751cc8f14d779aee45426fcc80b238137d623882450c8d37ce459925e9bdf2c640808cfc9bdb06fc0624de9a35647026f3c23b0c8d379640b91489bc30e0c1b84ddf804e25526eec23b0c85376611d82d09baf009c4794dd3804e27ea6e8c69b0cf9372e2648dca9b9b1a843ad4dcb897a19f26e4c7110eb1371e0df82029b8349a439d4dbfa3be15926dec1cf027936e628892209b67141c9564d6d808635b26d8c1bb290536be2e394629b5b1444a0b4da785ca50326cdc1c5283916b62a785ac9b33142445a48ad80c222b2455c0391155357e2e48d5e8c571404315454d839615326cbc1cb1a8d04ce06481329b2701046dc4d918baa4ec26c6c2f127d5361e0e892c29b0b0e349c048a980ba22a26c0c3c5232125a63b189688fbb072c3ee42bd85d60af26bec3d31d1535c608b93c49adf072c9834d698ebe46ea6b2c2e922c5358e32d876e9abf059c2de4d5b82ce16ec37b83c09ab301d403b93729aaf14a46a9c2ed0189353e29293589a971bd41dd47858f0a455252dc69d14b5352619483729a8b1c1c39c4a5b872e465a4cdc3e10ead25a61f3948a926f4d3412a4901a41601aa3b7d34d0edd237e29481d10ea6183246ec7610eb1212e02981268fdb1c2c38087071a7d1f7e0808a4c8fbb03cca4447898aaa16ea1d3c1cb074d1dfe37e91f90e7118c622192f08c5710ec269457d880a100c1e283c08ae3199ca49454d8a4216dc306452d89b61a8a23cc21504cd067e14c82c8832307c41e88763085d04ce15d810980a2026207fc07501be06e490840858cb65262013c063004e064408480ff010a04cc0a68d7e8267126405e80ab0a8a128c031814d1ef9021604280ff00c6009c0c8810902661264032819f0076128c23c94a71f1e39ac6f28db888f3))))) (q (q (q (ReplayFast.packedGroup 6 0x281c4af91390e2e37144aa872511722214458885b00c616444ad91e30c3203dc0ea94e69f671a7c7d954e580ce0e54877497f92fe490e2f091f2a273281c4af897f0bc247cc2c74fcd8d5e092a2c7ca070b1e25e44af8a8f0e223b7e2f0897e8b1f3b7c2c7913929ca294c51d8067072a3f348f18863101643bc92c83e113913f3603180f70202053c0f8890c9f270774921806a9dbf163c89c8a53140e53bc2ec8a6929ca1c644d38717151228ec37d806500c615fc23f8a171dbe3f34326c64d1f261324263919e9f9b0c542a488a3101e0d6276fc717151211fc50b80630cb6194c1ca8edf0e9e1a7c7e64edf9476018c01180170322243409381011dbd53be2c7913914a6281ca728719134e28eca778881062a1864a7b886310160ce40ea806329e153de0ea806323c653c607b94e6a9df018c42d91e301ee040448681f129cf0e540a754e58b1e44e45298a3b140e1bec54c8a7d29ca29a439e8063118e232c42d8871110a478c841861901ee04040a881d5121a053c1e885d521595396503858f22722a6453e80bd0172183c5298a3b0df61bcc39e8063118e232c40b885b110a478c30c80f7020207540a7890d07060f442e4939b0352269c4e494dd82a2492289cca8f0e2244e43b3930b0de6171c7a2530b940e4c2c2f085dd1485163e503802715022a3c388858f29b327f42f08a1aa97b17147a2ca750b752a060138591142d29f654c85e114a529d605c802328de1cd41e88170948f264c2f089aa945704042b54a07948e29f40328a2b14ea019c0138a070d361b0433e4a7d80ca28ac53a8067004e281c34d867d0d5e3d145408a7c94f3019c032909b0afe4282515cf4514fa1c04a5e8a79004e1c8c50388b110b619042288469232628aaa66c23f050529e67a28a7914f9531e1ed8de0a97b009ca5e4a798d0e29e2a56c7172959531634294aca97b1a7c5034fb39f9a1d3c7d94a81a19a2a02a54c06700c63e8c32d83fea94f171439a4f458b363d12a50c57f1149527e18e8354a6ef0f249bb4f0380ce0194781549b8afe383aa4cc3d306420dfc1a2502b8ec640aa955c09725554b861ea92e0a3fb17248fe419f8792067a6e4c75f1b914a2e2e4928aa7030f1c9c0549180be52a290fc05d243d52260da91f6a7eb12a4946c03f00d5229694684a3230a2294008800327e9396e72d9258860b0c3418280c4a8a31d842e194509b931c443aa82f31b911b2e38b86cb0ead520e3208fbd08b952060809258a8ef0f4c39a54738e024792a32c6010c7146b60679244830f061c8d69258a7174e2c3914a0d8ec22832a31c42d28b30b9ca04545587d60fa406254518bf618e2815c3c5205543b6876840aa89b17748e654378d4a3594341542d80f6020427d541f80fa02042df48b58a16168c45a40f58de61bd407a531388da1902954c387255100861e5807d00fe02cc05a9313004150762318640a82f08c412d832b0441505612d8220a81f1f0c3c647ed8dfa1fb2a06c6730df14ffe01a816320752f665e3847b17b14fe67669252a7e70a9420453eb854a4bda9f2c07d00fe0f029ecc731035d4db6040936ca7af18342a693c583a20ef29dfc51b0c1d4ec63798fe8a75f45e433e528b82ca4a2a9d2c60f0b794e5617082e70d494e1e02b8640a7030c8c1a2536d888a00d28fbc0d70261201e4038336a33302b48cc47ed8fda47da9b0c57f282934268c18d0919d94d4e0b085baa69b1c6c87386f8a66b0ddc991c0ef0df14c6e25084ad1c0104460888034a6230c941938034a1cf0cac87352a980ca02ec94a527da4fa1a92873c32d00693e767ce857f21cd433637e90cc84971bf412550d980be4aa2373c6e70ac541668508e0721b23ea444f9058a4d31cf493483a283cb091c307816103ca06a2985ca8114de176452b53078a9e17ac8f052fb835e06b40f2915ca01b201480652ef812e5132970c117069537066e083a2a5bb30948a48c66a5ab17240b085be8e7f0e7c934873ea593204446452c381ce03a437c52ad81e61be2781c691298907be0f78f02a557175427d52a39dca494a4e0c9c10bc226e294cd44324bd49f63548523047649f294ac063017210041b8528b8aba16ea93ec3d70c860b2434a8626a4f319643be52758532496e1eb809704760b3a92bc74f0df148de1ee9310a313173c8c452218dfa1c0c622521ba79206a2492c027124947f60b385bea3f31b643bd51f78e0a345a8f7c5cf07964aea8f3c4430925477e2a585491a0d47563b4893aa38708d41a151bd8a96152464d51bb8e0e44c439c519b8e0e17ac2a793f30e7146660588610a3230f2c1fa815f07793ede2a58fb6a307152c2a78ce4a2c7150c29e80c4a2b721642b2513388be15d2898d25b0b0d44b61ca842e8b5346d42d44893862a1c2444951238bba420c92e91cca2431b6488fc2d923f93e863818fa0a23750d42b44f8f8a9e3e3c2d351198e0e153c2f593f30e790d060498340a22f05440d44a8b95161cf2888c3971f9144362ee85e11a0d442e8e691c51edd43b69df8338a1d31d7c6b485291b913e3e7c78586a1c7148430450e180ce4b2286fc0330abd436e8da9144a1a7176430c50d1a682125a867c0b10c1d43368ad8724a17f1c049b650bb8e2e1d5a322c23f0c8942e68e5847aa16f01440d650b587824ebc1de50b38e0a32f2857c69d28c9) (ReplayFast.packedGroup 6 0x22fca4d4dd5940e1bcc2eb86fb0e4a22c440b8dd50bc23894475939b0742260a712c6f30e32244c9cd92a89bab1bcc4e1c3a111cf23e49cd89b891ab1bec9c647b3a6d649e21a7c1070bae281c379834f1292454445888bb102e20a44af85d912c61ecc9cd85c9129a53742dd47b3a38e239a2c7c06700c63e7c2bf90ee869f1c6476f895e820f281c07e86fb017a02e439288b110e20d3c08387190c1e163c4fb824b0d5e1a8c266914509ba27822c7c34d0df61c9445d882900ca018c205840903aa0bd482c83632152385444f8fb0820f041c38b858f0f5b47cc4d5458f820e1c5c50386fb0e4a22e4442834f115e455c458885b004e019c8e68a1b0b2228fc8c9861708a214ac2a9c69b0995041e50386fb0e4a22e444289c323b20d3c45791af101a22c440280270e3e163c6ef898b1416235418a8f6f2892154485881068aa3035c2a98586820f011c013806700ca041c3d687b30f2201ac71285851baa1544a0d4e25890252da2c7ca070df61c9445c8885069e22c442d8e250b1e16444ad4e25940e1bec1a78725117222142c888b110b6019c7128465131d389637d89c30e4a22c44028f6f044622ec41480650812371617a8a798d3e0a0253ac2f504f9270e1a78a0701fa1bec4e889c3149716444ea49c393a21c9445c88851162216c2c7c06708cb464c30b84510a561a7c265434f940e0d3c37d872511722214457880d22ae23644af8993062a4734a248a570e2e292c32b8a1f0c3203ec30b8eff20e2093c6b38531149d0d3e8f9871914ad03fe1e583bc81fb03fc07e834f0b1e1bec4e187251162216c1ca91f308c9270e2c888d1a3e63c62355c5c70b7511966e28a5681ff02f405c876301fe182423286f30c9b13749ad44658b5e29d207fc58f140e0d3c3b180fd0de6119407f864d0b923d12326c0ff0df61c9445c88850de602e401181710b76171430c81d50046005c093806329cd03fe37d87190e4a22c443880ab002e19341e783d1013203fc4c98997130623ac15ac15324d903fe37d87251172221430c83150df61c5c39288af28923d0c01380b9004645744588817100a101c46880ff0e9e3b1c70a900b03020ad4455464d8df61c5c38c87251172221445788b1102e2014203864d0e9e186446880ff10e2205c4c98983228a4bdc26682890d5503fe01391af101a21c440b880500b20c541aa835714f2292c4e1854f228a49b492c925325ee1614108843d0a12011c16d80fe94f3288c0da8871100a49fc3c587910f6a1f6c0ee91c102fa49b48fb4a2380ce389432d8e3891a3101c4de925907424a5c1ca8e068c9b1d8c37d87251172221430c81d52259119607e858f0df6281c39288b9110a18640ea8353872a40aa07ec34f140e163c32684651f421bec38b87251162216c40285d90ec6175c07e8a6111a2270c1a992531462235e1118fa291a31c6438b899f0de6235c9cd85c5120a28c42bcc101238103f637d87190e4a22c440b88050af215fc2ec87630bae3ecc46880fd14460d4c4c789b5062a04ac92c9253008e29e2511c027144503f601380fd144728042c88a2281fb201438c86fb0de64e6c46b85c5131e23d418a812b238203f453c48d78ec651ba468c8db11ae35642e2946f11a13ece42d88170de6478c070810122723ecc46d9279919e35649cd88d0a273265c47585c923493ece08186fb062a29e6013806700b20e5453c8e01049a01ac451878b0c761db27d0c7190e2e281c37d806500c623645258993004e1c9445888b9100a216c4428657143e0e540708fa10c3607540a7902b01ee49644dc4fa1837a04c48c287910a0a488c12789c1a4fe373a070c0e101ae159232bc0270b2227f21d0c3170741119632681bd069e281c2c7930b08ca295c01394d90cae270418b859f0df6018c3929449116203dc06b91f70efa205c3db88f90f8607c40ad814f24920e0c4c94657940e009ca6c84652616175c1a7858f0df61bcc9cd88f90cae291c18a877d2891195e0328063298d119650385e10b1e4c2c1a786f3004e4554a6c88b1100a216c32b89cd24a6496411180f71f42244c2e48465147e3e8e75691928caf163c50391551162216c01394d90bc24c2c2eb834f0de64e6c4898fa123c6195a7d0c1010caf164451f464d872a1932232c4650ae9193632b858f140e4554458885b0c9a009ca6c85e1069e385e2c88dc580c628fc8f180f70202053c0f889128caf163c1a7864d0cae264c38d8a4b14ae0e0c033806500c63e8c7c4865329511df60808591143d19361a7858f0c9a1c6432b89928c9b1c6438b834f0b1e19344cf8657862a3bfa326ca070bb2163c2eb834f0df6195c39288af101a46bc2c4864d062a0d6432c8fa08c9b1bec38c8725115e46bc2c4847f1162216c4cb898b1b8a193437d92788c9b0194031864d0ef937163b187190de60c5c4c183c5273623ac39a85c51c2e263a32bc06700c615dc1ca8fa286a71bcca5e434f940e1bcc4af91390ec637142eb85d912c60d3c2a494bd12b50d3e4af8dc52272163c6ef86fb0e4a22bc406834f0cae1c641a989488caf46bc37d85890e2e25b4031865b0ca63eca1a7c6fb0e2e25b438c89490e4a22bc2eb80670afe53c41a7839529ca1d3c3be8657221153c61ca8a789b8b163c4af86fb1b8a377c8aa8591115e256c8d794ef8a9216126e2c6fb0b1e)) (q (ReplayFast.packedGroup 6 0x1bae284843d0909108606c81b302b5105621084150e691aae0de92e68caf412c823857f1ee1178e34f8ddc8b1f0e0ca5245778b8a1e22241c1d5083a424c30c448190b620fa232c76307a24d0a1acd43b24b104ae9309154820f1c047ad40fd8256281c07e897f020d04ae08380fd017a02e4307804b140e04ac1ac8465029605341c38a47090226aa232ca07070e009c52389ab1316267c12586af08c912067e6802700ca018c2f0824b09063e4481e8ddb09023c72241c06700c6196c51190731f823d24240c8a9007624021acc0fd020e281c8aa88af22ae49541ac446580ce01946e84359809603f4083812b22aa22bc40688b110b6205c40280270e02286c0a58591029a28fc8f181031ede0d644e6949f22920b6c15687e286b3281c8aa88b110b6478c08089130206464c2a488af235e009c380839d222a4c2c53785851f7e42fc21c878f0f8a20c422c412b8256281c8aa88b110b6009c9218e17143504ae503812b06b2291c3d64359940e4554457915711622014380806500c60c5492a89f71ede512411180f7029e075453a8f0a825702ec032806302564a521a7c2230d0a0a0a083c0fd0096257c08380f7069e295c37e806523ba3d6c45889b9100a3524a70410781fa257c083834f94ae276c8ee88bb1052009c4fe88d9140e019c032806300b2164450f8eb501f6040c8f985e70bca433420482d924461e94916924100d6360c6d68d8e820f012c07e895f14ae47cc01389fd14ae02f405c860f26161bf42c88a1f069e0d6408391dc86b3151c39288b110b64ee21a7c6fd00c61a1439088b1102e216c1a785470aca1df447c85c903e20f440a781a9070605440b38993249226e21a7c6fd0d0a1c84083c8b1102e1aac0a881071326492475a877d11cd041e05c806500c6008c1c18d49029e07c40b840fd820e03f45294107940e041c1ac8a8f01ee0d3c5268a9886b3281c3d98a7c820f02f405c860f140e041c01383590cae2a3a1acc027017602e40338a9914fa238c4bc8f170e0e164451d937f06b20e540da89f308ca279c1a6910b297e100ca6182d7223a178c70a446580ca1ddc6ed8f1d069a00ec03580fb0dd50d662a4870700ce01940318587237636547c88fc110ce144432d885b227e464a083ca0700c6053c0ea80fd14fa041a1a7ca81147504ae1948376820f2a4454c40fd940e1ecc547404b81fa041c1ac8a8f12f215dc2c78465151e1bec503834f0e2e2a2438c8f17134e0c542c88a3b0a92120424188e300b2177c0ec886d101e219c37885870256012a378ca8f0e32269c37d835480970c54127824d0cb2484437888a10096271246dc6f50de6059c9cd83cb26dd21b6402885b11ae3dba2efd1d10c3111960838359151e3c5c2c8810706b22a3c78b8577140e1bec0338a3b0a921614433886910b6220c232458f8aee041c1ac8a8f0df62a642ef858f147615242c2886d11ab232c39e45df820e0d645478f170b2215dc1ac8a8f020e03f405e80b90c1e177c3bb806500c62a645038a3b26fe293485481d501ee0d8c0a74777817602e403284032151177e05e85770172183c1ac8a8f020e2a6407e834f12f2238c50386fb0176018c2c78a3b0bbe269c20194bf221638547d8937f29860b5c2f1c503117d177e2a488e30df601641a6871b1512120432d86590e7246ec46388cb10b6228c44291e301c20c6430c81030eed163e0838359151e2a022bbc10706b22a3c5294359820e281c1ac88d514a50d6646d8107140e29f438c897901fa1c5c54485d914d2177c2f185d70df61bcc2c789510afe15dc24089a7062a3c5c24c88e3140e019403180590b2205340a58a3b130e0d6476d8d83101e03ec08188a30c7a537a4c3cf170932269c471806300b2093412789871afe3b5c07d810329bd261e47180bb0172018c02c95112736221c1fd878b24fe362a4a8c107134e25e407e8f1711c61bec379806700c6164451d89510a92261c2c48d8f10ce2014a488f6e92a33c5c2c88a3b140e02ec05c806700ca05340a5895127360fec8534987820e3c5c2c889a7049e03f408389790de628ec4718a07017602e4033814d029625449cd85c913920fec2dd905f1c1e054445f923c92a3019ca88890d02023c022c7cf17140e176453485d7017602e403389510b1e0fec9cd951122d6414a4a8c06500c615fc7c486530d3e3eaa46dca0711ab1c443d9c0270caf166ca6c434f940e27cc547871113ee17844ed410781fa0d3c4a88107140e1bec4ed85e113ee1c644c389d11e86088c39288b110b63e8c525434f820e281c37d834f0e4a22c4402885b0f66235446d85d913263dbc32b8223143e265e756847a91b71ecc0838a07069e009c985871711aa1bec39288bb105222bc40688b1100a290c4cb8a611402236c2f185df1ede088c4e186151c45270e0138a0100ca371420748d58e324c2a3d9c5c70df6281c1a787251162205c08385d70de616ec0a888d503b6270c50381070bc2177c1a786fb01fa1bcc2eb85bb02a223540db81db1baa1c9445888051ede18543e688170f6622ec41488af101a009c712891311e61c5c4828e2384460c54033806520e2102477f949105ea15fc14084c91c45389650385df0df61c9445888051ede0c541a686f30bae1f3440b87b3117620a4457880d017602e4033939b07f641c42048eff05ae) (q (ReplayFast.packedGroup 6 0x19bc72c8e57095a1b5434754d984120b6c1295209a41201aaa63c0d11ca653646a180d11ca6033471f94c71c8602c405794e11c9e536c1338e4b06ce0db486854e1819a38fc6a181b500ee016c0688e53094622942bf93451caa1e2c44382dd1c96537697c8e58a9b700cc0588496a9b314042818e511402393aa63c07705b64cbc45f834d0a0a141c7248e4b1caa396495ac4171b0d0bf616a82a505fa4ad414554bf8afe5162a4ac1b71c7e52546a1504783a21d4c35090470c2152f61b686f884d739241358e40a96f192c366530b8a0614142838e4f1caa4c2c72c52a185ae0b6c72392a11c8952a628e87530c42183a9ead28527a90d9672483651c75526e1b58e42a92b511c01e806b0f1620cc94a8e590a52148c72a8e510dd615fca31c1431c75516609e8e3a9f2b45dc7ca54498dc214eaa23c4a31a850bfe15282fea88b4344727542d86be3922a12d1791c9d0ade05882eb056e0c42a10c07729b5506e72293c5a78638f2936c057036206dc0da81b31caa392c71d8e3d0a361884031807d01d6183c30493c90ea216d41b4917b24d94ee612b920d242600046b953a59a864dc616f84a31ac5225e1528896a6df138c72653538dae194416b933d0016094c3f8881f0d714cf616b805f288d4cee328932d23614cc6729864b05ae4cb4a1882f500da140c28385051c9e396472a80672616034c8bb8e4aa65b0004005933ca61b01e4280806ca617392c29292e78ea6366a954d27f1a8536e697c8e4a938b1cdc3074895a61a094a447c6d905b236e417f864f0a06223c44a89c4911f1b6432784a1111e1a3a6dcc2d91b721fea94ace4705b2128c6b18e43252a4a5e1358e48a52b391c94a8e5709460b64720803d00d61e2c6dcc8451b714a5616c84a31ac6390c940c2731c9149e60a28e48a4db4a1401a5267a8621b5436b8e531c8e0b9445352618cb610e4288848aa4870eac1eb91a2a473199437c5211897615c2820c3d7011a06ba776c61520812b065608eeca41f11e4143518d879246328fbc5c926a547ce2ea84f6a3774b444d551b9809a049a8d9c055024d46c616f806c8f8f06e48c287c70fb604c4998815aa33b0044242518da31a07241dd518f8c1a429c062513981e205c2859c707216544c62cc8246a25b045c816511d847e38421e1c08100fe01f41df83c30e661bdc2df50ed85f62052874d15123664522858c5d108da50b2854c5cf2575429e05b80b3010201f49d2509380f601fc39882cea0f30f149f24fcfa37216aa77cc31721d93ba6a228ee89d073a0c7e781811df141cea178467285941c619493e4a0b301fc03e83292319412e0c08e849cfb02d40548310961b39f458650478c1e170c2df4faf80fe01f41f88faea07b1d7c71c500b8f9221342694fd582fe077a7e6c07f00fa3ec27e0c3cf26e13ece03f807d07920efa7d8c3c5077d3eae31086369f474de499d84f89f4308dc9704a4b8062156c9ad8a4b0b710a561e48f91052a418a7c8c03502de40ea7bcc4d50bf216e27b8c23303093d2611d818481f30c6c07c83389e8b1a6c8bc4f1d85e61a9278cc52325c53c0626b86a29dff16dc8b84255840e095277dc70324723dba778c2992779239e4738b129dd71c0c9c54edf9622040467a41c5838a06fc7a94edb87c243a478d8d69078a1d8ca31902a9daf1b043524ead87c210b21d3d35b074e16e273bc6c112d139d629494589c731c547bc4d5f89ba357a712c5290a421a8a711c1cb2789385e38b86c10cf53856257848108f5383e019802b004a00741e5906285fb0bf493d4ddb8bba53d26eac7010bb246726e8c5490e0e49542f091309b8b170c2e781729b5b10ec267949508b1363e8c9854923612b5e14c83bf077603c46cb86a89583363c5608ad69b2b0df49964d8f83062b5a6c5c18302fa39d26c1d0ef0ca6425a6b1c5111ac535fe28c8494902b20548a44d498ec651543ac4b0d961a393a570cae11c852c3e33f86cc961b3c040bf8ef095c33bac0bf8efa95af3a240be8e78958306047ea4ab381be04c2554c0df02b52a661e881aa951350841504a8183920edc9a34a7da842468a17ed28105f912de25b863094eb10f4284848694df2da43568cd894c31c0c3808c0a9497072c0b84a4780ee01d473b40a785b2029a521c1b524ce04ba51fc17f0086021a511c6910c85280628f8449092d279e00689cd8026480a4e2c6ad0d711afe28986be8d6b170c2fd85ba8bcb1ad42f287389387047c1a547858f0a464a4dcc2231e8526ae2808536933f08fc321497fa62200d4086834492a30f1c1a44879a84a1cf22f9c5f302b61f0c43c484f909e1972489c54509ae13ea470c8e10e41239e56b88e71162201448983970d3a5324a2b8ac10dea463c3218f651565244e4898b0f15ae2b2c4a886ad15520c240cf495184762542489cad712fe2c4447388b1100a0ffc489899f161d244e111823f1225267e3588e111619261e27085b892ff2c4458786870d1a2c347628ae091cf2c3c47389518d5a2aa2489d2531565239e18483cf04760b2446c8b1124be238e342864291b344441cb869d2992451c13f489d870641e2436c05726d90796398872f02320792418d4fd23b91ece2d18fe28f5b0b5c3b74517837e01f406785168f13070c907477d80b622723bbc03b01b205f40ad940f00d51bc603f82e90189) (ReplayFast.packedGroup 6 0x4bc90f918500ea00043c88e3d00d603c40798499095a231472b55178052008c00880c524f238ec01881bd036a06e472a8e3f1c7a4d540788677092d54261378e42a5434a8472c54fd8a4a147c72a85a31ca153d69138e569b630e746d853e18e9a1be299dc1431c7d27364e6848a8eeb14446a19295094609c43ba864f1cad19de33b86f8a30f09b4720430d805e0b4c18691871cb24f84133933b1c7603b4077940ca67700a416980230022461c72c802f061a4f8413386c3018a1b0499d8e4f01aa53d4a7bc0110c5a395430786250c4209bc06954f585a6461c72c802f061a4f8413386691cae4cec72791850f22526aa50c6110b6616dc326549b9a86129493f53e1aa160c3299dc30d2542461c72c52a1806219d4a785187861a0b64a7b500b9b62394209ac135230e1baa186ce4305b63914725830d076e402c16f8e5900224a8472a92fd8ea6411c2ae8610a543390c16d8e4505be39643508e511c960c341db8e3d073a029406a85a31b621f2442684d0861b390c16b8e47002200a4169900b1a86392c0118da71c7e03147ca8e5305b6391416f8e59014a00c401791a3061a0fec9cb832d0ea6495c3608e5501de53c471d94a11c9d402e0118e431f2a394c16b8e471c960b7c72c82d301aa00442948e552542402c202878908020d341968e3f080e105c30a933506de290c71d500b85be39642918e510a4e393c21e85291caa0b6c7228e4b014a03541ce83b71c7a168c8058db0a5430b7c3638e589f2b0b7c72c80110a3a4a8212ec65105be094c3f88857103e3e52015c4bf25e10096017801128b2192c012825d1c850096012820505be00ac03b8e45042e39046a1924584a6484c3c5927a80570b7c2838205240500960158025037a06d472a8e3f1c9614946d3520b80ba017ca4d8e3aa363141c288850d1ca6393c7288081114d10fe01e81cd84d239020e1c2e7248900466a18011087e394c0e68e4f018212a4a7a4011887e394c008850527c100466a1801100ea38f40e48e4a8023070c71f843f1ca6004472b95091caa49fc3ca885712031b6c45e4011838638fc21f8e53039a393c06080111cb2199c9948e4d1c96074472a93f50c2a4bf2008c9010022390c0d891b09203350c32581cd1c9e06c4060920b267612449bc84431ca2393403c8900a4170044721824f1c96482ca7e533b839a393c0088e430362130425c8e571c9a4cec01f8e590efa543603b807928ce3912480c03f0ef907364808e3b039a392a480c9010afe4f86a848e54920310fc72981c31c7e140c4528d428387070c725443f887e350a262c50f2a1a393a21fc0111c86017c0d8843f1cae392c0e681c903a238ec71e93e11caa01d426289011c9e5434724827b0c62391c72682d72a2b00fc90c550d8a26142c72c95151ca1240672581c91c7a01d40e88e55039a38ec9f0843f1cae004472181b10a1e15fc31690d9230a391c3c8927b2a19131624c84c5097e3934727803f120218b2a8ac4490ae1543613b8e40887f543472784a51c9610fc905d20b24fd543625e950d1ca2542472a80c12a2a489ca7a55158022390c02f81b1018202b43c587910f6a1f04a0987db05b60b5c72581c3039a0724a7e8e3f1c7638f42a293e10b46184c0ae881503c1543625e950ca6770b7c99d550d8892030424754678d4239426c6ca011ca104c625e93788023392ca8a87b52a1a06c40e681c9087e38ec9f08e4f28ce04c472c80111b1910fe0d881cd0392074471d93e1087e3952a8ac78b1a86545472b94f984da53e2a8ac0c1244e49fc72684a52a274d64727550da52e39046a1803d069a4a9c3c587b51c9653f60e681c929fa38eaa85d42d1c9554260e88e4aaa0f1444283850d1c9e394c7289505897a45e2a80c57f091153fe264928ea8cf519c72554f784de391aa33c1d11caa144c0e48e3d00ea06c40608d4328ce53daa7ed2151c7953e693d8e4084df09bc72454f7a6c253dc7275467818202b405c82dd05b239147258e4728ce0734137814ea9ef01d4927803f29eb4d6472654c7a40635ce44380051ae522460339431018a4f8c16982ef05ca39147218e47041e224412987f1103e4c027cac2df09fe149428c851f0d7a39547298e51095a4c342f3853a8023086c72282151c8200ac01294c70cea00447ca8e4ea98f086c72282151c8200cc015802529e2393c2bf8e550a5245dc3a981d1298e366ca5480d2a9e3149c24b54e585ba396416a8e470022531a23cc4a5014a0b4c0329431087a5394325914704ce11e4722802f1c820b5401e8e4700d61e2c419848529ce38ec2bf94c722ee3952a73c1cd027953969ab803d04d524de2528653126d538609781b5029a38faa6dc5010876133aa6cc2711c8d4b2e13d8e48a5231264255849108863932448d4310ca6194472792cb1cb11a3e17793a51c850d6e36c92908023350c33a8e4f0cd2395c01e84a500d61e2c3f98011279a391a008c0d11ca6004428185071c9e19d472c4011819a38fc0688e53016202b43da8833007a192c03b868f1c9e128c1ad889b00d600443c887db1122028416e8e4b1cb219cc9918e3b0afe04bc72a834d0ea6361c30784070c260782991c36b027a03b4991489180b622fc4438e3b036638f4725836b27911a3e0688e53007a19bc72b84ad00d6192c3c5879324262244a6c8e430cea)))) (q (q (ReplayFast.packedGroup 6 0x1e40928e510a4216dc0628ed52331134e0038e43080a39540368e3d0056393c00880c309a601dc03c8e451ca20bb42db8e590c22196c76a812489a7001c72192791c76017418687a50fd6134c72c82ed24023912269c02b1c9e0c3432d8256800f001c1778e4a800f350c0158e4f24f238ec26984051caa01b471e830d01aa00bc2728007036a38fc72586250d5639643ba824702de1e2494a4775880a39540368e3d01e603c43a886f88d5714a497345f78a423bfa272c02b1c9e128c2028e5500da38f400880790002394403585210b6e1e5430488570c2614d2003c05d243e1eac927834d107a001c133864b1135134e2028e5500da38f40158e4f24f238ec02e830d004600a40088e532562146c71f81b50c4218242cf85b71ca201e421e87a3108e134a20cd36f1ca110160368e3d0bae392c272834d005e106472182ef04ce03cc078940d0bea391403b84048beb4f0c928876328d9139620c8e431c960bbc93c8e3b037a00ac727857f00da38f407980f1061a035401786ab0f7e20f491f800d0916192ca5e8266892f196c07a4419a4f238ec0de802b1c9e15fc18680f50cb63964a868405a4f238ec18681bd0056393c2bf80d5244503d69b189e7091501b60158e4f24f238ec02e830d00ea06e40368e430bea106432580f51caa15fc28787ab107a273207ace4b005217d472387750046004427280c5092e39640368e4324f205440158e4f1c7600c400d875301ea14242818e5127e2350c71f889f069a231207ac4971cb2392c3a980290eea008c00884e5018a49e471d81b900ea017418680d50f461f0c07a834d080a0e740ae859f233117d624b8e5924f238ec0dc80750056393c18680d5004600a400882e709ca03140688e530a0639249b0921f1caa0d342bed2b51c95139624b8e5924f238ec0dc80750056393c02e830d09fe148c294851d0f56394472a8e53107a139220cc4971cb249e471d81b900ea00ac727805d061a35cc3d5883d0832148c294851d1ca2395472984e5887a15fca238484883349e471d81b9061a01d402e8d730f5621f43d1922f0ffe3924725834d0eea125c72c81510062006c011802900223c1472a900b1c8a15f40368e43041e00ac72792791c7615fc24b8e5903720c3400887370e9217dc2fa85a31ca20a3c1ce83fb0832104471f87350c2a1394729500b8056393c93c8e3b0022054424b8e590eea1ffc1a68e4b1c923c1472a857f03720c3403a805d1ae61eac43e87a30f86035480587370bee168ca33500b80221014350839d20153c1601480230062006c3a98d87080a104481792fd078135ce3ff8e4b069a1dd424b8e5902a200ac72780310036008c01480110a1e142472a8e510ea62316350857d880a40bc2be47ff9c8e1dd40368e430056393c93c8e3b004600a400887ff09fe140c06293f11a86227c71f47ff9c96125c72c92791c7606e403a802b1c9e0c3406a923f0afe1e9e97c8e548eeb125c72c867985e6392a24bc02b1c9e14440368e4324f238ec0dc807500ba0c343d49205010a35cc6a1406d80da125c93c8e3b037201d40158e4f061a19e472c8e4904e6395c6a1864f250d1ae628d86210c1119e603a92791c7606e4186805d00da125c3d3918501aa00bc1788267069a04ba24bc02b1c9e00bc2888e5905e2542c13342b78ea64662036c15124f200ac15b928100d90ade15b8e531c960bbc93c8e3b037201d40158e4f00ba0c3406a802300520044334851d1cae0314a4d878b0f6a221c28794f70ea6395215bc26304de391c725864b24f238ec0dc80750056393c02e830d0a061dd43d487ab1cb2200441e86691cae12843709501060239542038d8681eb49e471d807503720354186921e80db03d433c402b9c9649e471d805d2542125c0158e4300da38f40dc830d00ea1ea443d866f1cae19d472c864b0022499c35c406d81e203cc33b402b9a86125c32588c5069a49e471d80310056392c72481bd036a06e472a8e3f1c7a149420c93c31c8a20dc909878b267100ae01888c51c960c3424b864b2542350c1a68e490056391c20b94211c8a4f0c71e8075240601b410384991c820adc247402b9a864a8424b864b061a00c40158527091e1264996806c80570c3495084970c96508472288c51c960d3472c93531cae00ac99e87ff00ea101c9e2402b9cb200c436c802b1ca51ffe99e830100163c143ff52a19a864a8427f8031267349fc24c848ea54313fc462834d0f16484c99c8e530a0e14149858e591caa4a8472194f51c96392495a80d2a67300c427f9338a9eb125c3258023002220dc72593e31c89125e01894f5092d537636c94dcaa2f0edc72254f58a32394c93c8e3b00ba13fc2928e55037a0c3428f8e5100f2221c3c58031092612e472693f51a85231646285251caa49e471d84ff037a0354186851f1ca201e490f48c58062123c46291850f22350c25c84c129ea3932950c50725412716035800504a1231624c92791c7600c40088e4b2a3a028c0de81b50372395471f8e3d01e203cca8b8e43092e23143388e5327e2396425f88911cad23164628e47061a00c400884970c9619c412b8e590fe21b6442b881f0a761af430989c4aa2f0bbca8b551da4f238ec06a812e918b2314a8dc2e51c95231693c8e3b061a035401880230052004406288a7019a394c6a18e3f036a) (q (ReplayFast.packedGroup 6 0xb9432583651cb203d43fc850f09a50d966a18013026a390c71d806f1ca60b5c6b18511092e12642bf8fab1ca90b9600981351c860b5c6a1805b05ca396432d8511024a531a172c06f1ca6004c09a8e4305ae350c07a8653118239443508e45106e484c3c5922726dd01be23a8013026a390c16b8d4300224dc424284a30a0639643b7864b05ca391403f82ed018a018c71d83650a9a01ba1b2c3651c950b9609a8e431a86004c16b850309461dbc32593711cb211d42428e4b05e60b941b28e3b264a01f471e81b326750d960de87a685d316bc0b942e5826a390c03b85031a86128c00982d700df016c0374135826a0ba472282f11cb2004c9408e570dae4a5c3fe8e40826b019400881351ca64894728836505ca393a1b2c1351ca60194008851906c90b9609a8e5300ca00441728e550a360d96a1880c485cb04d472980131a860b942528e5701ea39643ba82d91a86016c9af878b29f10b9609a8e5300ca004c1b28e5701ea396416c8d431c960b9495243658026350c0089431018a147472c864f05b21dd4460413580ca004c17a8d4300224a0472b9431095a0314246866f1c9e223c72c868f0a52148c1338e551ca20d3433683650afe04d43758003107a1e5420c448d9a86395c009800700221eb472786750a4a147c72c8e551ca2098c09e848d09c91eb63258d43095a004c4478e590a461eb2246c1bd1c75122601f84a92375004e0098e468833128c035401380261062132c4a908760976035821384261e2a009d509002650c400886510ca63964727802585ce4382009cd43004a018c03280671c76390c72784a504ba392c72482751c82081c01e806b0f1620cc909801304a6396405292b52a02395212ec0251a86019c72784a500ca390c1a6825d1c8209d4724425d84aa00f490440258fe23964a188011004a390c12e951b018900963ff87f11cb250c4008929f004a393c13484891c81009627f82e32862001c00888a7091a394c43e803722fa0994012487d9a860b8ca188011114e394c25686d527ce01aa3ffc7ff2a1112266a184a5007a13fc003801126ae01ac728878b0a4220cc72a84892a020d94a5f47ff8fe239646a1801105be09743d08e45106e484c3c587ff1c9e14443fc47ff9a864a446a1806b007e4b64726425d85be50c46a18011018613fc3fc8e4f114e149428f8e531caa394436a84ad261a09740dd820f1c7a392c72283b72806081c72047f9894a1dba3f8d4311a86004403682e71ca6031425685270a46393c3d6ce51252620f43ca92a88f530b643d247898a06126c96644859c9e390c16b806109fe001c00893a51cb2148c2948e511caa01e421e94470eea1ea444387a5240a1e2c9168485297e0d343ff4775836e06f4a318e3e8d1f0bd472c85231ca214a472a807900c213fc10a821b1c82391416a94950f521fe49e6466f9c8e1b843378215043639043fe8e448cdf147c72885251caa149c72c82670cda350c272c4ad09c919b60de836489cb016c03c82d909fe0d6a262cd4f098a4f1c7268a01098200fc7288e5704de391c37091ba898b12642568e570cde4f1a042c3870855004e9098833010a004c9e544418a564cc20a2ce570cce396207ace570832391c72482731c8609e46a18e41007a0b5c2628e3f0a3a03d42728e4f088201ac3c587f3028a4f3471d8e45117e153635080791ca1139633393290c8d110616b84e508fe051471d88bf24f6002422044e5840e0b5c92240f581ea134e0158e54898b033c28e94fe897f110c9084419a596395a202ce3f05df053472442e58fe60bbc1728e4485df1434a6c821b00fe01e400382f505de09b48a3836b241638ec44381b91c7a50449e0924305a10bbe1778065106601e4008864b0cde19b47278061087a221c24393231c7622b40da8e551c7e511c9588e5285cb0b94a6c430da2ba38f2172d3cd230d070e25293ca82cb06dca0940f58a1e393c25f84c480db03440e1402b9c961884008875309fe183a003c02b1c9e01b471e80f101e6001c288850f0a12140c72c8e551ca2394c37c874d0c421532003d2791c760c3406a8023005200442028e5502ca0b9407a8e592a1a14a4062800727e21062003c0f51cb254340b292791c760c3406a80070833359c71f40078056393c0038e43288e00a401180f51cb2101472a8e751c8e350c3d6864b1b7103d60158e4f000e390c32d84051caa0b940b292791c760c34011802901ea06d471f92b11a864dc472942e582ca001c721802b1c9e19e472c865b1c960bac722868f106e394c3f8883d2832498420c41658056393c93c8e3b000e390c2028e5500da38f406a802300520b940da812d1c7e392c31286ab1a8617dc72c8e510cb610f40b292b11ca6226c41c918529c239220b2c625015e030c6cd917107d205946e342e5800e390c0158e4f1c96134c17282eb05e6391c7228e5900ee083c83644d389a654342728e5889a749e471d84d3069a392c0158e4f00ba0c343d292410eea001c721806d1c7a49e471d805d061a00bca1092031c8a081c1db93c127863904a0182a3080e47fc723477588fe4aa2269ce4b080a395426987751cb254342948753296e1e223ffc9c51a851e261868007241a390a3bac4d3000e390c0158e4f061a196c90684e58056393c0038e430cb61abc2028e5500da38f401180290022) (ReplayFast.packedGroup 6 0x47b42b541a7a2921abc14486a482bb088c0c24145a436053a09ac1d10c1d04c614c86a8825f137435440f58132032c8cf40a781960262037c3cb268500de11d8e1080230bcca05400f87a210c2004c72f27b1001e028936c800b1b3429186a88003392c0048e4304de001c1a680091c86350c1778001001e391c06982d905aa001472c8e451c9e03d48a384790d0a19cca518e50800f002472192791c76350c1778001001e001c00880371c8e034c16c82d5000a39647228e4b1c9e03d410d84a524fe00ac3c592b71c7900de0048e43000249e471d800f006e3914a7281cc806f392c0048e4324f238ec6a182ef001e001c008821b005638f421f922a80570edca0893c122ba172482040099c92000472582df1cb2003c0558f951ca60b5c7238d4305de38fc0048e4124f61e5442b827b1cae12b401592b512023952015c00105ae391c13d8e571a86003c0048e4124f61e2c9098e4b014a02c41a6836306ba095449b864b2889002600082d704ea391a002c0011c960b5472282d91cb20b5c721942d22bd00060078001000a4c2c9f84005800200ac00780d3000a394400495051c9d0016286850b000900ae0158001001e02bc00880d12362394c72c85051caa15f4724402b8002028c93c8e3b1a860d34a8587ef1c85002628185110a1e394c002c4d31cb1000e1918950800349e471d8003061a000c93c8e3b037a395472580051c860004037800906ce00ac727800f27e2350c94a86ab1cb100ae00793f124f238ec0de8e55037238f46a184c526aa19da004c00f000604d43c587f324f238ec0dc8e3d1c960014721800100de391c0578d43000e00440158e45001209aa015d41103ea4f0a004c20905f9000e72580051c86000493c8e3b1a86016c90c8037000600fc01e921f1c9a39041a6802a800349e471d800f015e350c003801100ee01e403a809b000200247228e511c7a4a9c10d83b728221e2c9e0915d0f6a16c40979041082a4bd2002c0a71c8e04c420381a71a864a9c09a8001000904c60538e471c9649e471d800f015e350c0088131000a06e40de81b51c7a395471f93f1026a1e2c3ca921310ae051472793711cb2361c3a9834d08024804a8b4145801e49e471d81b51c7e4fc40de8e551c96057429b86e10db20514a6e415d801e49e471d81b51c7e4fc40de8e551a8612a46a78e4c826b003c93c8e3b036a38fc9f881bd1caa350c9fa927f1c9a511c6a78e4e800b029c72392791c76003c0588d4300b6221c3d2921921b21e2c3f5800524fe094c24c847f0c9612547274131a4f238ec6a1807700ea026c7228e3d1d1e1fba053ce4b24f238ec0078d43019a38fc0da87ef1c920d3420b806f00ee01d4a0d406fa4f238ec00780cd1c7e06d40688e530162350c02d888724321e2c01f927f1c9a128ca89402b842a003c05780ab0152350c00382670c9600d49b684431ca209b472788c11cad004e31285f6801f01bc727800f002614943ba8e54802701bc7278013026a390c007815d1c76392c0158011037238f403e8067037a39548bb8e591122395c0988e530db24f8c72282d7014e1e4c40082ff1c9209e4720415d8262394c015806f1c9e004c09a8e4305ae350c0038011027a0d34053878b2426094412b80050c96280496c8e5104ca3932053c1311ca601bc7278d4327ea49fc72684990886123a007c1311ca600ac0378e4f002604d472182d71a86003c726803f09521df499680790c963632007c0a71c8a01fc015806f1c9e019c00981351c860b5c6a1805b0022110c00787a500f2394428f80c505da39640ae864b265a12648bc415d80de393c03c8e510a3e04d47219329024a194472b400f80de393c147848f0fd6350c02d8013005604d472182d700de393c28f8e5100f21e8c3e185251caa504c3fd81311ca6149c72c86d90602101c06180a71c8a004472582e50e6e100c9cb834d073a0edc1288e3d001e53f40ae42e5802604d472182d71a86016c015806f1c9e147c72880790f56207c0988e530a4e396436c86ba814f04c4729802b00de393c00981351c860b5c6a1805b002201dca1087a50c9649049fa8e4d08860a3ca4984911cb2030c053840725ae392a147cd430262394c92093f51c9a01bc25c8e4e826304c40378e4f00ce146400894310cf20312098c06f1c9e350c147864b0c0e393401f94eb05ca01bc7278519051e192c24884370262394401584ce861b06d471f428f826239440378e4f0a32004403383651c964f8c72281351c86083c015801305ae001c41b87e9245e211c147839d09a2167c0aa830c86cb04c4728807906ca004c09a8e4305ae04c472880791a86016c015806f1c9e192c30395151c990d960158013026a390c16b8d4300b6531a172c06f097a393a098c06f1c9e04c409a8dcb00de5092015c06f1c9e019c00895071cb200ac72a85050a16394c7288679244900aea838e5900de393c6a78e4d05ca00ac72942e59a86028c0378e4f002604d47218501095239442208a0080df01bc051927905c901be003801100de0d34a2c8485036a1012037c1351c8601bc72983651a86004c16b84850ede127c7268499265e39049368e3f028638ec0de86291ca9121609a8e4300de394c1b2801305ae350c003801105ca04f41a693b886cb196c32980f51cb10b960378e53002604d472182d71a86))) (q (ReplayFast.packedGroup 6 0x772490ca0713e6276c38087231162216c4ea9193210a1144295919e8d371a6c1cd89f28d37274449089eb0d3624844f590e5295a27da870c597140d24864ed86ff0d0e1c8c458885b1242438450349218bae17644f093ab09ba155435489d5232611446d786ad12420afc32350e593de43844ed8a070e0e178454789f321c7092c3689084a1c3165c4e850db8dee3ed486cc29f078142de02a90b6a16b0a649be83bf0652074439a906da4524e0a787c6f907722a22337c3c507c240dc33749938e021c0c4c94ee982a63c3a739c6a30d520bb45444215842a190a589ce731dd12bee5828afb0bd62c4a741cf67196537b603e8dec9ce73a0c0c1817d1ce541065158101067539fe03980791cfd3bfe30a8efea04f054c88c46bd8a0e0b6436c86bc91c31c04470500ba29e15d27f0c54f191d3e867d086089faf1d843654fd58df23ed62ae855b00693e8630887610ead3e5628386d90a753e2e5ca86e68adf15bc8ba4f87909646cc3234f7d8d3a38e27bac1310a464e0a7b1c1fd01a53d7e210940f27b53d3e875857f21c93d367a681b9036a3f5a7a6cf6303663dd27a0c06b117e00ec0004f2187920a641664d5780fe355a782c07524e13bfe280816525893bf60e483b52271303e6078c3b08fe30a276ac0ad01821512756c5dd0bb2330a747d4430e4139d68a891591e0d396608581a49cab137c72a435b8a0e0d6a72bc3fd205e42d272ac5c30bf216f2729c7571cea1d623d8c7b102092b5e89c8ad70172171c4cf93109ca301dc16a87a49c9f03442a249119e9e3cc227cc4f9021213da147c3d716020a3c3858037162d0a3e488828e9c2b464c24084ae851f3d24147859c922300dc1eb8f4915ea24445848b19051e2b9c1e78ad916022c5c768847f0d121ccc398847b1b1e385443185d70a561b7c4148f7d0c7124461eb890d122237d41eb87330792267c72184dd025e45cc14b8293006a458c2ae816b0c990a3e1e983d7156e119c1e48acd16021ccc398864704464ba49c880f524a60a3c2668b091006436c5884e4d852e5052725c7190bf62372341c4c50d053926a1a943c9c8f072c0ba4e4590322174a1e4e4385820b1c32384eb0d5139060a993731c7616aa71fc6e9297138f6376865c9c771334719c2890d5137a63428ddc932f1c9c4cb88b09b97510c393499790b6265a6e3c22311c53716299868d1c6536e69db8646851b0b6c107828c9b3b01ec1654d9b8816498c92f4d958062007c0934b958d8a1a8a55ccb95157204045fc4239845a08e401a4d8da3da50f244fcfeb1fa63f847af889f1b3914be26e852e9b0f1a746ee4d738c8e12ec3214d679bd21f3a6a9d14704ce0bc43524d43844648f2662c17d08150ceea1a833a9863186c8e48a2a984f03b4a734ad781e205da559c54f0bd61612525c59122f23f9435148e18e061bf4618411d8d1a2382087c10f023a00d2523c6ad1701279e0d98fd48eef06cc3bb49cd83a252a24e2c7071f15267e26c8a4a92a30f2456b4937836a0772480c5d1226523162e18f7891830e447d048bf807201aa210c17d08411bc603286f08fdb1cdc3f64019805a006243fc5cd10fd105e0c68416915b01cc5234179838e05e2453c69d133d229629093d691370f2c9ff4891865a4cd2447c5072241222e3808f868043156c9d840198032008243fc769286521f665c8ccb0bc23312318d1790c6213e2293c6a30d52149c6a94837a41e0a12135c5b704d5207e02991da883f06e455942e983d610aa0cbc1cb01ca065c17444138826107c39a4801a9c6440a29fc5cd0a7e119c27b47ff8c2e169429584cd23e51ff62a48efc8b03076c2c047fb8bc2530a3fcc1990a5d1f5640883548f131b447da465f8dee1bcc81385b51b0109360da843900921f643ea922d0f721dcc44387891152093431e86b30cbd10b61c0842c8feb171c8c5442d8ec610b23f9c3b91e8240ba246c3d109191fc634f94828fdf173495d47eb8a9650f42d387e981ee445a3d6d17909ed1eae1318de08f4f07cca344793a49205f49fb4775aa3211ea3b7c3cf06123d323a1c6c10d451b9e35486a305da1b3235dc0770fe91aae14f82208d1f0c5c19d46798d3a532233bc7290e6910b621687588cdf0f8421690268cdb1d8c1e28eac8bef510c8ee45b18ea616c42fb83d10a5204d43b487348bef0bcc0e887530b6217dc20081670a521842331c5031149181e0da81de8bef06ac54c94f28b6317242e788de874f155426e83a70ae903d609786471b5e013c15f80f48afb1c2c8d7888b1e4110b63b1842f085a39d43ab454d918e139640b887123e1134e0b88177039616e2262d341091d125e373872489231da4a37448d8706509a245c38f27011216287857f091511e696787588883142c9f6443f835601340d4442780b6109a20bc0e5037e05ca202c61910fe16921bfc6a909d60b3a1b9c5fd23ed0d9e01982a105da14b21b2c3b70fb90d8e1c892e086bb0a641e482ce8693371495d430d9ede4714783430187a64c441a442ff879a4eca17ec32106fe046c1a342ef8e061c041778c270dfe405468242ef85de1bf43808d0a846f0f4c11b8d9485df1c0437f86c11a090b960408521280d0a3e29f916c84eb176468e426f9a424434697426b8396438a132c47f0cc509563b483d10e85094e3b394c906e609c421641cd8202) (q (ReplayFast.packedGroup 6 0x195c2ef80f700b207fc2c6858f0bf640ac4c98dd323ca201442d943d015502f6011865700b2019407e80271bbe163c4c589b9050502ae4b192591379019e3b184828047005c2e2805900ce132c2cb859101fa11442c789930e4a22c445c880510b622141ca805900c6008c0f8814f205603dc2b5895b24b226d2011c0590ec6012c50384830419005e2e2805900c614ac01180170556165c07e8a0700961d8c2c789930cae4214140814e804701641e892c10f7a171405e8e4e802f008c00b8149024e164405542ab855602ae32b80bd0156018c0a78ef30a8919f62e691d48b8b171402c839500ca1a7c14245c58b8a163402c83951e2e1a6c02c8065004e09f43f582230cf91fae6c280588d373c5c2e2805900ca009c13e8223023e19f607e8955294a3d0c4c545c58b8a195e1ca80588b8b167478b805900ca161c01389fb11e609f42e282231eba25522efc05900c607fc0a745c580b21da41e684348b0f1da41e8921c8593052481542818bae10743ac424d93261c82106c0630046005ca7642038bba1faa08bc5c512dd04161e5906a81774fcc8a4405981760e1c02c40b987ae0b2202cc0bb004e016405c839b142d02e610180591bbe009c508898b00ce019405c8105141619fc33e87170d5e39d450d41058d0e3dfc77d40b98176009c02c898b0406377c18a80b914221c0c342827b04f247a4a6785950d5a249205cc0590176009c508898b049a0e446ef8185044608ec49282fb269d016605c8059022e02ec1c8822304761644126895b0b0e4d3a05cc10500b2045c05d806507360834342828105ea164447a80b91475083605d839b020a016408b824d0b22165c47a820d03b6281a106ca3b1dd60932082c0bb0736016408285df00b2045c10682030b221c0c4ad8a370cae1c8c34380371461195e12688b11176201441491c1081e03dc0ea93ba841b02ec106806514f1177e02c82110b22161e99b892a84230bd42ca405980ca084417a8a7901760e441118059049a08444b982fb0476245a02cc0591e86045a02cc0bb073608442c382f500b202ec96f894104f216561eb93748b0f084405d839b05ea019496f894104760a02108c0bb0722016405d839b029605341088a9327760dde35689408423045c10880590b2e1524387806722aa22c442d856308a20ddc26586850f0209321bbc0bb140e45544588805029a052c08b870f00ce0194031852b099242149dd820d05023e741118f6f1d8a25cc343896c8423016405d814b029a293c35693bb125d016608b83770b0e016447c80b9849a1c0c78581db21c101662c3824d06ee045c8a888bb1052165c5038f8122d64544458885b140e478c8c9804908a222e444288af235e152438180bd0172233c2ca85df0992195c84285510b0a10e402c919f0c11016603280591bee425410893dd27e9195e03380630bae195c30a8f4f1f35177e4848a0700ce018c265852b0c2e3e743438ec51209165605d85e30419161e05d839105ea045c1bb80650d3e0a041118f4312be1e14228902286ef02ec1cd890d01760e444bc81010d350d3e3b090ba84070e4405d41178176045c2cd85910296269c4c7820311d6268c35693bb1235080e05d8f670722252208bc14d017702ec126834f0406281c1bb8a1f0e02455445c8885022e23d40ed85df23b1045e50f91551162201438080630b0e053c07b811712b603f47ad91c1136a3ce44c74587943e455445d88291f090dde2c88594869f02ec2ca8587020b164451d40bb8b2a165c1268587020a0d3c4bc80bb0172019c0318a0706ee35c408b814f270207541fd8a531f3e43bc205857f23a50dde2c38a07049a0414031916b2a22053c2058a5301ee37ea082c105140e080e2cb8594820b09341a78063020a07540ed814f040603dc7064105820a184c1a7824d06ee35c4a5886fb0bbe3efa1bbd38f12bd0416126810506ed177e126806700ca018c8b58f7320a640cc6da95031e150416082824d069e07540ed820380c6257c47c8117029d041603191550a9222c442d856501ee52ec2a491551162216c2b29193009203dc45c88850c260d3c05c80ab00c6272430d892127ea1e34903814f040605ec990810501ae0364730818f1ec10d3e2ca824d00c60cd446980f70b2e012c0a781d50bbe0d3c1bbc99327190d3e032806306ee0c4c403834f28f1177e12685870b2a234c2cb806301ee281c0a781d50bbe294c2ec8a690816209c442861b0a56208c42d939d232527264c98fbe9243019c0318d890afe3802469c5950b0e3ad434dc33514a6165c07e91e306b2218c4e4880b1e7247044d345958b0e165489b869b023e374c78b913701ee009c70689fc8d37165489b80f70b0e3c5c6ef869b1d6a374a34dc24d0b2a161c78b858d140e44dc013806700c604646eb89fd03b604ac7b9857f20a516560ea824d0b0e3c5c013938f13f9161e2c3869d2981161e34e859b017602e48cb8403004e019c0328f0321ee360c505424d93a21a7c12680bb015601942c3828504760c422c3c24d00ca0a0a126c9ef0d3627442c3824d13e5161e2ca8a8e849b2744870871f0d36184c12683910d0e012ca6289ea849b27cc4ed8a070e021c8c45791af116e2234458887110b6274446980590b22275449085491f7e478c4f08dd50b4e464c2c38585036a1544298817d049a) (ReplayFast.packedGroup 6 0xe9a4d8c1b7264d0f0e1e189b0852b3ecc14a498fa06e263a4e1c69526250e361c689c292ff216c6c246838de61a0a4a6c96f0c7119161fa83f3129911767f08c8c85570e444b982aa828b17541e8839503e20512155c97f005e0aaa193c23f064e0e441a3810d0fe10c9e192832708ba191217fc23d02360bfa7afc5d71b1d10d61e783090869388e8ef85629b1707249144b9b82be0a7406242918b463d7a0b6c16d052216f437b8e22852305b42df4169879200c400d898f12be0a440b480c495c32b846c5904b1fa10d163818b9a82431bfc7cc4027824208f4117802682430f5499f834b024225ca013c3d5004e25cc1a24f9b83fa03127ccc7010e0630aa7c8c1011f192b8e571868715c9304609c8c110d0e304a658ccb10d0e32ca2acc55904693e160a983a49f0331b491049c3847e270a72bd31b1c0a12948814a318dfa1cea239c47b17b90cb6080943a827350c43428a310e3204e4320941d08e625b437c8fbd122d04e6518871f28621a1432186411bba3ef438c8e57065a1be4961838702720dd481291a3029e1a943638b6120d13dce31c873309ea0b3a7b4c0b106213d6ea78932b0ea906be0278053035d3d4e0f781ae9e9f19fc2218fe89e7343345f94a318d0a19042368a309e2f155c785c55908353c0e3568b349de71ab45b94a319de628c434286411bba119c34686870d5a2d92779c6850c8228c47798cf90d16119c6594ef38d0a1904781868b1de61a1432084670d0a19042288831197d3c0e51886850c82114469e88311a293bce2338cda94631a14320871b04c628c49ac867e9db7173c3b491a49cc327ac2dc4e57883621b44de8447065239ca20dc241046200d2208c4110835109621286389ca707b40a743ef82760fbc1b84e0da3ea158a6fbc4610c8137b62ec8d349bcb17848ec4ddf8d0a4c4a6ebc71907f218043ac45f7a3ba22ec41488b1102e17dc9f584089ba7170c39a4da7815a433a483c907118d361622891929b070fdc0624d6387da0fbc0624d5788863f926a4c60f039616fa65dc1d1018925a607281768707508c2948968817b0e0c05e4b6183fa0042100c20107020c3c2154a93a5da494a082c3f10209044e08989fa8db7477445d8829219a1b5c20446cf87b60e047b443798db61b3c1bc433b8a92040419d856485fb08f417e4a0b9416385a547c2231f3110d61ca843495031b743678fde94f310fc00b454da89a17740a9854c94d3152c88d9258822307fc0884a5790fa17742f58cba94a70f5c527c0970baa06aa51dc8291421003e3b481f9001d10d63b48434946f1b0c36280c494631b0ca47851f0d45287ea3885aa94370c0c18580c4860b057c182498ba862262a50bc0f714234eec7d685949417359476b48d387ae234a341c6f70d0527464e8892f018a032c9a84a07839240fa4fec39713a9268e18789a282df17ec0b74017802e436a4fdc017201527de00b8d5693e7005c6f649ef802e3f524f5c0171f6919be00b866e903f005c40f49e1802e394a11cc0170471043e00b810e93b7005c72b4527802e149a4eac0171db51fce00b87f28603005c18042e5802e0b924e8c01728e9272600b9224800f005c00349bd802e4f52436c01710d901b600b806c8023005c0084295802e0a524dac017269926c600b8f90934f005c8c749a3802e4aba4c9c0171a91263e00b9062860b005c182498b802e51524c3c0172359145e00b851692ff005c4bf47f1802e1fc244dc017113507be00b81ee9307005c9b64979802e48da4b9c017262125be00b916292db005c8734963802e40ba4afc0172075117600b845c8f43005c3d0495b802e50224aac01727c5253600b93fa9293005c6d34941802e4d72497c017270924ae00b91a6924b005c8bb4921802e4aca48dc01723f508d600b8234818b005c0624035802e00d248bc017229d24360ed90d29107434c441870126d124262fd93aa920b1ab45b448f982020d6247ad3470b7910b638c842c91e74e9c92448eb8d5a2d82216c01707ce10b2469c097059d23461448de4919f11ec8db85a48fd700bc86f469ba25e44a42d190108caf0f2485a45dfa72a171606483108b1f0e448bf44cb825e0edc32644838a52183a1c7c5c709ba04bc54085bc86ef005c7da898700690d263609382859317ec9e942ab802e470a140c3f30d921d5a126c08d1e4108362e3946e82df0f147a9816f02da0d220b8c6c128d904461ca842a81fb171c26e93ab0b7a459c2ae8170817b0f9c0c840aba3a2186a031c03f29bd01661db8174804f005c0908110802f016400b839700b2005c0318599151e175c05580fd004e164c78d83e10b36377c6e989fd13620d6407b94cf03e2053a055c8a7002d019e16f8d62809710e422b4017849a281c05580170d0a171402c806304f60c2413b8281041a22e444280bd029e0bfc025806701f902f607b820d1162201402c80bd023e03f42c7899306ee0b241554377a46a415a155c98323822532140c017049a158434f859c849b005c34280ab0cae08342e285df01ee165c2c68dd31162216c02c830923c653a4527420d80b2093492f87210b1e1c0452b40bd946e1ab44954017802e02ae2e2805915260c241bb40658486190a00bc059002e0e3c03294cc80471da40ff842e802f016400b80230cae02f43b485df03fe3bcca3485d711a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ae0f581fb083134e626e8e290b8e04c43738529018223d2617c3c905320dfa576c4dd1c5204bc14b803513d64d6c9d580f127c125a60f6863891e750a497948c185b61f8a453caa1167215e4592474589ba38a437390db0d97147427c4693898e16722c7ccf919c611fc6594541899a14be35786a289630a5c1bf4419a8620c821fbc62112de0fdc46e43c7815a40c2146d20124620a321c8c51d0a361d6a1bec26b1b990d8e26b80c4864b01246d6410d821a046c01a43218d921b1c06243018ec60fa436542fd874a38ec9b2423f84422bac2a78aec846f1a4c817422f89ba171c2de87471c5108862a5854915f1047e08f8c2f0e16310208fc70d0e1e345a032c4dd2721000e88e88a70005009e4b79172800b023c27d40038b1e000c46080030722009a001c00300ca0014190837d046e0bfc11f8fd108e2097c086903b04be047c84a827c823f4e5c1104065800601940024043889a13ea001c3910602000c17e839106c6171c4cf822f064a047c38c832105fe08fc83980430c8d0d8e0018719064a043408f8321047e37c43234325800601961908f8280070bfc258806500060e3c2ce40038962000c7e8845106c61ab458c8d1b18f633f462183251a590d8e5a08b4d155a2ddc5bf8b87064b464c0a988f2855711c4323427399ca33ec23f8cb484bf096c12f83cc847b1aa435186c9280105d63a086a2817f0a848d180bf01861b247d0875c80ab05d40e481cb0eb1000e0018d7d07a63f4423084710555000e88e823f00060df42a08321267e45fc17f94311fa201540c2846100861c640868f4504b609f484a926b044305041b8404380aa1be49618f4504b609f4110855f047a04cc068852e800708fc38f800528623f44321846108e225cc02183c722fe000c13986ab006a039496183bd1a721d1484286a2808708fc1b18042845700f420c40439fa211c4a18846112e63e0c0868f45040a0aac3998731072208fc0c28e13000a1c7c19a859d029205041c789691be20c9435184e309d618e43a890811d6e010c11587e10f1a4a9c6fe43258e661cc4364874d0e9e0c9431c4df1a50a37c27d6c52311e93d161b38034921328dc35243d58a521b9a117c719064224042fd900b2882170c47a89ef0d4208bca0a402787aa175489680268f431c5c36086a30f423d14a1b438f8bf624241c78faca077088481d50eb8d5a2e3a5adc6ad16b5439e1ff90e58d5e38a2870c37301891e863528d650cf5100e1dd84030c5f0eec0e483c0800b0e4400242678186099a1a3c6ad19f90cfe31083258c66074c4b7429b9f7a0b8a002c2ff00ca001211ed3950621001611f8fd1047a0f4c1e38005064a0d1a002d11d047a0f4c1e382ff000a1a8c35490db263a359413e4005847a0cfc88e90e507a60f1c399873105fe138c26b84dd21c20014352821b053609f484a87a10c5e466431c40058d42001412c8220a1cb08fc11e83d321ce0d1c1e38325864a4392873c11f114e1672872c6430d2a43866a983cd272a09f285ac9eb0b7541466da90b520a1437e0b385c90ab613842df402786ce009a86dc0af01621b323eac7090e761f54464506399c6415e3568b6c9f3b3e7467f4669853a41aa11ec58f060208f2143c669050d0d0e0a081d285c70a1c1718282847b0d0c11e906286971aa475686a286870d2c08d83430dee1bd482b8e72a1ab34fc69985e11a2d433e2e693e8a1771ef440050b5893e414a7b4c0c31ed1425605f80ad062142162748734a0c7415c35186a905da418a54ccb9520c510a6397842915310f361508e5685ff50c41e682ff055608fc83f436786ce41ae26d86a89c5f168c71750698a321512831d4010d5119a6334827ca06f40dc6e750578102136c155504ba2f250143515047a08e19443299108a08f426c32790a4a07740ec323503fa2f2200281dc9830d5140de84d84a3213d40be8bc90258cce1a8a756c2ed0541395e00286a49a731d3c38e46758cea5012335d0d721aa127c6f5444fa80a113a262c66b0989295e38f859c90fb295c43e8ead19a1343e01d8039000109d672b827490032004812948d1c0909d670491130946441a137c27504dd0e4e07b839284df343c69c85eb04dd09d6886827504dd4096a65849b1bfd385623f8e14a02324bc21f500b8e320b22662c3a1198a49627f4d25317f53f4611f864686030f4c1808d7d048652cc1a1811b1fa112c6858811f09613f868a482a908113f562e192ba9ee306142368f71048a27ea7d9d43d17b90c06121907f048635f46fa83009f070e449d4458f847e163a73ec89b1f6600d234fc6ad164d15665758af108fe2b6a1abc54f1f0504b6096835682d349240be8eea80cb08fc1c8869f02d20a1c0328e7c88bb46f422e44b188da06141c2855909613f462308972993f106c7084b5596aa1ab464f4fbf8466191a7dac28922913ece0b18a0713b53eb637988dc9f3f36444c192ee9f3b1ab45bc4e7f8d5a2cf2171c2e304cd375e5a386ad18c5309e5be8bfd8d5a345259bcbfd0d5a2cda193c6ad154905a634f8326805300a40b44ab38e0e2aca1c6c3cd071901660e480588adf111c2b7499f8b8e267a480c7611bad1fce03a8e7e8aaf0da461343858aae2402129c38504a50ebe1d787f28057072401547c781be1f1a7ccc529208d0d6e16c835a8be706ec2f943a78b8e) (ReplayFast.packedGroup 6 0xc541cd839f22160924111869d04fd1f7e3ef8a638b2632ca408cc1300062efc18a88110ece0254531822328de52142e88ae5067632ca56ec23b13fd29a6389872c93ff30bc323481180062efc18a94af19b6321c9a7840904462094408919504920e6c34e8282873f1c241aa92c92399067e0018bbe812b02545dc40b9a4ea42da04ac0b9197e025464186ad1bb22d7a05cc0b9195a3d247e840b995ba32fc04a8c830d5a2d7c3b78309047623647b38cc0812b32fc8fc8cbd033e330434386ff0e461ab45af88bb105222c440280b9198627fc6f3823b08a2061490e8095195a32e46288a69290203dc1cf419f997e1ab40cf50b39c9a0bca605c75f1ef90e7e5088adc817347e465e922523f242cc05c830d181632fc1078cc11ff60bec0cfcd8716bd02e605c8c5123f242cc1118ffb197e0bd417d819f16bd02e68fc90b3062e489c9fc873b0446231c4668817105233141cf840915ba0a2417a82a501722d7a913d1f9197a48963588cbe9773000c5dc51f9997e00dc3568b5e998b20a4405881d1989335e391925f0dfe335a432c0d710c9463e03080790a121e928a7c0bf1dad38ce1e4876307c20c1485b4d5fa2fe137495591f88e8b171c69c87448d1f0c5c0a9868f1c8a133471983a48c17233492a416d8796172426e8d5f02da182c8c74e358d52437ca00468f8202054c3478e3526c935fe8bc8d7f23ce13da179c3c9225a4e0c14c8df520d6263c4b182f326fa46348a7915324ad488e3b49160a43b379c2308037025e38a426e92031a720a4c77792eea43702bc05683faa433128c8774ddb916222bc43891571bb548463339404a41f140494e43b5876a4f7a8cec82b0c5545ee3da88330afe143c8ce862c8fd71fac8bd4f5ba6823d6a906cd9f200a128c800520b80b601847005173a78e50143aa4eef8a3a1b32324c46d0c91233e3978eee8d77426c28790a0841f04e41ff405f80be083a16dc5cd12de024431c917322da175c2668451119d083e10782db0d752be62ee8af8a39732fc6668dd119b53f762ee91cb28791e263c48fdca393171c79249a193424724a1e520988fe2f02903c9eb26f508b611693ab1bea27aa901cdf515d947fe2908638a3f71d947be51f98c8e137411e4f9796661ab45f8471b9faa336a027c04f1f2d113e4e1810f88da17440c290490482245c4fd844f021d16a626685a884c71c6c34a82631e9e190253bc5e114ed47de22889069d23479c3204a778c2e29dc7484e6b9cd6232a448c7150d223a5c32182630cfe2244221841aa3e31184238896c859b064c16651ed99f6040458b509596ee040455643ed8d8250da126c32926ee39341f69095061609328edc15307411b2e05884d70d961a8a39ec8910069094e19483db078a094a195c7ed0e7908b6195822ca3ab02c426b853d09f1474e26d92aaa3a30f440f881148fbf32fc5df8cdb0fbe2b924e2c5330ff5241e48389c4a38b0ca49bb51c3809e029a450c5490e162282833d1790c6213ea81acdb7206a417c03390669c9b0ca41f89376845b08b472651bda75638a4097864d1b4e072c4fb51bba75613741ea438387ce0e0c48091b7934604428d8c4d71ac53ece1948fb287ef240438c83f69ec7150c048830b1ec546b64f593aa9ca725bc0628a1b01223d8a22fc13b1ca5113e22f852d09b6113a8d3c2bf09f523162e6941f118a03126cec07f1b3911be1e5846f233e44e222dc4db08b647ca8c2d185053a469626b81eea30b0f2c2ea9184a33f117c26d91f2a3330a5c469503fa07e47ca8c7d1730d461aa404789f687ab0f54351518789b600d2241d17f0796120a8bfc5d5079645fc39a5185822a042c8af517f82ce08ba8bec5c925160dda8bbc4d722ea1a8a085c163021606a28bac4d70a3a47ca8b5c9170df10c161828f209b23131c2648d90a2c700f4034515f8a5a1a9414f8034868328dc1b14115822a0d021b1c6a50d460a741b144838baa13747148d5f02da120a8aec5d509ba05842de47e9a4b21fa41d04a7982ce172453c939aa27344e444d4645a1c20442317c223012b0f2414c835d012a0244835807b12c6263c31786450642135c3535159a1ca3c1a8a7c299080544e614f898ea26f3dbc592513390fe264a897c6af2705376e6ed854128b944b626e8130a2530a649bb8f75279e25e2890cc5d0af22b22362c29927061b142014af98bc22be288ec32f0d55446e45888bb100a205c4148cc4a22f1d846c1c9010e320c843aa948b0bfe360a886c2891dc544263568b2aa1ef3654249488b8d62222a870c30f060e50c4062502d8ec2519256bc32315ad10963b4842480c7016c0314f53a05a3d4a1bbd03b06ed437e0618f8a9c8b04047224ad780fa2b5a3fdc7070ff50ebe03e83ae85d30e5417450b7853225446a5434f8d820d3a7bcd43f0b9e3de48704fb18e063092182c29902623ec49c185230609425614c9383231a28dc72b508585b247e281dc07d010216f2818c3cb1f89398629587a69307260c730502f878e27da7eac6ad16d53f465af86ad197d3ece12d86aa93b74b0c7c3408583fe02124afc83118590dce3568b4a802f3b6c2e783cb02ce437c7ea90b712be005c1b989da9f4334bc23d8cfe9f0731c423d8c6288e711cc5e54dbf820250e46df87209e8b040488d85789e5311fc75c4dcd9f662f2a6becf290af1)) (q (ReplayFast.packedGroup 6 0xe0493f878d0f3205ec9f78145038614a44d1807b1d11070e0f8839520b905160bd839503e20e0493f878d0f324fbc0a290531d12149403d89a2828b49fc3c5883303e20e5421e8067038640cc138905a81c7038c0a2437183e20e540a78381050e05ec187927f0f161e34419879906e20f8c1f2807d0326268c49283db0a4a41549f78e8d087a019c0e18e8504e23a4a1f2c371050e07c41f285b10d450f961f1927f0f2a215c3c587c10f6a07c41c082870bae05ec03d89a309fe14941f290771fb63dec83785350372037c20f815b0af610121f2c39503e249fc3c5882b081a414a1f1d27f0f221f6c1ca817b080e077449b81b31ec249fc3c887db02f6101c49b83710f1a1e643c5883303e20e540a78381050e0c3c03e8193134624942928fa527de39c4733843d00ce070c72e82711cdd0dc693f87910fb61e343cc878b10660e540f8814f07020a1c1e8817b061e0c1c2038255032210bc39789a70a4a14a41b88f4d03260f8c49b93ef1cc50f8e1ed906120be40d421e81c304e241921edd3ef1d290dc60bd8407072a07c41b843838daa14da1c0c1f1072a05ec20381b103a20dc693f87910fb60774827428783e20e540bd8407010214844d181b103a20a1c1b882772102458c827437183e20e54040852113460f440e581d1085e10a42758640850f101c0bd839503e2020429089a3036207440e581cf04aa06446c48da1050e07746db42878fae1f0c06f815b0403167c123413b80fa02dc495410fa0f619e401182632862043c2ce4085934609f2011d43103fe10d401183e507c60f9c3b4838104d2021409d88cf0d46080431c85290d521b34a00828684031a8c28e80c521b62a64143413b80460f944d1808503fe1da435185cd07b5021601183e5010a07fc1c088cf0ed20f8c1f3896f0c721484a50408580460f9421240238ed20e041008fc1004607fc0428733060e50c41c183710276268c1ed86a3139247fa1edc06d0a5218e21b8c2691bc21eac12f4269878a0f6c1c0802304d20dc41e2832920f210b436793bd053a0a7c1ed825323a2226c3518eef08de116c2ce426987020f6c134843306e20f141949079085a1b3c9de829d1de21a8c77790db09f109a67b583db0cb23af46f0827104d2190a32cc3c5065241e421686cf0e890fbe84a8b3286e30fbc32c87df0cb21b141c0832920f23dac1ed83708fbf09c432146599ed60e049de829d07b61962362c3db113a3dac0af832920f24ef4350830f06c50fbe9de829f1ed60fbc0b1886d0d8a09dc32046c587de0f6c44e43ef9ed60e049de829d07b60fbc32cc42b03f6135c4f943ef87020ca483c8f6b07b609a41b8c37107de3af426f89a2884b135c4d141f583ea0312091c123122d07663b483910bfe10920cfc1d112a9041608280e100062efc3428cd90272190c1118f43182504160708cd900062efc0828c57062e3a840828c5701c2000c32c8c87177e067c5728cd91b9607640c28cb31d6a1c9c07b8a3b117507665b380e119b2000c5df810518ae19646438e1119a61bfc39188b11176205c41481850fbe4dcc0a881d903aa0ac6158840e83b303840018bbf19b2041462b83170dfe47a407b86c51826067c57285d503520694398808f0b3a076466d8a151b051f7e1568b668d8b041462b80e1000619646438bbf033e2b9466c87031df63bd43918eeb01ee22c445d81d5102e20a49dd80bb16cd04160ec8cdb033e2b940708cd9142a0f2c08287ef0802304c3238483030a11446639087196510061e583f108023f12082c19f15ca0f2c0ec8cdb2152076466d819f15ca03840018bbf19b2088c77d8c13020a331c1e58fc702a2333485f80948cb3076466d819f15ca12363b1916683b3076464382ff177e038466c925f11622014246822324a6315c0cf8ae50baa124466688b1100a494c62b819f15ca038466c8483198e3c246ed448d83b2321c17f8bbf033e2b941e880e119b2497c4588817100a17542468c5703e21fa2246c0e119b20764643925f1162216c0cf8ae5030a191c65984510ad611ec07b8cc703e24452200c2ab053e41fc44d41d9833e076430980e119b2497c45d88291426283c1ff88c31b36102416c8513036e4b920ecc0e1199a336492f88af22ae07620cfc19f01c233647418a15089d0e7e772925886eb3c5c37c427f9bea0f248968299270604c4835898f12c63c649be9129231a1b148a989b483b3038466c8a3123d61abc2ee8e29198d038613f80e10cf2321a070c27f1efa101ca578cdb04fe1664666809524aa232c44288c910d2231c438885b0bc21c1c1ba834d14261cbc398859319664dfc8e58a4d29de0384a6191d903aa076407b8503243e2b941018a0705a606a4663816708010dd613f8599199a1c541cd94af19b61234643839f18ae0ca41ba8129012a3744531448d84fe166466694af05fe1d9c24687de873f09fc2cc8ccd073652bc66d839f100620842058409238e07545728d71177e0c5c19b80950bc2495487a88c7048e205c2e492f70fd20a941eb8b66873f166466694af19b6455c92a809484ff067c04a94af19b6304c13f8c57063a16641cf8ccd19a617843488f7f22150e7ea578cdb0e12164c2cc8cb3199a15242f09255073e21e446486591c3909fe6098811295e336c17a8003177e09fc04a85990bc2333213fd4af19b6) (q (ReplayFast.packedGroup 6 0x40cc05681b7036606d485090971fc63e2435c93c90b6a4c0a139c0d121220b646e780cb1d3600e403980cf2066353c85082718a2606dc92742398ebe5212110c4dd1c520f5437385bd0a3a1fe439a4207840e190a010c6910041081e26e8e34839b059c14c830e836304e446141ad9eaa03d4097829f08e20dda08ecdf70836190a02cc0f5025e0a5c9bd847113d5008638a8e971d8a11c48f886f913de085401040018476190c11d8647047209c4721823b0472367490e836b000606c434e823b0c8e08e413882b9035a05340ba814b05960a2401b85e323ce0f246ce8451030a1a1402c85d71c8e000439382931162394c40b885b0c02074408e847b1cf6230c585411d91864b7202cc36b0476191c01b85e3047209c48f3800303621a7415c81ad029a05d40a582cb05120f243998451030a1a1415186390a56138c373820702a2016402a832b0df604740c8828f1a12073465a8273095d07362b18859247607348a083a318b1073663781cd17a9047639388b1102e216c08e8563232611ec37782211f222f3a08ec36d096a343c08e858f095d0476479811d254e1e2c41587af1d850db66049149189d081e16591470546000409087271162216c103823f0ac62bcc56d85590239081e6b08b1315c2343c10382290fc21e3493d4001854606441478d61161a23cc1398001020248245ea436b806e08ec11c82cb0362451c13e432b907e210440b885b116e1c9c68485631846492463241b1835a08ec11c82cb0572191c01b85e323ce36740c2817505463d8c1c3800304fa482c1b586f123664b0c19581b106da138c3508eb700e623cc7058deb111e38121b5c38704fa117c378432ba22e1b9a0d6c23b0c8e06140d642b98476191c11c82710e660ae4181c4d725721a8a15cc23b0c8e08e4721827084f737bc5f842718e6a13d4168425988321b3211cc23b0c8e08e40c2869d0d520ae48b0869284730c2c138827b0476191c1818461030a37d434e8037010213a427193930e6a0ae472b86a5064208e419582590e9a25a4349432ba7fa24947b9869284b32784816869284730fe44b68ed8835b1a74349417587ae05d452793bb01ca06b20bac14902e906b60d68df5286208e48cc8034835b11848e94175865609641eb85d5012e06b40df9431065637d439a92751bb2361c3b58aed25f64f7c07986f90e8205d4a3091a4865750c42ea83d70e6a025c854861f24fa517c149892e84b3025c2ea80330062007c6fb84611f3e41346c8891283cb49d413f41e3a902200c8da923b26ca38ec9b9419183c609640c88c7903ca2a3485981e304b2064463c8a8d04fd0c3e32b8d5a850f237c45286a684b3064463c8d3b0d5a49d45c741918322078c0018bed03ca32ac12c828925ee206440b91ab104608ec50b925883232c5c0018bed03220a1c8ed8d288323078c0c88d3f073a2a34154c99f24050a1e0018bed103246ac92c925302ba47b212cd25b03c508462e88f70832308440c842578bba054c2724211866a084492992a3100a208c12b825884230a1c0f28cab055208445c782fb1a750846143822304210aa619a8258850f079465584091526208c111881725ee0a241568b8f066a234c12c425783ca32ac20482a9171e0f5c12b425983ca32ac5f68b17198a233412c9259100a208c20487ed0e761b4c69d42598e6e47b4195858d21a9095e205840903aa0bd4527859502a2350a10ec3cf26ee0a649c1813112a241ac37a83bf279e148c4c98627075d079610e81e518f2078c5468df526ee0a648358962843b079463c81e307ba0f8414c8e5683cb079458b81e3079e0874001876317da46fc98b8d2919f6054c3478e4526e6088c144837f0c8d09567da86a4843b34fc0f28b1703c60f3c0878c411a7234a42a692231a6507960f2848d1a7d079669d8edb03ca335469985330ff6345a0f2c1e50b2233ea0f2c1e303ca34a439b84dd25de38a486f8eee83cb043c6208edb1a665134463881710e2452471d8e6c83c743ac69d419180062fb20a2d431146d04ee17891471cad038e6578bbb02022b7a05ecf2b1ce9028e2f083790f11028612c821d0805019e03385d50825019e05e80a30a4a07c41ca830700ce1264050921921e502f61ca8dfc81470e540f8806709320f44217819104aa07943b3859c8143146c05082551c9d019e14381f1072a0f44187830700ce246c28d80a104aa0644217863708524744495807b097a132412392d50de627ac8558eef0d4502860e8813b1241019e050806703e20e546da40a180ce0e540508e01286202f2050c0a300ce0e540a280e3014237f2071ce0b0c9e196c70482711b9d02860e883950146019c0bd840714ea20e441d87db240a02840ee81b501c63622050c1dd069a02840da8257038736241b58dce828b05143258a75106a211c3d74145a76a4be40c840bd850e07c41ca83d10a4a268c0e8842f0e5e353c27b40a380ce0a1c1ca8e0280cf0a1c1ca817b061e0c1c203838106e249fc3c887db028a07740d980a3200643c403e9325124a1494887910100ce038c1b5909c81470e0493f87910fb6101c0bd814503c6184c0ee80a303661e2c415921306e20c240e1843d01c602f475282468387184c1ca80e3069a02f4134860f0a4a43bc800836b06de1f7453e909b240243020a2c39503e20a1c82a839503e2) (ReplayFast.packedGroup 6 0x6048198f15019a05cc029827c82e7034c2cf813502b63f8c0268e9b03023c5407380070aee09ca026c00701a61bdc2cf815b0aee17047f1813502f602a4063903302fa3c54073804d237213844b9415b826a05ec0698efd212d04d6067815b1d3604d48198dcf02e6050c7c4832b15520adc7f1432b87021f1215bc0cd2122373c0678383115505ce00390a101a606ec0de8fe31f12425c1b493c8826b001c85081b70112427c30a813503bd056e06983db0112427c00390a1018e40cc30a8f890c0e04d61bc87d8800f034c06783d720660d6c00390991b9e4a343c587910f821f6c0b98fe3026a077c30983c70b3e056c84b80df065504d60039099019e02246e7928d0f2a215c84f81351d3603248488371078e184c7ca90a5056e425a1b8c1351d360f5c81981731fc605f478a804d01a6039c003909906e2033c0448dcf251a1e2c41583dd213e02a42cf862b213a11244b98a4b237105ce0039099019e02246e7928d0f1620ac1ee80d3213e02b407881731b2e0eba09ac0072132033c04483d71b9e4a343c5882b07ba40cc069909f015a05fc09a8fe3213a03c40b983e38b3e18aa1eec17b000e4264044909f1b9e4c840478e9a800f001c6e7435b836a425c195c5571f1104d60c1813480571ddc7f1400787ae40cc1ee8f89036a016c0698089213e353c84d850306560324848835b24823944847821f005601e403a909d1fc603c4003402b81a60f5c8198d4f21360cac064909100b60f747c481b50112427c281835b24823944847821f0dee02b484b87a9214a0ecc7cc80f128f600aa1eec0d307b7155c84b43d787ae426405480b1015e256c84880ad12823a6c6e780cf117e1e343cc803901a602bc054942b1ada021c15182a7070641f40bd908f1fc6086402b82a10302258c23183231b2a3c521ebc0a9016202bc4ad9091015a250474d8dcf01a61bd437b80cf0112427c1eb8fe3264250ac0c082af1e2a41f4073881f086e535a1ebc0ad015e02c44a08e9b0112427c054895b2122373c1c188990f2e20ac31283c704d60ebe2cf83ae8707034c37a86f7015e0a8c1538382875f18ac84e43839e1e423a1adc0cf24fd09ce0bd8003024d08ae280909c826b09cc78a40d3826a3a6c044909f01a6426c281835b016202bc0548dcf065640cc4ad909107b608ac1c1863f21310e0e0678439117e00e4a69422ba12241f4115926f1ad90cae74d8dcf0072022484f8503019e0f543cd884910a614d430983c70b3e02b46c980871b320caa09ac0cf1b9e49fc044909f06b6034c84d8371213203248488503019e02c43c58795108a215c1c1853b0c260ebc8519097026a1cdc3a990a5208e1af21d7c0cf098e04121c1c83306b6034c1b89099019242446e78089213e426c36c90a5212e4be4325929309d642721b8c0c92122373c044909f2136140c067803f227e01ac32587952482215c1b886d9214a4be484b43718112427c0639033019242442818061019e26ac29d909d0c2609ac7f1807503661ea472883ae81a70d6c058837101a63a6c064828481a702c41ad83712146353c0678089213e034c8488dcf07ae0e0c85283dd21a21d3431343838a0e0e0a1eec089213e020c1ad80cf0ce20f7484e85010a6a184c3608da687bb16cc8b683c681a70d6c6a790990112427c04180b106e2428c17a86e11b9e034c1ed862522e21224283909d214a28042d9867086e3130426293c686b7022484f80b1015a02bc850850506e218548198941019a373c74d909106b6426c1ed84c124221254341918087b7033c044909f214622fc37093e686b742841ed909d015a02bc0588089213e185481989411d3601cc6e7805b019a424428280cf07ba0a9c84786a1214a0b6436c835b1b66179c96d885487bb02b405780b10112427c30a903312823a6c6e780cf28550f6e044909f0c2a40cc05680af0162250474d8dcf0a0a10f406784cf070221221ebc85307ab033c1c0422b9b9e08ac83e437186e242821d7d0a50d42423a1c0d241117d0dc6044909f0a0a0dc44298379a482033c4e04371819e022429a909e86db14140678dcf0072525a1b5c05b1b9d0cae78a827321390c3e41594da819f033c058830f26b24262187c089213e0b2e2548dce819f40dc044c0cb1d36373c9798089214a373c0658e9b01a242443c5878d10561e6406784990596428418784b7213212ac85186670ae24de421b909d0a16133a187c30f1b9d0b2e6e782cb061f426ca2d84a5214635b431f907c859712646a79099242212ac851427382f605fc7f180e51a8d033e04490a5019e40cc0658e9b01a20b2c78a8273097a484414242cb8f1a0a4e3cc8d9284e7426c04490a50f16425c4e690a104e345ec0a08f888113373c0658e9b007209cc149945b00d60a4c84d851104e24284068909105b2373c02d80cb1d3601cc06790330f16022444381b31fc50a4e13890a101a2424416c8dcf00b6032c74d8039019e40cc25e9179213a14343f38fe301124bca138c0d121220b646e780cb1d3600e403980cf04e240ca044c78d0f321e2c068909105b2373c02d80cb1d3600e403980cf20660a4c4439097036a3e24075808885730edc84740898112021c153817b2822423a149c0ad015e02a4286909d0b6e25bc1e3427384e6426c28880d121220b646e780cb1d3600e4039924f019e)))) (q (q (ReplayFast.packedGroup 6 0x28042db84c11c2e184201ec235024d00e6025803f0072018c2e690668073001c02580391b9e3f0c022907d007a029484f86330c42139c3de90332142427416282c1036e142c03c9091211e0b5492740a58096173401f852b014a162c2b987ac814b14ac02585cd007e029427b80d38b2e45e2052c045007200fc25c80d901ce190a022c04b000e00e42e68fc31b9e48cc15f82c7014a4ba4848908f0f7a428431a909f0a0a40cc0228135213212b431f90a2807f012c309909b007e427c81b8503019b14d40678852814b187431192e8807f426c01f815b213100fe02586212142373c84d849f007e01ac138878a80c7165c02540458096184c9fa9289253900e6025861302f600e474d819d032640cc7f181b3008a4264031909f03be021e3ec924127ea373a031c0391d360684031404580723a6c0d0804b0f7a373c01c8e9b033a40cc0c98fe30366012c309817b03be1f64920804524fd020e275822b0a69011601c8e9b033a40cc0c98fe30366012c309817b213e077c3ed84ad214618fc06940398096173c0bd8083008a42646e78039019a12643189036807300e47f1819500c71ef4025403980c640cc6e78039009605ec309930913cd018e022909902f6012c0c681e903f23f8c031813f1f11018e3198dcf00b601cc84f80632146029404385030a02426c84e84bb22f102966e780392631021e0dc87b50f82221c90a815905a60d341ce83fb212d018e01c84ad263d011602581411f1201140bd86131b9e4c8484f863320664c24303404b80c6126405280e12132046c025817b09ce3a6c022931f1b9d012e08d80a509ce373c03180a509923a6c02580e51fc6018c24c88bf0f1a1e640709099008a021c0bf81728097012c14180031095046e84e80a500c612f484d850901c242646e7803f08761264109810d80d6373a070c0a50986018a066c039263d029684f8063093205240a090331b9e3e24066909b097242649fa878b1056043485080e1014a3f8a086d3f50f2a215c30a850525390386292826b039642741f18608814b4fd43c59431213606d402d800700ea02944d888872142141c85280df924a425a052d3f50f2a215c00382d3014a425c29a86152142149465d40cd80c6119c06640cfa536373a066c1411f120524819909f1b9e198c2bf90a10a06426401f93f5087244fc3c5878d0f6a03347f1819704d613da066c6630af6160c02d807501be48543b8831f0c7a228c407835480c705cc07081411f1206ec04a8dcf019a426403187110ebe1cb4a6b91730872426a031c0cd2132018c21c80ce80c7086408d8dcf019a426401f806b0f1a20bc3c5882b034603dc22b85490aca21648d78063213645e484e810d1fc62b5c139887d0a163a92139d09b214253bc9e38d6f0df619c48c0867a821b20ac3da921508821c3ca7740639b9e033484c803f00d61e2c4158219037645ec85091310b3e171c6cc90a7213a09ac26c8fe3021a01d406f820500c508660d18dcf019a426401f804b1b2a0864978909b28b610e4a6a42199b9e033484c803f213e0b2c9fa878b0f1a20bc187909d22f2426c21c84588347373c0dd80cd213205ec10c909f03464c8474d41a3859605ec0d0819303463f8c03a81b3020a373c02d803f27ea3e4c3c58791080e1f6c0ef8531110e0b4c17c9091262a19dc1414219800e09cc7f1821905421e2c41586370a8a139c8508519213a22d484d42a1819a42646e7803f01c201aa10cc0cd2132373c01f817b043109ce06690991b9e00fc0bd819304333a6c043879b2482038445f41bb80961672070c0cd2132001c165945b20d2427a066c0cd09de13c400383030a8903360258149206605047c48dcf019a426c84f90370cc615fc850909b213e140c2ce80e1037618fc83e93450f161e344158799081a4274275826b1d3628fc7f141bba146465c37086d5212242941738529276a1c4c5874173829240ca0adcdcf09e23a6c271909d0a1210f410992f2819b012c06680d923ce4b0c389859c81cf03a407384432302124a06cc00323650336025817b019a3f8c6a78141029242846e78f8920661f1c069863f23ce16743898f4e81a71e4493d907c819b012c03e80e5088603342ea8193193e3e8a066c0031f0d012e2c880cd213e15cc84c82cb0ac2373c01f93f50f1a20bc0258457019f426c21d9179213903362b080070ae6373c84c80cd019e41a4a2d40cf819a00fc035878d105e012c22b909b086e4bc2066c03f093212f4035909b0f1a20bc025408992920a12026c1431f11001e06c8e9b1b9e016c0649091000e42840669033036e022484f8615009a141406980cf015a49fc3c587910f2a425c3ed8857076a078445e8fe305f23c1209ac05b036e141494d8e5081b3001c85080cd2066022484f861506d9033600390a101a602c405680af1282033474d9091026a3c540ad87c502e60a8c1538383211e3f8c0dd821f0542060406c92d282e7056c3cd80ad015e02c44a08e9b1132373a0adc0ad015e02c44a08e9b07aa373a09ac04d000e428420b8fe30376034c09a8219015a02bc05889411d3601cc6e78039019a4244044909f000e428428280cf117e1df43c682d50f32425c84783b305420a8c44c4135815a02bc05889411d36373c0669091019e41f445f82af285101362cf813502b63f8c0268e9b02fe) (q (ReplayFast.packedGroup 6 0xdac014801f213e1854009909d0a1606dc03c80391e2a00ac77f87a50f464b943bd87b9245e05ec0be8fe3206e007c0169099213e110c01f8f89009a1b44852403f800e00fc74d802d2132014404c82a300f603ac75e9349006a0a541ce83b7040a0a2c847402b805a4264015804b1f1201ac0368d57214a0b64031909080db007c81b80ce80d7007c01f8e9b005a4264028807b0052427c30a81b70bae004c84e80391e2a001c3ec885303be07848b7817b02fa0be404c84f51fc6424415d82c301d63af44c1949d0b71012e00f803f1d3600b484c80510052427c30a81b700723c54003804b2122018c852804d0f6e1ee43f087d903be05ec04c813324660a8c847907d04124afa026c0391e2a035c016909900560134014406385a600fc74d802d2132001c16e9097211e0aec27a84130621012e01c8f1501ae00b484c802b0052007c84f86150026427428581b700f24214852804b0a72214c3dc804d8c5a355c84d404b80723c5406b802d213200a400f909f0c2a06dc37082f92146078425f87d921361ee4316402b805a00ac84c402d80264274014801f213e18540228dce8057126400f803f1d3600a484f8615019e214c041401f805206dc009909d00723c540259099009200ac00f8499097a373c84d806b2482463a00fc02b0052004c84e80391e2a007c74d8d930f2e0dac0b2401f8096007c84d945b0059007e0268013000e007a016c02b00723c540259099009200a40db8013213a463c920810c803f4bc4225801f0062146427985670e620664016404d802642740259099087600a401c8f151fc6168c21087c9109a1102016c4d327260262015cdcf00723c5402590990092004c84e80290a1600b424c806b0f1612f484d913f22f63e24264804d0056428c848943100da411a016c04b2132004c01684ab28b6428c28c9025092900b602582d30072426401481d5000e018c84d851925e200b4062802b029d018e01c8f15009201ac3c582d3002642742858007227e45ec3258f890056018c28e825880c7429435981048057004c84e81c70f6600aa026c00705aa0b6484b908f214a01fc939404b810e3e24014804d00c6012a026c57f0099021e009909d0052142c0db807900723c546e7803b010e3f8c0e380890b3e05e4927807d000e0b4c062851d214a0b7415c9096811312dc84d8dcf00723c54009909d27b61e2c4158d98810f373c01c8f15002642741488028809b12dc84d404b89e23a6a014d0a10052012c81b90a1009a01860038faa8097428401c8f15010e373c01d806b0f1a1e6403084f10095018601c8f152142373c01d806b0f2a215c3c580292136427c01f8e9b00c23e240da80e1011101868508087007e3a6c028807b213e013404a80292136004c84e8509087a00e478a8dcf007601ac3c58833090e1c2c3ca885700c201e400381cf011206cc1ad8fe3212e03ac9e4892506de42949428655006a08143b680db01ba4af42a8408980f6004c84e8509087a20cc243806100f2001c44382d3018a14a485286b30a6d00fe01c803f1e29021e009909d0052426c284909900723c5402480131b5a4272026c04d0932004c84e8029213610f428480391e2a001c2638dcf214600ec03594310f1620cc24380df208d013601490990932426c009909d00723c5402485091b5900a6009909d000e353c84c843b0052427c2808dcf04264fd2020cd49048d00a629286212505004e01c8f15002640cc0148e9b007f060c020402989ce427c00990330052428430a8505009a0332014c0292136004c81980391e2a45e401f84991fc6373c3bb859f01b100fe0e5803e805300e478a8013206600a47f181b300ea022404384e7213e034c84c8081000e039c16980e10189039e24d8503087201840248887105900a604484ed0052066439a862304d500a60438007010202240e580c50b6e365c723801b013200a41f986108113139c84f80d32132126c28180132066428430a80cc810f139c84f80d32132126c2818013206600e478a852109aa428404381b70c2a077c29a817b02fa21447f1917b1d7a3e22043c0d3010e4262026c0d32132126424d91792135004e0098e9b09ce020484f804d2136147c8bc84c10112425a026c04d0a06017406990991b9e4fd43c587b52482016c003862d2142189413582e51fc60b4c03a81b90f49017601c8f1501ae0132009c0d3002612648bc945a802700e40698f1500263f8c0c08dcf2132012498f401380e600e478a81431f12035c00990a1037a017428b82d32a0a426c35d8de280bb050c7c48013214206f401c8f1501ae017403980d321320124003909f01ce141484d851f22f227cc24c82d3242e0432073c49b0a0618b42bf87bf107a4c3a069c0391e2a13ac74d80d32136138c0208183030240cc7f18dcf206e3d043c581431f1245ec00990a081b314942248081000e4cac06c80e183a2425a06cc0c50c12184448489551fad00ae01c8f150382071c0159032808300e478a804125fe373a069c4b922f102962218a4b0b39018e01c8f1529120a4c3db404b9b263a6a012c04b0886184c84f80391e2a373c01d84b9091e030427f8063214612b4968802480c7012c25c869523cd0096a1880070a76512436a9091004a4292025d0990c26427c6e7804501a64272022d3f52512483a01fc52522f2) (ReplayFast.packedGroup 6 0x140430b40a582ae055402487b10f490266036803f01060144458885b08e6114432393a1176a15b417b823b16610186036805b17ca01845ee405b80b631b43b0804b01062ed45d4803f179601b45ee854b12ee1c94458881710b621c42398dcd08a24e843238099156a054c0b49365173a13346c18901047a02bc0fe82da813301b401f805b18da1c94458885b08e611443238dcd01ee21c45ee804b17961d8485481f327222f4c266914326ca175c0a887a709ce0692041c0a510ba22cc025805b013200ec5f5806d007e11cc041946a814b012c5d4810f173a0c7402d806d17ba00fc5e580a502a6123455a40a590e6206417e403b8ec61b0418081710e2e00ea04cc05b0ec60f3c39a85cd00b6012c5d4806d17ba2f942468ab502a6018685f8bd280b72fcc0368bdd00b62e740d885eb17a5016e5f9804b17524774026d0cd11621abc40b8254809701341e5805b0096459202dc04d07962fcc02d85cf0e6a00fc5e5806d17ba25dc8ee88b110b621c42398dcd08a203dc323806b0c6a0f2c0d781a902a2058c0af936522be051426691750dcd016e0368bdd007e2f2c5f2806323b9013602d806d007e013409c93a11f0211448fa8472809b00fc0368727116222ec42d882908e6114404c8bb5009a2fcc0308bd2809b0134205409980b602263b483c522c1016e55a803f179601b45ee854b17ca014445888b900c6216c438888517e611cc02584510c82191c02d8bb5078a0f8481c84cd0d4607ac13b843080b701b45ee805b23b1021e3b18000810711449d0406d9c521abc79c803f17962f4c8aa88b110b6464c2288d5f01e9018e2a58dda807f00fc2c68be508da4e8439388af22ae018c5f9806d17ba15549bd406d88da4e8472f406388da16345f28d5f17ba018c5e9406b8a863e9a031c70108da4e846ea8f2d0a5613348d0403f88da4e8455a80f517ba16345f28727117222145e990d3007e076c5da403f88da018401f8bf280c322bc8ab88b110e203d45ee805d8bd6153c7f885410b4901360268bcb156a012c4bb81d503b6075c5f285cd18da165c5e98bbf0a921e1439284511162205c42d887122c2478c105817d00ba18e42a1853d07ee2e743c981710c82191c5d48beb092a09e412083c9290e3ca202ec5d70bf6169c5ee404d809a16345f2404d956a076c5e9888302562f742eb85552755012e025804d11620146393915102722e72026cbcb00a22f742a5804d0ec22f9442d887108e6114432086850e4e22e444287ff00b717645e94051809a01445ce915122fe04bc45888d117510146026876117962f94398897702721c9c26e822f17a605843fe808f06421a8a026c7610ec62f945da8ab503b6013409c9478809b2ed455a81db27ee2e72025c763176a1d845f2846d00962ad407a81db17ba220c5e9404ba6261a143b08be517a61c9c45c8885116221c42368d5f17ba17642a787fe808b076ca3c403f8b262fc45e987010ba21d8c24693171bbe0614a378ab50e422ea44588871056a01945ee403b9dae50dc7128d65151250046b98682805b1bf4871402b9502366a014d11707ee3e9a012c0250052361c5b8402599ea009460e802916e2000c5e3802b19ee1c0c5178175005a2bbc39188b1115e3bec40b9157044627fc02c8c5f19ce00e60a99248805733d40128c1d0e0600a45b88003178e00ac62f817515de00b477d8ebf0e46088c458881702d232441e7918b0b8e339c0a9937305120b3c27686a8805b00a46f48b70805700a45b8823b005227fc5b84025804a33d409c810f192200b462f80390d5e083c67b86c119e21bfc39188bb105222c44388817100a00a45b88a2f062e47a407b9253044600ec5088289243a2bbc01583a480771abc1078cf70e3200a45b88a2f0d5213340ba906b240637d45778ce712da054c37c85470b5500e667a810f192200b462f803919ee000c5e387190d461334352828900522dc451781751c5214b46fa8aef19ce25b40a986f926e6151c7e740398272366c0d881b7041e497c45d882908121b4c51480290a2628b488f402d80522dc409c8a2f1c9a0a648e28cf724be083c45d86af10521a9c20482f51e4202448d8402b82a6339a014c6ad19e500960018bc6803f17240e640138ec6266a003c0071b9e00ac009909d097a12e484f80292131001e012909f005a007c8198007251d0096009909d004a426421d8dcf0952535a016c0252132373c0158013213a1464292909f214212a49fa8045012a1e2c2ec919c804b00ac2218025091e3f948f3801f206601740a1802b0a4a42846e790a509fe192c01c8f150076004c84e80791f1206f401f802d21220b64927403f837a373c852805b0026427403c908f05ba51fc3d1887b108e1afc2f584d0805b00ac29290a11f120304061801f2066004c84e80391e2a00b43c587b50f82219484b834d083a17d41fd8db11fc500b66e7803927b63c52012c025005600b48f386990149009601f8025005500fe25b802a805b00ac01684b7213d00b68518dcf095a0252015c01f2066050c84d8013213a00e478a8dcf007600ac016934b0dd500b601c8f151f12035c009909d213610f42848499206e0184850862d1af61eda015cdcf1f12426c00f90330afe428401584990c5240da015c0391e2a00ec009909d213610f4284825c80534fd4187878a803f))) (q (ReplayFast.packedGroup 6 0xe344bd8877103a35641a989ca84af037c08b8235071a25ec535807500f24e7c2ee887710ea20744658d59139609a44d487090e721abc9c18210846b000c038807500e60e642c9823512ca289412b89d5137e356440d87d12712123447e42578b2628942cd8255940629140288a70846b164c2cd83990ece01d403981a510ee1f4c40e82351ab2095412b8a212712521447d425780e20e643b3859b0b26069443b881d1ab209544ea807504ae446452042578bb2153c03883990ece166c2c981a510ee20746ac825513aa21cc434807500f239942288e97024a478488c8a1c846b0694439886912c2255c11a895c84ab06944398869136e26ec4d982358bb253445348124834b01d403c9365228a288208bc0df14fe2974524854f00e201d403c80030b56038443b881d1ab203644fe8a8304a62674524870900ea01e42a785eb0b5a21cc42e88690b36164c2c28a09004a11fc8c9812508a23a5a06fc11701be06942e38f6c845f164c012422b8b2628e206fc0df121e08860ba821084331ab44a140df81be084e001897a81bf037c108c9430d5a2a5206fc21101be28f2108c07500e64e243e5923b1ab244b44e540dfa25a11b406f411780ea01cc0018a5b12f608444e58d5910361f44109890f2712062c51e80f708da045a109c3d10ec652d2108c76300060f141f0865f14aa0844487816723fa236c1df86a10ead08464bd807500e6529c79b8a3c84171ab44ba4209826213ac436835c840f4514266813083fb17548f984fd012607f2102d36b11d107060e080e083fb02048c341f9911a38f419b41bd95f617840de41e992f20ef2057c0af24ed078e1448f8483c3124c24a803304cd077e0018bd083af2f4c0e7c6ad1651073638c83c91f8e0fc47e28f51039640bc3ab41c78006055a0e0d25901b106fe00180e0837b176458541bb84f219020bed07b02f906e607b812082fb028c2f087070e6e495446388cb100a205c12b888523b21fec545853302fa06e40018bac83730e7417f8bc1177606963b385c7239206920bec3a102fa49620dac6ad16b906ce8359485131e362c35241a5840e1a4406641a393da158a02cc17500b10686374819d82721c8a0cbc703235622cc7b78dc70e4506560f280b901d5064e17a8408831b14cc53b41839c92470205cc763017105e6762826282d317348ea410b8796042a0b0c16d090504868588210823f048408f4157807e2fc20a5c6c31e0104b6387812c81e71c0c9a78223029503be0a280ef02ae50c408280f303ca2412079d43103ca04e41318169020903be0ab832923f61a7438a8f7d07121cc47de93e50c8619047dc808313de26f42b780ef10fa091c0798f331f52401c9238e0682af055c0adc69d1f7a0e2438a94311b0e190c32080831122097c71a84450e79055e0ab815b030605845748c5b02f232dc47c809482f3061411d8179030105860ad818302c208ec0c280010ed208ec099864708a202544188adb189e446c640418382ea058608281611faa04e410786af221a1a920c0c1390e4d05e608288b1100a05840b9c15d24a5056e62c815b15ce05c6082816f8d5a05d45b4415b943204140ad8cb50d5a2da4030921d1991056e3568f4916d1055e082810f0ed6056c09c800102c2055c1118e1102d3335c45791570d5a05965b58f3116c905863568b4482b7043c3b58105000224120acc0370321055e94c8fd48297238c3c04145820a05143568ddd1671051660b898d0d0a1a740828c1524be22c4457880522ae052c55d814504461ab459c89ff00b206145fb8c0d00c230220a5c175027d051655d898d067a03dc0808c09042204fe3568b38826704e492f412b8792433a070cbe5026604ac5f1810d17ce038400087631d822fa205cc3cf07c202e209ac3090ede08ec46c410d821a2f8c095c03701c10436086812b02662f9a095c68717c904365f2864b026604345f38f0d115e455c09541339b0e0382095cf3117d104360868be48237175ca68410d81c2043408d8f4917ce03840ba896b1d9e22c442d8df501ba3b445ec411b81c21d7c000410d81c225ac075c175216503860708b2c81cf0e24448403b88a21dd2009c6c10e2e004c01d40e18d5a2f9206fc555022e36bc1d381930c9903764cf8aec81b341ec06c802518aa037463b8c750d1a000c5d38dbf15961ab40ba8b4a81bb31d43568d871695036e7b2818481b331d40c2823b06e5035e2e193e8801f17ec007915d071d003e007944101ae51442a18320801f17ec00787612016036206bc0d71c96402c2fd87611ea22404a2085c303e63eb45b040d7801e17ec3b085c301ae16f42dc81bf0de61d6423c83ad1ba5035e00785fb0ec2035c06cc2c90eb61bcc35a93c30d49035ea2085230d9224bc1c7400f83fe003a02dc6870d160412007c38f28a217ec3b080d7001e23743ad82e701a2016a06bd45101b2262ca2083e907a21d842fd83eb13a2034406b40d981b214f4a2840d98ec203042fd816f0b8607e447a8523082a1d6a06bc14b0b0d034e1909382819f11a49d040cd84421d12052cab9067902660018bc081074e1c321406d8e0a3fea030c15303c5016e3798f7880a339ac92a403f92e225d401f8bcb00da2f742a5804b1752020c5da805b17ca014445888b91176216c4388885105211cc6e691c700c2026405285db0b4a) (q (ReplayFast.packedGroup 6 0x2a0a12ad36b0f9e46ac2bc8593148108e60cd8021047244b44e740d7833600844e783c901ae031a11cc19b018e003c3af823901b226741e48255272508e606385930486066c0068239135e26dc9b581010f9e21748f189ba8473031c3af823884ab3f1c2d78f50848700440108915018e1d7c0cd88ef0473171c9c9419b8022066c00188e9044223dc6ac881910ba004403a80771c5a235c47d42218b26031a0cdc0c70b26066c03a80730442000c00780e11e7a0092110c02100ea01cc520822110361f449c48210844300846ac82108337066c03a807726d61f2c91d83a28433000c4ae4211800626020cdc0c70022003403a807311e2000c108895280430044006819b004223c44f8912d135e05f44ee402180ea01dc0cd821926d61f2c91d83a322ae1cdc063801100e244b48ac8985004234e210cd12d002208840cd421380220f4c1e48213043208860cc88fb103a182a10cc07500ee4dac3e587d3247622241d18de51375084e0638011001a01d403988f112a626bc108cd5910361f440e8d3890b26275a0cdd12d018e066c2cc80d88337031c008807500e601dc1d1881b0fa2066c0df890303934e2411741bf8b32031a0cdc07500ee031c0df87650b8651dc4b0870721ca37020ccc01100ea01dc1d188ee831f090c51140c7952a086406380712439031e54a86ad12860044487800d13ea29ac063936b14fe063c2c68a3c831f0044487800d00ea01cc063818b01ee01c403c9365271221dc4bd881d2932084c17989ca818f01d403c87cb236a09742d54011844200342cc85930021024e03a8079273e4974a2640118126031c008859b047201d40c78a8314ba4464524418f80ea063c5128a41223228820c7c07500f209549b28e6510e621a40c789ad14b228742ec870f29de126c80c418f80ea446489189948127066c00883290e2a024c2268593018e157c7dc4093831e004404983b70331024e03a8079042201d40398093071639e2049c19b00220ca438a844d031e0a7c03880930069066e008818f018e05d41e5807500f201cc0b18fc7048e0e2c8018e79200e1a842739009200a177c13786d91ff1063e00880c707120ca41e583c1206201e4039807721863aac452818f218e01dc03c90c300e63aac273819b150629742f58a48818f0584008c0c70022072403a807903a208461c5900283a301e403b81991e220e24861419980f20e2c87840c7802207240ba807900e601dc1fe8199018e247c8648ec3138e0bec86e82e10b89031e0ba81c9018e004403a80770746207446681d1133a49544ca41d180ea01dc1d1881d119a14bc783419980ea26bc4fc89e91312492440e88cd24aa2772008c1c90022175c0ba826302ea07440cc8259118e4954108425980ea01dc40b86ad0746271a008c1c904b201dc008826704d70e24863426780ee0ff4865426380ea01dc48f894724d21c1c4984259839205d406382591272177426e893284b305d40e881750392031c2f082118d5a29420cdceed218906660e48175018f251c3568a96802300440ba86a11aca031c12c8199033608440928a012179066e9d7812526f242f20ccc199033619da12cc1c9018e004478880731d8d08463898696818f05d40e481d10422031c2f086ad1261031e35689468023004435081c902ea01d40398077018e3a0481084e7203a177c7fe86d9152e271c934870714a108d698086511129031e0ba81c903a2031c108ca970bc22942063c6ad128e38a42ee893280231a9403a80771fee22b40ba852309ce3fd4456807100ea01dc0e886151fa6031c0088fee83a324e43568a7a839305d4038807500ee084482281c903a23c6c7bb8dc90d423fdc11a921b00223f4c456807500ee139c2ef8ff51fd618544f4893905f629ea11ac3f900e203141a6807500ee22b47f6894101920d841af889e83a30724108817503a208d403b80751fdd095e49186ad13e108d6108817503a21d4c35241d1a08a1c443508d6903a229f42d9860883930844388817503921a847bb8d6906ca29f20e4c21104ae09ac03980771e3637240e483fb07123aaa108c75f02ea084411a86a300f201d403b8ff302ea09648d1821f1aca3f9c3609003024a1d7c388807500f23d6c39590130ca6406a12cc17500ea01e403b8d6904b23fcc756869d1da509660ba821104af1d7c11ac19903361cd2108c7110fe6084478d87dd1ce50846039807900ee3abc3f993c307123aea105c299077e0fd406941dd80ea01e403b8a5d01b2009477083a2822f000c4a940df80ea01dc91d80df074626fa06fd23b236a01d403c8077273e16ac9cc89ce8137082c48c400d801a16641088435001b01d403c807301be045c11a8a6b04ae28f49b288770fa6098c4e5800d00060f844bd93892116243a006c0df022e08d454d8a55022e037c11a82631396096403c807514d6095c51e936510e2220443b87d310e621a442e854b080e003404f809b00e6466c3838ea92326410c8698ab31f1e03dc24d848b12f64e240ee87d9245a1ee424388a90caa224a131c07900ea037c08b823514d6095c51e936510ee2074109cd590425096606f8117046a29ac2ec8a5484af037c08b823514d601d403c807304ae2a6c232890f04b2287c12ec54f14a9096608b80df046a29ac03c81d504b2451452a425981be045c11a82571536) (ReplayFast.packedGroup 6 0xcfa00fc10106b2478c5ff8df910c500461f083d10ec638cc14c8d4b270602341df81cb0641003635681568017003400f88b10302007c458800d22a200440058add01ad00464d2801f11624544006400b801600444e3800d001600444c2801f11621c0c3918685139e1a1c09280371415004600f88b1101e00340088703293e1c8c1248685004208440018e1712ea1a1c092402180ee00340089149032e2062008c01f116200343938003129601dc03a8dc71c59002e00f88b1001a008492f800b00ea01dc008800d0dfa370400f882308121b5c4d2400b80ea01dc008800d0dfa370400f88b1101e002c04f809d293e205411a925e8043007c458800d0022261492f88c71e0e208c20486d7138d007e00180f500f2008400f80730022101c03882f280f3008493a8072803f01cc00f8805001a3934099819d22962602010c01f001a008440b880500ea01e2010c021033901ce00f800d0172000c07a809b01be01cc06340f5801a088c471801f0e4d031e47187268173007c402800d030a088c001809b0d5a45344ba409b803e201400689191ede0cdc0d0891c80f301e49248d59025501e64a78f6f1309008640b880500ea01dc37483a5066e253a00fc003003e01e404d401f817201e401088af22ae21c43e68011080e000c063810d040a007c4b0820712c9031e1e48299001a28344b089810e02069205cc00300f2205c03a80770746253a03cc02108da0084402807904460cf407b838500e217447858574812713ac3234079830a008202cc9ff044606e419e4021902e01c4010805900f206544db40799ab2086202cc8af22ae00840068071000605d46fa807913fe02e406380dd00b2260203cc175046609140018071032a02e40c5899f15da27ac07a91f127a246ea010c02101be024c039c6ad000608c4120807900ea21c49b287cd00e201cc533897509ba27ac9c4834b23fa242a06fc92d0d5a28e2049c09300f201d443893651266205c3e680731ab24e2448f816111c9008643888170f9a01d403c80730006037c3568a390d5a191c228885b23262942008c00d00421c9400680110e061bf437f8125022e04ac0018e77130104ae001894a822f00343808703132a045c008800d0dfe049437e82691cee273a08bc07500ee38b4111800d0dfe04aa06bc6ad12390086008802101ad031e40b87cd00ea01cc6ac8116817321c440b807500f202e40cc8d59018d06664388817136e356405c40d78006035c458885b100a1f3408783c500ea01cc4ba89a51ede088c323818508a2488c51c847b2712299c241890a8257384409240d7938e000c45888171ab200fc00640c7a6ca26fa05cc07500f2031a010c8b10022008406b812b000602e40ba818b902e01d403b818b0332252a0d2c73b03371abc352412b915e455c001812b0d5e066c4a58f071301066e06b81751162062c03881948317205c6ac88050f9a01d4039898511de3dbc9c48223030a26da095c0d71162205c0cd88b1102e35643e6807500e605d40959389031603dc9c18121136d066e001807500ee252c9c18199a6ce253a095d38311dd045e9c488ee81af01d44588871102e1f3403c80730d5a247406b8003030a037e48c892d1ab24e249b2891f11ca058449940d7916221c4402807500f2088c06b893326ca24b406f87630ed2251c9cf893881bf174449d8f6f1231035e4579157001a38a42e3812f0d5e0bb4a00820d02c21d8c0d6908d128d031e4ae936512c90086087801193e2031c010800d01be27e4008912f041d004606b88b1102e004206fc0d71162205c01080031c9a037a06bc00d0302008608b89f10042031e356892280430cd44c4800d00e205d40cb881905e6037a008c00301bd003600680110042095a049c003123100460638093004200440df893926d61f4c44481db0b3624f478f892681271ab40018975037e29ec00880c726d61f3c8d58093067a0404115409380224dac3e8882703b60ac2008c01100422394356890a8043031c2c981bf00060084008800d00ea01e4039809312ca254c47480e10432152c0ed8a1e812704ac0df80c701260084006819901ae066c0808f3b150e26fa0ccc12b037e008400681990337289401289d7034a21bc9b5419980ea01cc9c48f3b0f9e26648d585788257024c0df80c70042004403a807911fa23dc9b2887310ee46ac40e8d5911de035c476862f1edd035e3af81cc8127031c04980d70b322a0a06bc093037e008406b812b04420092095ca5d018e01d403c80730ac24d940ee88770fa64e240c5839301c1037e4a98d59135d035e06f887501ad037e010801111fa01d403c85ad11f5035e00880931206031c40d812b0331024e01080c7002201d403c80770c26035c48a88fd04264e7c2ee809310ee23b440e819906520a649bb828704d5035e006802100ea01e403980d714e227e40ed8a1f0a9e296206bc0210006035c9b587cb01be0044038827e81af0084063800d00ea01e4039895313c64e7c43b87d303a1008601080d70422035c008800d0006003c4748953045e038206bc19b018e003403a8073048608e406b875f039226bc1e494a713ae4e240808d668393090c0e4822fa6d6076c3e891ce8393031c06b800f0472090c03a8073045e20243e881c8845f003c2bc822e81af08e41218021018e00344fc825501ae))))) (q (q (q (ReplayFast.packedGroup 6 0x184c00682231c26191c2288015038a1a7c0da8ef30446191c2288723115e46bc40688b7111a210418a86ad01722db47db847f025a45048f081470a0a1b440d18264802b46bc671803f19f2308451a8b7519d62bcc2c7810506ae089411391410dca03e431d85050a72215c00a41d98d0a4b04658805b0d1a33e2006c1d9001a2c9a0eccefb03a730840e2c6ad167506f606380fc82ef173c8b4414d900a216c2b18eb11edd0426080915a81fb1c44056d07b0b39029e38881750249021617d8580809f1d8c000804e80ab39649ef92ac809f043c02780550cde05341a94055809e02b43238763286201543ab87550d461a941f5852109d23594208808480ab000c2468013015a238c7098185017e191c228836709260aac0848105000600fc246804f13b61d8c07e80550e4222c442d8f83072a07ac0a28ceb014e2bca0a2cdbf08f62c1a084c003091a004c05688e3030a02fc323845101fa1c8c458885b02121ab4593847b1655042605688e3000612340098e13030a02fc39188b110b6191c22882ab01fa04240a286ad154e11ec55141458e4622c440285790d5a1234001804f13b6004c1b384930ec603f402a8b6f16ba2d1c1ca81eb014f054c56080a7241904263568b3716762a7c0308b3e817f1c0c37f8c1f068a36fc56140ad84620d9ca1880ad1e1608f426b9431009e042489980bf0479042683d8a56815b013c00186f906664b0c9d6823d015a02fe07e804f017e1a943a9907b09ae50c452b8601236d02b602780030df20ccc96193ad20f608f426b94310e3e264c43f859c809f013c0ff804f2862051405686410c8e09e40de40ad809e50c40a28111009e02b43b19161286205142e681d90846118420d90e10c020392056c76308da11440279161286205141e285cd091a1bec07e800311c607140568601205a04243ad852b09c60d2c357802f072a0ba40bb91b305ea1c8456088b1116e08fc42d87830dc6158c57941c5809e1d8ca188145038a0e4432241c58b9a1d8c31c85ff0c8905162e6876307d20fac3a8894c809f1c7c0e2804f07d21d3c35294011c260512027c1d3038a123483d81df0c82191c0e88279047a013c21984d71d4d077e83d871f1ab9074e38f907b072a10ac6ae81d1a02e19020e2d4310dea36041be81c50d45010e942804281fb03f403f812e81fb03f41ca86030c0a268c26e81d103f60c8471441d188561d4c35140fd8ec607440e9875907d603f20e9c6f3275507461e28763237d0716363839503a2071481541d1872a268c33641bd84ee10aa0bfcda502fe3552072c13703a603940a741b7837a2bec57c8b02834b40ec85a4145830a167208fc145172d01660ef8059193a309c0ba8afd023e338408081a51ece06443af87651a3234340ed89a11df234148968c6a834b0004613411f984e047c40588bb036e19240d28000836f08ec61341a58d0a1ca43938190823f309c09080f702ba0cf206dcf07239a144c18a882910161e1c204840b1ede46540db81a480b3047c57e80db00062f4402c869d262619043218ce108a2088c820411fa8a6016206dc00317a2016418a83171856094c63540598322074402c8c2b023e077c92580da80b307440c88d1500b21ab45be4059830222c4402800317a2048407b925900b231aa0e8c1df032233845fe8b7d1ece05d457e41cd83a2073401b8c92839b32540e68c9504221ac464c8003175e078c7268c49041a325c0c08139116222dc402884124a6088c70986471902114410391411919083664a82110d62083464c42118432078c1098c970422056a10ccc95039a27640ca42138422326410781e28423078c64a89d900062ebc3568b5302ea37d47268ad101ba3124647820d192e0604457845d0255083660581e2840f32542f1800119021d84299802483c732540e681dd1b0e325a0eecc0503ba324c386907b1902325434489d90e4622c440b81d100062ebc18a82071bea3bec11181750002379c56e8ad10e62312406e837f03c6323a103cc9503ba324c7608c98840b0f2c89c41dd992a00dc0e641d1992a07363568b5281d72b444ec859b1902323429986ad16a637d407580dd18923ba464741cb84820aaa0c4c1a10311002e00590848393002c21341bf8016493a0d2c00b1509068e0059490802b002c00a41a180161dc20cec00b0ef106660058772831740047ff849f1b3d04ce777851d09c63e2a095d23b236a3902092cd1b0d5a2dfa08bc32d0af10276a57807080e701cc04e410d9e862f72083cb071ece33aa07acf671df6057467540b996de3d9c553409da0f60412039c09d0172178c0398a05032901ce03981750bc6314c56f8f67195e048404a80f7020d037e7b78fe881af1c8c458880524a62b247b38c5c818f1d84000401187c200441a4821c817301c4a578cc90bc6027204fc4672741027683d88ea81371ab45c340798d5a2cfa03bd2531df62fea03acb3f154e3bd4080859116dd01ce001907b177501c60398d3100e2166c6654071893201cc69880750d3a16646858d2f1a4a14cc0388d2b08fe1904825913509e2138c27783030dcd01c601b807080eb01cc69886851a16000c5f08a731a5e1a24695859301ce33bc61c86430c8215242288223034501ce697807300e2000c5f08b0b1ece3d2467740738d5a05d45c440718d5a2e22010c3b10756) (q (ReplayFast.packedGroup 6 0x62203dd1791d45003683d800c80ef1754047904d035500162ea83210d42001202dc32f21b100360068a5680af17540af807d0796015c0d7904d06420d8a021c08f0baa058c03e83cb03660a7c1dc80430069015603e83cb0c8e06cc230829f076e226a024c3cb00aa3c84185804902620204105404980aa3c84185807d009101561e5807b011a082c024c15f01a500ee818829d20620a7c1e58fc702c60ca48c88faf07e200842ea8401137a45dc062808f209a010c08a8204802b1b1c780400d801a00543b08176802b003400a803b0092015403b80a700b6003c05dc0032211029e007803b017e015203bc00f00f1016e00791ef009e0bbc39188b1100a01dc45d8829115e203440b8ef502061ab45a480a716ad01560068015007601240278003001e0bbc01f8c35194e2e1477d915123de089c45888af117631c440b880d1052029a024c00f0e6e01cc24c86850d1a016c69391ef141500ee00a800f0042000c02a804918da00fc05d80f90076088c3f5907b229e077a01dcc6d0076191a07cc0bb002a1a145058003007e31b400788e3044641ec0ef40bb809e000c01f801503ba318c6108b75032e20644128fe0809302ec027800300aa005438f804903ba1ab459d8b27032e209420486dd028d012602a86ad00921a14346868714164b045b24049802a02ec0018055001e008439088b110b611ec228864704461fac8a78137009102ee00a87010e0639fa00ac01500ab47bc00640159202003400780212862445c0fb808f00d647c402a8df0801b41ec0068761009e031c001916107b23d442eb8179030222bc8d78139002a1ab405d80f9164a2cbca688b2881f336fc5558aa529a22a8205dc0150d5a00343b0804f018e000c8b083d91ea2175c0bc8181115e46bc0078b6f16e62db483d8fb723c206d200ac00d0ec2013c063800322c20f647a885d702f2060445791af001e00546758cf919c641ec2a791e102090056001800d0ec2013c063916107b23d442eb8179030222bc8d78015162a2bfc2cb94d102090056001803f001a04e46df400d8ec2458402780c700060f64088907b00420a04a1885cd001e184c05d8c6d007e03e43ac85d70c0225bc39288b1001a33ac61a91df0299003639288b7108222c4438885b100a22bc38f812d099a13dc228847b03b20054006412da666450c67140f98ec2458402780c700060f64010828102d250c42e683f5075603144b786a50ea64baa05dc76122c2013c063800307b2044405d80f882233b5c1d5834e81f3031c00780030e6e01cc34680f90d5a2cac6df8aa681f3003c06380bf8d5a2dba05dd07b0006031c05d81b50a9602fc9d0868715c630442288f45177902fe05f872311621ab440288a68177013c06380030ec245841ec943100421a3405f87231162216c05d86470556114423089630df2151c23d87231162201400180c70e3e1a7c0e2800d0d5a470418a804715462dcc49488a301f203f631e863b0fee067205dc0030d1a031c38f8223001a088c3468003017e1c8c458885b100a031c00780491ede0392010c02101fa02ec3888761000600047cb40bb8df6479442d80030df61c4438b80fd0ec204b40108157001e1c6405d800100931c9445791af221250f423d804908a21ab458f8b29165e190483d827904da412c592800729a211fc12785ed0bd206fc70040bb8006191c228847b0f0a2f3a010c12d01fa1d8400787190e2e1bec39b8021009e06f4088948520f6077c11188e30c8e114439088b1116e22bc45d881710b6210440691af105211ec03980bb03da329464d94d12282175c73041ed80f235dc08180a70d5a2d2205dcb8518e230d405d8ca683bf04dc9d0805b08a20164a39880510b611ec06f41379e863a3c59b41118e3203f4007812d004206f437d80e51e8635dc3928223020222c4323823f10b64eda072ceb502022a7c3568ac4814f43a405d88c1293d008683d80fd0b9a50c43b081110e9a1b1c364802103fe18e2010c1110d921d343a7943101fa25bc0f6802120d61aa427186410c8e09e4072841a804303f408886c928621d8400087ef0d42029c3218df70106008411e40a782221a8438c8717228e03f42e686c92862150c295876100021fbc3888191025a000c34281df0c8e11442388461004204dc1ca83d9014e38540b840a78fde000c05383d8826f03f400787110c8e044429586af0e2e064409684511a1209f417a856310be21043c186e31a364504082402192de0a7c01081370069077e0008241047a18fca4384fa822303f43f78761001e1a94351811109c6191c15e875b0c021ae2088c0fd0ec2000438881250d461334352828901fa1d8400087110e2e0644096800f0e32077c9ca829d05d604443ad85d703f630dc6968b87195243b463941fba66621cc43481fa83bf1a8c26b943101fa077c0ffc1ed1f35077e35184cd01fa1d8400085cd0e22003c38b8191025a18e42eb81df03f7534453741eb8d5a04120efc86710e24ccc0d1c09b1a5904b6388812d19fa06f43568b76825b000c0de804f01fa1c640ee87110ec21c5c37d81d9025a52140a3c00d0e4622ec41488b1102e051c6108b750176318a0a3c1c50e4622bc40688b1100a1ab45938b47238243a4a4f8047118104b607e87110df61c5c0ec8723116e21044588805115e000c0de8719001e) (ReplayFast.packedGroup 6 0x76c03c831701b63be440381010446288c0c28ce880f3361c5a4404580060384026802b01b2328c6908b05008a01c452394af0476348c0c2800c808b34840228c33062e036c88d8d1f0302348c5118e970b26088c2289041004901160228071198a233478386af0d4a0a243698814808b1cdc0398113295e348a015c02b1a42291c082802b81f200ac001804517ba01e42cd8011138a2f3a03cc00317ba01345d980730a662b740428b2a808b011407c802b009a1a7403c8ca715ba034e3568b5680f30c540ed8f7f100d012e2c98cea808b01140908c348057000c07c8045005630d469680f5009500ae026800300562ecc6548c071ece078c03c80d28057047c0908119000600ac07080f315ba0bec5c0402b83b600aa090c6ad15ba2cfa08fc073023e30cc61b81db1b89047e039811f00062f7c07087030d1a1c8c0ed853306a1047e03980710226046656e809a8227003434680d281f303e45834045808a046407cc0f911fe0652022c119009a1ab402289e5032a2d5a022c1190d5a01145c0810594be0652022c045022604643568071020a076c5c389351222039c5c14119809a329c6908b0703b6044c038826f1522341a089c0450e6e044c04e8d2c822701141f88c0b238a026a07cc6ad154d011607c8e4d01f2013409c8113194e34840228b0682271cdc03981811172221402686ad16ae2e047918aa681f303e4082d059032903e603880f917022e140518b7a81f301c402680f90d5a2c1a07cc0f9030222e444286ad194e076c9d18d0681f31ab469040efa876520203ad0fd1c0e127c882404d821e041402680ef00ea026a067c0210cdd01d6077804d186e2c240018bdf013e033c3848074819f021c038409f81ee04040908cec80eb03bc001804d17be30dc18a8a6d032a31cc03a82890d4a1abc766833880eb0e7c5ef404d80ea013c0388003013e259c5cc819523ba01345d2409f813e01d41e7804f00e2041406780d78d1a4e842338010819f1bf4a188195019e088c06b40cfa4be22c440b88050c8e06541bf8289019e452489040cf957e36fc60d409f9e9201d203cc68d01f101d6082807900ea004434680bb0d5a2cfc5538d7d16dd01d604f80bb0d5a01d203cc1050006046400880cf022601e208cc68d0176045e06980788227034c884410581de34b40828c35160e03d607a81119372238a082c00317b903e6067801081df16642cd801100060e6407780f9179e2f747e48bdb031a027207cc0ef0b36004407c81051a0e30d408b8b06820b02742cd801101de0e647e48135020a1ab45bd4105831a1ab45c140f98732164c66f8fc919d633a452d818d00e103be2c9800301c22c146198025022e340a023c6fd07fe3b7494c87810d6e011c15287e281c70a8c479409582a2448a008c0110b3203e4071809500062ef41a68011295e03ba071c011012a038c001834d0022039c077895881c71a4481e40958022044c8888111190a046456780e31916041408f8c4702fa0252078c0f10c99047e08281110232274c35682f316a1046608881050d5a05d45a84111800604440718bc319a2044c08c8ae902ea1c6a08ccc17062a00440ed8a230446201a088c11301c6044408280110d5a047c0c78b388223044c0088111020a1ab45118223022a000c5924115861a1b4c9a7411381f2004408286ad1b0e2d9207cc0f90223361c00840f98022038c0f58b6b0b26166404a8b5d16c6004434e81050d6247dc32040e3a95e004206dcf31198a2332069c15d1df5029e8bc8526813304647a9401183d602641a69431014e03bc0088181116220140068719030a088c19b831306e9029e00881050132000c59280f9178600440c088af22ae083c79886af202a2ef204cc1050d5a0044001809901a6044438181050226003408a88e30e4622c445788bb102e455c05380e316d63cc406d40e38022000c082809901a60444089800d022a238c38187231162205c4579157014e3bec77a804701ee22ec414885b0c8e1144a1889ff14221e0417c87e3243a4524071847b189d0456111823b164a2dac77d830d0dae4d3a089c011030a088c00180d3022208ec5928ddf1df504460828b97023e00343b085cb14c204443568723167222c49c9880502e62fda088cddf0019034e08280d3027e004400180d3023e03e67a4800c81a702642038011020a000c069800d0ed60004356871b164a39d436980f281a70614989822304761a1477d86ad1649026608286ad0022000c04c87030e4a00440018099116220140698223047644da069c8af22ae22c440b8011000602640828e11030a00340538165030a191c458880502ea034c56785790399034e22881851162216c40b83cf13fe05d41bf828922922b1c5158c4e814f2c945e18add1742069c7834099823e013c601401181320414008816f15cd02362ea818508da0904118811308350046082808d014e33740088c89198a233479881910d5a00dc5b440a7811a029c667800f1992018465a80950a9e04ac4018172814f02341ce817b020a28643568b69055200440828c890d5a2da40ed808d199201840c381b91969023662c8105011a2412008c105120a004421a8cce802328640538cdd002231643b183cf05fe2f040b88ae70fea4c5c66480611969029e0b88ae7020a02540be8c59011b28640ca407d85ae))) (q (ReplayFast.packedGroup 6 0x2ee7a18c2080c71bf407080631026002c2eb91ac817338fc74340a38476002204ed0b1089d02368338519205101a632080090022015413c8800800b11b48589177011a467c26d852d20d63b5400286e680ab08dc8254009813a002c3238451030a01a40ba88e30752074c05188e3030a191c228809d00160ea404f88af22ae22c440b8805000601a4004944d0049002637e82ab030a191c2ea88e31db6077478391cd0d5e4e2c2eb86a50d46075414484e309d618e48a480090e6203dc0d591c100aa2e8a051c8e3030a191c228809d00160ea403481750171027e006925f1f621c8a04ec185001a23844718723030a04bc03481611c521abc14488e31162205c04e800d07fe4b7204ec8b110b606140068643025e1374034817502c20d2c10f809d0a8e36e204ece29247246ea034c09d013e50c432182ab030a0034323846112c6028c00581e511c6114439388b1115e22ec42d915710521ab423d8b3b16f201a405e802501120732051c745025e38a414f89eb2471027e04e88e3030a191c22880a30e4e22c440b885b013e002c23d81c50d5a02ea04fc185001a027c32140bb954600e45a340b9801a3e72051d4310c860aac3238461030a0034051800b0022000c04e88e308a21c9c458881710b611ec000873106fe0a240559265004a10d403c81dc81572f3457b8f1318cd028e3a2812f1c520a5c332803513d603c44f7409d8022238c0c2871f0006055c00692210e4622bc8d788b110b60614006864708a2190c471809d15e6051404fc6950e89027647186431b7e1a540c2800d19fe1d1467c800b01374c1c67140858b8e002a039c6e90dfa1c0c19b8b9e80e300345e68f6f184901a60068b3b289a2de2027c2151aa5012e005804b009d01462fe816b0349013e041864328621374714812f042e27ac9d585290e8e1b9a025c00b006e1cc4015c0830c8650c46fb84dd15323ef41e189eb0995002e0158593001500ae005804b0056166c2cc8011009e014469086ad02ea2e02028c051138a33aa027c02b1a0e1ab40ba8b7a8097027400540478d120042022c0471dc5002e025802b02ea002c0698ca68017011401581750006012c027806914ca30d45ee8b85030204e445b88bb108220a40398e111c2606143238d270022003422880710bee31c4a42876b1a0e184c0d8820f0812450428985f1001501ce022804f00d230d40c088b1100a00ac0018bdd039650c41119253067a31c407b83cb02f201cc6758387010a408c008904b21761672042c1811162216c2288e2280e708c448b93ac80d3013c02281cb286200ac0ba8069010a088c1188073001a245c3568b3f03021c64458900d0df101ce02780710d5a01140158175167e05e40394085808a00ac0ba8e11030a003403886ad00e73b045c14069805605d405d404f808a00ac0ba8003009e01c4039800d030a088c034868d0d5a3bec5954069808a0614111810c809f0d3402281cb0056000c025804f17ba065c40c88251192102c78381d50d5e1a943518289229231c41e58f430446191c02a85d509d606aa027c045005605d4001804f01e64422027c0451d8200ac0ba800305f62cac5c181971c2223241118f070dae3bea025c085008a00ac0878dd9009e01c437e804b00d2026c47182232496037a04dc04524be22c4402881701be31c45c28c35055a4522025c04b00d301140158dd9021e026c08b8045009e01c492f88b9110a22dc42088b1100a00ac76d810f1bb21bf4203817b0d5a2e0459f8b6f20f63dbc77a81030022088c40985330c8e179c30d845100d212d204dc0d70089012e022810f186a0444022804f0056043c61a81cb28623bec1118e110c8e1754025813b08c207c4085911d006902160018bdd00563764884404d87960ca46b183bb173603fa025c6a3230a1a92022cd2d005605d404d402b8056012c2cc80450345012e022802b009a000c00087610eca01c45848ca917be29b4696819518e6036c0ac4045810a012c583809f03020114006807900e1012e04f81810096011488d80a3144e33ac62e8195017d028e7b3804a813f04e40258045009a2b546df81cc810b012c022804d010a2b540ee8ca7180e040477a86ad0d0a37745ab4085810a027c02580450d5a02e204fc04b008a041a042c04b008a041c022800d00e20bbc03c8de90e4501e645788bb22ae20a47958a3080970114006807100062f747608084808b1634015c04d000600ac0228079194e2f745838c7103b6012c6968f6719d6057418b88068097000c5ee8c71009a329c58381db1df204040254079808a00ac026800300f22ecc56a8c4b013e01c403980a3195202ac075810106b2326a055c04d00e201cc05185931951028e02680031766003434686ad289606e45ab409f808a01e4026802b18962b540be8c9a80f3011403c809f00e614cc0018ab103b602aa04fc07900062ac402281db122202165ed8037221101e6022802b009a01e40428737013e2c2405183fd0e6e06dc123839b21e9028e015804500f2027c58480850e6e056a04fc085219a1b6c369856c810b00ac022807915920c5c0388073013a2c24006868d02ba3a7a03cc1db00f201c40398dc5295e31cc3568b87013e14cc0ed92590d02202203cc1db0d5a01e40428c73014631a2042c3171df2201c11188e31b36027c5c340798d5a) (q (ReplayFast.packedGroup 6 0x2d02034c009188501960048ad880c70024566405d80122c72022c00916fd00fe0048ab680730024580402d80122bd2015c00919f900361db8f1080130024858800d089d008e2c6876a802f4a2c005400d8b220026004823b002e238c0168dbf0002424c0ba805d006e00340118b0300b22bfc6f985d7045a01146f34023801208ec2f1809f1162216c00b8ed12325005e004871f002e008c21a859c8047005c004823b013e22c440b80010e62424c0ba800d0006008c56e8de7243a002c1bf82890155008e0e6800900021cc411d88e300ba1bf410787810d5e0bd43518de709d60b4200bc5e3001300241a6802a8013002447182410462088c011800d027250c40168017004a309437e8039066e1bbc39288af1bb6455c903800a8073002409c800d249a309200bc0092742114400b88091016218445d8496802f00244718223274211440068139005a000c03983370dde3832004c009002e0604458885b100a008c016871f0072088c19b86ef0ac61144811859c807300340118017030222c442d81050c8d005e0068f9d0046034c012400983a600340048b430d5a3112004c02d0012088c94c8023005a00e459b80170906002a01cc0e5005900ae00482231e8600b2011c02b005a00e492f88b1100a008c1a68f6f04460022011c02b0072497c4588805004600b401f800b132e005c1118337067a0c6418d810302f2173483d80111afe0ea422984510c82074413c826d0cd6482c03e8006802f002483d83a9002e11440dd403f805600e492f88b1100a072ca18802d001a000c2e1803f0bae033403280630012088c20d8f5501490196019803106ed018e00680cd02f21d1201fc02b007243943bf40398056008c01681392742114406b811112bd00ae83d800d005a00e4011803f04463d747a1802a807f238c323803f008b11441d4800a8057173400881cb0056002c0228b1b188a0f2c0bc83871afe01a2022c5cd00221a3435683a9155e2d0c22883cb02f20e1c6bf90ba8057019403a87310d2a00aa01fce1100e900e6016800d00720024111803f1e86300201fc0390012088c016800d24a6202c45d88e10e4900e60068023005a060445888af100a216c8d7803918fa52049298b1b0446384c70880111a7a191c2288fa11a3a046c0664039821e00e40068b5a8073003401c86ad169d00e60c088b1100a00b4929802324b2040c45d882901d6205c35687e325ed008e0068f9d00720734044802d000600e40e680230012088c76d924d014900e601691dd115e46bc01f813920f6004403182231c2200e4051834b09ba002c03c804501363182051c0630446384483d801123ba22bc8d7800d00ea002c03c8ef301374c1c82b4079813633e203ac16d0e89018e01f907b002247744588805005a1bf474383370dda1bbc18c806302f2418c07c8cf880c741ec00886ad02f2418c4458b72807f00b400482231e86071405d4039827200b4a0b8fb305123b8c6eb40099c260022016c0a3005a003400180390bc608ec01b805d013e00fc087874500ea002a01cc039021e06040518003007e1ab403c8b228073072ca1880a3005a000c83d803f00220024346823124be22c445d86ad102e20a45938b1f153a018c05e85cd21ce2c8c005849100722c82051c0030e3e055c00680030146060435688b1166a216c6f3845101fd028e00186ad166a01762f180a2805b000c006802d007e000c0ba8f02805b05d4001803f0d3e00b400586fd02ea000c01f907b00223b2445888af10e2455c02e81ce805b4394016800d019a175c12540cda516513c2e781751db6037c3f881cb22fa00cc1189049193e00248f880cd2376097c714915d0de64b1c8eb402d801a000c01f80e123ba22c442d8107001600b42eb81cb22fa4124082c451020900b6001803f005a0382083c6fd23ba22bc8ab85e5116221c442d9265287a39b4192847a80eb22bc8ab88b110e2017403c8074820b11ec2b1800b0a8e46f207fcbcd23262f5a052cf6f24a6029207cc181115e46bc45b888d02720d3423f91e10cba19842c482df04a21eec43240f5852e04ba028c01b09ba27ac028802701222312079d0590499034e09c820f1cbe1abc06940f18b72002a075c2f90811037e0b38e550796356c53c829d125d034e714800a817f07cc52940b980ae06ca04fc1810011020e6d185a31c3501d603a8d8716a901d6041807513be113a041c0031762020c5698ca11ece0732041c17516a901d62f18b54801f003c005407181c22adc5d582b517a9005e04e80090446000c0088075013e22c440280170106009492980711e8630845fc86ad24ca2cec896800a8107088c04f88b1100a494c0348f4318422fe41e481c480d31ef485d863f04e9005e0048223013a01d404f88b1100a494c45791af08ea034c0418efb013a00346128991157a2fe460c83cb15661ef4005801700d1020e006809f1162201492988af235e05ec7b78c2517f2306419b8ab329f6002c2eb85c7035901d604180550012020c31f82230e4e22c405c80fb020603dc4028dbf0022200406986130c4218cc05f8075029e114c9e483a921f2062c28784770be5034e38f809d0b3902fe905880101ee494c319814f20a20cdc9e48319031606643e2878e81070024320808308a20ea4005804b00cb50c48df812f00ca0ec410b89eb0c99) (ReplayFast.packedGroup 6 0x35d47ab818d1e8d003671585a31c61002e031810100f100160058edb000a0062005c00d0d5a071c01d800d002e1ab403485d5000a0144a18800b009200bc00d8031014203dc0c140498796047402b869509b6118403840339c2204fa00bc3cb002e3dac005800500a200eca18800d0d5a02948b2876b2352046402685eb0e0e135c0a591770a7e04fc228802382fa363a00bc01702c60014a18846120fe37dc00c87f104f201ac029853d0099005e01d943104d20f2c0b18056800b05740018049007650c42e9800b001a1ab40dd815708da008c76d8269002e02ac002806902a2057c2ee83411ede023c40185a909f5008e037803b004500360248033001a016c0b18067079602ec02bc41b0c8e11c401a8963010e1aaa019d1ef00ad0036019805b02c6057c024806700ae0f2c05d87ef0cd241ac4b7800d00fe07f202dc05703e60f2c02b87ef00b6136c6fb84610d2a01c68bb86e680b70f2c02b85cf087e012405d805b021600d2033cedb00af012401d80bd0016019c06f805704d201cc06985d5012a005a033c9c30009014602480508033175400c801700af521401d876a8033521401d876b0092006405586ad01a50066024803b037609a40b181510016177400c802b00d2420c38488751196474439c86af00e1006602480190d5a037a00cc00b009209a40a886ad224601ca005c1110015005e7b583cb00b6005c0f8843f0032052c01d94310e3a042c01a86f9088e45da00cd43112c611848bb401780ee0f2ca1880570356005c273808f0796016c27580dd066207f200bc3cb007650c403b80570016005c0b883df215a019c2154017807601dc1e5943100ae06a40d5805b0016005c06580c90032104403d812301d21b9c0b984470896154c2ce407b80761aa41d986f90dce1a8c3328673050900661e5943100ee015c0d48017079606ac06490ad0855005ea18807700ae03144bc8342801700ec075800b010202a405980b5016e00640b78edb134d002e1e580eb0e6a005c03d805b0086002c37b80f5077a0f0401a82eb2021002e0758623001501ee090816502dd005e1e580eb0e6a00ec03b801702ca05bc29486a280ef0f2c14e8f1d077d005e07580430796016c03b843f1136258c01a83c1002e369c0cf40778ed6015e0f381f4808703e40b0816c807701ec010803b009250c4a4280430e921d2c35286a3053e4f040454043891a0f2c03b9191077a0eec14e829f00fe45dc32380c500ae010a03bc32f00ee01fe2308471113501de1978331091a0f2c32381fd00ee0ee405c4077879642a48bb83bf00ee151403f87f0811701ec01083cb053a01fc350875d0eaa0fd439784d7018a023c0f781aa80f7022c38b87430d823f6403d408b879642a4002c591000900ee1e590a920620a74838803b053e3f1c38c832922d604448c883f101163b9c0d6846e81171b1c190808b013101460a680de809301240289189017e057c04b817701e641b204bc0512312039405f816302be00642e783cb05320eec70786f71eea025c1048fbb13f6286c16640e5a6ee02fc194811102a206f443988c902624e0c26686af26ca027c78380e4837b46ac191803f06263d6404bc09706b902fe05f80518532025c2ea948508d61dac209805082df0444075816e837702f435680a48373026c356808880fb01f419c41b7800600fa0dac5990b1a3b6c0018435028e1ab40a241b39c6e38bc6d541b1836206540cc8dc2836336ec0c79074835f065488941ad8a363532008c4af0021069e2598010834b11f400841a3893600420ccc4a10021065e24f8010832b128c0084191895200420c7c4ad0021063625280108317129c0084189893a00420c3c4ab0021061622a8010830314cc008417d88fe00420b9c59f0abd05c62cf860c801716ec005416f8b7a002a0b6c5bf001505ae2e0800a82cf1374005416589be002a0b0c4e1001504ee0b5800a824317e4005411182ce002a07cc55b001503d62ae800a81d7172400540998ba6026206ec3c503d1021e10d808681430f2c73e4053a07e004201ec0530079021e12d80a080eb1c5c1f64071a862457a028cfcd060900fe090803f02f604ec0ca8df500e201d407a80eb00a20382038c121007e05ec09d81951bea03740058087018e01c2043c03f02f604ec09081951bea037400588711102021c06380e0810f044404380f9121a00fa043c13b086a038407a808700e900fe01f815782ea04ea075c00b01d604ec0ba803f204e0442028c5cd09ba1d144cf8b9500a103d609d812102ae06540758175007e05f4088405181ea014401a415b81fe076c066407d862e0c5403e4159902e20149298a8f25ed00de01b813e8013002476f4071801201c20a6c009068d007e004801e824b0024092414780120fba0a2c00904f504fe0048190827700247cb41398012425209bc009051d04be0049182824300244be411f801224fa08dc00919c904660048d1a822f0024637411380123442088c00917a904360048c4c820f0024588410580122c6207fc009155903e60048bb681d700245d540e58012308a06fc00916ed035e0048b9081a700245c640cd80122d6205ec009172502ee00489448157002469b40a580123502051c00918fd027e0048d00813700245a64089801231ea03ec00917fd01e60048c6480eb00245fa40738012)))) (q (q (ReplayFast.packedGroup 6 0x191c00381bb0bd6004c3578d45118e21c42d284cd09f613dc0058e3480270004004802b023202b40078007037617ac38386a3099a04b443a88d4800f001432380ad0b9a00843b092bb000e1a9415e8756800f000c01f80050c8e088c3208685000200240158119015a003c2a486af0d8209b409f85970e1605f402a81d104f2001c2be8585100607e443540078002046401585ed0bd243e486b80071c0206140e44005800200240158119015a003c2e6943108a2464c42c91b5000a133426b84e3025a3c9c2eb80a500421d8402888dd16c218e2002c001023211440158467232621648ab8009015a003c2e686a30d521abc00980051a8a0294001802125761d0c01f8145075604fca1c88dd02fa3d7a009c6a30d520bb4000811908a200ac233919310b246bc2308009015a003ca00834b0c8600bc10f8173247239cc09f802102fa2acc0dd400f801e059c00981bb0d46114438386af232621648ab873a8027059c35186a905da0214323803b09f65004005c005238500260ba9431000200ac56e8003020a0224029803e8003004c0048613286237d400f801b000202140b387350d461aa4021803501ea03c42948747008100060098003007e05d456e80090052000403c800b00c600cc7ee886310b6028c40588810c2e543c2eb810d284601f2000c0090052000480c811b0026002401480012032000c01f81750a9600e40958108800300a40098003007e05d456e8009099a1aa41448001103620249b981530b4600b485c84510c8e088c01340018052004c0ba800910c2221430b861b0bba16840008de70e5e11442b1809f005a462c0ed81cc806701e4005943c8053002483d8180804f494c005833c8037006c009401f80b6006e3988000802706dc35680090c2641ec00d8027021e037c009813f005202f4246839501fe033c00f8044805329dc02240138d5a009c0878073062a002419a80df0026384434a8e990376088c2288f6f1f1a200c4048147236a21842ea916707a207c4101804a804f1ab406f800900521ab436f8003006e05ec01f8005004e026c83d81250f4215241ac813f01f6040c385817d006500de01f80cd01fe0dec0924029836e1ab406680df001200a40dc800502b604e40928dfb081d00a635680cd001200a40ad81391cb500a61ce817b004e00a43d0813e80530e7400486ad0052088c11e9253099a059c40191b5228a0112014c6ad01be002430986471c26114400d8045002b464c240801080131ab4004817b000a05d406980df023e026c1b38edb000600fc18b8027001e00542a581250b2e123c6c6807501f6040c09f817d0e1600cc01482230c8e114407e88a0805305ec0028edb000600fc01386ad019a026ca189253269e202403988611b0a00a2019c047062e1ab408f86d30dbe213c31e863b033a06843f2878d04524a9c92981a710862022013c6ad013606ec0138819103a46ac46692531e62088c01940278d5a06ec066809b25ee0e8414486a90336059c0aa803720f6009a01bc1bb0512066c35680cd013601cc01b8179027d00de14486a909ae1a94356864b0e0a01b4971825f27f20a3417c82230f3a024c74e402785121aa426683170d5a04547838fdf0faa232c36f889700be17bc0d28514801350c40048027079e000c01f8add2446015c012402780121ab4069867d0b9a06d424886ad013600fc06f80ff01de0112004c6ad001206dc09c80df024a009c759817900e5009e356800901a604fc3568169036e04e419a80df024a009c05e8021001e276c2cb904b02fa060c797838700e5009e38587370d621b9c26681671e4e17ac77b4009836e50c40048add006e009c02bc10701b2014e02980610109009ea188add004e00dc2e6805700c6019409b805d062e08ec03386a30d521abc144873f0bd600e2033c64709d6056416888230325016e7df82330961015e56e943100a6028ca1880530202152c02b84cd00ce088c32384510ad2016c42c4067867a200c02dd1b51e4e045a02bd43100a61a8c3578ed10202152c2b4885910c6455c4058339022e1ba47e5404388c2469c83f40278b9a37d40b390df0d461aa414b8043004e134c07c8034804f173407a813b01e2009c04889f680a737d4a4080611006059c91d86a905120a5c9b981510087010c0b680f5006900de56e809f039a00b403c80db006d00260638add066a0094089800900a6152440488611da215a2029c009038100460be8047002101463b080210eaa04bc844404d8716465c0268e0900a2441c0cb804921fe138c02981330d45014e71c85990e5e50bc07340519c721cbc1c58599011a444c0c890ff26b2479c05b80e6809b0e2ca18804d0092014c7008e05031601446ff4053a8620e2c0c3818f21f6440c028c44301ce124a026ce390e5e16641c594c9009a0234700818721f213c475c8053018602c402880e30621014e0c390f909e23ae47278051a1ae0acc479404d8b320e2c8cb8ed5277e06240c68dff1c0e13c42718d511c060134029805900a215fc6cc8d89109a05040a1879f1ad6364c6da40538c9e194c705800705e23bba028c0590bd637b2026c4e31c06381c38a864b087a143c23a867f0492133c424922d090a070c6fe4049809206340cc8e04809306bc704403b810a059c27b401b81ae06040694019a03e44f42d1913a802f) (q (ReplayFast.packedGroup 5 0x114401940178002043c0158027000a1a7400d8451002e2c6c01a8c44802f0004011801b23ce114409a869d0006052400c802b002600bc69a8d13002b011c0be8f4a8027000c0ea8005030230c400a40119f3a001c00b905680070084000801d000e004400c802b0ece28cc67f80270046000c67185e1003e163c009810f080e1a7482586431f7a013c0d88285060e48cc72b83cd078a3db4217808524a2080488c817f260a3b2a00fc007005633fc2f0802319f2043c610870d2985007600080070ece28cc00890570002000c00880070ece28cc0158f9d002f001c011801f1de5004e00380230056009c5798af715e2007c57540118002000c3b38a33004600ac013802928ae1bec0088015162a2bfc0098b1a802b009c0c083270046009c00a86ad155500460008003002200a4a2b86fb0ece28cc087802300560014515904110b60c54440801703021ab430b8b3d0bc22d0a00bcc45187e004c61640118446003e01486428007000400380190056009c0028407005e0094473869d215e1bec008800f0ad621648d78003029e04a4019810f0032008c00286ef062a30a460785888007000401780070032009434e8011001e15ac42c91af021e42bca1886fb0056009c20388e7004600140018d95003a124c17181b1044600f482080d50dde0c546148c0f14861622007c023004e000c00384510316064400790f71af10046000869d005e043c0118027002e00741718223004200ac01384070032239c0038025005e043c01180050ad6410442f8315108230a461d80111879005e011802d002e3d5c6ba91e7030e3cfa01cc4510c8100de3568b8a806b0c54019cf7f208100be0da802b004e00140038407004a0404473402d8002006c271802b005a3f24373402d8002009c00d84ef1e4a1b2a00ec003000e00740178126805752ac00040298d3a0002013d4530001001683d8004804744440004005800244440028135000100160018007000a2f145e48bcb00462f3400f801901c1008e52d8000800b000452d80050043114400d401f830229da00dc0010d3a1902002c0030032001407040198b320002002c00500062f5c5f98bef03020052002c003000a241c0eb40058d5e001435140138bc2008a007c00f031e062c0cc8e18801f003c71081a31c4d003600980190036007c0c3800d1b51007e89385a3201d006e0c7818b0105006600c818f0316387a00cce31030e44aa009c1b30d36064400c400f832206548924009809238040248009220d002e00087130d223d3c74b4009831e440a000c001000f164404e4005899a39a40b340018002002401581190a9202b42e6800f000a) (ReplayFast.packedGroup 3 0x53a001c0d1000500060268000802f29a400040159d160002009c7130001000e00183108023000c7b4400787360002002c0b10182029a001c001072e00042cd8019000e0014012802b000607540088ce326fe33fa008c001026a00640038005004a00ac00840058002000c0a480230d3a001400a8059008e004c0178f348027000400281350d3a00e4009401580021a7400b800303aa00740008005026a1a7400181490032008c01780371d220052002c0010d3a000c013801703aa043c00c802b000a101c00d801d11ce30f418a8f7f067500762f08619110225fc320401b80021a740878027000a2bfc61683150036))) (q (ReplayFast.packedGroup 2 0x50c4002848f26b200c4225813d1b7a05ac76a800c800741ec00780290032000c009801700161cbc130801d1daa02346fb9073002a006c20d401d800600748bc800b0cea1a8a00ec0290011000e014801d0012003c11d8029003202bc001401d801e08ec01481e1092a00441424003800620da00dd2c3130e) (q (ReplayFast.packedGroup 1 0xa6a001c0190052001483d800b0006004472780088007000c09e80ed28fa0014142800d281a0052006c04f0509002e76a8008800b000c9e4907b22f2) (ReplayFast.packedGroup 0 0x7000641ec01480008007000c11d8e110052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38322 : (runProg 6 (evenMask 217) (s38322,get4 s38322 0) p38322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h31 h46 h54 h64 h68 h76 h84 h102 h107 h108 h114 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38322 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7355 u28 28),(R u1 Z4 1)⟩,⟨Z804,Z4482,Z804,Z804⟩,⟨Z1603,Z5430,Z1603,Z1603⟩,⟨Z2437,(R (R Z6841 u28 28) u68 68),Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R (R Z7522 u28 28) u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z4670,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1779,Z5588,Z1779,Z1779⟩,⟨Z2664,Z6929,Z2664,Z2664⟩⟩,⟨⟨Z459,Z4094,(R Z7748 u28 28),Z459⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5027 u107 107),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u7 Z1981 7),Z5788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z7075,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4311,Z657,Z657⟩,⟨(R u84 Z1425 84),Z5285,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2208,(R Z6750 u68 68),Z2208,Z2208⟩,⟨Z3333,Z7200,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3614,Z7396,(R u65 Z24 65)⟩,⟨(R Z859 u113 113),(R Z4555 u107 107),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1642,(R Z5470 u120 120),Z1642,Z1642⟩,⟨(R u108 Z2485 108),(R Z6861 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨Z1070,Z4925,Z1070,Z1070⟩,⟨Z1824,(R Z5623 u107 107),Z1824,Z1824⟩,⟨(R u117 Z2761 117),Z6964,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z483,Z4202,(R Z7789 u31 31),Z483⟩,⟨(R u121 Z1265 121),Z5194,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R Z5820 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7111,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z695,Z4351,Z695,Z695⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5328,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2306,(R (R Z6770 u31 31) u68 68),Z2306,Z2306⟩,⟨Z3382,(R Z7249 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7424 u28 28),(R u1 Z40 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4587,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u1 Z1675 1),Z5501,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6887,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3875,(R Z7645 u28 28),(R u71 Z331 71)⟩,⟨Z1110,Z4959,Z1110,Z1110⟩,⟨(R u108 Z1852 108),(R Z5678 u107 107),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u117 Z2862 117),(R Z7002 u31 31),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4246,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1331,Z5220,Z1331,Z1331⟩,⟨(R u102 Z2069 102),(R Z5872 u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3242,Z7149,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z736 71),Z4394,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1498 u125 125),Z5361,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6790 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R Z7455 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z4630,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z5546,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨Z2637,(R Z6907 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z402 1),(R Z3963 u120 120),Z7707,(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),Z4995,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1914 117),(R Z5756 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2897,Z7045,Z2897,Z2897⟩⟩,⟨⟨Z629,(R Z4279 u107 107),Z629,Z629⟩,⟨Z1373,Z5250,Z1373,Z1373⟩,⟨Z2136,(R Z6732 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3293 126),(R Z7178 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4438,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1583,Z5396,Z1583,Z1583⟩,⟨Z2407,(R (R Z6819 u28 28) u68 68),Z2407,Z2407⟩,⟨Z3489,Z7320,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,(R Z7361 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4487,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5444,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2449 u107 107),(R (R Z6846 u28 28) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3764,Z7547,(R (R Z270 u8 8) u38 38)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1790,Z5596,Z1790,Z1790⟩,⟨Z2672,(R Z6936 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R Z464 u12 12),(R Z4110 u120 120),(R Z7753 u28 28),(R Z464 u12 12)⟩,⟨(R u84 Z1219 84),Z5034,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),(R Z5794 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z7082,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4319,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),Z5291,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2213 u44 44),(R (R Z6754 u28 28) u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7402 u31 31),(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4561,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1652,(R Z5474 u107 107),Z1652,Z1652⟩,⟨Z2489,(R Z6868 u68 68),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z318 71),Z3840,(R Z7602 u31 31),(R u71 Z318 71)⟩,⟨(R u54 Z1080 54),Z4930,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6969,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z493,Z4213,Z7806,Z493⟩,⟨(R u121 Z1274 121),(R Z5199 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z5830,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3114 108),Z7122,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z701,Z4363,Z701,Z701⟩,⟨Z1474,(R Z5337 u120 120),Z1474,Z1474⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6774 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,(R Z7254 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7439,(R u1 Z44 1)⟩,⟨Z917,(R Z4595 u107 107),Z917,Z917⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6891 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R Z7654 u31 31),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),Z4971,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z1861 108),Z5685,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u117 Z2866 117),Z7017,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4254,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1339 u122 122),Z5227,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2086 57),(R Z6716 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3246,Z7155,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z745 71),Z4414,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z5377,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),(R Z6801 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,Z7285,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3719,Z7461,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z997 84),Z4642,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u114 Z1752 114),(R Z5551 u107 107),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z6911,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z4059,Z7718,(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5001,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1955 102),Z5763,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2941 57),Z7054,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z637,Z4286,Z637,Z637⟩,⟨Z1379,Z5256,Z1379,Z1379⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6737 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z7183,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z788,Z4443,Z788,Z788⟩,⟨Z1588,Z5402,Z1588,Z1588⟩,⟨Z2412,(R Z6827 u68 68),Z2412,Z2412⟩,⟨Z3500,Z7327,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z7375,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z4502 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,Z5449,Z1633,Z1633⟩,⟨(R Z2453 u107 107),(R (R Z6850 u31 31) u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u102 Z289 102),Z3799,(R Z7578 u28 28),(R u102 Z289 102)⟩,⟨Z1051,Z4707,Z1051,Z1051⟩,⟨Z1814,Z5610,Z1814,Z1814⟩,⟨(R u114 Z2694 114),Z6943,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z472,Z4116,(R Z7760 u28 28),Z472⟩,⟨(R Z1232 u120 120),Z5040,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z7092,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z681,Z4332,Z681,Z681⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5310 u120 120),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6758 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3355,Z7224,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7412,(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4570,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1656,(R Z5480 u107 107),Z1656,Z1656⟩,⟨(R u108 Z2497 108),(R Z6875 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3859,Z7615,(R u71 Z322 71)⟩,⟨(R u54 Z1089 54),Z4944,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1842 u44 44),Z5667,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2830,Z6985,Z2830,Z2830⟩⟩,⟨⟨(R Z515 u12 12),(R Z4219 u107 107),Z7820,(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5205 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5837,Z2038,Z2038⟩,⟨(R u126 Z3203 126),(R Z7132 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z705,Z4374,Z705,Z705⟩,⟨Z1481,(R Z5343 u107 107),Z1481,Z1481⟩,⟨Z2330,(R Z6781 u68 68),Z2330,Z2330⟩,⟨Z3415,(R Z7262 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7445 u28 28),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R (R Z4611 u107 107) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,(R Z5523 u107 107),Z1712,Z1712⟩,⟨Z2620,Z6895,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),Z3919,Z7671,(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),Z4981,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5692,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u54 Z2881 54),Z7029,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z599,Z4262,Z599,Z599⟩,⟨Z1361,Z5235,Z1361,Z1361⟩,⟨(R u57 Z2097 57),(R (R Z6721 u28 28) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3256,Z7160,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z751 71),Z4422,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1542 126),(R Z5385 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6809 u31 31) u68 68),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z7469,Z194⟩,⟨(R u84 Z1003 84),Z4647,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u114 (R u102 Z1757 102) 114),(R Z5563 u120 120),(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,⟨Z2656,Z6916,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),Z4071,(R (R Z7735 u28 28) u31 31),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1963 102),Z5769,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7061,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z646,(R Z4301 u120 120),Z646,Z646⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨(R u108 Z2173 108),(R Z6741 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z796 76),(R Z4459 u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1592,(R Z5415 u120 120),Z1592,Z1592⟩,⟨Z2420,(R Z6832 u68 68),Z2420,Z2420⟩,⟨Z3506,Z7336,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7381,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4508,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,(R Z5464 u107 107),Z1638,Z1638⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6856 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z294,Z3824,(R Z7589 u28 28),Z294⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨(R u84 Z2701 84),Z6954,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z479 76),Z4191,(R Z7776 u31 31),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),(R Z5054 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2010 71),(R Z5810 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3057 121),Z7100,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z686,Z4339,Z686,Z686⟩,⟨(R u76 Z1439 76),Z5319,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6764 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7416,(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z4579 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),Z5487,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,(R Z6882 u68 68),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z327 71),Z3863,Z7625,(R u71 Z327 71)⟩,⟨Z1104,Z4952,Z1104,Z1104⟩,⟨(R u108 Z1846 108),(R Z5672 u107 107),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2848 u53 53),(R Z6994 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z522 76),Z4227,Z7831,(R u76 Z522 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5210,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z5851 u120 120),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7140 u31 31),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4386 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,(R Z5354 u107 107),Z1490,Z1490⟩,⟨(R Z2342 u125 125),(R Z6785 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z7269,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R Z7450 u28 28),Z88⟩,⟨(R u84 Z944 84),(R Z4619 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5530,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2629,Z6900,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z392 1),(R Z3939 u107 107),(R Z7694 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z4989,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1902 102),(R Z5705 u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2888,Z7039,Z2888,Z2888⟩⟩,⟨⟨Z620,Z4268,Z620,Z620⟩,⟨(R Z1365 u28 28),Z5245,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6726 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3260 u125 125),Z7166,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z768,Z4432,Z768,Z768⟩,⟨Z1547,Z5390,Z1547,Z1547⟩,⟨Z2402,(R Z6813 u68 68),Z2402,Z2402⟩,⟨Z3471,Z7300,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3752,Z7480,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1011 84),(R Z4662 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1768,Z5579,Z1768,Z1768⟩,⟨(R Z2660 u113 113),(R Z6922 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z446,(R Z4086 u107 107),(R Z7741 u28 28),Z446⟩,⟨Z1191,(R Z5021 u107 107),Z1191,Z1191⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5780 u120 120),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7068,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,Z4306,Z651,Z651⟩,⟨Z1392,Z5276,Z1392,Z1392⟩,⟨Z2202,(R Z6746 u68 68),Z2202,Z2202⟩,⟨Z3325,Z7195,Z3325,Z3325⟩⟩,⟨⟨Z800,Z4467,Z800,Z800⟩,⟨Z1598,Z5421,Z1598,Z1598⟩,⟨Z2429,(R Z6837 u68 68),Z2429,Z2429⟩,⟨Z3524,(R Z7343 u28 28),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z7356 u28 28),(R u1 Z5 1)⟩,⟨Z808,Z4483,Z808,Z808⟩,⟨Z1604,Z5431,Z1604,Z1604⟩,⟨Z2441,(R (R Z6842 u28 28) u68 68),Z2441,Z2441⟩⟩,⟨⟨Z247,Z3760,(R Z7524 u28 28),Z247⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4671,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1782,(R Z5589 u107 107),Z1782,Z1782⟩,⟨(R Z2665 u113 113),Z6932,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z460,Z4095,(R Z7749 u28 28),Z460⟩,⟨(R u84 Z1209 84),(R Z5028 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1984 7),(R Z5789 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7077,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4314,Z663,Z663⟩,⟨(R u76 Z1426 76),Z5287,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2209,(R Z6751 u68 68),Z2209,Z2209⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,Z7398,(R u65 Z25 65)⟩,⟨Z864,Z4558,Z864,Z864⟩,⟨Z1643,Z5471,Z1643,Z1643⟩,⟨(R u108 Z2486 108),(R Z6864 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3835,(R Z7595 u28 28),(R u7 Z315 7)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨Z1825,Z5625,Z1825,Z1825⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6965,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z484,Z4203,Z7800,Z484⟩,⟨(R u121 Z1268 121),Z5195,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7113,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z696,(R Z4358 u120 120),Z696,Z696⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5330,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2310,(R Z6771 u68 68),Z2310,Z2310⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,Z7427,(R u1 Z41 1)⟩,⟨(R u114 Z908 114),(R Z4590 u107 107),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1689 65),(R Z5506 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6888,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3880,(R Z7646 u28 28),(R u71 Z332 71)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨(R u108 Z1855 108),(R Z5679 u107 107),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u117 Z2863 117),(R Z7003 u31 31),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4247,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1336 u122 122),Z5221,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u102 Z2071 102),(R Z6713 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3243,Z7150,Z3243,Z3243⟩⟩,⟨⟨(R u71 Z739 71),Z4402,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z5362,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6791 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7276,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R Z7456 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z4631,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u114 Z1746 114),(R Z5548 u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2638,(R Z6908 u31 31),Z2638,Z2638⟩⟩,⟨⟨(R u65 Z415 65),Z3967,Z7709,(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z4997,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1951 102),(R (R Z5758 u107 107) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2903 u64 64),Z7046,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z631,Z4282,Z631,Z631⟩,⟨Z1374,Z5251,Z1374,Z1374⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6733 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z7179 u31 31),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4439,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1584,Z5398,Z1584,Z1584⟩,⟨Z2408,(R Z6821 u68 68),Z2408,Z2408⟩,⟨Z3491,(R Z7322 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R Z7367 u31 31),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z4494,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5445 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2450 u107 107),(R (R Z6847 u28 28) u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z284,Z3784,Z7550,Z284⟩,⟨Z1044,Z4703,Z1044,Z1044⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨Z2674,(R Z6937 u31 31),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z467 76),(R Z4111 u120 120),(R Z7754 u28 28),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),Z5035,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),(R Z5795 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7084,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4322,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1430 76),Z5293,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2279 108),(R (R Z6755 u31 31) u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3351,Z7219,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7404,(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u50 50),Z4562,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1653,(R Z5476 u107 107),Z1653,Z1653⟩,⟨(R u108 Z2491 108),(R Z6869 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3841,Z7607,(R u71 Z319 71)⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨Z1834,Z5645,Z1834,Z1834⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6972 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z509,Z4214,Z7809,Z509⟩,⟨(R u121 Z1276 121),Z5200,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨(R u108 Z3117 108),Z7123,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z702,Z4366,Z702,Z702⟩,⟨Z1475,Z5338,Z1475,Z1475⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6777 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R Z7255 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7441,(R u1 Z45 1)⟩,⟨Z928,(R Z4602 u107 107),Z928,Z928⟩,⟨(R u65 Z1700 65),Z5513,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6892 u31 31),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z3885,(R Z7657 u31 31),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),Z4972,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1867 u68 68),Z5686,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2869,Z7019,Z2869,Z2869⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4255,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1340 u122 122),Z5228,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2089 57),(R Z6718 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3247,Z7156,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z746 71),Z4415,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),(R Z5379 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),(R Z6806 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z7290,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3721,Z7463,(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z998 84),Z4643,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u114 Z1754 114),(R Z5554 u107 107),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2647,Z6912,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),Z4062,Z7724,(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z5012 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1957 102),(R Z5765 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z638,Z4288,Z638,Z638⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6738 u28 28) u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3315 u120 120),Z7185,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u76 Z790 76),Z4450,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1589,(R Z5409 u120 120),Z1589,Z1589⟩,⟨Z2413,(R (R Z6829 u28 28) u68 68),Z2413,Z2413⟩,⟨Z3501,Z7332,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,Z7377,(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z4503 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,(R Z5451 u120 120),Z1634,Z1634⟩,⟨Z2454,(R (R Z6851 u31 31) u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u102 Z291 102),Z3818,Z7583,(R u102 Z291 102)⟩,⟨(R u117 Z1053 117),(R Z4722 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1815 u107 107),Z5612,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u114 Z2695 114),Z6944,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z473,Z4118,(R Z7761 u28 28),Z473⟩,⟨Z1235,Z5041,Z1235,Z1235⟩,⟨(R u7 Z1997 7),(R Z5801 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7096,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R Z4334 u107 107),Z683,Z683⟩,⟨(R u76 Z1436 76),Z5312,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6759 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3357,Z7225,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R u114 Z897 114),Z4571,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1657,Z5481,Z1657,Z1657⟩,⟨(R u108 Z2498 108),(R Z6876 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z324 71),Z3860,Z7616,(R u71 Z324 71)⟩,⟨(R u54 Z1092 54),Z4945,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1843 u44 44),(R Z5669 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2832,Z6987,Z2832,Z2832⟩⟩,⟨⟨(R Z518 u12 12),Z4223,Z7821,(R Z518 u12 12)⟩,⟨Z1282,Z5206,Z1282,Z1282⟩,⟨Z2047,Z5845,Z2047,Z2047⟩,⟨(R u126 Z3209 126),(R Z7134 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4375,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z5344,Z1484,Z1484⟩,⟨Z2332,(R Z6782 u68 68),Z2332,Z2332⟩,⟨Z3417,(R Z7263 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R Z7446 u28 28),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4614 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1714,Z5524,Z1714,Z1714⟩,⟨Z2623,Z6896,Z2623,Z2623⟩⟩,⟨⟨(R Z386 u68 68),Z3923,Z7680,(R Z386 u68 68)⟩,⟨Z1129,(R Z4982 u107 107),Z1129,Z1129⟩,⟨(R Z1897 u53 53),(R Z5699 u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u54 Z2882 54),Z7030,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z609,Z4263,Z609,Z609⟩,⟨(R (R Z1362 u28 28) u31 31),Z5237,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u57 Z2099 57),(R Z6723 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3257,Z7161,Z3257,Z3257⟩⟩,⟨⟨Z754,Z4424,Z754,Z754⟩,⟨(R u126 Z1544 126),(R (R Z5387 u107 107) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z6810 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,Z7471,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1005 84),Z4648,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u114 Z1758 114),Z5564,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2657,Z6918,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z431 65),Z4074,(R (R Z7736 u28 28) u31 31),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5018 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1965 102),(R Z5771 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2956 121),Z7063,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,(R Z4302 u120 120),Z647,Z647⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R u108 Z2177 108),(R Z6742 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z797 76),Z4462,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1594,(R Z5416 u120 120),Z1594,Z1594⟩,⟨Z2423,(R Z6833 u68 68),Z2423,Z2423⟩,⟨Z3517,Z7337,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7386,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1639,Z5465,Z1639,Z1639⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6857 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3825,(R Z7590 u28 28),(R u7 Z308 7)⟩,⟨(R u117 Z1062 117),Z4731,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1819,(R Z5617 u107 107),Z1819,Z1819⟩,⟨(R u84 Z2702 84),(R Z6961 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z480 76),Z4194,(R Z7777 u31 31),(R u76 Z480 76)⟩,⟨(R u57 Z1245 57),(R Z5055 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2012 71),(R (R Z5814 u107 107) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z7102,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z687,Z4342,Z687,Z687⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5322,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6766 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7418,(R u1 Z37 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4582,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u1 Z1666 1),Z5489,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3864,Z7630,(R u71 Z328 71)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨Z1847,(R Z5673 u107 107),Z1847,Z1847⟩,⟨(R Z2849 u53 53),(R Z6995 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u76 Z525 76),Z4235,Z7835,(R u76 Z525 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5212,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2055 u8 8),(R Z5866 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7143 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4387 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1495 u125 125),Z5355,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),(R Z6786 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7270,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7451 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z4622,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1739 102),Z5531,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2632,Z6902,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z395 1),Z3943,(R Z7698 u31 31),(R u1 Z395 1)⟩,⟨(R u7 Z1141 7),Z4992,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5706 u120 120),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u54 Z2890 54),Z7040,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z621,Z4274,Z621,Z621⟩,⟨(R (R Z1366 u28 28) u31 31),Z5246,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u121 Z2126 121),(R Z6728 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3261 u125 125),Z7170,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z774,(R Z4434 u107 107),Z774,Z774⟩,⟨Z1580,Z5392,Z1580,Z1580⟩,⟨Z2403,(R Z6815 u68 68),Z2403,Z2403⟩,⟨Z3472,Z7301,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,Z7481,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1014 84),(R Z4663 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1770,(R Z5584 u120 120),Z1770,Z1770⟩,⟨(R Z2661 u113 113),(R Z6923 u31 31),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z450,(R Z4087 u107 107),(R Z7743 u28 28),Z450⟩,⟨Z1197,(R Z5022 u107 107),Z1197,Z1197⟩,⟨(R (R u102 Z1975 102) u118 118),Z5781,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3018,Z7069,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4307,Z652,Z652⟩,⟨Z1393,(R Z5277 u107 107),Z1393,Z1393⟩,⟨Z2204,(R Z6747 u68 68),Z2204,Z2204⟩,⟨Z3326,Z7196,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z801 76),Z4474,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1600,Z5423,Z1600,Z1600⟩,⟨Z2430,(R Z6838 u68 68),Z2430,Z2430⟩,⟨Z3545,Z7346,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7357 u28 28),(R u1 Z6 1)⟩,⟨Z811,Z4484,Z811,Z811⟩,⟨Z1605,Z5433,Z1605,Z1605⟩,⟨Z2443,(R (R Z6843 u28 28) u68 68),Z2443,Z2443⟩⟩,⟨⟨(R Z268 u8 8),Z3762,(R Z7526 u28 28),(R Z268 u8 8)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4698 u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1787,Z5591,Z1787,Z1787⟩,⟨Z2666,Z6933,Z2666,Z2666⟩⟩,⟨⟨(R Z461 u12 12),Z4102,(R Z7751 u28 28),(R Z461 u12 12)⟩,⟨Z1210,Z5029,Z1210,Z1210⟩,⟨(R u7 Z1986 7),(R Z5791 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z7079,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4315,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1427,(R Z5289 u120 120),Z1427,Z1427⟩,⟨(R Z2210 u44 44),(R Z6752 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,Z7399,(R u65 Z26 65)⟩,⟨Z869,Z4559,Z869,Z869⟩,⟨Z1646,Z5472,Z1646,Z1646⟩,⟨(R u108 Z2487 108),(R Z6866 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3837,(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨Z1077,(R Z4928 u107 107),Z1077,Z1077⟩,⟨Z1828,Z5627,Z1828,Z1828⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6966,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z485,Z4206,Z7801,Z485⟩,⟨(R u121 Z1270 121),Z5196,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z5822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7120,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z699,(R Z4359 u120 120),Z699,Z699⟩,⟨(R (R Z1472 u30 30) u61 61),Z5332,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6772 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z7251 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7432,(R u1 Z42 1)⟩,⟨(R u114 Z909 114),(R Z4591 u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u65 Z1692 65),(R Z5507 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6889,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3881,(R Z7647 u28 28),(R u71 Z333 71)⟩,⟨Z1116,(R Z4963 u120 120),Z1116,Z1116⟩,⟨Z1856,Z5680,Z1856,Z1856⟩,⟨(R u117 Z2864 117),(R Z7004 u31 31),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4248,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1337 u122 122),Z5223,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2081 u120 120),(R Z6714 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3244,Z7152,Z3244,Z3244⟩⟩,⟨⟨(R u71 Z740 71),Z4403,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),(R Z5373 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2380 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7278,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R Z7459 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4637 u120 120),Z958,Z958⟩,⟨(R u102 Z1749 102),Z5549,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2644,Z6909,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z418 65),Z4055,Z7713,(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z4999 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1952 102),(R Z5759 u107 107),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z632,Z4283,Z632,Z632⟩,⟨Z1375,Z5253,Z1375,Z1375⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6734 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7180,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4440,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1585,(R Z5400 u120 120),Z1585,Z1585⟩,⟨Z2409,(R Z6822 u68 68),Z2409,Z2409⟩,⟨Z3495,Z7325,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,Z7370,(R u1 Z14 1)⟩,⟨(R u1 Z821 1),Z4495,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5446,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2451,(R (R Z6848 u31 31) u68 68),Z2451,Z2451⟩⟩,⟨⟨Z287,Z3789,Z7559,Z287⟩,⟨(R Z1046 u53 53),Z4704,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1803,(R Z5608 u107 107),Z1803,Z1803⟩,⟨Z2683,Z6939,Z2683,Z2683⟩⟩,⟨⟨(R u76 Z469 76),Z4114,(R Z7757 u28 28),(R u76 Z469 76)⟩,⟨Z1222,Z5037,Z1222,Z1222⟩,⟨(R u7 Z1993 7),(R Z5797 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z7088,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,Z4324,Z679,Z679⟩,⟨(R u84 Z1431 84),Z5296,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6756 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7406,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z4563,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1654,(R (R Z5478 u107 107) u120 120),Z1654,Z1654⟩,⟨(R u108 Z2493 108),(R Z6871 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3854,Z7609,(R u71 Z320 71)⟩,⟨(R u54 Z1083 54),Z4935,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1837,(R Z5663 u107 107),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6975,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z512,Z4215,Z7810,Z512⟩,⟨(R u121 Z1277 121),Z5201,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2035,(R Z5835 u120 120),Z2035,Z2035⟩,⟨(R Z3119 u122 122),Z7126,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z703,Z4367,Z703,Z703⟩,⟨Z1476,Z5340,Z1476,Z1476⟩,⟨(R Z2321 u61 61),(R Z6779 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,(R Z7258 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z7442,(R u65 Z66 65)⟩,⟨Z932,(R Z4603 u107 107),Z932,Z932⟩,⟨(R u65 Z1703 65),Z5519,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,Z6893,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z368 71),Z3886,Z7667,(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),Z4977,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1871,(R Z5690 u120 120),Z1871,Z1871⟩,⟨(R Z2876 u120 120),Z7020,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4258,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R u57 Z2091 57),(R Z6719 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3254,Z7157,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z748 71),Z4418,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),Z5381,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6807 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3452,Z7292,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3722,Z7465,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1000 84),Z4644,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u114 (R u102 Z1755 102) 114),(R (R Z5556 u107 107) u120 120),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨Z2648,Z6914,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z427 65),Z4063,Z7725,(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5013,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1959 102),Z5766,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2946 57),(R Z7058 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z641,Z4294,Z641,Z641⟩,⟨Z1385,(R Z5268 u107 107),Z1385,Z1385⟩,⟨(R u108 Z2164 108),(R (R Z6739 u31 31) u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3317,Z7188,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z791 76),Z4451,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1590,Z5410,Z1590,Z1590⟩,⟨Z2414,(R (R Z6830 u31 31) u68 68),Z2414,Z2414⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7378,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4504 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,Z5452,Z1635,Z1635⟩,⟨Z2463,(R (R Z6853 u31 31) u68 68),Z2463,Z2463⟩⟩,⟨⟨(R u102 Z292 102),Z3821,Z7585,(R u102 Z292 102)⟩,⟨Z1054,(R Z4723 u120 120),Z1054,Z1054⟩,⟨(R Z1816 u107 107),(R Z5614 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6945,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u76 Z477 76),Z4119,(R Z7766 u28 28),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R Z5048 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1998,(R (R Z5808 u107 107) u120 120),Z1998,Z1998⟩,⟨(R u121 Z3048 121),(R Z7097 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z684,(R Z4335 u107 107),Z684,Z684⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5313,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2285 108),(R Z6761 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3359,Z7231,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7414 u31 31),(R u65 Z34 65)⟩,⟨(R u114 Z899 114),(R Z4577 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1658,(R Z5485 u120 120),Z1658,Z1658⟩,⟨(R u108 Z2499 108),(R Z6877 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z325 71),Z3861,Z7618,(R u71 Z325 71)⟩,⟨(R u54 Z1095 54),(R Z4949 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1844 u44 44),Z5670,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2833,Z6989,Z2833,Z2833⟩⟩,⟨⟨Z519,Z4224,Z7825,Z519⟩,⟨Z1288,Z5207,Z1288,Z1288⟩,⟨(R (R Z2052 u8 8) u38 38),Z5846,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7135 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4382,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,(R Z5349 u120 120),Z1485,Z1485⟩,⟨Z2334,(R (R Z6783 u28 28) u68 68),Z2334,Z2334⟩,⟨Z3422,Z7265,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R Z7447 u28 28),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R Z4615 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1727,Z5525,Z1727,Z1727⟩,⟨Z2625,Z6898,Z2625,Z2625⟩⟩,⟨⟨Z387,Z3927,(R Z7689 u28 28),Z387⟩,⟨(R u7 Z1132 7),Z4983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1899 102),Z5700,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2884,Z7034,Z2884,Z2884⟩⟩,⟨⟨Z615,Z4266,Z615,Z615⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5238 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2115 121),(R Z6724 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3258 u125 125),Z7164,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z758,Z4430,Z758,Z758⟩,⟨(R u126 Z1545 126),(R Z5388 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6811 u68 68),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3469,(R Z7297 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,Z7472,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),Z4654,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,(R Z5569 u120 120),Z1765,Z1765⟩,⟨Z2658,Z6919,Z2658,Z2658⟩⟩,⟨⟨Z436,Z4082,(R (R Z7738 u28 28) u31 31),Z436⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨(R u102 Z1968 102),Z5772,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2957 121),Z7065,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z649,(R Z4303 u120 120),Z649,Z649⟩,⟨Z1390,(R Z5274 u120 120),Z1390,Z1390⟩,⟨(R Z2187 u122 122),(R Z6743 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3322,(R Z7193 u31 31),Z3322,Z3322⟩⟩,⟨⟨Z798,Z4463,Z798,Z798⟩,⟨Z1595,Z5417,Z1595,Z1595⟩,⟨Z2426,(R Z6834 u68 68),Z2426,Z2426⟩,⟨Z3519,Z7338,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7389,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4511,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1640,Z5466,Z1640,Z1640⟩,⟨(R u108 Z2481 108),(R Z6858 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3829,(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨(R u117 Z1064 117),Z4921,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1821,(R Z5620 u107 107),Z1821,Z1821⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z6962 u31 31),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u76 Z481 76),Z4195,(R Z7779 u31 31),(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),Z5056,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),(R (R Z5815 u107 107) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u107 107),Z7104,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z689,Z4343,Z689,Z689⟩,⟨Z1447,(R Z5324 u120 120),Z1447,Z1447⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z6767 u68 68),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3378,Z7246,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7420,(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z4583,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),(R Z5491 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,Z7631,(R u71 Z329 71)⟩,⟨Z1107,Z4956,Z1107,Z1107⟩,⟨(R u108 Z1849 108),(R Z5675 u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2850,(R Z6996 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z545 u107 107),(R Z4243 u120 120),Z7846,(R Z545 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5213 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2058 102),(R Z5867 u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7145,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4390,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u125 125),Z5358,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6787 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7272,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R Z7452 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4623,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u114 Z1741 114),Z5543,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2634,Z6904,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z396 1),Z3947,(R Z7699 u31 31),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z4993 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5707,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u54 Z2891 54),Z7042,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z625,Z4275,Z625,Z625⟩,⟨Z1368,Z5248,Z1368,Z1368⟩,⟨(R u121 Z2128 121),(R Z6729 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u125 125),Z7173,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z4435 u107 107),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1581,(R Z5394 u120 120),Z1581,Z1581⟩,⟨Z2404,(R Z6816 u68 68),Z2404,Z2404⟩,⟨Z3475,Z7305,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4666,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1771,(R Z5585 u120 120),Z1771,Z1771⟩,⟨(R Z2662 u113 113),Z6925,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z457,Z4091,(R Z7745 u28 28),Z457⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5024 u107 107),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5786 u120 120),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z3019 57),(R Z7072 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,Z4308,Z653,Z653⟩,⟨(R u84 Z1422 84),(R Z5280 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2206,(R Z6748 u68 68),Z2206,Z2206⟩,⟨Z3327,Z7197,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z802 76),(R Z4478 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1601,(R Z5428 u120 120),Z1601,Z1601⟩,⟨Z2431,(R (R (R Z6839 u28 28) u31 31) u68 68),Z2431,Z2431⟩,⟨Z3546,Z7350,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7359 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,Z5435,Z1606,Z1606⟩,⟨(R Z2448 u107 107),(R (R Z6845 u28 28) u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3763,(R Z7534 u31 31),(R (R Z269 u8 8) u38 38)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4699 u120 120),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1788,(R Z5595 u120 120),Z1788,Z1788⟩,⟨Z2671,Z6935,Z2671,Z2671⟩⟩,⟨⟨(R Z462 u12 12),Z4103,(R Z7752 u28 28),(R Z462 u12 12)⟩,⟨(R u84 Z1213 84),(R Z5033 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),(R (R Z5793 u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z7080,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4318,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5290,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2212 u44 44),(R Z6753 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,Z7212,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,Z7400,(R u65 Z27 65)⟩,⟨Z881,Z4560,Z881,Z881⟩,⟨Z1650,(R Z5473 u107 107),Z1650,Z1650⟩,⟨Z2488,(R Z6867 u68 68),Z2488,Z2488⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3839,(R Z7598 u31 31),(R (R u7 Z317 7) u8 8)⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨Z1830,(R Z5629 u120 120),Z1830,Z1830⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6968,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z491,Z4207,Z7803,Z491⟩,⟨(R u121 Z1271 121),Z5198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),(R Z5829 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7121,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z700,Z4362,Z700,Z700⟩,⟨(R (R Z1473 u31 31) u61 61),Z5333,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6773 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7437,(R u1 Z43 1)⟩,⟨(R u114 Z910 114),(R Z4594 u107 107),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u65 Z1694 65),Z5509,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6890,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R Z7649 u28 28),(R u71 Z362 71)⟩,⟨Z1119,Z4967,Z1119,Z1119⟩,⟨(R u108 Z1858 108),(R Z5684 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u117 Z2865 117),(R Z7006 u31 31),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z584 76),Z4251,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1338 u122 122),Z5225,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2083,(R Z6715 u68 68),Z2083,Z2083⟩,⟨Z3245,Z7153,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z742 71),(R Z4411 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),Z5375,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6797 u31 31) u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3446,Z7284,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R Z7460 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z4639 u120 120),Z969,Z969⟩,⟨(R u114 (R u102 Z1750 102) 114),Z5550,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨Z2645,Z6910,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z4058,Z7716,(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5000,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1954 102),Z5761,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2940 57),Z7051,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z635,Z4284,Z635,Z635⟩,⟨Z1378,(R Z5255 u120 120),Z1378,Z1378⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6735 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3303 126),Z7181,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z787,Z4442,Z787,Z787⟩,⟨Z1586,Z5401,Z1586,Z1586⟩,⟨Z2411,(R Z6824 u68 68),Z2411,Z2411⟩,⟨Z3498,Z7326,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z7372,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4501 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R (R Z6849 u31 31) u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u102 Z288 102),Z3795,(R Z7568 u28 28),(R u102 Z288 102)⟩,⟨(R Z1049 u53 53),Z4706,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1813 u107 107),Z5609,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6941,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u76 Z470 76),Z4115,(R Z7758 u28 28),(R u76 Z470 76)⟩,⟨(R u84 Z1225 84),(R Z5039 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),(R (R Z5799 u107 107) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z7090,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,Z4330,Z680,Z680⟩,⟨(R u76 Z1432 76),Z5305,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2282 108),(R Z6757 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3353,Z7222,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7409,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4564,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1655,(R Z5479 u107 107),Z1655,Z1655⟩,⟨Z2495,(R Z6872 u68 68),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z321 71),Z3858,Z7613,(R u71 Z321 71)⟩,⟨Z1088,Z4936,Z1088,Z1088⟩,⟨(R Z1839 u44 44),Z5664,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨(R Z514 u12 12),(R Z4218 u107 107),Z7815,(R Z514 u12 12)⟩,⟨(R u121 Z1279 121),Z5203,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2036,(R Z5836 u120 120),Z2036,Z2036⟩,⟨(R u126 Z3202 126),(R Z7130 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z704,Z4371,Z704,Z704⟩,⟨Z1479,Z5342,Z1479,Z1479⟩,⟨Z2325,(R Z6780 u68 68),Z2325,Z2325⟩,⟨Z3413,(R Z7260 u31 31),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R (R Z7444 u28 28) u31 31),(R u65 Z67 65)⟩,⟨Z935,(R (R Z4610 u107 107) u120 120),Z935,Z935⟩,⟨(R Z1706 u113 113),Z5522,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2619,Z6894,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z369 71),Z3899,Z7668,(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z4979,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5691,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u54 Z2879 54),Z7028,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4259,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1355,Z5234,Z1355,Z1355⟩,⟨(R u57 Z2095 57),(R Z6720 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3255,Z7158,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z749 71),Z4419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),(R Z5382 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R (R Z6808 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,Z7293,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3733,Z7468,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1001 84),Z4646,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1756 102),(R Z5557 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2649,Z6915,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z428 65),Z4067,(R (R Z7734 u28 28) u31 31),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5014,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1961 102),Z5767,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2947 57),(R Z7059 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,Z4295,Z644,Z644⟩,⟨Z1386,Z5269,Z1386,Z1386⟩,⟨Z2171,(R Z6740 u68 68),Z2171,Z2171⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z795 76),(R Z4458 u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1591,Z5411,Z1591,Z1591⟩,⟨Z2415,(R Z6831 u68 68),Z2415,Z2415⟩,⟨Z3505,(R Z7334 u31 31),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7380,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z5453,Z1637,Z1637⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6854 u31 31) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z3823,(R (R Z7588 u28 28) u31 31),(R u102 Z293 102)⟩,⟨(R u117 Z1056 117),(R Z4727 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1817 u107 107),Z5615,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2700,Z6946,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z478 76),Z4190,(R Z7769 u31 31),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),Z5049,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2007 71),(R Z5809 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),Z7099,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z685,Z4338,Z685,Z685⟩,⟨(R u84 Z1438 84),Z5315,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6762 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3372,Z7240,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7415,Z35⟩,⟨(R u84 Z901 84),(R Z4578 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨Z2500,(R Z6881 u68 68),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z326 71),Z3862,Z7624,(R u71 Z326 71)⟩,⟨Z1103,Z4950,Z1103,Z1103⟩,⟨Z1845,Z5671,Z1845,Z1845⟩,⟨Z2834,(R (R Z6992 u28 28) u31 31),Z2834,Z2834⟩⟩,⟨⟨(R u76 Z520 76),Z4226,Z7830,(R u76 Z520 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5208,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z5850 u120 120),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨Z3211,(R Z7138 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),Z4383,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z5350,Z1487,Z1487⟩,⟨Z2336,(R (R Z6784 u31 31) u68 68),Z2336,Z2336⟩,⟨Z3424,Z7267,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R Z7448 u28 28),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4618 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1734 u38 38),(R Z5529 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2626,Z6899,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z389 1),Z3935,(R Z7690 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5701,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2885,Z7038,Z2885,Z2885⟩⟩,⟨⟨Z618,Z4267,Z618,Z618⟩,⟨(R (R Z1364 u28 28) u31 31),Z5239,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2117 121),(R Z6725 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3259 u125 125),Z7165,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z761,Z4431,Z761,Z761⟩,⟨(R u126 Z1546 126),(R Z5389 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6812 u68 68),Z2401,Z2401⟩,⟨Z3470,(R Z7298 u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3741,Z7474,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1009 84),Z4655,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1767,Z5570,Z1767,Z1767⟩,⟨Z2659,Z6920,Z2659,Z2659⟩⟩,⟨⟨Z440,Z4083,(R (R Z7739 u28 28) u31 31),Z440⟩,⟨Z1184,Z5020,Z1184,Z1184⟩,⟨(R (R u102 Z1971 102) u118 118),Z5773,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2963 121),Z7066,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,(R Z4304 u120 120),Z650,Z650⟩,⟨Z1391,Z5275,Z1391,Z1391⟩,⟨Z2200,(R Z6745 u68 68),Z2200,Z2200⟩,⟨Z3323,Z7194,Z3323,Z3323⟩⟩,⟨⟨Z799,Z4466,Z799,Z799⟩,⟨Z1597,Z5419,Z1597,Z1597⟩,⟨Z2427,(R Z6836 u68 68),Z2427,Z2427⟩,⟨Z3521,Z7340,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7390,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4554 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1641,Z5468,Z1641,Z1641⟩,⟨Z2482,(R Z6860 u68 68),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z310 7),Z3830,(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨(R u117 Z1067 117),Z4922,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1822,(R (R Z5622 u107 107) u120 120),Z1822,Z1822⟩,⟨(R u114 (R u84 Z2708 84) 114),Z6963,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨(R u76 Z482 76),Z4199,(R Z7788 u31 31),(R u76 Z482 76)⟩,⟨(R u57 Z1250 57),Z5193,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2016 71),Z5818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7105,Z3071,Z3071⟩⟩,⟨⟨Z692,Z4350,Z692,Z692⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5326,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2295,(R (R Z6769 u28 28) u68 68),Z2295,Z2295⟩,⟨Z3380,(R (R Z7248 u28 28) u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z7421,(R u1 Z39 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4586,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u1 Z1674 1),(R Z5500 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2602 114),Z6886,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z330 71),Z3868,Z7636,(R u71 Z330 71)⟩,⟨Z1108,Z4958,Z1108,Z1108⟩,⟨Z1850,(R (R Z5677 u107 107) u120 120),Z1850,Z1850⟩,⟨(R Z2851 u53 53),(R Z6998 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z573 76),Z4245,Z7852,(R u76 Z573 76)⟩,⟨Z1320,Z5214,Z1320,Z1320⟩,⟨(R u102 Z2067 102),Z5868,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7147,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4391,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1497 u125 125),(R Z5360 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6788 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R Z7454 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z4624,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1743 102),Z5544,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2635,Z6906,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3955,Z7705,(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z4994,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 Z1911 117),(R Z5753 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u54 Z2894 54),(R Z7043 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z628,(R Z4278 u107 107),Z628,Z628⟩,⟨Z1372,(R Z5249 u107 107),Z1372,Z1372⟩,⟨(R Z2131 u107 107),(R Z6731 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3291 126),Z7176,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4436 u107 107),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1582,Z5395,Z1582,Z1582⟩,⟨Z2406,(R Z6817 u68 68),Z2406,Z2406⟩,⟨Z3488,Z7313,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,Z7517,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1018 84),Z4667,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1773,Z5586,Z1773,Z1773⟩,⟨(R Z2663 u113 113),Z6926,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z458,Z4092,(R Z7746 u28 28),Z458⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5026 u107 107) u120 120),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z1977,(R Z5787 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7073 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4310,Z654,Z654⟩,⟨(R u76 Z1423 76),(R Z5283 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2207,(R Z6749 u68 68),Z2207,Z2207⟩,⟨Z3328,Z7199,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z803 76),(R Z4480 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1602,Z5429,Z1602,Z1602⟩,⟨Z2435,(R (R Z6840 u28 28) u68 68),Z2435,Z2435⟩,⟨Z3547,(R Z7354 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38322 ok38322)
