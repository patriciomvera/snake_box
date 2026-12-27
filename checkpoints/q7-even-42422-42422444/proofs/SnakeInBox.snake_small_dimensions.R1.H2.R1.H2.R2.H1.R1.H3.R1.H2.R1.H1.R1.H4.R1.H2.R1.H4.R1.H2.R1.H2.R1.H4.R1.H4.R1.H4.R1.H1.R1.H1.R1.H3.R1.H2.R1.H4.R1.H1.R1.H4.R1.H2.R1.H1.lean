import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s38916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 7674701301061115166742) (lf 57349)) (node (lf 55528894275619) (lf 1008918475777507404) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430036163) (lf 7822338316140471222316) (lf 14430036163) (lf 14430036163)) (node (lf 7047258181) (lf 134700913049622) (lf 7047258181) (lf 7047258181))) (node (node (lf 1188959098322862084) (lf 3539315) (lf 882809991307231294) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 8265096207105371308084) (lf 14966989007) (lf 14966989007)) (node (lf 17114718383) (lf 7010438362724686807048) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 810733698323546119) (lf 891813892698193962) (lf 11879587985)) (node (lf 1387137825643986964) (lf 981896874993221656) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672278) (lf 9371972910223507357750) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105589) (lf 6125012663782550487052) (lf 2105589) (lf 2105589))) (node (node (lf 2080595987) (lf 981883680853491723) (lf 2080595987) (lf 2080595987)) (node (lf 4228309023) (lf 963856087936139292) (lf 4228309023) (lf 4228309023)) (node (lf 53332690001999) (lf 8486466160781729382484) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 855771900063236116) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335429) (lf 3244369) (lf 936836693758705690) (lf 1335429)) (node (lf 99517413499013) (lf 1026937269984591883) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362498449544) (lf 8265105209906579554348) (lf 114362498449544) (lf 114362498449544)) (node (lf 57731273252903) (lf 134702523777060) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 111061412675658) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 981870486713761816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 8412724202890844700724) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 999887087334047752) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 963856087935844363) (lf 7674755358550294872112) (lf 14161207443)) (node (lf 34638307680295) (lf 1117010363385823256) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068439) (lf 1035944469373550656) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358756543) (lf 999887087602483212) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521223397525) (lf 1144013270727770164) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 9150539909450900865052) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 8265123247394833252438) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391773) (lf 891813891221798932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7453376403172240179226) (lf 2483101701)) (node (lf 15503646887) (lf 1035945568885194763) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921869) (lf 9150620983040286703660) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 1103490772168654896) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 98965106622488) (lf 7453376408669798318116) (lf 385041)) (node (lf 11745452199) (lf 819754091852234776) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1116992771199598646) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 891813890416492552) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626131) (lf 1144000076588236828) (lf 936859785516154954) (lf 99516339626131)) (node (lf 135802505322663) (lf 6641602571436743295004) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1144037459110920256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 7453277316283856453644) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 1116992772475125814) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412128261) (lf 9150620974244193681436) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321425) (lf 9150593986731289870426) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 792721505414152214) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 909818394931970086) (lf 13221666949)) (node (lf 101166882275464) (lf 1144034161180262490) (lf 101166882275464) (lf 101166882275464)) (node (lf 990906280989769868) (lf 981883680853590068) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 827437) (lf 1103512763877933126) (lf 827437) (lf 827437))) (node (node (lf 1695919) (lf 119856096296984) (lf 1071957877524906022) (lf 1695919)) (node (lf 1466419) (lf 1008906378532012056) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 8043744286519220420662) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 828743704692031500) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 1144008872681259052) (lf 8191264204709729747014) (lf 47832447000599)) (node (lf 172627486720042) (lf 8264952078723155656732) (lf 172627486720042) (lf 172627486720042)) (node (lf 999919527894007962) (lf 9371909871923351961676) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 8781650055176219508748) (lf 3293449) (lf 3293449))) (node (node (lf 15033704592) (lf 123151745286155) (lf 15033704592) (lf 15033704592)) (node (lf 15369543813) (lf 7896026213243641315372) (lf 15369543813) (lf 15369543813)) (node (lf 6913024035) (lf 9372063007504822370404) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 7674593214670058078230) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 7674737329858134196246) (lf 548869)) (node (lf 10773348927598900822020) (lf 1117004865827602443) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023109831) (lf 8412634126500250615852) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134550210374361710628) (lf 1103492969715548186) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187977) (lf 3424633) (lf 999903581619077182) (lf 1187977)) (node (lf 11068262641749675245580) (lf 1117019159478976523) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 9371900851529957670964) (lf 16040714443) (lf 16040714443)) (node (lf 17114718415) (lf 6272586614173472079880) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 819740903148535836) (lf 855777394668585002) (lf 1204243)) (node (lf 103915996995733) (lf 1117004865827602456) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 954875276826345536) (lf 14430134471) (lf 14430134471)) (node (lf 2007229) (lf 7305604284502109274124) (lf 2007229) (lf 2007229))) (node (node (lf 85772310036618) (lf 1026919677798285319) (lf 85772310036618) (lf 85772310036618)) (node (lf 17047216310) (lf 1116978477548437532) (lf 17047216310) (lf 17047216310)) (node (lf 69825498701855) (lf 8486484175180238897236) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 936836693356052500) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3391829) (lf 7010510430214329516058) (lf 1335431)) (node (lf 1368103) (lf 1117009264881107028) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9371909854331165917228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798886) (lf 1103512761596231716) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479126669) (lf 98965106622475) (lf 828753601907441700) (lf 112710479126669)) (node (lf 4228259887) (lf 1116978477548142616) (lf 4228259887) (lf 4228259887)) (node (lf 1712333) (lf 9150611980239078457396) (lf 1712333) (lf 1712333)) (node (lf 2007267) (lf 7453223270889304653832) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1008892084880637963) (lf 891817192172601406) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1117012562409111576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761493) (lf 1008923970718318656) (lf 1761493) (lf 1761493)) (node (lf 140203773386943) (lf 828753600296828940) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 918834384642424843) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8412679153700431380508) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 9371927891819419615318) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178789) (lf 101165002719252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 747687708834709540) (lf 4630618117)) (node (lf 11208532105) (lf 1144031961552699403) (lf 11208532105) (lf 11208532105)) (node (lf 5436448837) (lf 7527091336166825705524) (lf 5436448837) (lf 5436448837)) (node (lf 197920146923622) (lf 134704134553680) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 647179) (lf 100064886702104) (lf 828755801064947750) (lf 647179)) (node (lf 16040452263) (lf 963869282075574296) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 8265060179407863906358) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7453340364479616499720) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 94567060209708) (lf 122058139566174) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7895981168451274506268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 1117019159478976576) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3252619) (lf 7305766414088694906892) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615890572) (lf 1144014370239397942) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940565911115702276) (lf 810742495222071340) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 141302345490593) (lf 9371972930014716657754) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 909815095725998102) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3162479) (lf 891806195445710890) (lf 73735)) (node (lf 10994466657705893576714) (lf 1026943869671735392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 1116991671687970868) (lf 5436465227) (lf 5436465227)) (node (lf 1648386740300070990) (lf 134705073422430) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 3288473613) (lf 125353386082328) (lf 7453367402570055188518) (lf 3288473613)) (node (lf 450611) (lf 1144014369366392856) (lf 450611) (lf 450611)) (node (lf 14832804037) (lf 9150548930943806783542) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 98965106720820) (lf 8781650087062056714310) (lf 118209782145171)) (node (lf 12685058221) (lf 9371756723147742019612) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 9371927886321861476428) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 828744804740546580) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 126450682822667) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 8486322023603420708908) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 134702523547656) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7674611229068567592982) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 7674755344256643710998) (lf 548875)) (node (lf 125905692565667) (lf 1144026463994478603) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277897) (lf 7896161321232462676012) (lf 13356277897) (lf 13356277897)) (node (lf 1099004218327990436) (lf 134701986873392) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 352267) (lf 3539321) (lf 936856485370658884) (lf 352267)) (node (lf 103915460059301) (lf 1144040758518464614) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 8486466143189543338036) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 7674539163777948139528) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812127763) (lf 85766202163211) (lf 8191264189316566958122) (lf 1812127763)) (node (lf 101716973625493) (lf 1026937269984591896) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 1026932871938015296) (lf 14967038103) (lf 14967038103)) (node (lf 69826975227999) (lf 8781343810401557757964) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 119857170497674) (lf 1035926877187244043) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028272) (lf 8412634117704157593628) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364418591) (lf 8486511196778003169364) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522841) (lf 7010510426915794632724) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3359063) (lf 7305676349792728727578) (lf 1597579)) (node (lf 10847144907794593103878) (lf 981902375571374166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 9150566939844758159404) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 1103496269055787046) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 117656804573195) (lf 7453250307880231714852) (lf 112711552835717)) (node (lf 7449468971) (lf 918828887084204056) (lf 7449468971) (lf 7449468971)) (node (lf 1843409) (lf 9372062981116543303732) (lf 1843409) (lf 1843409)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 1035913685262712860) (lf 104465953521726) (lf 46731190542357)) (node (lf 101717107957927) (lf 1117015860944044056) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 1144031961552699456) (lf 2040023) (lf 2040023)) (node (lf 1153061708313116862) (lf 8191102043237306908684) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88521223348365) (lf 981884783385329718) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8412697168098940895260) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621446862) (lf 8486529212276024311894) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 936838893184614436) (lf 9463472261)) (node (lf 12416589989) (lf 1008926172627337306) (lf 12416589989) (lf 12416589989)) (node (lf 121510062301387) (lf 8264961099116549947444) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040681643) (lf 1103490773108179006) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187979) (lf 112159246352408) (lf 7453277330577507614758) (lf 1187979)) (node (lf 35737416605713) (lf 1035926877187244056) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698602707) (lf 9371864823832450269238) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 8191264170624869285896) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 918828891312324652) (lf 7453376422963449479230) (lf 954848892909928580)) (node (lf 12416639157) (lf 9150359765465805717532) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 8265096220299510841420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 7453367388276404027404) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 116553870213131) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 8043591158634331406380) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821457) (lf 8486529217773582450784) (lf 17248821457) (lf 17248821457)) (node (lf 3326257) (lf 1071944682311630870) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122439) (lf 3309935) (lf 96767761514544) (lf 1122439)) (node (lf 783720904639398026) (lf 1117015862219309152) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 8043699249423435006004) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 7010393326728413020168) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 126450682494987) (lf 7674755353052736733222) (lf 5436219409)) (node (lf 12148170899) (lf 119852807749656) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8486484158687564480566) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 117659959222406) (lf 918833289358835764) (lf 999913473465630800) (lf 117659959222406)) (node (lf 1564735) (lf 8043600157037493141532) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9150611993433217990732) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 675621314945531924) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 136348770959424) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 954857684640202796) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859779) (lf 1103512759717183496) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 855785094336987158) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 765699907918315546) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 981901273039798283) (lf 15369347237) (lf 15369347237)) (node (lf 1712325) (lf 8486457131592242069548) (lf 1712325) (lf 1712325)) (node (lf 57731273482279) (lf 134704134357072) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1400971) (lf 3359103) (lf 999907979665588294) (lf 1400971)) (node (lf 846773498580123812) (lf 810733698323546136) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502292496) (lf 8412697181293080428596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973613744) (lf 855771899257929736) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013707411) (lf 954848891969896476) (lf 909828291610361904) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 981902372551442456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 963886874261880896) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 855771899526365196) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 156132597514260) (lf 1116991672963498036) (lf 156132597514260) (lf 156132597514260)) (node (lf 21475369008) (lf 8043735265026314502172) (lf 21475369008) (lf 21475369008)) (node (lf 105785658223678075989245982) (lf 9371972926716181774420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 828755799856988180) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7453277323980437848090) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 1008923970718318603) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 9150593961442522431532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720846534) (lf 1103490771766001706) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7527046280383705464964) (lf 85763786211339) (lf 909828290805055524) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1008900880973791256) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 981884780365217846) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7453250292487068925960) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 1116978477548142603) (lf 936857586492899398) (lf 46732801187861)) (node (lf 101717107859607) (lf 1144039658134208536) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 1144034160575987776) (lf 2040033) (lf 2040033)) (node (lf 17249067233) (lf 7453250294686092181516) (lf 17249067233) (lf 17249067233))) (node (node (lf 121506840682637) (lf 1035927978913873974) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 9150593952646429409308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 23623114846) (lf 9371981935014948159574) (lf 23623114846) (lf 23623114846)) (node (lf 3326247) (lf 7453178242589612261398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 101166211137574) (lf 10000375941)) (node (lf 828759099600830600) (lf 1035947767908483083) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973564586) (lf 1103492972668338246) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433739) (lf 117656804573208) (lf 909828290939273254) (lf 1433739)) (node (lf 1450159) (lf 918834384642424856) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 8412670160794827784246) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 909831585313407038) (lf 1237015)) (node (lf 136351858475188) (lf 7527082315773431414812) (lf 136351858475188) (lf 136351858475188)) (node (lf 999920078253867210) (lf 8043744298613848326220) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 7674755338759085572108) (lf 3178761) (lf 3178761))) (node (node (lf 10805805200) (lf 117657073008704) (lf 10805805200) (lf 10805805200)) (node (lf 15369609413) (lf 9371756731943835041836) (lf 15369609413) (lf 15369609413)) (node (lf 9445746397716005126304) (lf 9371981940512506298464) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473717) (lf 828753600967917590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3391859) (lf 111063023747146) (lf 1122313)) (node (lf 3288703019) (lf 1117018060974129252) (lf 3288703019) (lf 3288703019)) (node (lf 7449731143) (lf 9150503893848021368884) (lf 7449731143) (lf 7449731143)) (node (lf 1958063) (lf 720658412878348296) (lf 1958063) (lf 1958063))) (node (node (lf 14026940557) (lf 139647037456408) (lf 999890383721447462) (lf 14026940557)) (node (lf 1482805) (lf 136347495432216) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 8486511180285328752694) (lf 65427317907527) (lf 65427317907527)) (node (lf 25233924200) (lf 7453160222693544607756) (lf 25233924200) (lf 25233924200))) (node (node (lf 153933305774088) (lf 963869285364187188) (lf 153933305774088) (lf 153933305774088)) (node (lf 8523358271) (lf 9150404801462079504412) (lf 8523358271) (lf 8523358271)) (node (lf 53332690034775) (lf 9372062994310682837068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 747685509006147604) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 954875276826345483) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1026915279751872556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139264549) (lf 1103490769752735756) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506497) (lf 999900282413105174) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 8191210135125922136086) (lf 90117)) (node (lf 55528894341157) (lf 1026932874555457612) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 7896125292435443646508) (lf 15503777987) (lf 15503777987)) (node (lf 7047258149) (lf 134702523662358) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188963496369373188) (lf 3252619) (lf 891817190561988670) (lf 1188963496369373188)) (node (lf 3288703013) (lf 1144039658134208523) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 8412670159695316156468) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 7453160220494521352200) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 810733703893778460) (lf 909828291207708714) (lf 14027071633)) (node (lf 169328347742228) (lf 1008918473160097816) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104419007622332438) (lf 9150620988537844842550) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105565) (lf 6272586616372495335436) (lf 2105565) (lf 2105565))) (node (node (lf 6107160603) (lf 981883684142137396) (lf 6107160603) (lf 6107160603)) (node (lf 8523341879) (lf 981870486714056732) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701911) (lf 9371909876321398472788) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 882793497827508244) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3293521) (lf 999887088542007322) (lf 1597573)) (node (lf 125906229502117) (lf 1026937272601968724) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 8412679162496524402732) (lf 1663051) (lf 1663051)) (node (lf 61029808365639) (lf 1103490771363348516) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 1071967772726902858) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1008892084880637976) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 8486511179185817124916) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 87970057879560) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 963856091493089308) (lf 909823888732012592) (lf 12013756563)) (node (lf 34638307581975) (lf 1144031961552699416) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1117009263874179136) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310388959) (lf 7010501415318493364236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397517) (lf 100064618348598) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 9371900838335818137628) (lf 6644359235) (lf 6644359235)) (node (lf 122610245099727) (lf 8412697199984778100822) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440925) (lf 909828289731313684) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 7674755346455666966554) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1117010364392734806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996997) (lf 9371981911925203976236) (lf 5167996997) (lf 5167996997)) (node (lf 9076870067985174806694) (lf 134702926594110) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 98965375057944) (lf 7674755351953225105444) (lf 647185)) (node (lf 12819226795) (lf 98960341893144) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1144014369366474806) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 909828288926007304) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670547) (lf 810742494416699403) (lf 999910180299456586) (lf 117108525670547)) (node (lf 135802505322647) (lf 774704902110019612) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 1035953265466703936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 882806691430170636) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 1144014369366392839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953868503918561476612) (lf 9371981903129110954012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17248821471) (lf 9371954915616207143002) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 101165808402454) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 936839992696242214) (lf 13221798021)) (node (lf 101166882259080) (lf 1144034160575987723) (lf 101166882259080) (lf 101166882259080)) (node (lf 990904631520952460) (lf 1008905279020466228) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 630829) (lf 1103496271471706186) (lf 630829) (lf 630829))) (node (node (lf 927837190414745734) (lf 123154362794008) (lf 7231979452087373643814) (lf 927837190414745734)) (node (lf 3691421747) (lf 1026920777309929496) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 8265105215404137693238) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 7010429357724455305228) (lf 17114783975) (lf 17114783975))) (node (node (lf 84022336846697872777953286) (lf 819754097288069172) (lf 8191291226307494019142) (lf 84022336846697872777953286)) (node (lf 172627486720026) (lf 8412526031313100505116) (lf 172627486720026) (lf 172627486720026)) (node (lf 15101305051) (lf 8265123241897275113548) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 720658413683654676) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 125353386082368) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8043600165833586163756) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 9372063008604333998182) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 8191102048734865047574) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 8191246163922941165590) (lf 286727)) (node (lf 11611185315) (lf 1117004867103031372) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 8486421102795223040044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 134701181567012) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1138699) (lf 3449251) (lf 104464342908990) (lf 1138699)) (node (lf 97318390292645) (lf 1117019160754192486) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 8043744285419708792884) (lf 14966972615) (lf 14966972615)) (node (lf 17114718383) (lf 6493947543058389352456) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 819740897712504843) (lf 7453367404769078444074) (lf 1543675923)) (node (lf 99517816152213) (lf 1144026463994478616) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 963882476215304256) (lf 14430134423) (lf 14430134423)) (node (lf 1810621) (lf 7453178237092054122508) (lf 1810621) (lf 1810621))) (node (node (lf 981870491076804746) (lf 1026919677798285323) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 17047216302) (lf 1144000075715313692) (lf 17047216302) (lf 17047216302)) (node (lf 52232909938767) (lf 9150566961834990714964) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 999887088139354132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3424597) (lf 7305658335394219212826) (lf 1597575)) (node (lf 56628540137507) (lf 1117009265149542484) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 8265123224305089069100) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 134702523793446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 100064618266635) (lf 7010510435711887654948) (lf 112711552868493)) (node (lf 7449485359) (lf 1144000075715018776) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 9371972909123995729972) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029715) (lf 1008892087766876188) (lf 909831590682116158) (lf 29138736029715)) (node (lf 11437512784544503578646) (lf 1144034160575987736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711868629) (lf 1026938369496236096) (lf 16711868629) (lf 16711868629)) (node (lf 1153061708850118878) (lf 7010510422517748121612) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 121506572230805) (lf 918834388870463542) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 8486466129995403804700) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 8412724221582542372950) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195173) (lf 7305766418486741418004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 855774099891798052) (lf 2483200005)) (node (lf 12416589991) (lf 1144031962425442390) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 197920146923620) (lf 16443179112) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 647199) (lf 9060220952) (lf 7010528451209908797478) (lf 647199)) (node (lf 16040583343) (lf 981883680853491736) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 8412634131997808754742) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 8191210127429340741640) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 94562295316491) (lf 130854232637544) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 8043555121041219354652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 1144040757645852736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 112159246352448) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 7527082324569524437036) (lf 13758931139) (lf 13758931139)) (node (lf 15101305041) (lf 9150621008329054142554) (lf 15101305041) (lf 15101305041)) (node (lf 3211569) (lf 936836693490270230) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3244399) (lf 909820593955225642) (lf 188423)) (node (lf 11745468587) (lf 1035951068658057312) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 1144013269854847028) (lf 5436465223) (lf 5436465223)) (node (lf 1648378493358686254) (lf 134706147213416) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957261) (lf 125351036649483) (lf 7453376409769309945894) (lf 5435957261)) (node (lf 3691405347) (lf 112155286831128) (lf 3691405347) (lf 3691405347)) (node (lf 14832803989) (lf 9371909859828724056118) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 7674512144379207122956) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 98960341893131) (lf 8191291228506517274698) (lf 100065692762246)) (node (lf 12685058205) (lf 819740898383806492) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 8486511192379956658252) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 126453166161984) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 9150404810258172526636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 1103490769484300296) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 7305703369191469744150) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 8191264178321450680342) (lf 286739)) (node (lf 125906229436579) (lf 963886877550231636) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712327) (lf 8043735273822407524396) (lf 1712327) (lf 1712327)) (node (lf 134155788124324) (lf 16443179168) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 614411) (lf 3187075) (lf 999906880153960516) (lf 614411)) (node (lf 95119232770189) (lf 1144050653854679160) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791076940) (lf 9150548929844295155764) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 17248690353) (lf 8191047997842755108872) (lf 17248690353) (lf 17248690353))) (node (node (lf 5570224147) (lf 85771235622940) (lf 909820590197129258) (lf 5570224147)) (node (lf 103915996881045) (lf 1035944469373550616) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650887) (lf 1035940071326974016) (lf 16577650887) (lf 16577650887)) (node (lf 69826438225983) (lf 747685508469276684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 1035926879670681652) (lf 1286173) (lf 1286173)) (node (lf 21475369022) (lf 9150503880653881835548) (lf 21475369022) (lf 21475369022)) (node (lf 105784551419033653416149022) (lf 9150593983432754987092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 7305658332095684329492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3408215) (lf 7453250302382673575962) (lf 1335443)) (node (lf 10847144912192639614982) (lf 981902372551442443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698520779) (lf 9371927868729675431980) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 134701315325990) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 123154362793995) (lf 7010555471708161441828) (lf 112711552966797)) (node (lf 4228243495) (lf 954857684640038936) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 918834384642506806) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 7453232278088559411208) (lf 2023603) (lf 2023603))) (node (node (lf 29138736029701) (lf 1035913683047514123) (lf 909834889216999492) (lf 29138736029701)) (node (lf 101717107957911) (lf 1144037459110920216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843413) (lf 1008926169741606976) (lf 1843413) (lf 1843413)) (node (lf 1148553160883421374) (lf 828755799320117260) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 103914654638229) (lf 1008906381149601846) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235342531) (lf 9150566931048665137180) (lf 15235342531) (lf 15235342531)) (node (lf 1144036915530088654) (lf 9150611998930776129622) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227943) (lf 8191264177221939052564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 999889287967916068) (lf 10000343173)) (node (lf 11879620745) (lf 1026940568519524363) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 8412535051706494795828) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 1103492972131467326) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187975) (lf 116557292929048) (lf 855785095410728998) (lf 1187975)) (node (lf 1369121227842879504) (lf 1116991671687872536) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 7896161326730020814902) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 5534689831825006821388) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248530) (lf 1008900883591462956) (lf 891817186803892286) (lf 954862087519248530)) (node (lf 136901614297269) (lf 9371720694350722990108) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 8412670172889455689804) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 7453376395475658784780) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 116557561364544) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 8264952087519248678956) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 9150612004428334268512) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 7305649325995941199894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3342703) (lf 104465953980478) (lf 1237127)) (node (lf 1417261) (lf 1144037459715145824) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8265060178308352278580) (lf 6375989323) (lf 6375989323)) (node (lf 1958119) (lf 7453115184498247565320) (lf 1958119) (lf 1958119))) (node (node (lf 9731940489) (lf 126453166161944) (lf 8191264187117543702566) (lf 9731940489)) (node (lf 12282388643) (lf 123151745286168) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 9150566945342316298294) (lf 52232641470535) (lf 52232641470535)) (node (lf 206716307161192) (lf 6272568601973985820684) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 13745439023113) (lf 954862086109429812) (lf 1071978764487688286) (lf 13745439023113)) (node (lf 4362592311) (lf 8264961085922410414108) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 9371972922318135263308) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 720660612706942996) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 139647037456448) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 963864884029161516) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859747) (lf 1103463281961631756) (lf 1859747) (lf 1859747)) (node (lf 3375425) (lf 891813891356016662) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 855771900465889306) (lf 1106053)) (node (lf 12148056197) (lf 981901276328181844) (lf 12148056197) (lf 12148056197)) (node (lf 14027366537) (lf 9150539918246993887276) (lf 14027366537) (lf 14027366537)) (node (lf 61029942616135) (lf 134705073881182) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 3383707) (lf 1071965573703647302) (lf 1663115)) (node (lf 792728653582860428) (lf 85766202163224) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256791076880) (lf 8486484157588052852788) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753461969072) (lf 891800696276959240) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14161191059) (lf 954848888546885643) (lf 7453340386469849055280) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1008923970718318616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 981901273039798336) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884026638398) (lf 891800696545394700) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 156132597514252) (lf 1144013269854748679) (lf 156132597514252) (lf 156132597514252)) (node (lf 1597507) (lf 8265096193911231774748) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 9150621005030519259220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 7453250299084138692628) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3391835) (lf 909828290133966874) (lf 1089541)) (node (lf 15503515811) (lf 1026938371845161046) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 9371954890327439704108) (lf 1679437) (lf 1679437)) (node (lf 1108016365720846502) (lf 1103492970789290026) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046286980775231620) (lf 85771235328024) (lf 7305766427282834440228) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 1026915279751708696) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1008906378532094006) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 8191120055436793167880) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801122309) (lf 1116978478823964700) (lf 999907981276201030) (lf 46732801122309)) (node (lf 135802102669479) (lf 1117019159478976536) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475983060) (lf 1026943867054456896) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105593) (lf 8191120057635816423436) (lf 2105593) (lf 2105593))) (node (node (lf 103914386137229) (lf 1035927976698888203) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 9371954881531346681884) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 9372062999808240975958) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 7674539171474529533974) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 855775199403425830) (lf 11074117765)) (node (lf 101166882275492) (lf 1117012563415990362) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510062301325) (lf 918833285130879028) (lf 121510062301325) (lf 121510062301325)) (node (lf 15168258218) (lf 1103496271203270726) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695883) (lf 117657073008664) (lf 936849888703545382) (lf 1695883)) (node (lf 1450157) (lf 954863182198259736) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 8486457137089800208438) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 6124985642184786214924) (lf 17114800375) (lf 17114800375))) (node (node (lf 47830433718291) (lf 1116987273641295883) (lf 8781560010671462629438) (lf 47830433718291)) (node (lf 4228276251) (lf 7822230220953321111580) (lf 4228276251) (lf 4228276251)) (node (lf 999920078253867162) (lf 8265105227498765598796) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 8191264172823892541452) (lf 3211529) (lf 3211529))) (node (node (lf 123156108116112) (lf 119855827861568) (lf 123156108116112) (lf 123156108116112)) (node (lf 13758931077) (lf 819749694476828716) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 9372063005305799114848) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7010510428015306260502) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13745036271621) (lf 3424627) (lf 114361558630480) (lf 13745036271621)) (node (lf 24741897609229) (lf 1117018059967332363) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9371864822732938641460) (lf 7449862223) (lf 7449862223)) (node (lf 17114718439) (lf 6124994647185017716744) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715081) (lf 139647305891864) (lf 8781650069469870669862) (lf 10805715081)) (node (lf 29140480991253) (lf 139646432968728) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 9150593966940080570422) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018103) (lf 7674521151578461880332) (lf 17249018103) (lf 17249018103))) (node (node (lf 1269787) (lf 963869282075574283) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 9371765730346996776988) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 8043744303011894837332) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 765699907515662356) (lf 3326223) (lf 3326223))) (node (node (lf 15235113123) (lf 954875280517398604) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504384708614) (lf 1035922479140831276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778806341) (lf 1103492968776024076) (lf 6778806341) (lf 6778806341)) (node (lf 3522881) (lf 101165136936982) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 7674728322658879438870) (lf 155653)) (node (lf 10773132750418740527108) (lf 1035940071326973963) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843527) (lf 8043699245025388494892) (lf 15503843527) (lf 15503843527)) (node (lf 57731139018789) (lf 1103496267982045206) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1188963496839159814) (lf 3375481) (lf 909831589071503422) (lf 1188963496839159814)) (node (lf 3288702989) (lf 1144039659006836836) (lf 3288702989) (lf 3288702989)) (node (lf 13893198023) (lf 8486457135990288580660) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 675614717875765256) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 810733698323546123) (lf 936849888971980842) (lf 14027202705)) (node (lf 101716973740181) (lf 1026932871938015256) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248573974) (lf 9371981917422762115126) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 1008905281637974068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 1008892084880932892) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001951) (lf 8265123246295321624660) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 891800697082265620) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3342673) (lf 7453223280784909303834) (lf 1138823)) (node (lf 125906229436549) (lf 1035944471588290644) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 8486466138791496826924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 56631493189671) (lf 1103492970386636836) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 9059893259) (lf 999913477223727184) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1026906483658555416) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 9150593965840568942644) (lf 1712335) (lf 1712335)) (node (lf 1666396739890462770) (lf 1071944681372106760) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 981870486713761803) (lf 8781560002974881234992) (lf 14161240211)) (node (lf 65425170161703) (lf 1008926169741606936) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 1144030862041055296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388927) (lf 7453223273088327909388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914654638235) (lf 100059853537291) (lf 103914654638235) (lf 103914654638235)) (node (lf 97322144410151951708749891) (lf 8043744272225569259548) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 8486484176279750525014) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490077) (lf 936849887495585812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 8191264180520473935898) (lf 1409392645)) (node (lf 11879637157) (lf 1117010364661170262) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 9372062976718496792620) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 134703463465030) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 100064618266648) (lf 909817291662245924) (lf 253963)) (node (lf 16040452267) (lf 918833285130780696) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 7822338321638029361206) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 936849886690279432) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 819749699241558060) (lf 111063023288394) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 7527046286976412385308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 1117018059967332416) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195139) (lf 891813890684928012) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 1144014369970962486) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940561512599404548) (lf 9372062967922403770396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321377) (lf 8486529214475047567450) (lf 15101321377) (lf 15101321377)) (node (lf 3326251) (lf 855771900197453846) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 999890387479543846) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1026943869403299936) (lf 1400875) (lf 1400875)) (node (lf 990906280989720716) (lf 1026919677798383668) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 200117827764268) (lf 134704133898320) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 1187857) (lf 123151744958475) (lf 7305766428382346068006) (lf 1187857)) (node (lf 434227) (lf 1035927976698888216) (lf 434227) (lf 434227)) (node (lf 186922681532436) (lf 8412679167994082541622) (lf 186922681532436) (lf 186922681532436)) (node (lf 17114783959) (lf 7231790286609372577804) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517438318590189256710) (lf 819754091852234763) (lf 8781587036667273412678) (lf 84023517438318590189256710)) (node (lf 172627486654490) (lf 8486313007608072929308) (lf 172627486654490) (lf 172627486654490)) (node (lf 14832853205) (lf 8412697194487219961932) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 6051207677487115059220) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 125351036977163) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876195) (lf 134700912934920) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 7305676347593705472022) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 891795196571336726) (lf 155659)) (node (lf 12148056227) (lf 1144026463994478599) (lf 12148056227) (lf 12148056227)) (node (lf 14027382981) (lf 9150503889449974857772) (lf 14027382981) (lf 14027382981)) (node (lf 134155788370116) (lf 134701315784742) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 106507) (lf 3473785) (lf 891820489096872004) (lf 106507)) (node (lf 103915728511147) (lf 1144040758250029158) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 8265105214304626065460) (lf 16040714439) (lf 16040714439)) (node (lf 17248936145) (lf 7010456377123196321800) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812111379) (lf 819740903416971292) (lf 7453376411968333201450) (lf 1812111379)) (node (lf 103916265447589) (lf 981901273039798296) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 981896874993221696) (lf 14967038151) (lf 14967038151)) (node (lf 140753864720572) (lf 8191048000041778364428) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 119857237680266) (lf 1026919680415924276) (lf 119857237680266) (lf 119857237680266)) (node (lf 139650796011694) (lf 7822338307344378200092) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364451415) (lf 9371927890719907987540) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 87970863185940) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7453232287984164061210) (lf 1204363)) (node (lf 56628540203047) (lf 1144030862645379156) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 8412697176895033917484) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 1103490771497566246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 9060220939) (lf 7453232293481722200100) (lf 95118293049477)) (node (lf 3154468903) (lf 810742494416699416) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 9150620987438333214772) (lf 15101206733) (lf 15101206733)) (node (lf 2007219) (lf 828753600028393480) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074131) (lf 1026906483658555403) (lf 936853188446388286) (lf 46730922074131)) (node (lf 11437512780695877238806) (lf 1026943867054456856) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843415) (lf 1035945568885194816) (lf 1843415) (lf 1843415)) (node (lf 1153061708850118846) (lf 7305658327697637818380) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 103914386186381) (lf 954863185621057590) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 9150548916650155622428) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621479638) (lf 8486511197877514797142) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227941) (lf 7453340371076686266388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 891802896910827556) (lf 4630683653)) (node (lf 11879637129) (lf 1008926172358901850) (lf 11879637129) (lf 11879637129)) (node (lf 5436448781) (lf 7896026217641687826484) (lf 5436448781) (lf 5436448781)) (node (lf 16040878283) (lf 134706147819630) (lf 16040878283) (lf 16040878283))) (node (node (lf 647215) (lf 4295163915) (lf 7453250308979743342630) (lf 647215)) (node (lf 1450033) (lf 1008905279020367896) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 8486421108292781178934) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7674737322161552801800) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 94567328645164) (lf 7305793463174249873470) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8264916049926136627228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 1144050653250650176) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326211) (lf 8191210129628363997196) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 112155286831115) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 7822230229749414133804) (lf 14295802051) (lf 14295802051)) (node (lf 15101304993) (lf 9371981937213971415130) (lf 15101304993) (lf 15101304993)) (node (lf 3244337) (lf 999887088273571862) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3260783) (lf 855780696961564720) (lf 319495)) (node (lf 11611234467) (lf 1035951066443415563) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 7822338320538517733428) (lf 6376005711) (lf 6376005711)) (node (lf 1648386740299874350) (lf 5460866824533992112136) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 3288473609) (lf 125353654517784) (lf 7674737338654227218470) (lf 3288473609)) (node (lf 12282405043) (lf 116553870213144) (lf 12282405043) (lf 12282405043)) (node (lf 14295802005) (lf 8265123229802647207990) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 8191020978444014092300) (lf 16577650871) (lf 16577650871))) (node (node (lf 117657878806662) (lf 98965375156276) (lf 936859780147445834) (lf 117657878806662)) (node (lf 12684992669) (lf 7527091322972686172188) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 7453160227091591118868) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 136348502523968) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1103492968507588616) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7453277321781414592534) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 936831192845123606) (lf 548883)) (node (lf 12148121765) (lf 963886874261880843) (lf 12148121765) (lf 12148121765)) (node (lf 14027382921) (lf 8265096202707324796972) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 134703329050692) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3219847) (lf 909835987118014534) (lf 1155211)) (node (lf 97318390243469) (lf 1144050654123114616) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 9371909858729212428340) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17181819088) (lf 747685508200841224) (lf 17181819088) (lf 17181819088))) (node (node (lf 10134659219) (lf 918820090991050763) (lf 8781559999676346351658) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1117009263874179096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 1117004865827602496) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884563640414) (lf 765699906978791436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 1116991672695062580) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 9371864809538799108124) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664121374) (lf 9371954912317672259668) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3490135) (lf 765696606027989018) (lf 1597587)) (node (lf 10847144912193109417990) (lf 981902375839809622) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 8412724198492798189612) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 1103512761730449446) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 136348502523915) (lf 7453277329477995986980) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 963864884028997656) (lf 7449468967) (lf 7449468967)) (node (lf 1712273) (lf 954863182198341686) (lf 1712273) (lf 1712273)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 46730922074117) (lf 1035913685531148316) (lf 936856486981271620) (lf 46730922074117)) (node (lf 105015777091751) (lf 1035953265466703896) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950549) (lf 1026940568519524416) (lf 16711950549) (lf 16711950549)) (node (lf 17249067257) (lf 7010528436916257636364) (lf 17249067257) (lf 17249067257))) (node (node (lf 121506840682645) (lf 1026920779659116598) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 9371927859933582409756) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 9371972927815693402198) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 999880488116797460) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 90170691747876) (lf 11074084997)) (node (lf 12416491657) (lf 1026940571136852058) (lf 12416491657) (lf 12416491657)) (node (lf 121509793849541) (lf 8486322028001467220020) (lf 121509793849541) (lf 121509793849541)) (node (lf 15973761226) (lf 134702925938750) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433745) (lf 116553869885451) (lf 882806693175001126) (lf 1433745)) (node (lf 1369129474381430800) (lf 1144013269854748696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134419) (lf 8043735279319965663286) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 5682263784414951669772) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 1008900883859898412) (lf 7674755366246876266558) (lf 954862087049461892)) (node (lf 16711622839) (lf 6715425576528734748700) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 9150539935839179931724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 8191246158425383026700) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 117656804573248) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8412526040109193527340) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248821409) (lf 9371972933313251541088) (lf 17248821409) (lf 17248821409)) (node (lf 3391797) (lf 7453223278585886048278) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3482023) (lf 107764488863812) (lf 1368199)) (node (lf 26941055131685) (lf 1144037459110920203) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8412634130898297126964) (lf 7449731147) (lf 7449731147)) (node (lf 2089199) (lf 720657313366704136) (lf 2089199) (lf 2089199))) (node (node (lf 10805715085) (lf 136348502523928) (lf 909818391173873702) (lf 10805715085)) (node (lf 12282388627) (lf 125351036977176) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 9371927874227233570870) (lf 52232641470487) (lf 52232641470487)) (node (lf 206716307161192) (lf 7010438364923710062604) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 153933305790484) (lf 954862082686615563) (lf 153933305790484) (lf 153933305790484)) (node (lf 4362592303) (lf 8412535038512355262492) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 9150621000632472748108) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 7453178241490100633620) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 139646432968715) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 981879282807078956) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 134700912967692) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 909828289865531414) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 891800697484918810) (lf 1138821)) (node (lf 15369412773) (lf 1008922873824018516) (lf 15369412773) (lf 15369412773)) (node (lf 1613961) (lf 9371900847131911159852) (lf 1613961) (lf 1613961)) (node (lf 61029942616103) (lf 16442982504) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3408255) (lf 936859783905542218) (lf 1155085)) (node (lf 846773498580123788) (lf 918820090991050776) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513262256791060496) (lf 9150566944242804670516) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17181573296) (lf 909815094786473992) (lf 17181573296) (lf 17181573296))) (node (node (lf 10403111059) (lf 954848892238331932) (lf 855780693203468336) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1026938369496236056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1008922871206674496) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358887647) (lf 909815095054909452) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1279038238836817932) (lf 1144013270459334708) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 8412670146501176623132) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 9371981933915436531796) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 7453277320681902964756) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7305766421785276301338) (lf 872488965)) (node (lf 12282355879) (lf 1026938369496236043) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 9150611975841031946284) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071983720075411622) (lf 1103486374122078256) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139275) (lf 94567060045848) (lf 7453340379872779288612) (lf 139275)) (node (lf 12819243183) (lf 1116987273641295896) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1026920777310011446) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 7453277314084833198088) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 1144000076319801372) (lf 108864000032838) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 1144040757645852696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1035951066443415616) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 8781415867995595816972) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 1035927979182309430) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412128323) (lf 9150611967044938924060) (lf 46734412128323) (lf 46734412128323)) (node (lf 193520556818512) (lf 8412724223781565628506) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 738678309885607958) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 882796797167697958) (lf 13221601413)) (node (lf 96768164659336) (lf 1117012563684425818) (lf 96768164659336) (lf 96768164659336)) (node (lf 990906280989769924) (lf 954862082686713908) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130857051963562) (lf 1103503967784779846) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433735) (lf 119855827861528) (lf 999900283486847014) (lf 1433735)) (node (lf 11879686289) (lf 963870381587218456) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 9150539923744552026166) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 1116987274916986924) (lf 936853183077679166) (lf 30238650343447)) (node (lf 4228210715) (lf 7896017197248293535772) (lf 4228210715) (lf 4228210715)) (node (lf 999920078253801626) (lf 8486466156383682871372) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 909804097522712588) (lf 3227913) (lf 3227913))) (node (node (lf 15033704604) (lf 119852807749643) (lf 15033704604) (lf 15033704604)) (node (lf 15369674949) (lf 7527091331768779194412) (lf 15369674949) (lf 15369674949)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9739988966106397196292) (lf 3473779) (lf 122058140024926) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 1117018061242564708) (lf 3020251173) (lf 3020251173)) (node (lf 14027448523) (lf 7896161325630509187124) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 6272568599774962565128) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 774704900767711243) (lf 7010555475006696325162) (lf 11879456905)) (node (lf 169328347856932) (lf 954875276826345496) (lf 169328347856932) (lf 169328347856932)) (node (lf 65426780905495) (lf 9371954895824997842998) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130745) (lf 8781325796003048243212) (lf 16712130745) (lf 16712130745))) (node (node (lf 2080612379) (lf 963869285632622644) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956087) (lf 918820090991345692) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 8265105231896812109908) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 792721505279934484) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 963882479503720524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 1116987273641459756) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6778806309) (lf 134700913033236) (lf 6778806309) (lf 6778806309)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 7453376400973216923670) (lf 286725)) (node (lf 10773348923200854310916) (lf 1117004866834595916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 8265060173910305767468) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 1103478676064174106) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122437) (lf 3408249) (lf 936853186835775550) (lf 1122437)) (node (lf 3020201997) (lf 1117019160485757030) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 9150539922645040398388) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 6125012661583527231496) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252833928) (lf 810733704162213916) (lf 7453340383171314171946) (lf 7674638256168252833928)) (node (lf 103915996995749) (lf 1035940071326973976) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 9372062982216054931510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007261) (lf 7010456379322219577356) (lf 2007261) (lf 2007261))) (node (node (lf 120407060603027) (lf 1008905281906409524) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819284142) (lf 1026906483658850332) (lf 12819284142) (lf 12819284142)) (node (lf 69825498701903) (lf 8412697198885266473044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 909815095591780372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3375445) (lf 828753601236353050) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1035944469373550603) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175202411205714526218) (lf 9150548925446248644652) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808136231) (lf 134701181108260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 85770966892555) (lf 122056528953438) (lf 95118293082253)) (node (lf 3288719399) (lf 1035913683047514136) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 9371954894725486215220) (lf 15101206733) (lf 15101206733)) (node (lf 2023669) (lf 7010501413119470108680) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 981870490002604060) (lf 882809992917844030) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1026940568519524376) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255893) (lf 981902372551442496) (lf 15101255893) (lf 15101255893)) (node (lf 140204310257855) (lf 6272640659568023879692) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506840682651) (lf 100064886784054) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 8265105201110486532124) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 9150566962934502342742) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 999900282278887444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 909811794104107034) (lf 2483134469)) (node (lf 12416508069) (lf 1144031962157006934) (lf 12416508069) (lf 12416508069)) (node (lf 5167996941) (lf 819754092523339828) (lf 5167996941) (lf 5167996941)) (node (lf 197919140266084) (lf 134703731900490) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 385035) (lf 100059182202891) (lf 8781559996377811468324) (lf 385035)) (node (lf 12819226791) (lf 954862082686615576) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 7896125297933001785398) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 7231979435594699227144) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626117) (lf 819749693805658123) (lf 1071971072872398928) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7822194192156302082076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 1144039658134208576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 909828289194442764) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 1144014369366392843) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 6715425585324827770924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025113761) (lf 9150612001129799385178) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 891800697216483350) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3342701) (lf 91270203375654) (lf 1105927)) (node (lf 3020251171) (lf 1026943867054456843) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 1035926877187342388) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1103512764549021776) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 123154631229464) (lf 7453340380972290916390) (lf 1140957193)) (node (lf 3557187619) (lf 1116992771199516696) (lf 3557187619) (lf 3557187619)) (node (lf 14295916693) (lf 8486466144289054965814) (lf 14295916693) (lf 14295916693)) (node (lf 17114783927) (lf 7305577262904345001996) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279781031942) (lf 819754097556504628) (lf 999907975907491910) (lf 84023517546408279781031942)) (node (lf 172626681348122) (lf 9150395794262824747036) (lf 172626681348122) (lf 172626681348122)) (node (lf 14832853197) (lf 9150566957436944203852) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 126452897726528) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8412535047308448284716) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7453250300183650320406) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 8781541974282720559126) (lf 286731)) (node (lf 15369281699) (lf 1144026464598868044) (lf 15369281699) (lf 15369281699)) (node (lf 1630405) (lf 9371864818334892130348) (lf 1630405) (lf 1630405)) (node (lf 134155788370084) (lf 134701584220202) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 221195) (lf 3506553) (lf 909834887606386756) (lf 221195)) (node (lf 97318390292621) (lf 1144040757645852683) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8412679166894570913844) (lf 16040845519) (lf 16040845519)) (node (lf 17248936113) (lf 7453178234893030866952) (lf 17248936113) (lf 17248936113))) (node (node (lf 5570207763) (lf 85770967187484) (lf 7674755355251759988778) (lf 5570207763)) (node (lf 103916265447573) (lf 1008922871206674456) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577716439) (lf 1008918473160097856) (lf 16577716439) (lf 16577716439)) (node (lf 2089087) (lf 693631315408535564) (lf 2089087) (lf 2089087))) (node (node (lf 981870491076804746) (lf 1035926879402246196) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 139650796011694) (lf 8265060165114212745244) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364451407) (lf 8412724220483030745172) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 828753600833699860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3539285) (lf 8191102050933888303130) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1144030862041055243) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 8486484153190006341676) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 1103492970520854566) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 116557292929035) (lf 7010528450110397169700) (lf 112710479093893)) (node (lf 4228243499) (lf 94562295316504) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 9371981916323250487348) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 1026906486276390940) (lf 999903583229689918) (lf 29139004497941)) (node (lf 105015777091763) (lf 1035951066443415576) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950551) (lf 1117010363385823296) (lf 16711950551) (lf 16711950551)) (node (lf 1153061708849987774) (lf 7453232280287582666764) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 121506572230797) (lf 963870384875814966) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 8265123215508996046876) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479630) (lf 9150593984532266614870) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 891794097059708948) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 909817295420342308) (lf 4630814725)) (node (lf 12416508041) (lf 1008926169741606923) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 8043600170231632674868) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878251) (lf 1103489673596534846) (lf 16040878251) (lf 16040878251))) (node (node (lf 81605370723245044590002182) (lf 9328656408) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 1026919677798285336) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 9150503894947532996662) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7674755336560062316552) (lf 8523800679) (lf 8523800679))) (node (node (lf 810733704834072708) (lf 918828891043889196) (lf 882809987549134910) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 8412490002516081475612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 7896161338824648720460) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 855760901994168332) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 116557292929088) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 7896017206044386557996) (lf 15369543875) (lf 15369543875)) (node (lf 123709890896033) (lf 9372063002007264231514) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 87970997403670) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3285391) (lf 909823892490108976) (lf 581639)) (node (lf 11745452195) (lf 1117015861950873696) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 7896125296833490157620) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 5682227753418909384712) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 126452897726488) (lf 8191246172719034187814) (lf 5435957257)) (node (lf 12148170915) (lf 117653516058648) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 8412697182392592056374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957162926262) (lf 666609717644263436) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 963870385950048390) (lf 918833285130780683) (lf 8781587038866296668234) (lf 963870385950048390)) (node (lf 103915929829532) (lf 7822239228152575868956) (lf 103915929829532) (lf 103915929829532)) (node (lf 15101304989) (lf 9371954907919625748556) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 7674521155976508391444) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 136347495432203) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 918828887084367916) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007331) (lf 134699302060040) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7674638250666331865110) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 8781587010278994346006) (lf 548899)) (node (lf 11611185285) (lf 981901276059746388) (lf 11611185285) (lf 11611185285)) (node (lf 1630345) (lf 8412670155297269645356) (lf 1630345) (lf 1630345)) (node (lf 57731273482311) (lf 134703731703882) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1269899) (lf 3416479) (lf 936857584882286662) (lf 1269899)) (node (lf 103915728511117) (lf 774704900767711256) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252525584) (lf 8265123228703135580212) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 17181819056) (lf 101165808287752) (lf 17181819056) (lf 17181819056))) (node (node (lf 10403094675) (lf 918820095219302428) (lf 891813893100847152) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1144030862041055256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 1144026463994478656) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884563640382) (lf 101165808320524) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1279038238836817932) (lf 1116991671687872523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 7896161312436369653788) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424395685918) (lf 9150611997831264501844) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 8191102047635353419796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3539287) (lf 8781415875692177211418) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1008923973335646294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 8486511174787770613804) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 1103478677137915946) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 85770966892568) (lf 891813892295540772) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 981879282806915096) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 963870381587300406) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 7010528434717234380808) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1116978478555529244) (lf 909835988728627270) (lf 46732801155093)) (node (lf 105015777091735) (lf 1117018059967332376) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040021) (lf 1117012562409111616) (lf 2040021) (lf 2040021)) (node (lf 2105599) (lf 7305676342096147333132) (lf 2105599) (lf 2105599))) (node (node (lf 103914654638221) (lf 1026920777309929483) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 8412724189696705167388) (lf 15235375299) (lf 15235375299)) (node (lf 193520556818512) (lf 9150621006130030886998) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 792724804620124198) (lf 13221568645)) (node (lf 12416589961) (lf 1035947770123173978) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 9150404814656219037748) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973761194) (lf 1103490773510832196) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695889) (lf 116557561364504) (lf 891813892429758502) (lf 1695889)) (node (lf 11879702701) (lf 100059853537304) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 8265096208204882935862) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 720657313635139596) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087519248516) (lf 1026915282369413164) (lf 8191264200311683235902) (lf 954862087519248516)) (node (lf 16711622837) (lf 810733699129049116) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 9371900864724097204300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 8781541968785162420236) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 117653516058635) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 9150395803058917769260) (lf 14295867589) (lf 14295867589)) (node (lf 141302345375905) (lf 9150621011627589025888) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 7674584207470803320854) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3359091) (lf 108864000491590) (lf 1630343)) (node (lf 26941055131661) (lf 1035953265466703883) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8486421107193269551156) (lf 6375989319) (lf 6375989319)) (node (lf 1958095) (lf 5682272789415183171592) (lf 1958095) (lf 1958095))) (node (node (lf 11879456909) (lf 136348770959384) (lf 8191291208715307974694) (lf 11879456909)) (node (lf 819754100241744018) (lf 126450682822680) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 47834326425623) (lf 8412724203990356328502) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924214) (lf 7305586270103599759372) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933305790472) (lf 954862086377865268) (lf 153933305790472) (lf 153933305790472)) (node (lf 4362592287) (lf 8486322014807327686684) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 9371981929517390020684) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 738678309751390228) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 139647305891904) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 1008900880973955116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139264581) (lf 1103478675124649996) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440961) (lf 936849887629803542) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 909815095994433562) (lf 1204357)) (node (lf 15369281669) (lf 1008922874092453972) (lf 15369281669) (lf 15369281669)) (node (lf 1712265) (lf 8043744281021662281772) (lf 1712265) (lf 1712265)) (node (lf 65427989127239) (lf 1103473179177041956) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 42334217805837) (lf 3441023) (lf 999910178688843850) (lf 42334217805837)) (node (lf 846771849111306380) (lf 954848888546885656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448525) (lf 9371927873127721943092) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 936836692550746120) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 963856091224653852) (lf 7453376415266868084784) (lf 12013723795)) (node (lf 1499191) (lf 1035945568885194776) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1026937269984591936) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887615) (lf 936836692819181580) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 156132597465100) (lf 1144013269854748683) (lf 156132597465100) (lf 156132597465100)) (node (lf 5033730115) (lf 8486457122796149047324) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862871) (lf 9372062998708729348180) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375389) (lf 855785094202769428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 15503581351) (lf 1035945571099918422) (lf 15503581351) (lf 15503581351)) (node (lf 5436448843) (lf 9371972904725949218860) (lf 5436448843) (lf 5436448843)) (node (lf 1108012517094375590) (lf 1103489672657010736) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253969) (lf 94560952975371) (lf 855774096133701668) (lf 253969)) (node (lf 16040468655) (lf 1144008871808172056) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1035927976698970166) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 855785093397463048) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 1144000075715018763) (lf 1071965575314260038) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 1144050653250650136) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1117015860944044096) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105569) (lf 7010555458514021908492) (lf 2105569) (lf 2105569))) (node (node (lf 6936696433977169445004) (lf 1116992772206690358) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 9371972895929856196636) (lf 55531042086981) (lf 55531042086981)) (node (lf 23623114832) (lf 8486511200076538052698) (lf 23623114832) (lf 23623114832)) (node (lf 3244331) (lf 747685509140365334) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 891803996422455334) (lf 11074183301)) (node (lf 101166211170440) (lf 1144034160575987719) (lf 101166211170440) (lf 101166211170440)) (node (lf 936861435992506508) (lf 963869282075672628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 827469) (lf 134703462809670) (lf 827469) (lf 827469))) (node (node (lf 1695879) (lf 119852807421963) (lf 101166210678822) (lf 1695879)) (node (lf 1450129) (lf 981884780365135896) (lf 1450129) (lf 1450129)) (node (lf 186922681647124) (lf 9371900852629469298742) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130775) (lf 6493920523659648335884) (lf 16712130775) (lf 16712130775))) (node (node (lf 47830836387863) (lf 1144008871808172039) (lf 7674755370644922777670) (lf 47830836387863)) (node (lf 3422904347) (lf 8043591149838238384156) (lf 3422904347) (lf 3422904347)) (node (lf 990912328639266970) (lf 9150548943038434689100) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 8781559983183671934988) (lf 3260681) (lf 3260681))) (node (node (lf 123156108116112) (lf 123154362794048) (lf 123156108116112) (lf 123156108116112)) (node (lf 14295801989) (lf 7822239236948668891180) (lf 14295801989) (lf 14295801989)) (node (lf 6913024067) (lf 9371981942711529554020) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7453232285785140805654) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3506547) (lf 12349341800) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 1144039658134208519) (lf 3020251149) (lf 3020251149)) (node (lf 14027448519) (lf 8043735278220454035508) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 828744803935240200) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940553) (lf 774704907143184412) (lf 7453277332776530870314) (lf 14026940553)) (node (lf 169328347856916) (lf 963882476215304216) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672326) (lf 9150611981338590085174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410315284664) (lf 720660612170072076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107144219) (lf 981883683873701940) (lf 6107144219) (lf 6107144219)) (node (lf 4228309039) (lf 954848888547180572) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034719) (lf 8412679184486756958292) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162391) (lf 101165808386068) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 981896874993221643) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1144008871808335916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 55531981545509) (lf 134702523645972) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457347) (lf 7453340372176197894166) (lf 3457347) (lf 3457347)))))))
set_option maxRecDepth 524288 in
private def p38916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c93481648eeb033c3b887751126220c3ac880d26320fda98dc0750576038a98ac1cd011e4c5298cc00901014c5e1919256a62b0444989c323254d4c4618f838ea61f00f4052530da5521efa985c0ed08e21d22984c46900d20e841fc530780d20fe2982c0ed08ee18843a444af895e038a3bdc77b019d4c0e06793018ee2224c3ac8080a5ff4aa4410474980d21d2297ec771019d4bee13982d2a49f493c1184879912e21e435251ab80be46aa03ec06900f94be6034808480fb010403e52f780d24982937c069008601fa92bc06924de21243db822f0026001c92b526f80d21d843c3926ea4cf499c11a52f5822a01cc288816c900b220c40252f3822a4aba409c7f11025498e93180cea5e31dcc06752ef857e1a52976d2db07314bae03480e7014201fc974d2a90ed14b9e26085790a8d4b962bc8dd4a5c70af41c552e186f20e4296fc89d0fd3225c3f447c190de1f0296ec2c707151f0e41287f10edd1db63e188490ed94a3e04a80f7052a4a3a96dc8890fed1d2e3a58824a5b312f492047538ea620b296bd1cb0b714b5636386f4a407227441dc89710751f9e90187e69113222c44452d38ef2033a41ac83510aa2282414c89710514b4617282fea59f07a4945d28b24994b361b192cb8722485690a87e6a59348dc17e52c78da2160c38c52c585ca0bf2961c7dd0ffa22448bf52c185fa4afe3ee87fd11221bda95ec2e907060d8a95dc0f52491226644d8899239d4ae617283630fce226c44286f4a56f30c42c68c26a56b120c07152b3891e16ba958c0f30e9d4abe039833702d54a9617292a4a55b224c3dd52ab91061eca954c8830eb94a560369294a54f01ac067926902cd4a9617e91f706c54a8e44d87e6a54321ac335529f84f209a294ec2fd24db48dc37a4767a4da1d9a94dc275253309a494bc7bd24db49b41695295807e01f2949c2e5247348e437a5291912a1d9a947c05b01694a361559270a4f7024403681e924f64a2e13487b1251322543de5267a4ce1eca943c06d24f5498e3b888930ec91d3e04a805101691d2e067874f0ef51d0e3d787b70e861d2c3ac881124c54a163ba80ce8e93033c3b887750e861d243ac880d24c7498c040528391062032940c7af24f549fe3db8849102149f63e782d2a4f707a411852798362076293bc3a109f60ffa93ac10324e7174c0f05271819e1dc43a187c905a549be03e800502c549b644a87caa4d7026c23e80e2a4cb4994067478391061e0a934c78324cf220c3ba52658eee46c40b147cf8e961f3a931c00907f1492604a81b124911dfe449877ea4c301f4925c0cf24961d6292fc86f0f31497618f8388a4a7494c3d7525b8396058a92cc8930f5d1e5644a87949013224c404418d812e06323dac11502d51e163c2886f0f69495e0b1807d24ab1dfc929c8930eb11df644a877ca4a31d2c3db524f8f6e033c3a587788323025c0c8524d83d208ba0c8c11d0321492e4498770a493016405a5247a30a1bca922c0970321462636391888fcb1cdc33d872c8eab1d543f2524386c60bfc8fbd1f70fcd490626f9231905a1bdc3a9c753111d480636391cf107348c444c4757a4021d5c3f38839247f0d8c3518546a47b02a4232523b82fe0662917c82d05ca1d4c3ed82fea39f1b1c38c47518de6473c44487510fee48ba8f0d1e10fcd48e617f9237910e1f5644b87d4a46b221c37b52258d864892919c8890ea21fdc1c852318eae221437b522f89221a6c916c2cd072148ae3a1881d092d48a625d84dea44f0dac386522585da0c5a911c38b01c216c2910c12905fd487e35e873b0dfd48768fd85b8a4371a8c17f52198d8e1bda90bc1f3007148563ab87f2a42716e425d8851242320ac26f520f8aee482a906c75310a616e2905c5b92413214c3a987f90725481e25e8546a40b1b4c38c52038eae48063f98392a3ff0e4c19591fd8fe61f7e44d87dea3f720a444b884e8faf1f5c1c987510fed47e644c91f791361f4a8fac2e305fd47ce2b3870ca3e30584195487b90f61a928f7c4af0d3547b63d1882b911620aa8f5c83911361e7a8f4c6db0e591e3e3a9878ea3cf20fc42a87eca3cb209c8f1c89b1071478644d8884a3bf1d443f1832aa3bb151c352883d111621ea8edc8271063226c41851d98f46475e44587d6a3ab1b640b08500a3a70b0c13851d18ace10cc22e51cf8de647362db91cb9112222c428460d8d7e18328e4c7350dfd471e369837d0651471625d84dca38707c41488270a37b122c8de51c18a3e146409351bf8ada0772000c46b0001175e1d785d6a37b14342d551bb822a053a8dcc2d3236f1ebc44987c8a36b035c0ed51b3901e46c64378784a35f036c06f803883e707cc0fa86baa35b1b6c36f85aca3570c440a751a981f607628d3c6950d3a0afc8d2c48f01c5466624085aa8003002400083f72332125a8d1c57d0b7546861888156a33f04540a8519d8ada11928cdc0d303bd466640488931039175e04d84850871173e2eb85cf0e19465e04d83a9089e11f421c4213844a084c01c51958aea464e1b6870ca32315d4386518f83ee09c242cc89710b146362b6870ca31718d48bc44b38966038a8c4c6f5230f1c5c8c2c8852307226c44c51818d961bda0c5c125031545fe36686f6a2fb13342678038a2f70ba41b98360a2f307dc1608242a2ef15e48bac4c10a89) (ReplayFast.packedGroup 6 0x5920b1c06b02c510960498424814702340514429812610a2430c88b10f51f8e44587e28f1b222c3c647a1912e1e823a3c8830e8d216e44188608f5b220c3d6485591264bf23a0c8930e81205644988688ffb224c40a47fb8ffa1fea3f7c7fd0fdd1f763fe87dc8f4f1ff43d347918ffa1e42429c85510a520fe42a883e905b215441647a590aa1e921d2c87507491fc643a885a8e9b226c3a646658fe21992437c7f110e521963f8886490971fc442548258fe22092403c7f1100d2126424887090c72124431484790de211a3a2c8950e89200e44a88028f5722543d546a591021a92433c87f0d491ffe43e86a48e9b21dc352466590ce19921d2c7ff074900663a680188e8f1d1c00c47458e8a00623a0c7410031474e0369324a3930444035925aa38702648e9518f8d7a47228c5c099238510e604d84388177025405d40b9812a02e2307c6bf0c1d0c66361831886371b0c18d517980ea462a121c075048509c604c82708fb302648c7417180e605c205bc095016d02d604a80b482df01cc0b7416d80e605b2309c6bf0c25184635f861089df1b0427743178d860c5a18ec6c306390c5636183148dff1af437f418b812e062a0c4c0970311063e04b818e8f6f01d48bc416b83621ef2067c2cb2569021604280cf02d6439a3aec7b7225505ae3da8fad207e05ac764911b00e605c43ae81cf0a22455a3aec03f01da023c153806d0a2a14448a887d922ad05ae04791070f36446a067c085019e49342c5816b0f6a0aa4048835d1eea40b47478f0b007e07a407682770eba09a23dac0730f6949362c580cf010a49340b5d03302d63ae294ac5f1007105ae866807302d604547cd803f02e201b40e6808f055203b428a8511221a44443ecc47726051f1e3ec88750f8d4936926928b86ba407a940c0ed252949361ae8e090f7a06dc07a81e10b9e1cfc34e475d80da1d743df47bd81ea0762067c0cf0b150706039816a819f02149a580cf0f7a41aa0dfc1c10e1606fa8ccc46d08ee443c20a910ca073107c34e47bd80e605c407d87b38a5a07823d7cf1d032a3e1a118d03b03d202441548255204a09d413487bd112a1f2c3df88830f6601b415482310f5e03c484e90a1082a188484a47af85520b4a3b9c27704ea3c92067c07302e20aa41ae80cf03aa411428f904120760954812904704ea188493d40cf855240ec0f4809100da0954812904704ea49ec13486210f7a410444a851f082a1dcc822933b2085021604280cf21ce446c88387af207d1ede13a825521791ebe047879b854e44ac12a879b217a4564078827522aa49ec20a862122a11e6e0f482a704aa4a6c85e40cf819e162e9ac9038819f0aa4067934b0b163f9c79c83230e9e1de6858825522051d3e074806d03ca0a048dc822e8b17162c1ae8fb88b170c8c0f4809100da0aa41ae8f0b04ee4a2a067c2a9269646648198fe7039a0c8c8359103019e03c420f910e819f0444047806d24921edc3d7884911261de43c3879b0f92033c0b3846709e21d3c0c981850a7a162c9679110a49301b412a933121614666154835d1f720c8c0f4809100da49343d988830f7e09a413a87bba04a095481d474f81e64bec3a7458f8b8e4662187c25521b102162c7830f21ce446c81f91071d923ffc03682a7011e07a40e5808502e642147d680f52491021607681e9054e01b4042808f0eb2224c3dd929e881701b4042840b0eb218544499280a49306c4924934f04e6455c13487bd112a1dcc99d930122a90c3e187934aa59f17142d5430f8b1e4b3c159806d061e3a3c81c90331f7203b404881e903a2493492b901f0f6605cc4418f750f7e4aec1398268861f0d740e682b3012a43fc7f38eb91c7603b4835925701ea440c0b98f9b0362016405b81dd0b9a174c2ea870d08ba0c3c2768156a69f17140ed52998d5e196a2c7d29926a2163a9a5d0cd06ba40b2980c5d303b94b3e191934f1f71163e94c92cf25324d2c3e0858f26b146f603b840a8b1f0d7415981cd011e14f47f38eb91e7203b4835858f0b8a4d5c0f091bd0b56040c88684f1221e11ac98a458f807a44449a980ed039a0acc835806d011e163c2e9910f26024cea2c7c2b326b64c542c7857b19f94d6e2c6857919f94a66873911b207e441c7648f4b054e023c0f480ed04ee4a629a5d35126964b3e81690391e1640cc03682b3011a09dc967534ba6a21f049a5935986ba43fa9abc06d08ce122c2479267221a189c88a534d86ba3ae29a5d34b00da0734047934d02220d7475c8f3920d603b401e85c503ba064c0c287970ebb220c3ae8080a6ab16bc2d884d10abd4d2e9a593538cea1cc639b8730a6a34d4481683231f714d469a787c186ba43323ccc7c10f314d3e191934d86ba3f9a9a5c65b0d6a158465c837919e94d262c18c1e90371fc440d5347895211723c9c8930f254d1601a83eaa687025c99b534184ea49c299fc06d04614cf6240869aa67703c423680ce8eef1ddc0675339820a11fc0715337820a4cd624080e2a667498c052533183ca08ba98fc077263d4cbe04892a6a65b0b7c98d522b90121d623b8c0cf24561dc2995c2d901c54ca60c981d8a64f0e842145267a4ce033a992c2ad24994c8e4058817912a205a990c0990572038a98fc51502d94c7603480cf0ee2224c3ac8081000e493a98cc2dd01c549a621d8496901b)) (q (ReplayFast.packedGroup 6 0x4bcc0f08ef90b6a072c2e985c51eb23d6c23692d30eee4944423822f063e05842cb870f07114bf63948f5ea4b714f497e441b8016496c20d52fd8326061292dc0ed04f2496a97dc4f10c2a46f294fd09d08de11b48518729213d4a2e0f98226a2df020492991d2a2db175438650c381da0a9413a87649ea31b0c35e83588e971d343e9441b80161d2c20d477384ee03a492a441ba18603c40748e731eb2106c7a887731e8d3c9640983f88ee707a415282550ee63c94134804f0f7e1eb410386051eb9430e0f4928b253e39ca754c72907151d2e00582a50e963a7475480c301e2427420d8415211e428484a839d0f7718843dd92868e97002c3a580f121863b3c07a9272a28b0b2c39550c381e203d4042809500a2430c12a914504e602e425492faa28b01c4438916d082a45143109136a18703c48b78275218545be8d481b701ea0784028807101e20254438916d094e0a6405c516da2da188430e915f253645ba8d5c33723554bee12a9140a5d70e741fc52cf83c206dc2e750c3883e430a956c6e50e554a2e945825525594ae6258869ca55b07a47a3929f84ee495294dc2cb252f1234071528b83d21dcc92a525d89521a72754cea9209e095483c4ea983d21d7615282750eb91d2e00580850e9603d492d827304ea3aa402d80b5036e06e492e52678e524d5292ecded01ea07a403682a5012207842e7870d1d9e1ce42e48ed1039e11b494292ab24ba08ba712c72905960e323a5d267010a002c02880f504e602e495881b70372389403680f508760a940488e470e1a07842da85cf0b9245048a1849d039e11b43a550c5a3a61e148e44e2580a203d413980b908764ac40db827503d20a9412a8e25218a07842e785b52186127441092ab045e4a1c18f861d218e49f61658386a4cf002c92dc1e924ab0a943ae400b80164182434d2a925f11de607c845901711db693e87608ecb079c0208269261a01fa0b1c04703ce02843b68268801702140b1800a861f0c7c19b8fdf02e64722005cf2f01d209dc15280910ef242b44348f95032a011405087690eca4aa4956826900160c3c759807f02e643647ef833702e2144428a90f321d6073c23b885490d343647978779215a03a413b82a504aa3acc01e88688ef303a413b82a50ef112663fd839282c7058c042849921b10eae1d683ab0d75126618f833702d63f7c7ca84991d6603b40b9803f0f9701fc92a91c88e9f11bc24b471f85961c7c1c641638e9e3acc07680850f96058c0b58f9482c703d41b881d903c2064c0b18fdf235705c41c38389059643d639c86e50b3e1caa0b1c03f021a072c0b9807f0eb21d6c3bf877d02c6059409e82e30db20bf419490e98fbe1f4a3e5c0ed0f830a9413a877983ce1d7694b82688e9f05ac7ca849921b1162e3d687be89330a9412a90ad21ea09d40f3804b04d21efc94487ad0f96081c169860501e243a420d90f0810b162c042849920d508c642985b6810b02143e08499206608c479c874f063e1de475c875d220546669259280a237446c0b6475d807a03a492482a7063e08bc0f290b10eba00f407480810eb64a4414280a08ebb064c0ca875d1f351de63bc80e9054e011c0f28281045e1ec494880a1032646a23a7d107068a3f9c18f80e9054e07343a78eb924ae05cc7cd803d24b607948588285007a03a4434c86903261d9e3b380a090d3077429988688e9f0a9c12a874f21611d7608a91aa89331f040f482a70462021418f84991e1609dc13487bf2556474a24cc1e9054e4664134835d04ee3d2a118c58b04621f04042875d20663ae424c906a8f7b222c8894499854e441c0e6808f00da0c7c93381e5216238ec02d87bd036e03d4076927b0ef6209493882730172078421d85cf0b6a1264887527b83c249de2e285d3222211b4887526782d63e6c01f80ed054e496e1179249a4a21d84040475d8f8208c4042875d2516421288dc6ed068d1d760f482a7063e1d7476480ed23a61ec492892890ec209a413992bb1f5a00fc040475d863e03d40f48091054e01b48e987b125564a24134835d04e609d4747902501da016c05a81b70eba4a140ea90450f3717140f0475d9c1203d40f085cf0b8a410c23690448463162c3cd87c1010a0c7c835875d046240fa3aec1e9054e474c3d8928904d20d743ae479b8f36162e2c5911aa3331efc1a6d2ab045d0d161a286b306991e6e02880f30f8201b4042831f054e1e6c8199107011e073492d910303c249242da87b924a2496441292d30f92466488885c7221e0b4c24e8273087602e292dc2a7018603c4887841b082a442c889910d073a1884927c2350f7749fc1fc479b8f820a9c042831f03d2474c3d8928904d209d43cd835d0f751e6e048879a8f8340b43e090e6a49b4aa404051bf811a4cca8d0c06d249d226e0369266912f1b3495c489581e2125a449c0932615222e15393048e8701bc3a1488381264c9a440c2b3262921fe239927690fb0234975487b8aea46fa43bc077267121d6235930690e702349874871855a49ea434c05f234102060348080810701a4041407f80d201fa117c06d045d029604680a484d302441344185811e06121fdc06f07f50fe603783f88143023405044278126109a1fbc06f07ed0ffe03783fe87fb01bc1fe423380da08ca11bc06d046d08d6036823482cf01ac0b3416580d6) (q (ReplayFast.packedGroup 6 0x49641c091d2898f407c07b903f055a4c5c7dc81d903c206c47ba803f00fe1d6492c91d3063e0dcc1c1817115f60fc637287390b3e1cba0bec00b02fa04049a843ef807a112c03f83a5a5d2028a0c0c763104a126a0bec0fd061e0ab40f4809100da002c1f7815907e207342638f4b007a01fc3ac875b24b24a443be91d3250e0c7c36b835f02fa06043da80a30e823eb42ef813f097e0ef43ff83a50c424562263c1cd22420ab40f4809100da1d9495d8fad021a00fc03f87590eb649643a0877d23a64a1c2ef86d706be05f409f84bf0d4a1d5419543f180160c3c07e83ef055a07a4048806d07e20d741af8f4b007a01fc3ac875b24b22154948877d23a64a1c18f86d7093a1ed47d6449d8f2612721f8c00b061e03f41f883ee88171a3c38643f186ba0ab43b29085012a01cc15681e9012201b495d8fad021a00fc03f875924b221543a0928708ce0e6c1f880e322a20afc205915b0a3e11ec8ab449d821a06543a08185014604fc2ef83f1098e0ef424e43ef87de0d747ff43ef855a469492b8323225604441f7825121790fbe1569257064607a4048806d008201f43ac877f24b221543a08165250e119c1cd84f107de18548de91508ecb09cc14a8765217903f6187800b26b603f49ac44a38d121caa07ec0fd094642e69ae8e8326c23b0a251c4a321724d2a8d4c5e50c1942e615682572352064c0b182532171128e251934aa6c30af419b8386a6bf19d432c534b84ae41e293dc1cb1f91128e9a5927b03c216d403882bd055a02548d580e309464c2c40e935ea60b0ab40f4809100da4a149559304a6bf0af404a80e308ce126c8a05143839e450a9a5d34b26bb0af4862c387063e431207ec0fd02023a729adc00b26764d66747935784ae40ea9a8c35d21094d2e12b8ff4a677499c005825725030d74895527b84ae3d1a933c35d1d91496e03980e2a34b07340e58ffea2430734842430f801643340428eb3061e3cbc89080e7007a01fc3ad929104fe0282349c6930e19448e01e807ea243064c83091198202076287fc2b125090c3e1879060a1a315c4386430fa1b20214759800b21a206c47ca803f061e1d6404150ad84a242b2187d02d219a1dfc1ae90e7057a0c3c1c350d1801603dc0ec50b586da0a7a042c08521b141be15e93368b17079c134858b040d3fb60a8815702320c527cec5eb0cb53d061ce83f69d7b19dc071408584ae002e00580852231033e03980ce8f7b0e743a24085801602148814773854e1874335449d874a1ffa249c2cb2349106e2f2865a82d749fc1fe40858016106c81d400b810a05ac00590d1092641ba0b1c27b02c5124e87f8f4109263af4073803d22460ab4040875924b24c2c94380d901ba035424e4767a616192a249d0ff055a3d0407d82552352078485a819304f6058c07585d3224110461728360827b112c051400b801605ac09e90331e1607a43b9413d80160a9c036816b010a023c20d8f3920d603a42088eb9027a124c7f3833702e2144428a9111221a073c3de4493811e072c0b98f9b24ea3ce401e910f09264c0a325c7590101124e233927708de11b40ee9115222206d4933413d88223ae401e80e9054e01fc3ad876125221df443184931fce0cdc97981c11f3600cc00f8109032a04f405082f904e60a041ac90b10de2089c88985f50c95124e01e807f0eb2023c03681cb0f96215418f8493221e040c93d449388de11b488a8e252221104607482a704aa46a485881930502011c3b3400ba05a002c866416b810a104424990d11d7a05ac83747bf85fa1f543fa83908b1f21a43df416ba1fe46ac0b58fed1f3a05cc01f912301ea0ab404a80830eb24964985928701ba1272249c411010a124c8668eb90b1e3e6c0b5906aa33321543a3c75925f1163e8358747221e03e401f9033021a03b404782a700da02548d58fe7039605cc3e59281063e1d643bf879310aa05942789199222a11ec88885c70b1e496c0ef519988ce0b2c071838d00ee1ca4886847722211d1e83580ed2066023c153806d012a03d43a391ab1fce072c0b99198a35703d48d581e08e8f1d1c2358077221946e607c81bd08b602da249c49301ea46e299cd30b0eb14cce2358774a373106c80f512580120fda861c7050d39124e2498411010a0dc420d8e8f203e07840ec816b03263dd48d5803f1f7205cc08590c325021d6c3be92a50279104620f84108ebb46e499f4493801640b2208c08508224344890906f01e6014489190ff055a01c404a81e10b6a1274438928704e61ee405c882508761d74249510b89f6059a3aec46708de038c1659124893b187431091252536447a208c0850eba433488780f100a203cc12a91132162104413980b5017210ec24e906a8e8f119c23780e30596445224ec19303ca03c4819808f054e01b40f092bb0b6a46ac7cd849d1fce04340258821103e208c0e5874725561e543e7822f267e061416a82e90dae1864263917b0fde1a92208c1e5054e0b4c3e687ad25564cfc310910d0822442c0278605040d1d7620d902d208607a407882550eba4092998c033044d4c9e0a0820d00714c96390870ca62b21243365145a28a0e1a987c51102e14c361d391bca5fb01b40488f591df2072c1c58387063e474c92892d308da11bc97e8f5aa61707a4983d259260b08bc980c31f070d165e0f4806d0122) (ReplayFast.packedGroup 6 0x21fc8d981669c77010c6f6c0ed01011ffe2f586548b9f03a42228049237d167e02880b68b2f04740e0458b8b4613442ac4321823a06220c5c553031505f630d866a82c7048c0c4408589a2158c2cd855880fb03ac024844b014901ee0c4818d024a1562005c00b00fa01ec866906b220602140808e3b03b2078407ec1b5036645b2042c17d1d723e6c0b98fe7206604040f085c52222073c2e9910f01de49dc7cd803f011e01b49b0910705664c0a03dc07d001602140b180e501fa03bc03d80e70642427478e90790b2e01648dc8e17055a0944850904f217202d405b827308b2162c302908e8b2f165c80f4321a4e60c82192d2bb0362016414b829503ba3fb436085ce86433d648a08e63064240440b98fb1257606c414b81dd0b9a45b2190d04323561ffa07ec32501fa40ec07e8321083e3b0a190c0fd02c6002c190859f1bd9394e0db870c8b3f03942cf81e1057a0e2c39c809524b60e1c2d08343094537b694080fd80163b440058ded26c203f26f6c32102c60394939432180160c840b180e500163acc0758ded25020af41c581e10baa17141c386e706961cac35c86b705e60bd47618f4700e2107404a805101c600e424683b89bdb3acc07580e503b207842b785d51bda095c7394ded84ae06dc6f6870c8b3f45040758f4682c7058c80f81631d06021403e800b1ca6167c7dc8fad1f4649ec15681e90122427c8508691214611ec30e91a09f5b4bd493d8fad1f92143484a84790d22428a7e4c5c1090216c439490a308f2104c84a4fb982c64d427d9c5f325293dd602080808b3f4d447298f750b3e3e8e97990788b3f49ec15e859f26093dd672992f526a249ec7d682bd253e0e2a7b6cf6d08da11dc8af4f6da2d611ac8b04f2f806a046408d91bd1d9f18ac31886ba9ca741e42cbc59726c24d422cfd09d08da427a2cbcfc902e63e1a0b1ce83010a0ab403e800b0b2e167c7ba903b020207640c981b104a23c2c0b190248b3f04040b9803f20763ee40f085d30b8a410c822859f26c240fa2cfc46d055a01b404881d52605165e005807d010a3a0c72981011d9e0af40ec81b503660e2c2cb859e8ecf1b0c386459f8202078439c859e8b2f394c15e82ad020207640d887670b2d3b3e9408101055a07640c981b106ba3b3a729cf2f02020ab47298fa3057a07841c58f6d1e8e1d9e01e87669edb3db415e809524b6119c2d091431f5b0af49824f6d9eda3fd27d1ce5325013db60b98fa29ca704041568e53057a07640f081931eda4d8412892fd1f5a3f527b6c1011ca6078415e82ad23563eb47b6803f0ecd3eb60e581731f621714982846d1f65394e1568e5306ba3eb47a581951d9f09447674e5382020d7472981d903c206e40db916c9d073a0c1924fff8ae61c327eac1631fa93a0e0058e83020241847478fff24cd41869ab810104ae4a047ffc2bd0716078439c85c7070e1a447efc6e70e553a0e00580851d0640ec00580851d06040494082bd0716078439c8f958cea1a52741ce831da3095c7474e839d66040412b81e124ce0af49b08e8303961714768846d26093b3e7a5816321793ace7678257228102160429060893b0ccc19e83b187660ec435d4085810a3acc005849d01de43c4797c10124e5127624e90d89c13204c1fb449d810a3acc005807d093a3e547048f2f020207640c990ad007a09ec050924d0ed138260809278893b40b40b990d91fbe0d749b090e6861f0dac18a407d80fa0394187849d1d7203bc073906b221e382479c4e9da4a64cfa704ce3b1d391276005817d061f01f4072849d01de039c187901f20863c2c7048e9da59e0762187c07d093a039c060830f00163a747ff835d1e963d1c979935d1df13ffe774835d1e960af48424e9d80fa127406080e5061e002c7ff8e9d24f241e4128904f008242c285cc1bb0d253ffe03e849d061e002c74e8fff20f20af49b090c51f9142c615e933901053ffe0608fff1f460af40609085a6161d648424fff857a4c2c3ac91ab1ffe421601f80829fff4d747b64e9da6a201f424e80e501de1ffc0ec81b703c20d7472985ce8fff0d748aa449d80164d6403e830f0016127499d47cb82aa15cc0e2466d852e06ec958459f9c8e1c3224ec49d21720af40f480c30182094c1c5870f070e0c7c8e987b10f724a2443782690cda19d47af827b218d127624e8e9d1d8646ac9ae8e82893b03949a5935d057a0e2c038809501c6095c7fa838703c20d0c1c0c5a10e72128a192c00b06434d2c74e40fd84ae499a03ec00b01fa0e0403e910320660c947cd92f31fce0af412890b100820c82192d033057a0c949b08fe6864b00fc190d3010f9501f607e910301fa0c3c1c0800b2066441c2cf8f39007a01fc3ad877d25220734036808f05661d6442a9259262e3f9c12890b12226079403e933f063e0c841928621093a44347cd81150ecb14540b7459fa20e167c819407d83ca01f4352d253045d167e07b80950566073498b8fe700e6023c03682512162444c0f2807d0eb2496442a933f08ce187488a82bf01c505ae0b582328b1f0bb418a438181fa002c75c817d84ae440a07ec30f001603f41c0817c898f122c8de4381857a0ab499c92f882fb03f40be800b061e0e0478582ad03d2163c134827b204a094481d4381a07e131c80f83810eb201f403f9025007e4a3c0d88f748703)))) (q (q (ReplayFast.packedGroup 6 0x4ee29fec56f0bb14fee2198462a7f3178c30653f785e2051418d53f58afa15129f9c36d01660a729f8c0a908c10f861e783e100714fbe0cf91ed09c54d1600f9344a7db0df41c94f9d813602647ce53eb812a0264111829ea7d3085418e4e9d9d3a02029f3c8310a014a6604d809925314f960989228a7c34f844ae53e386e21f9637187e4a7c3026c04c841b27bf198453e53aba75623fa9eec1611ff14f162b693c4a7b7219c41684dc94d3198453453d98aea11829d5c09b01324eaa501c66314054f5e3398696a7ab026c04c841aa787158c9e153d392ae25429e8c137257d255e04d809912ad4afe95f82fe92af197c20d8956a79f086414d53cd85c604bc17f52c3a5860bfa9e5d3a7071d4f261c19188a78f3d3c13d90be9e7f09ec13a8f3ea167221c3ea92c49e473c8c13b90b2a78b026c04a84ad08c14f0e04d80970b3a15729d7c099275e4f0c0ca8f7aa787025404c8f149407026c04c866114054f0625e84dea763026c04b85652761235e9e093c3118604e446b53c3826204bc4bb53c19176241c09b891ca3e31b648f853bf8fb620b491453bd8d821c329ddc4bd026e4ee626f93b785fe4ed63ee882e8f970254016801d012e1f2c0df53b3812a026414e53b18996157a9d2c36927494ebe04c809720314eb69d689c906f2269a9d6c373070627da768c4711da14e6e195939b0de94eae20d8661125d280e20d8a02a753026c04b84d10b4a15829d3c09b01324d7a9d2c215053d4e8e04a80972743406c9cfcf81032a3c628efd1df113d4e76195939b8eaa22429ccc57d0a8d4e5e874832aa72b1b34174837323fd4e4e01681c0a723218444f538f8cea1a6a9c6c6e50e5d4e2e02e80b8a7131f541438302a70f07e40fd86ba940b45dc2bc8a04a70b4bcc1b680b6a70711c41d083ff26474c8c21453818b8a16c29bfc06d03ca1d029bec4750742189c1ff537b8c4e0ff29bcc56712b14dde15981d525094dd60f28204a6e703dc14780b8a6e31b3c38b536f8202038a9b6c2b905164dae0f88270a6d319846204899913222129b3c441087a3b929b2d08522fd480e9018546a6c7040c07a8eeaa6c311ac75c83fca6bb00f422080a28f8b21bc3e2535b80be05529acc63504854d5e39e870ca6a30af41c352ffa5fe125a9a5c0990586038a99dc12324894ce63a2875aa66b1fd41c9480d80d6203298cc06300714c5e39c872aa35717b48c5c6eb0d75443e23c861b07f12a3e176836b062d2a26161838694ef475c3fb4a6da3061c52520c583258e289e2dc8853114127a610a8314932315ac386495989a2156a0abc1170311054e0ab801f02a523c653b88f1144d24ce1ec860c91e32564499910f1512023c046899114da14bc4788a41026212ec0ce91ed09bd26464ac8933011e02344c8819d026223c24c8c7a710ae443c5448991151e16e42c189e894ef2564499910f15122644547808f011a14d42958a6d1482160c2dc819b0f42213a52cc3bb09b927a62988a4092b3256452c89e9221e2a244c88a8f011e024c53b8a6d0a5e14d45208a270da216347d8883f11420de438c4a7793222a3c04780930afa4454502c83b109e16e24acd31706da2564330866314ee28142199043083646ac162918aa62f15a48878a8926171af497a530581660a8297ec21920854bd639d870ca5e703e405c52e98afa16e2042c433010945ae44392188a9b16342a6510fa21e221c3f4916aa59f132c27752bb86f20d9294fc3bb23514a563768524a5031bb41a4527b8b0616e293cc2e306fa0caa93bc2ed063149ce1f18610a4cf1fac8eb92d0a42315dc2ad51bf8e7e1c328dcc82b0fd546ae3308a77234b179432a516b93222a3c047809106ca0de44f451618ace10cc2ac515f909e16da8adc6f722b3221c8abc7d525a145562df91cb0ded450e2f2912b87ba1832890c7050d2944562be8548a227023c0498fb1097a20f6908883ca2231a8c1b3510f932248645475107909e2144414888909be1a7c37b49918e6e2642866d0cd05fd440e0a484eea1e317a42f38038a19b1a8437b50c7892216da862c4dd0776119485ec4910b7d42e62658558a1631afc38650ad895a1a52851c2d72631428634080e2a12b1b2c847c6f7210b4b6c1c9507983ae038a830c14b063540963f5888922fd26ee09c819c932326444dd87ed107e40948308932a04b023c04985730ad241e24ddc9bb011e024433a90250e5941e652c8fb1144d41ae33a872c932326ec0478091132224cc33a872d06e20d943f690618f4a3f9a6fdd2a30f3d26464dd808f01260234048899114ee197c3308a0512b219d41b680b30e561cb43868dfb0aee0dc4219836514b21fb4827c83f0a9126468278a27011e024c04886bf0e1a0dac1b6899112b20b943318367140a1fb42f28675107e19547d8843314b1413e4dd86c10e1a0db44ac86630cc2281453b83e30bca19d4308872d0cae4116161918aa0871794307502586e20d927fac2e506cd3f9e047808d033526ee36d8a890dce1b144dd4fd5a5ce3ee441e49bb9376023c04882e906ce3f263f58fb991121bda259c48109653ec625e854a9f5b01b4408928324a24a14007933e9f47025407a80e29f37159c2af4f5980ba02da78ed29110153b461d08ec387f23ae691580808317122c28c818b0aa6075c2d54eb382064cd2741c06b09f6) (q (ReplayFast.packedGroup 6 0x16944ac54f38e721cbaa78c4bb0a0553be36a86cb0da2378aa76cd9b077e35d22a9c1250aa553ae0f282b3045d167e079859ea9d3014c8cf54e78996156aa72c5ef0071491e36392470e29155e09285572489538e027860507893f7e1c58fdf070d538624385550b5d537e08e92aea9bb17c42188654a9b715bc1b691be90bf07bc121485d88d6188430181e50c8e217c42e885b0f56202492c882107f24cfc00480c1040e198c24b54d980ba02d2a1cc6272871535e3b487ad040d53562b884eea9a71aac3538524a9a3068c05b54cf897a1372a66c5eb0c7d530ea61888e907320e438a54cba4661be2a64c6730c79531e39b872aa98b0c7c54454c390a616faa60c8530ff152fe0e984fb02c952f62b38460a9770de444c54b981ba0e1a2e8c5cb0ba1528e35a84ee8ba317443865491a9465242a5bc07700ea1ba431f54b58eb201faa59c281014952c639f85d89097164c4258788a95f0c7c44d54ad901652ae40b8426a953079411754a780ee01cca52c6b50d5e1492458c47700ce074c27d88b1101b03b41538855101a1d64002807ea947009c00d836906da053aa50c1e923414a1e1569286a93f09948bd489991324b52a48c0d3003652420f6c1ed03d61d32a4ec6250de61d34442549b8bc6183a8c8c6c32321526640b87b0a92f08c438a46418faa0c0a31ec6410d5e18f2a4ac0d303c1524e00883fea92306ec05a548f8d260982a46d10104ee445aa45d01d032a3c6aa44c753238951f639b870ca8f71cdc858547582e63e12a38c6c70e2951a62198654a8cf02cc232544183ca5102a2cc6e328b151861bc91cea2b3456437c51db81a60784a25518f8fae4b42193c5310a6e0c9a8b1c3551fa35134a3843279fa2519c8c78161064e05cc06981e122c6124403b8071004e006c21083bb23b65184a3e89aca8c312ec90e84e0a3b7009c00d947d1365463e19394671fa205cc8b1849100ee01c451b85370842284c1dd85b923f613927e8c32701a607848b180ef01be01dc03a80731f9a3f3c7e38fbf0b6211ac31087431d863f4499f4ec3802e001c7614fd1856a0acc7e887291f890c9e06981e100e601c473c80d328ce07848b1849100ee01d4038918f063e14dc21094751d463a5474d83bb28d21884191832723b651ec74c518f81a6078406f807700ea01c47508ea31d2a3a6ca3485b10c42463c1aa9460a8fb51f40aa83552895521e2488f94a8cf519ca26947101ba0e3406f8531119616c447c88c506fa44baa33d163092201dc03a8071119614c429b842111b2234c1dd84bb09ba20bc3fd87dd06ae0d5446088c505c6519aa42c3c52907200c3ad54818eb220241fb547f9e3a028a8edc9b9144a28fc25d816123b551f6370835328a11efe17187bea8f73894320547985c251de1b8834ea8d3037c36f9468a8eb034c03881e11d4151a636d85b0a89701cc8b980711d2d4f76013801b02a20dac0aa51739efe05cc7e15171846e1e140b3516980e23a828b1d4692896037c06985310a6e16c48b181e100e601c475091711f99458ea34944b01be14c42d8916900ee01d4038947128e645cc8b191670d2209828b9c0df0b6201cc4dc93dd147d45c60698027003605cc0f08f8b06ae05528b4c0d300ea43ee0f09064a1f3459c87c90ef0c3643ea8b3d17122ce18748b451718c42189c8b9516380ee01d48b891630c4243da536ca6d109951ce36e921ea8d3512ca349471118a238ca2588f911960df4902823184622282a38c0dd00ea01cc1c58344a8d3512ca3488f8a8df0df4902946d872251ae3fd88a2a8d301d4038835706aa230446588c528bb0b8c1be86d30e32227445187d50ff60bf4a2e8390a8cf0bf40ff825d059a518e1b98390a8c351644dc544ba89a0d541ab807500e2512c47188cb118a5184460544ba89a0d5c36d83550a6e518c298944aa8cb1f5417f546380ea01c44b98a1d135a273ca30c5bd05c6213c42b87d50ff60bf41cc945d83fe0b3412e544b804e006c0aa80d303c201dc03a944b026e3e147c68f790c425172a25c979130a258c25d85bd28964752a2ed45928b9517e191908aa8bb29ac477898f1372289417181370b7a0bfca2dd1d710a1516603b80750cf619028c8c36b2321502e96288c0a8135024a0554578ad21c328edc50123b61372a2ac1611371514e03b9076a8a301d403982ed0695513e03b80750bc618faa26c6db231d512e418884ca89312eca2391db23a9511e09b9228a88b1d7c40783f7001201faa21c6510ca618e2a20c2a7234150fe3a1933ea3ff072c0e691fea87b47f41c9543b83ca50e615a933ea86f1254a1ad24d104150ce4028818a86317ac32e542f8e6e128aa16c5eb0c7150ae22b9429875210e2a13c6e70e59154e2a99244a84b072c0888166a84703d40d180b4a843134ca0fc3b70d7550762aa85d6a8370ab411b541980c213b41f5451b8242146c0b7541783a2059aa0ac5670856162aa09d0850df1504641587f6a7fb41e49fe45f78fa61f743a688910bee1bcaa06d40d281e2a9409b8b9ca81f04bc09c8b10a81b2b3c5b181311905502e45b88d302722302a04d409120604dc48c5409826204bc4b9540780e605b401680e2a7df2b943228ae2a3bb0ba40bf91dca3d747ac0cd409f813e4fbaa02c67b0dc61caaa01c6c90de5500626493ff8dda1aea9dcc69f0d42) (ReplayFast.packedGroup 6 0x17b4201863e90c30b8c3698860a357134c8d5568b8f861252b43c7372d0d5a2639b867b2a121a5c8378694a51b03c494645f785c61d349ed85f7110a0bf430286f2a46b1b3491a56878cf6571ab42c2df096a1a62b41c6d905c6219ab40d0e905fd480e36884c10b1a480c38c567f905248a23a5c6d90e9656eab3ec2e3026e0bfab3dca270e3129b653685b8a69315f49a45679aa1a47e4add56778afa160c58c5675872659ce53b82feace31f543c5566f893e12ba94bc077252d59b61ab944cacd715e42dc56698d3a094c2105667876246f29dbc137276d59960e181c52cc701640aa55db8c1a183c20c95daacc3035c2d85187a30e1bda7eac6cb1fa9597e090816eacbb1b8c396565b89a65632200c4d308020ee238ac84f113a1c528afd15f0a89596626986baacaf051c112831a8e2b1b442c18714a3ab13042bc91d4acab15a498555cb826e572ab29c5752615594624885770b6d593e09b93c0ac9b08ec31f564b880e5662b24c5472c8f15dc39756438d9a590ab22c5772a11590e91894cea39b473437b518b8d7e178c8c55399897a4e62b20c21f0c2558fe17186cd065110ae240842b08b958f624385b0ac771b1c36686c91a0958e624384892b8558de36686cb189958d6b1a8c9f0af23252b1ac5830afa322ab19c0d103c21f2ab18c0d70b5558be04b8095038d58b637b962b8d9a1b2c65b562983c20712b13c1c3038e03d40f0562586e21cbab11c4c119c5588607085aaac3f193c35d561d8d8e4afab0dc6eb0482178c31d522189721a8c910546da8da1c5ab0cc129257d488691084eeac2f05ec2a556158fea0e62b09d2b1084158460978302ab871cd4ae15237a46e0c0ab07c1c10a4958361f1860cac170b6412c55858afa5612b04c37d258d581e09795a6ac0b093431e560380b203dc05a5601a2ee2eb2affc58d0afa36baafecbf717ea45dc5f955fb8b1a36aaafcd2d70ded57de2f4820f0c1d57d636386c91aed57ce02c8464abe3017c2775233a4661bd2af7c667059a1a6a3dfc37d0f7d57b61668398a47b15d491e558bab161bcaaf5c13709bd570609b86408e2b1c54ae085b6abd30b6c95c523585c621e491a55e78952519aaf2c1372aad578e0988ad4abc3199c34c55dfa76e1392431c863102157762c18714abb7094434e55d985c61b5c3a655d785be1a72916c3712459575668f95d38cc22fc2977d2ef0d395746375834aa76b12ec9da91f4ab9f080cacbd59722fd4b0617192c0ab9b1cecae255cba76e511aae4c82f0f2205e2995c2df2655571e2548694ab8b1b841aa86feab871b6c39555c18922199c34a40bb80b602eaadfc2cd0d3156f610195bb85c60bf2a0fc3b5283d56e63858958ab6f1cec34a55b58dfe092c34b55b3859a124434e55b18912038aad7c05b016d569617195a4ab5b0b6c14c55ab859a0a62a01c645280556a609c9557a772555aad3c37d2aa156960ff82fc8b3f098c2cf82a0ab47441c2df55a1859a55c2acfc47d09121a6a90dd21b09c5567616d869ca427160c909559b877e4712accc6e90c71126624c88a2ab2f0b8c964559585961a6aac9c9bb2b2337eca82558f8272444aac6c6e50d75562e443883b22ed190e3748642ab130a3434d46418c821bdaac3c143007148de91b86f8ab0b160c6d143e58ae20f9488155838d8e3ee2ac0c37326c955fe39a951eaafb0df49b2557b82fe3fd2abcd4c10731457e41d915eaaef05ec7fa5575806a008c0aa430185c60c029abc6bd26ad55ce2698038aae34bb437b520da41a1f6aab7c2db054155b6369837d0e2d43162ba8887111e20a442990c4aad7428c34d55698272558a8fbd1f70821559e1bc92d523c21042ab2d1e71f61558e968923725a955863718642aabf0edc1d4860caabb0b8c3a591f4aab747e438b555987b24fe2aabc6f72aab221c3ea88292a314ed69da84deaaa74b2437c55518fae47d2aa7c4a70bb10a2e130828b04bd35ee2be85831af52aae09c8137155519063208886aa9b135435d554b8db650baaa4c4bd27ea479426e5547905e1fec1c855458b1a36b2aa1c139026e2a6aaa0c57d113154fe53b8398aa7b460ca86553b81e21dc2a98c4bb2a6154e68f1884caa6f04c496c524189764902a9ad23109c9472e8e586f8aa673fd48fb92c4aa6304e4920c6cb248154be1ed8464a8230e4ca089228aa5b12a41ec8420aa571b1c7e45529826e04e455155278c42491aa92c2190c25548e10c860eaa43104c31e551f8db61cbaa8ec46d24e1546e96f8716aa33486c26f54458d8e1b3462c543781de50da993c21b264d3cfe07794449e473cfc791537780da4dda9b0c0ef26c13a0e0e98e8282fb11e40be4f2f891a3cba44ac46f112953c636594f0aa2f04040f054b3808e52ca9fdc56727f550063609400a6eb01049ba537b88f24dea09ec0eb0279545615e936e8a9b13042a652b98e7e4ae21f7c0eb07dd544e238888290ff01bc43f487d807a21f2a88c5d52929519e2ba9466aa1f047498f535985924d62a86c37d24094e1607c938490e7039c439550b8c4e23c29f5c36927d5255e3318956aa131cdca0251e98e6a47a23ecc2c10fb1541e313943eaa0b023c0488ff4aa07123c16280e2aa031d4c8c054ff8d6e18faa7ec0ed287d53ee35c834aa9f30e741fd543f9d8650faa0dc1e9283553de1b98f80a9eb))) (q (ReplayFast.packedGroup 6 0x2802282c07500ee1314535863d0cce1a3c7428a6e898b1a3c278853b14de1b2c37b88851062221c41484c522c601dc03986450c3a1884532900f0a061414bbb84b9098215dc3268a4c9d0b3a1403a80772999293652685650ab13a163718a730706461a500d4590e2e29ca262ca0105d21312459c0ed072d13169e48a6b201a0fcc8b18625140208ac34784f10a76238c53786cb0de6223c3c7888710b201cc43c84b9098a130452685651d0a22cc0ba812909de106480a48b3916601dc038806709225df43258f710086182453283dd0841192e020937f0c953a1603980711d095df60778176a7931a3c9e48a6e94031a3c5378a01279229aa500c9b30d1e13c429d8a6f0d961bcc443888522c65df4806862514025dfc1a8898505ca21e2bc0d18714e55dfe03a807306960b843a64a0180e63fec3478a6f098229342b286cb0de6221c3ea8351130a48841ee8a0114c9403603b807320195df6069807700e607847e389b30d1e29bc8b186e714e6277c313837923114ce62b2870ca2c701cc03a80d303c23efa7b8d33901011a3e03a8073004e006c3478f710a6e238c50e916306ae26140aa81371ecd458e7b8807500e61a3c7ec4f71a2c63dc44d9468f8d1e57344d9468f8d1e3dc62988a3702c2238a347c8e31ee226141ab807500e2098403b80731ff63fcc3108a6b0dba5dc434786fe9ee30be429b8985004e006c50e8155026e01dc03a80731ee23dac3108a6b0dba5332bbdc737284d5de617483730651280641483bb0cbe28048e283d714395dde51b860d07760f748e28a1ca79301dc03a863d28b2199c539918906e25dd49e489b2aeeb01dc03a80730dd65cdc35b834eaee71baca28577180ee01d431e576f87765db624884209e7f11ac79f4f6d8aee3db2b5cc0b32d714d1e2b89346acaf0dacb2b576b8e764972a59c0e92965547e39a951e8b37158c2cd56b38ad25acab0ac11502d949960359264aa7f54fc9685389850a4e24b0a576985b6085413153b7a88e0b949db551f8db61cac165951ead7b0db4b5e5767825e4b424f4c36913d15d96b4487e4aec71834afb83e0aec304e4968575f86d21c32baec10325695d6e91d91d9a3b24b42bacd0850de95d5e39c870caeab04bc95f50a18cfe4282acac2bd2b295d4e39c8990a3db12f409884df23da48eaba8c2bf26dd59ceb399704ae9f15f49025729812e0254b94574d86da02cc10c956eae97025404d8462ae93025c04d855eae8f05a41a557458692091c1a756e9adb25ba2ba1c6b10d66049a1f3c3e72c815d0616c86790d3103ce07980b8ae7f179c1ea860cae7315a4b9c43e987d25902b9ec6b70d5e0d22b9dc23903f91e563ca875a8c6718cc35d57398b16038ab9bc6eb0c7d08462f482110c1d57fe03081549b0b57fc6c28dc0ae0f5c1c6a656b189a60ee2b2cc6ed2cb153bea7796b0adef3204a678c96844b0894b7b572b86d607240e281412e55556e1bc955b25895cd619e86baae6719e4b90869a8b37166c4ac5173a2e63a5ab98c6730cad5cbe3508718ae5b09d4208554d8dd25532b95c097007143f638281c8a15f3c8c87e8f35050242bab94c0d12c515c5e04d9716ae4f0de41b153ffadb24ffab92c4810b615ace0c396b2a7ff13449ff5723a6aa1572b90c2b9057e195ab8fc5e5293619ccb8ed36d0cad5c6e15c8270ae33018c306413d809204f2b8bc3a900715c562bb8898ae27042c0b24f6d88e63db2b11d62319d95c461da8438ae1f05b41a5570d8fae0bf229fc7e910f214fc1b1570b86e24a02b7bc36b2ded58f6b1e855eae131b4c93c570786e6341ab82c37907255c0e8fc92c4ae0317948d2865b03e25b9ab7fc2ed27fd5bf621b91a4a237446c1a256fb997215f465d539d8d8e4e7490c56f784265b7cb7b56f98dd65b6435d4da786f2369ab7bc141062d5bd601f807eade75b9c8d256f186f2348ab77c34b2ddb048435d56eb81aa0e2ab74c6ed2a995b9e32d96e58cf209c2b71c60f0d6e179c2f4831b2dc3050401c56df85de0bc401c56d985e65b623bcc05d0ef15b7628b850b0d755ade26896b6adb7478437c56d985ea00e28c3c6c7230d20e63638838901b01b44064da7870633026c2c5831b4d35ee6bd8d84adaf061c2af56d586f21c6496f836494c329cc5308579148d5b4e1f096d18dda135417a86baad9f0de438b56cd8ade46fab65c577248d1c6e38d93711b9615f46eb56c9a58a3222b63c0b327b1546e1bc951b06c95b161bc83609b0b35f42c68d84acef59dc592858d16355b0e595857916455b0637786baad7f0e0c65a489f8fc6227ab5ec56f26ad046608c811b0d75484e09b9212ad77035c0f056b98aea118ab5bc5690ab147de962837923ed5ad685992d4ad6713642ad56b18d9236e2b57c383188d5ab617d84e2ad5707fc12c54778da251dab54d63b0de55a9e2588698ad4b0df41c8542189a650841dc56a3897a12ec69356a1913e55b2b4fd46b0e2d5a761be969b893255b2b4cc0d70b655a5e3308c30ad2b181ca67564d8cbe3012638c65f18e1539632f8c0e8bdb1ba435d85ed29c94d1e1eb93468bef1b342fb45ef8bde5932a3bc831230613042c685010e320564a3b43d187a213ba41ac6d102c2543441a8500ad2720a438a5583a58e560c44f474b84060b8c3a5569182c23f0ab47c20d043600e2b46c6eb0482) (q (ReplayFast.packedGroup 6 0x29cc79284c50de2037c2d8853b141e188c1ac4a0fa30222443fd86cb00ea01cc4e288f913e60e4c1b8834f0d720b845074f25898a460444887fb01be16c479294951ff22a344f9839306e25dd27fcc6cb00ee01d403885831072199cbb894cd13cd3c964d989c5137220e433397708c47460444291830d9601dc03a80730b064b1c41c83710cce0d3c17091670c4529ce37e89df143a29cc503462380ee01d403990ef1fc6188c27b874c94e7277c18f86f106b128de40283c4940f13148c0888523061bc406f85b100e629cc503853b11f205847fc8a3709963c92539c4c50d961bc406f85b100ea01cc53989c50a760d2c35c82e111f2283e8ad9755025224f42b98a0e94e74604442918300ee01d40398583258e20e489d90dd06e2199c53983450c7a26e2503c0750b06281c9634a1d93be25e450e812914d6291a50ec9df148e28747b5c4c525ae486250ec6f1146e14ec265856513f9277e4ef8a43143a3d9e013801b0a6e055250ec9df11b2277c5218979143a04dc29b8a12943b277c5218327146e25e452380df0b621bf450e89af05c62754aa39674943b0d54069807500e6512c1a2834b03b60b941b886b90ad2156c0bd924293bf13144ef8995133a160c19349dfac32287437e84c500ee01d403989df0db20b8c0b090fb064e160c29b8a2d097604dca238f6b1ece209c3a685db0c4a18fc54650fb943a277c26290fb1525277eb0c8a1d01be16c4262961d13be5a428b4c07322d15a46069807303c245a68b48f8b02e63f32b0ec4c5064e26cc1aa91daac331314013801b02aa586429b89deac3304a426283271526265496887d323064b1c1bc89eca1f726541718a6f82c20e0c536c6d123be4b1a50ec4c511ea2874193498587ae2612503ca6f21b926161ee8985140d29ae172961c92a7197c4f146fd94d61bf4193895314da1b9c4df80d300e65a42536ca6d0dfa254c06f84f10b6201dca4a909894db1bf44a980df09e216c4069807521f6254c37e832714d62a4ca5b84c514da26fca2ec37d148129b636286eb150e189c536495394d652dc37e8327132a01d40388a430dda1b944df945d15251bf6535961912a61b7c36d84c501a6009c00d85370dfa05540f0944b1439254e52186ed0dd21b94543852912a5586653584c501a601cc278961913be1b9c4df969191ea07841ac9690ac331b8426285830db6271427880d300e6078450e81610dfa3f0aa5bc4c513da0c9c36d86df13e6518e2c189d494d7009c00d86f114d6232ca3189d50dda14a41ac815523b5518e53588cb12d2518c26286f10d8a160c4f986e713460d64171961923b529aea3184c52f0229ac46e85790afa52da535d4632f025e1c3628a6b0dee22443fd86f100ea01c41cc82cd06b2476c09496ab0c815e1e37686e7146d5e0626297810e061b1437b978591221fec44788532b670e64ad985beaf03518cbc08a6aaf0707fc12e57818d8a131437b888f10a616fc35885770ab605ec36286f711221fec1cc80f1110e1fa43ea92c50f823fd2535d463098a29acac08962aeff0dcc1c94a6b8dda1b9c5358978aefb22443fd888f10a616f4bbbc0f10731551e4ea837d135d549e9e484c4a99b480441c82b720ca4264750957108f229cca7e54b791f21b9446c54638d8a57e426253c9a5ae46029bfc4230ca94b9e3f48a3aa58305fc973500d827247d2089c1130216137a7d5c8d107ba197c4744f9185c65d5251dc2e506c527f627783d707ba27f432f8a3a9e4b460444388290faa511c516856525a204a4507c4ef07ae0f74507865f15013a163ea82e5258a4b4443c8041025618941d18f25003129e693d899c94e7189ca934a6f80e60c8c7fc4a6b8b062672532c8790fc20cb2530c17b257928de2628a610b0615f45184a1d91f2160c46c49df9526160c52149b3935e160c4e249858cbe29e24a9c9951452009c00d88f502aa04dc4df8a9301ba01dc03a838f25a20e0c3e98f911f56460c313937091c704dc968468f8dca01dc03984d114c91416376937e898b131451b850513661bb49bf868f098a14a451b468f943a26143478a6f2bca238a282c50500ea01c44a989df04b929962d2852493bf0c7c3478a6506b1254e3478a6f059a277c8bf88910ff6518a282c68f14de141453586c900ea01c4130825f05b607fc4a992c1130a08748064505898a28dc2f594b6898b13147428a6b14e6261428286eb26ff0d44a284a739d0a29ac53989b30d1e29bc365977506e2423c4ef4a739d0a29ac262807700ea0b8c31e8667299a29cc9e4832326fd533603a8e8514d601dc341863ca79301d47428a6b00ee18f4333868f2f0229ba9bfc9df2ada227c8e3523780ee01d486b84fb21b93a162628e850a09299610e821514ca19844a94e858d1e29bc278807500e6277c8c08887112220a43fd8e850c8a2994bbb86b70d5e0d3c1b883929d0b3a143478a6f11c6460444887fb110e20a43ea89df06a2261406981e1098a13c403a807300e20e4c8b18371246e0bfc0ff82e104ba0d3c16d86af12a65ddc1018a64a2c705cc7514e85949a01d4039834506e201c413082cd09e20b6c4a98e85201b19845324e8593be551cbbb4a4d80ea01cc35b86af06952806172874c8a0b238c0b089b2898b1a3c53786cb00ee01d437b888523061314535863d0cce14144d9977506e2) (ReplayFast.packedGroup 6 0x59ac602856509de04a40bc8041289303b43b68080981310149df86b50c1a180c60453bf85f630349268c032302221c3ea9243258a2f2a605c2c910bd101617d8c0d080a302c3228c0907ba30041dd924d18062546a8091c4880b490c5e593bf05f630342028bdd07ba30244a7c6032b2d10169df83cd07be253c4a886eb04825b64a248c0528ee303c33d87e52d0a18f41c28404a8ef493460182fb181a51dc4429180a8930f341ef8951129e5b6437586c109964b9a9dfc3bb277e3002202c40501c517e625d92350bf2565a9dfd24d18060bec606894f12a25d9478d8c0ea4f311a424b524d85f630349218bcb0a522ac4af28c0094df018c11342fb85f6300c537924317960d545588bdd17de0b8c9268c0f06fa59d409b852b180149369218bcb14de2fbc1aa8bdd05c62ac417d8c030dbe1cd42958c01277604dc60296750b4a589217dca6f24862f2c29b8c0109760d545588bdd026e058417186d9249a0bfc60787d30db61cd43ef883106560bec280524d85c62ac45f781612d0249e2537d24317965134607873b0dfe1b8436f8bdd18060b8c9268c010a6a2ac45378c06a49b493429c8c06a49b1cec37f86df1806490c5e586e117ba5134607858328922ac2921d243181a1cec9218c0d06ae5134607924d17ba1bfc36f8c030a7214dc6038ab11802160c25d883517dd490e921924d17ba253c4a88bef2afa5d94607539189624c0e39f8694a5af04c4272524da49a303437092d6a49b4934921d243181549361a882ed0d86253c4a886eb04820d1c1a5968d249a5a3c09092e78bd61aea96bc353243d493612d82d92d120e2a921c6451812483610e9042a3bf052c5475167a7221c6289ec82f10521fec42795b2a217572427250fb890e10e2846c57108c941a6375901d8bd618ea7fcc26508213eaeacf86770ca93e8e21b85589ecf07fc9624f2580c65c5a78dd48924313a16313861d2279394e15394fc94f31b4c8ef9204940f06e472949fd834606240138fa293bf01a498147d181e20b4c24b88250fa11e560c2879500fd261623883a107ed254e13881fb0ca922b60e9910a9117179432b47bd8cea1a5a2c2d2e70fe913e633a865681831594a7340298052188c069807501820784a29907f09f24162060c0290b0a290c4bc86230dfa27541ac82e5018204a48ad96750d921ef2060c9d511b2034c0f08a430a76222c097891f0ae622b41b883930fee222437b86c9018122b603a8073069e1ae44fe488b85ca01dc8ad96751f1a3e1430f87bd86e25dd451f4585805225e446c862300ee01d47b38537142604dca4a8f8d1f0a3de427cc6210183516451f40298052188c27c80c089fb52e439744f98e6a1bf419385770e5e0c7ca5c44f7a77e4b42060c029063e030446088f52302221c3ea83592b7607fc03a807104bd03060608028874716e417dc3712c8d0b86397812b8aee16e2060c161063e034c03981e106b23f0a014c4c501a601d40398071005215dc19381e10a7604ac060896311560d644d189bf2896514c8c086cb025213b47e18e9720b25df4320907502b6277a060c0df005216ac2bb8327098a14ec26585650dfa03044b489ed0d9613f41eb83dd12a6272a060c0c127922652060c07500e601c4170898509de04a406042e1a3021b2c44388912ae21f543fd82cd07260dc41a782e12f060bf2095c0df005216ac2bb83270a7615943de88c0818348349684029898a1bf431184f7140e034c0f0888b005204ac0608537276e273a095c07700e601c473c84fb1d35030645684c50af2276c06981e114f2160403b807300ce14ec4f6856523021b2c50e84fd110e05cc1ee87d51f8e278c96284f304023a12014c4f701a6078453c84c50dfa188c503888b0af2161403b8071004e006c06084fb02b63a6c0b98f85029e0554276908d008600a4076953e8053064c03b80711d36037401480810eb21d6c3c99259252206148e9901d20d206a41388f1b04e60282060c4f701a6078403b80731f8e13cc27c80711cf23f0c26286fd0c46281c4458a7900ce3c941c987f70fe61e340f68175026604ac06080810eb249641178233018e0fcc7b840c180e607b40388e7900ee3f1c03380c1017a03b41178fc10f6209443a28fbd07460bec3a64f258c461bf41b88a738e6e1cba445c5810b0a01dc03a807300e222a44b1896914f23c947e38e7914e613e4279839307320dc41ba888b01da55fc1a7943f132a0b84a4e4f25915216042c2807700e2019c013801b09f63a6c0b98a731f0a0e4c1cc815509da0dd4076908d250a010c9264a7980ee01d40398fbf09f6417a539c07700e21fd43fb87f9105222244299181132a14dc4b991c52ede16fa50ec6cb22b5283e30888e8940f131446284f70af2237446095cd0a7615943dec8f50a761b2c27e83d71f5513f6378915b0a7604a496744f7898a0c9c27b93c911e913de19380d300ee01d4039807100ce14ec3de9527116a27b40f09691025213b4a9f8fcd1d42419484c909325a203b427b815b09fa010c1ce87d303da3dc24efc39d0c951ef6262832701a601dc03a807300e2019c4ca88a923021b2c442888f112225a40f088530ff645a4ab883931f9a16f47509065213213b415480ed06ee13dc0ad846b21264bc40f680430f79188e26289df143a4604447885314f2277c50e86fd140e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec473b887f0a56269c43289c9134223ec52582e906e64b4436c8161272d219601681c110ca230c47088c911b64b442c6953d0fa521964328e8b12cd21961bc8e8b130621944be49a781b20e1c73b896d119e269c4fb82e525a243a47464e779cee55fa746c6d307060cac295816113b13a2e17296729d0f034429c81e091ff03440ec88ff003a00b40a780d91d160e1c7434e8b81320d547458f9906ba3e7a743ce8701323dea745c0d9289a0e2a744c0d10132025c0c9812f03b23dcc7bd8e8786ba3e02740c61d2f7d39f6034809b012a022c04c8097219640a479590e71fb6439485581e701ce00f408883a11ee139de06d93b10a6a14ac2d54e7186da1f2a515c7d52b7527aea468f44937b522c7c24047a7aa011a491c73b0d2d21960b0858d20050d7e04a8099279d011e06c802f008e0d7c43289c11f3a2a2c12189bd13d627c41b98095013244a412a892293d703649e549bd90ca3e7454580d9005e090c4e0825713e20dcc1c3912892470a6c857895c921b1acca7f48658e7621941ab890c90cb1cec432890da5321bfa432c02d04ae219448685372911243604a8097037e4ae4a3b48658132095c04a82550536093c068853103b2219447fc53711ad219600e802d029e0704432890d125e241c47f88bb1246080c0b08f6490cb4ebc7bc8f850c424a1c32488650f71187e76c86051dc9185e2d885438ac6157a1afd5cd274e2a5404d80992d56196454586670d9e5efc4f84047a74e26f4023835f2b9a2a2a1afc9bd2f96187c30d861713d6573454a80d9013600c400e8099012e0e2c4f883791d6e3b24746937106be227473788790d6a150c52e93b1180a28ac1f58a0b077e3b1a4f5d5cd14f926f602397cb274e39c431089bd0136026432c49bd952226f436986672f7e27aa738c0d9005e090c04c80971d563a1c1c7835d1d5d39be04d80990cb5011e06c942d008e39bc375838e9cdf17ac31f8047285a0364120838e81d313c40b64047a85a5f2c04c8097008e39c49c98e811e4603a473b835d1cf921fe06d85af0a5e16ca074ce7128e64e4c7408099012e03a4749835d1d7503a604d8099012e03a49a68e8e81d3185404a809710fe03a41ae8e6e90ff21fc4078847236213ec23b81d10132025c7448541284a0e0c2cc40e98c2a21fc941847703a201bc0458097055e3a9c94280e901d63a2c748824b0d2218f2740c6150136025c7648e8d1e463a047538eca9e4714e406d85310b613a9e27d8541270539c636e83552f99011ea1686152f96036c06c80d10136026454a80470dd60904b9b89f10d6e0de41a78ec91d6e3abca03847107424a1c278927e808f5f3ca168a950c2a5f2c4e089f106fa0d6404d8ec9074211c404c8eb7012a39c44e082f9272623dc740816107fe202c40887ab24a24a1c757824704963a9c791804703ce0812be7d42d152a5f3c37597ccaf9f27044f8837d1d7d5f36120863f0d6e0d1aa16c6e30cf650b2be5c0d12f92078474d57c98062007425893c52eea1082be3d299243d5626382959ca9471c1433a958909f10bde01b803505ed49ce2b883e3294649ca7cdc03509ae06247cd57c5853e03dc05b57c386d2085414c57c18b4a4ab2bdfc3792d3f5a7cb8257bd86f21614b8257bb8596195abdcc57722c15ede380869c82cb042c0e98164af6b15542d541eb83ca07ac17e57b383ca08ca936c6cd24da56eabd8c08324562612bd7c65f16115eb616d925caf570e4c96d9402a4ff49fc1ff57a9a456020abd3c8091001116622c8f58abb31774aec547f81d62614220947eaf4b0744b8957a381de49babd0c1f11e495e7e3669758af3b16a4a1751a78e0212048d3579b974204dc5b357998cbe35d2bcbc65f199d5e5632f8b92af271a0434b56c38e02575e25a95d6acef1af43618b3b026e32b2599d6772d862ccabc8c5eb0cad5dbe33a87352b6e5dbc34b4ffba1be3fec1919130af1f17ac3418656af1b0dcc8bd83912b570994ad5578b814e0a827ffc6c106da3ffabc4c1190071055e0ab8f9aaf0f03ec0ed56e9add200e2ba8c48f2ea15e0e1ac825aaf03123c24387feaefb1b8c341863aaeeb14cc1f5577181da5dc2173c2e705fd5dc60788e9ea6731b0499c576fab8641bc8f457658afa51c2a19c39f084e50cc1e240f380a203cab98c38305d20d82b55c5eb2e615a462b984eead1b0d442c756818ce61ffab23c099058a5d72894d1290c42434ab12c2b30469493615386212499493e31082b3249d40d6048808f206958766a58383197d541e23c9506a90b010c1cf8445290a58660738080a59745ec1b992caab931a8c281559fa8d64fb2a6bca7d12ba080c4cc4f7d9efa3ddc140c0470502535ca5955478066053aa93c11102c953f62f294fcaa0304440c254fdae424cdaa73d38704e1533629e848728513ed67da84fb1f5d52e69c391c2a29b0ba41b150e38122023c781460b8c1629ba85dd0e30c4242ec302914ca1c742ac30290e2a93b2b34564858315a9525608e816ca913014c0aa547781f607829dfc485075e46f2926cfad07f2490e0088c09802e4682338c47b0ce130162198f9a880b04dca3242fb85f630349268c0317de460444887fb2bda101495c8c06880b10149df82fb181a49346018ab117de460444887fb111e214c3c788871052490c5e5944707260e6460082a91812) (q (ReplayFast.packedGroup 6 0x101c245903d8e524e0228dc16f0a36047c76750299d523b8c0e681d11daa3b4c2aa819090b71c3c2d847c99dde05f6155861b08d64a8415580f102fa0b4c30d885b0cc2191a0bec2ab02fa1f2240acedf055603c4a838edb102a407e1238ee0902b3b7c77782ab01e23b6402080810eb205f640a817ca03b070408e81711daa073c801c5111dd93ff6313839d08f20ffa7edc73701c6428499e942e9f6f0b7c34e80ff04c53e6618a922500be05427a2cf4516713df632f8c7a8e371c5c363871a9e573cac7bdcabb0cc62c127b9c66129c93d966558d992aae37827a2cbbf1b3247b46e44f2b8cc2197c5584eff9dfe2a5a791c2db2f853bfe330940c9d970de46a24ec986f2347a75bce931d6e198475d4ec7ac3a0dcc6824ebb9a020dcc6a34eb78cc23abe1bc838319793aae1bc961c9d4f144c28486ba9d273a4c5ed838317fd3a4e1bc837317d93a4607892549d1f264c1b98afa90bf217c131499393262ba2746cda72e0d3a268bf8d009d0f0e0c65d4e8185521dc273ec65f181939de4ab8b16968f148c35d4a97952e39dc5a38137168139de097813117992a5e5598a9702722ab2738c57508b938d6077943515092b5e234843d28652aae1ce910e953b53b46ee4a95804202da548c51502e6380a542c43d24f129c615a931c94ab269c14f4a4b949618743108e60949738d430d8e2c948b1f0c24b4a23855e1dc250dc6dd141719cc80e49c1802a0fda4decaa7173e04dc5b2454f8a9e06324c9c37915ad255e55595e316d124d67e7945f20cd24ae4a98658907b12f441e8544924f16bc48980e2923b170408181e091e72a9432f8a9c91c3337c1b98d2491af33ac1b98d308f5f5c84332c6790d2d1586abc85b885cf12ec13fd69309b9011e39d93a70cea5dbcae186950aee1704193403182960dac2b9962e804b12f409884de8003158433d8001003a24d404a802f004a00c42b0972b0aea255a000c27f008e026400093d505cd000649a80011382011c33287af11ae0d4491248d78136026404b870b0abe1ad432d47af938203641c393a327621bc49d693c3275214ea3b7d17f23c245ea332c67b2755000600086650ac119ee04a80992749199604a8099274a255a2b0d3d504fe011c04c82e7931a1914b5589928003026c04a84a908be4f14230857107b200740168151087624d402386f1012e0b9c47089271436295409887af0c8a3e2476b840f083a14ec07589bd1cea13c40008ed085cf026c04a845f07b2007401684610ae20544381869507764f1421d8935008e1bc404b82e70f5e103c29d89bd09e211c450542e78cce011c495891d0ac2533c33d88271282460cbb2427f91e6235c097801d005a0be40c9814f126a1ebc9d780951efe3b5c13f8447144619943b7887302f239d43c5825504ae1f541738f7c94474ebc04a8ed704fe011c322860310e23ddc1238f7891e7011c04c93d511e51ebe04d8095012e1ebc80f48d7a7aa235c17c8935012a025c51181bf0ae639c4276974b12ad288e04c96ab0ac123ce47696ab0c8a23ca46bd3d505f224d404a8097003a00b40aa81bf11ae011c04d809926be5aac52286c72aae19043018a22948b011c54886451509282e4c283a1295927de2b883e32e9527262b79756926b03440f0893501a24f149ea81d91392269c4ab89f1812a026485a49a7803a00bc4d349c981a207649ea8935003a00bc4e4822706da4eca4e4d3c5012a026414d89579406255c17d493581a207840ec88ff86d621fe36196cc8ac3011c49a8645125d0d7eacf950c808f011c1af88ff10fe158452e49c1a762009404a8031005a00740178151138205522b0d3b10136025c29d85090a1a15824e0c5692e5521fe47f89c112760d7c43f836b2e5215d450589570cbe4fac53e487f91fe270449d8095012e266417289c9037e39c4094895d13e259d49c4887e939303441af81e0938314f447f835f14e2036c06880970326076c9d38a950b5e15f40bf9022934f0b6c113497d8136025423049678e6e571a489c0db0136025cb9148ff808e036c0188f9d0a6246f247dc7030e0a5ca21afc53906bd236e16d86969193479c2a5435fa78a12c4505895705b656249d9404786be011c1a882ed13d257349f0487f812a026404b8eff06ba3c52023c35f008e236c4f840479f3a0364017824306be4e4c02380d1012e0e1c47d88db13820dcc36b88c910fe23dc47f8e7d1d02188454a8ffd02c2291484183f103c123fe1af804700f2034404a8097043a0c44be481e1037e4e7c49d487f81b20d7c7ce802f0486011c03c825f043a085443f48fb86be3e7454588db86ae5f1a467c09b013250c23e5c6b30d6e18e21afc0470f96233c16d93b306be1c1453e869d0952197c50548cfa7aa011c3e5887fa7be2572432c1731f3d1f2e467802d2b9a07043e580d901a2007404b838710ca053c0ec887f11ae39dc46d83791f6e4e8c0b988ba91b70074016814f134223ec744894090ff025c7b9486581b257341c388cf005a07043e58095003a025c74381bf025205549d88e7710fe14ac43289c9149623ec1b981611f6d233e01695cd0f96025400e8097119e3a1c0df8129134e0552467c8cf12da0344016801d012e053c0ec8913025e3dca464d03d0c4240a23e5c0d9012a00b400e809711fe3a1c3e581bf0e0a04a40aa95c5070e) (ReplayFast.packedGroup 6 0x1b408e8ed5011e52340e685950ce21484233848d091e12243bd8ee71dda3ba440d85238a82220a290c5950ce2047476a81cd01fe3b6c0478121023e52346f985230c2a3b3c773835d1dba14843288eed1dd211dc2a090e88a43193c32886830d761ba430b85208a47165408e8ed50a4646d47744523806a16542918c091dce19c408e8ed5011e52340e680ff1db601b408f8121005a009c07184b70ef6206c1d08df3085214f429086bb0c9e2d1a290c7230a4216ca291c5950ce2047476a808f291a073407f8edb00da00d408f8121005a009c07184b70ef6206c6f98eed295e3ba42a0835d1dba193c35d842907423b9c2919278a95f3b548dac651168f0d7476e44b79be612dc776847708e63b9c77492790c9a2d1a25bcdf318123b9c2358eeb096e11c477444b7896e193433a86bb0a4216c2604c51f24f121b6b0280e28ce3009c01680e52bc6038c2418eea8b2b047476a81cd01fe3b6ca468109004e00b47788c0901ca578c0718eeb08fe12047738eed0c4e1c4c2ca886d0ce11656af18eeb09023bb423e8ee90a82030c92f8847030a16540c985b5236a3b5a604cef1023a3b540e680ff1db601b4047948d2dda5c1c9429283295e13c428a8ee70c4e30241ff54af823a3b54047948d039a03fc76d806d2e0e4b4c42494af1dda5cd4b9bc61d1ddd5cd6389948d0ce152beb838035098e3b9c0b880ff1db6189c08e8ed5011e52340e694aeae0f047c08e847b08f211d47768ee71dd247049df56edadda1ba43758170addb048408f8df325cd03fe32380fea64711e43e488639cda1d2431bc61b1ddd03fe090811f006637cc12180ff1dce18be31786370d7503fe6f98121023e00cc121862d1de2185408e8ed5291a03fc43184792bc63bac23e84811dd23bb41d0854126460fe2431c8632dda39b207fcdf30242047c01982430c5a3bc4013802d01c65c1c73687c901fe3baab83c02d004e038c0728121023e00cc121811d1daa5234b76cdf30c5a3bc423c8615011e40743a4548d85465c1c77880332dda52343398242ae5722b40b38eed09e216c4b91c5c51dad58169b18ed6a91b5bb4a188edf0552523294ccee70486091430a96051db24a647365707adda0aaca19463382ce46cc4c2462d8c5a18cab76cedb054e3b7c01696ed05663b8c01395151dad5bb676d82b31dc60a8c1c582b50d123bc2b0fc7252c3d5a4e39586af0ca959ce0ea901d066e3b8a315c61d056a4cfc3dc882510de18aab17c6150c6a21d4773562585ea0484b9a52b5857e4ad29a0c09126815876928941aabc703bca505579882e39b2a76c091012653b476e524f8646188427d924f002e05aaa9ed36d1db929c615a8a70a9ff17ac328863aa9db194477454e588263b9aa6fc0ed29433b5c30f8e6c85ab0aac16a548da4a63b8aa45c0ef08da277aa44c47908de4ebc773545f89f60ff2a1ac8631cd950ce76f943184963b82a03c0430ee7103c772423780ee0004071934b05460b1c15e8edd1db63b7c0f48237267e1ee443787728c570ad4233848b08fe12143378eed1dd63ba4077862b0b12126a9c4c0ef13bd4a6e31a9279891a46f28dbc10124b545c6234839f084d1f2612687c91dbd187e30f8863849e3b8230fc61f082e3b9a3ddc0f11509187e76d8eef0c421074772839d0f763bb423b83f9102249449438edd0c3e3b8412a82571db245c476f461f9dde107c20b8eeb0c3e3b9a324c8630c9145c6162809901f601c4b238eeb2712038a11bc0010c421874773929b1de1004e0e8806b064645c494292a72556004c11b5171801a003c8b850ab81e20a8c16382c31db63b748558ed9250e46dc93c53e18a1a3bb219fced3067e3b8a9efc11f2dd94f3e0808ed6a7970704769539783a6073c9cb53c39012494c8bc87b71dce18541fe53af88263baa9d5c6170b654e9677082471db142868508ed8855f024415792848a37030c235846908da11bc7738ee91dda3bc404d93bf2ea2146c76f53a389061ca42e085b0a6330eac98c539f9dc20ce476947bb80e203ec20e8ee5082e107c7738eeb073a11ac77780010c3e123c07182a3058a0b2476e87bb1db54e260f282a701e2123c2448eed1dd2024c235806f271220449419251250a08bc0e981cf063e4e5e76985971da94e261d083f9269b1884777533d81f64d8c73692a1808249fa94cc0411da149fe07780808c3f1074772839d1de205f476f82530c3d49e613a82d28c8f0ce4770461f8c36187c88788630c8d1f1615882690f8a19aa929c3351dc143a6036877b2342206c00b8428a1cf0244a5050aba16a42aa865c017287142d607882b52a0d42be153806d234249c40f181e904e6470c76e4a718c3a19f453850ab9cda428612a8ee09047032c775817d1dce208c85590a11dc542ae0ea81cd1dda155476a48238bae10ec24b87731092208a850ceeb02fa3b9c1d78077000237cc8508ed50396073c7698eed0a3e15449df816d02e2007c2f596f8a143155477681d31da6537c7704e9d9dd61854153867d263a11ac237846d1dce3bc4776851b1dad19f6001800f1d39146e24580771dde000433e851b01c518ae04984692639146e77780fb1cda18d476d86151be64284771851b1da6103c1918ee52c4a494c71d451b8806101c000862b0c2a01dc28d831f2c4a49643ac8081007605b409096f8a143))) (q (ReplayFast.packedGroup 6 0x120423e8eed1d063ba2206c2d51dce03fc7698109004e00b4019840d08ea0394af194df1dd63b7c15d931b256a4cdc121847d1de23bb418f8ee91dde186c741447588ea03fc76981cb011e0b54773948d0e8e3bc4770824f10c51d2624085c10b551d1e04780ff1da6072ca46806b02f6103423a877723620b54773810900660b24121831f05ea4a9c456812709e23bb426c848f0cdf5c8c2d5447585aa3b9c013802d08f211ac7788eeb05925d7476b440d82f60b5477380ff004e00b420682c908ea18e6233846b10d911d607f82d502f6103416486710c2a03fc76981cb011e0b54773948d1dc2093c3a48e6c881b5d0c3e586390d6a049a16ac0ff1da601aca468df308ea103430a8b470e8e3b6c31a8ef11c6a3b5404781cb1d9e4b4c3e78849203a3b8ca188edf05aa0df4337501d881a1d1c76d823f260211d2767c40d0e8e3b6c11f8027005a0394af180e308fe3baa71ac123024a18ba3a3c6171cda103430a8475063e03fc76983231c6a3b8c05f815d15123b7494392590e8d38d607f8ed308ea0c8c771948d081a18545a3930118130af41618edf1dba537c8734b4788ea0c7c07f8ed30066522477893591db629c6191927d1dc5148607f8ed3004e00b4290440d881a4eba290d06f020a3b8c98d83231db5103601a8521237a10349f0486f8086578c71a84971dd210eca0e440dabc603fc76981d308da55e423a831f01fe3b4c2078ee50086208c76d8323081a3b8c93e8ef0904752343db8edd0122277a290c475063e03fc769803301c2119c245847f091a090c7768eeb1de23b6c0e995e3081b105c2068e6c88eb03fc769806b291a11d4233848b090a11fc7768ee91dd6074c04995e30ef620942078a851dc911d629091b10ebe105c73684751db6208c76f840f1c763b92411c02d265911d620b8e6d0a4246c43af878724a2523442d88231dbe030c23a4823a91a208c040485b9bda208e003822e8a4303fc76980351be629c47718823017e032c0e981cb1dda3b5c76a8123024a148476d850d237a216c76793630307060c778485ba91a00d46f991bd0c2a3b3c11a8ef10f722094437849b0cde16d442d4521858e1482411ca711dc603fc769948d021200d4013802d02ce13c420b91bd1cda18542098ed71dd65454af1851b104529c607f8ed3291a042401a802703a2505c27891bd0c2a105c73684131dae3bac28d95e308ea208e4118edb0c6a1a62411c67d113511d607f8ed300d65234084803510460aec15e82b91db63b8c76e81d1012211d494295e3275d220e3c2941a9047009c0168595a79e038a290c02d004e038c07f8ed3006a37cc0e981cb1dda3b5c76a818b024618bc28691bc8a3f50c476d44758f064aac0b392fb283508de191822e81ff047476a80ff046e105677882cb058a2d1c7714237823a3b5407f82371dbe0d0e15e8ee305722d1a11bc2371db6047476a80ff058e3b8c1608b46846f537c11b811d1daa023c1a18eed08f61054736973729be11d225bd4df0c4e11d6a2090a0882b08dc206ca711ddd0d0ea46834308de11e4b838eeb1dce185428f840d082a3b947368e3b0eb2496411a831f02e10d0ea6f94a1046e047476a808f291a03fc070803506863b9c313889b063e4c3a1a1c51f237a185498e423781fe038406a811d1daa5234013802d017e032c0e781cd1dda3b5c77184930c3e0b1c7788e6d1db6060ca838ee6830708dc77740ff804e00b407f8edb0b2a038c07281831de20d0c7748ed7020646dc76f847510463bba23ac02d004e16540718ed726c6060c77891b71dbe11bc07285211dc603fc76d811d1daa023c85784751dce0d0c77486150a2a4efa23ac1831de200b4013859501c603fc76d948d08e90d0e0c18ef1005a009c2ca80e301fe3b6ca4683431dce11d676b80e5071f187ca838e6c86870d0c2ca8121023e00d46f9838f237a1b8c973438f86861c3c0c18ef108ea00b4013859501c6039407f8edb00da047476a808f023e523427891c11dda073c2a08777108e16621a1c5211dc60d0c0b4838e86870d0c77381831de211d4211802d004e165407180e50a423b8c07f8edb023a3b54090948d006a46f430a901d27563bb21a1c1831de203fc76d86272195060e01680270b2a038c07285211dc603fc76d806d023a3b540478121023e523401a8df3181243a477491b5068612dc35d864f071e3b7418f816923a61ec49558817250a060c44143438a420d0c77151b59be6047c09085211dc643a477486151d9e432c77350e98c9a0d0c35d50cb805a009c2ca80e301ca03fc76d948d08e23b5c30f943f1cd9407604781cf2622226a604c02d004e165407180e50a423b8c07f8edb00da047476a808f0242047ca4680351be61c3c39287290d763bb40e7864d1dd211cc2a087770ef6211c40d859909e2220e2f5842924f20e8477343438e4a0d0c1c745958b2a1dceaf1866b9dd649d476b46178c3e3b5a2cac5211dc6165477083372039165623380ff1db601b408e8ed5011e523496992850ef64944941881b0a463bc42ca84851dce189c865846707f1165608e8ed5011e523423380ff1db601b43bd881b0a463ba47788467011e5234036877b10364b4c42485950a823bb42458ee70c4e19aa2cac46708520e841cf87731dcd148e233848d091e12247738eed0a463ba2290c0ff1db6) (q (ReplayFast.packedGroup 6 0x1ac0ef8013068253b43ba898520523ba21c7c013058e3bb416a8ee7082a3b6c1a0948d071e3b5a009c1df082a3b6c16a8ee701fe3b4ca4684290a42148c778862700263b8c15e82c31dbe3b7485592871dd61ee4409937d1ffa3ba48cb8ee48a4303840ef84151db60b1c77682d51dce03fc7698109017e578ca6f8eeb1dbe148415f82b902ce3bc476e87870c4e5872291c1df082a3b6c07f8ed3291a042416582c51dc63b740e88323265d10a60ef84151db60b1c77683431daa03fc769948d0212155477480930852148c77882cb1dc60744989452386863b541638eed0aaa3ba429e81df082a3b6c16a8ee70c4e4e0a214c0e103be0b1c77680ff1da6042405f95e329be3bac76f852102ce1e0440b842883bf105476d82c71dda0b5477384f103be578ca6f83411dd63b7c07085c10a420afc15c85ab1de23b74313941b293210a20efc2d51dce03fc76984f1082a3b6c1638eed06863b54013802d0a46074476b8ee30c3e171431b8e6d1de2077c7598eeb216a3b7cb5d936e83bf171406a80e10b56061c0ef4523882a3b6c291831f0c723b8c16a8ee7269a105476d948d21ce2a2476e452385aa3b9c27884150a463b6a31cc2d51dce03fc76984f1082a3b6c19185238a463bc4a76934d291a105444d8eda8a47148c20a8edb05aa3b9ca46862711360b5477384151db6189c33382c71dda0d0c76a8027005a024404988f11dba3ba4243855501c65a6432995608a47105476d82c71dda0d0c76a82d51dce0384291809101263b7477482c50aaa3bc42d986530c4e55844784523882a3b6c07f8ed300d6523494292ab0a463bc416291d31db9148e16a8ee7291a189c11a4415882a3b5a214c3431daa0b54773853d0aaa544c7744415882a0354163879b1dd910561638eed06863b54092812301fe3b4ca468109006637cc1a08429082a3bc431694ed04860c7c95381d11d523b8a20ac4150a4639b416a8ee728622052214c415058e3bb41a083431daa0b5477380ff1da65234278842902be18e47788ed70b8a16547748093264518e607f8ed30852057c0b0841509220b1c776834106863b54092812305aa3b9c035948d0212009c01680331be618b4a76848f048621543bb80e30eb246c4b9587290dce5d141a48ed90496093c99e8106885310a4a50452385aa1f24773442985aa3b9c07f8ed309e210541638eed06820d0c76a948d021200cc291842903a23b5c77185c50b2a3ba431b8ef105aa3b9c20a82c71dda0d040198eef24a605f494c8ede8c6f123c81e4595890e5ed2291c2c71dda0d0c76a80350126000c774807f090e155421c87630b5610ec41284758b6a1252214c06b24ca1dec97b831f10260024121861510e910561638eed004e00b47758eb31dad0d06013802d01ca578c07184811dd50b1e20a8edb058e537ca1942c788520d0418f8033082a3b6c163824315123b74048861501fe3b4c0e982d51dce01aca46877b1026517a1a0c4151db610a416380ff1da6074c16a8ee709f60d0c76a81250246523408480331be622b43c4881308ea4a9c048809300223b7477483ff0c2a090c32983410d7511d616a8ee70ce211d2214c4151db60b547738027005a10a429180e52bc6537c7758edf256a0aec23acef10c6e11d2291cee30a460b54773810901fe3b4c21488ad0f12204c3c184151db6074c27d83431daa048c035948d00664a9c15780111dba0ffc160861529da090c778834925021b9c3898a488a4710a416a8ee7021203fc76988ad0f12204c20a8edb03a613eca46824b1dbe0fdca6f8011254d10a620a8edb01fe3b4c0e982d51dce13eca46831f28623b7c77094df049e091c7368ed9008202043b1882313be204c30a9492882b10a476f82d51dce165477886270c7203fc76984150a4611d231cc2d51dce03fc769810905720af476e8ee30646220c456459588523b7c07f8ed303a60b5477384fb291a042415f867129da4a9c291c31f10c512de313840c8853537c20ac0ff1da6074c16a8ee709f6523420686271de253b407f8ed3291a074c16a8ee709f60424953831f14e110367d6924307fd0d0e20683431de2009c01682bf0ce216541a18ef101fe3b4c0e5808f05aa3b9c035948d08ce1224247877b1dd23bb440983a109f60fda206c0ff1da6103476d842906463b8c18f8415070d10a620a82d51dce009c01686391dbe10a477194df06863bc407f8ed30396023c16a8ee7291a042495384f109f63bb42478729274616c42e1869c88531054a6f83431de2103476d80ff1da6072c04782d51dce01aca4684b725e222041ae881709e213ec76e8eed0a46194477483a1085214f433744b785aa3b9c013802d0c71105620a8343881a3b6c07f8ed303960b54773948d0c4e11e425b83431dbe537c424832318123b8a1a1c343096f0b54773840d1db6189c07f8ed30e8e12dc23a886386460e1c77144b785aa3b9c23c840d1db6189c07f8ed30396023c035948d25a61dec92888131092218c76f84b7287239b400b800707fe0584930486381fe3b4c2068edb1dc20b54773847903965234047806b25a64944313825128763b62424c2d51dce11e407f8ed303965234047840d1db6189c44d474785aa3b9c23c840d1db6189c07f8ed30396023ca46831f113611d616a8ee701fe3b4c0848027005a0394af180e31dd6) (ReplayFast.packedGroup 6 0x12081c0e91da6001407286171cda02440628edd298a495a01dd3cf0009004607286171cda01a48cc4003800a0b1c00280e50c2e39b403480e91da63b8c0e88003250a4aac42a875900223b6c191885a802305f40748ed31dc6074430b8e6d00d20014072800310aa1d640088ee5020600ec0208ed903de001406a80d301a2185c73680130486185401c9717074e3ba44498ee6820703a47698ee303a2185c7368069000a039400188550eb20cc2001cee301d23b4c00280d300260244049800f1dba3ba40018ed903e23c9477280110eb2496411b901f1db5004600286171cda0d04b024003859a185c0ff825d000a05f476b93630206185c73680911dba004400182cd01ca1edc0408759101258bc34c417d9dc600140be8edb030608ec772960501263ba4002808f1daa0034001831f01d23b4c30b84912862041c19887590efe505c278840f1dce22b4776833b8b8a1652198c6171cda0b5600280e5010108ee002823b058f4f3c76f423b8306024476e80052c0a0014072823b0ec21f3c16982730fb108ee30b83411cd9060e0748ed303a2001407286171cda01a442a87590cd6060c1a08ee4830703a476981d10c2e39b400280e501a603440098df31dc20cc419d81831db201044ef418383de4c620bec31f01d23b4c77181d1000a039430b8e6d1dae4d8c0808edf02fa3b942078ee703ee000c00786a51bd905f6021834113be1d640079259045d03a600293cf067e0b1c76f80e91db60a9c19f84f102fa1d644049259269a4cfc00b83fa82fb004c0e08edf01d23b6c19f84f1063e400c15386171cda001423b8ed726c649fc42d80091c121ee207fc00501ca03fa074c0130c8e0702002c0e91dce00140c1848b02fa3bb20c1c0e91dce001411d8ed303a23b8c16a81cb1daa025c03b81d31dda124c0c1433f802605b2163c5151dcd00161c78edd01320b540748ee700ee0b1c0028edb054e185c73694df00d20cfc94280931dd2121407182c51de2102430a867c8813001476d973711e10e3e16a82c7000a3b6c15386171cda537c0348091250a0cfe30b8e6d067e3bac95483411dca03a41a1c40f1dcd0d06021927e867f03a4a7242d581d23b9c16a8eed08da4eba16ac0e91dce14349d786171cda032c0748ee7058e001476d84691dd20b549df423b81d23b9c009931e81d3004c11d80cb01d10b0618f801302ba4f2a11dc6171cda0b1ca6f80051db60a9c11d41df802613c40af81de81d30cfc074833f00e60d0423882c11dd10d0616380051db60a9ca6f80fe85830b04775926b058e001476d82a70c2e39b4a6f95071de23bbc16286211dba4a1c3dc925910261d641fd80091bd90cfe16380051db60a9c30b8e6d29be0cfc30a943f08ee3bb476b82c1123a3baa19fced3058e001476d82a70c2e39b4a6f8069067e3bc43138479096e23c48d0889b10aa001c0b094b4867f0b0477582c7000a3b6c15386171cda3bbc31088931dd2194476e928724b21d6471d84191dc90b0616380051db60a9c30b8e6d29be11ac11dd34d287d07de0348855250a277c3ba87592556001c97c8161045d077e0b68ed2800b00141608edd058e537c80f87c11db1001603a80051dd649ac77481df03ee3b9a0efc0051dd601d423f81de83ef0014775807503ee3bb424081df83be038a0fbc0051dd601d477782c70c2e39b400080e309063bc430d82ab112605f62148ee0800b01d416382cd0c2e39b4777800101c608ec1c78ee702fa3bc40fb848f0912090c7768ee9063e0cfc9cf84fb0c66261400288130ec649fa11dc6171cda3bbc16394df0026147c7738635091612142048ef11dda3ba4120823b02de0d041a1451f858e05f43428ef0885359cc1a0c1d31da50b1e76f82c71ddd06060c0927e858f147c16380010c3a18847788ee7057e4a5a163c6171cda0b1c039807500ee3b4c3b98edb1dce10a429189b906463b8c77082511db2079402080810eb2202492c8341267e3bc40668e2528be3bb2291c2c70c2e39b403a8edb0ee60c7c2908ed904a23b82214c6171cda0b1c03b80751db601cc3b9890d08520c7c375834b04a23b64290d7b300824922214c2c7085201dc03a863d01ba3894a84838c8853185c73680751db601dc77387731dc60acca1f841588d619aa163c51f058e3bc430b8e6d056a10549908edd0ee64a1c92c875908523b9c23c943e8853185c73694070101105615a86171cda119c3b9943f1dce18ac0f48edd26da079476c42c78002185c73682c7057e3bac07195e3091a12247738ee9261220449288ed100823b641228edb250e54f2206c46b25d507de778848f1dda01bcaf1846703de07dc76c8edd054a4d0419f9396871f3b7ca6f838f03de07dc76c87c11db90e3e2428ee909163bb42468ef129be004c121833f068650d219fc1d303aa0cfa1a1c06901260aac233953b13be4d9c01d83a7235d0d0692c88092872005c88742d58922537c74e42c7820a4ad20efc0011ddd004e6f982d51dce0d0c76a8123024a004c23c847708e211ac7788eed1dd23bac32686bb0e461704a70401380263b5a07fd34d0819004e009838f1de253b41638eed0682077c20a8edb05aa3b9c07f8ed300d65234013802d0c3e5d447368edf0eea10a4408881324a21d8c42d815d25f110a616a8ee7071e3bc41638eed0c3e39b407f8ed3291a)))) (q (q (ReplayFast.packedGroup 6 0x3a2c6bc4785a5fa1e128a2c7b704860b244455125865e0e227b2c64d0ab13aee367955a94d70de4900416389a253d40b1958c8f0b14a41b683690e0a14c432f940d21fa3d943c28a6b1d7543a6288832112b13aee8748caa9d5f3abc75d512382f6484287ec6752f8143a67708c64a1cf0de451d47859a8a3b2c8c78ca8831f45341b08eeb0f0a4a1a0c4c1890abd048e091818ea1c70e0c96350cb8706481285cc6cd0d8e33aa85acd851b9d08de1598236a15f11dca2f4f9b8da25772217c42f1f3542ae01896329f5b3eb43f250a188d63d02835c73720d50f462b883d08c1717acbbe41f583ea182a830c0e72245411601e96189de31bc4778503d8aca42e2814c6e52f39407e04690e288b303e422c501d86d65b8a801c2f52ddd3ff6237928c9f5b5164b444fa58d865bfa778c6c729dd10ae2b3842a9ddf1cecae3484b90965c4a42fc85f04c103d607a94d09ddb017c90b4eeb8396549a774c1f123853b9e35894fa9dcb05cc83982571d313b8e8e585b89dc35c1496d92189dbf16dc2a28491084639c276ec6c90ded3b6e1b98ece8bd30de452043e587c65cfc30686b50bd25a441f295869db304c4ad14ed582c23b5276bc5a7285d3b561c182e914d93b4e1b6930a9da3199c24894969d9f0ba48f84ec58da20de4970946b0e313af62b697569d730dc4a0948378a0605dc3c888369d5304c49204e9daef221c48bd46338d8218ca747d1811d074b6cb824e6d8e7e15b4aa7409f877e12ec098809e9c6b04e40cc4e25a2360702704cd2502722e2a6fdc0e30b4e1a2403d87032d2501ee03d855c9be75ce421a80e29b7f1a0c3ff4da7896214ea6d0c5e51265055e219815709b20544030805927f531fe1a88152981308a4166825a865b0584196477382c21dca5a3c17f06e648ec6fd914c94e305847f84a51898210fc224854523ca471251ad1fd0651277e1b8914c937b0ba443c49938b4a26462689160921b20a4b56887891b711ac24b489b83061ad4602489380d601a40bb48838ff65c1243ad0b32431040e081863a90df0de4963486d825e04dc5bf48638e76236a42dc4cb0866055c277417d8bca060c30993fb00b60a4c0be484987b2184a411c6450d924a7240dd1cf102f227440ac7e9107648fa408c021006605423e7c0d503b10c46188935a8f9326f43e4813102722b423e4cb13025e32123e3d1450e5d1f06302808329060f1a3cec47d08711e0e15993888ef749fc23594808eef3ae44c2411b823655ca3b9c12f02ea59c48fa421389b2135c109476b8d865b7c35d47618cea1b9439b872c8e8f0de465b47239b4e341a352c6630cbe30b233ecd670cc630c2338c5b92a721512337c489285519ae6c28dda8c8f00dc13882c529b918e6219935e8c6f1cfc8c646338e7e2642315c2172add187e39b82d92f25185ebb195f721e20f84b204523ab7647e4ab6451f8cf23af228ec3692dbe0c6a25bc1470635129e25b851d0d9236fc3f2851d0d9236fc25386cd19da586c6de86cd0a3a33b425b838514a21b2c6d084c5094e1b14330865f1856358c39b979d214647bc7ed451d896e129c87a86cb0d9a338436287390e5a1cac51a8a310b420e14b4280e28a370db40e144b7894e1b1c3648dcd0d9a33d43658da9080e090431e44a78d921b1c33a86731b99120e1b482152d1911fe01a8023029d11e6098813716c110a62148b99025e31fa214c131026e2d7a212c09b00ea0b24ad844158136121c0714409894e46721fdcff71f4a05cc762438f9b4a160c6df428985121f1c17e43438d865d7a19fc66711150cd61b59060866310dc32a42d5ae624af4134879903090b1e1c182e902c24e72160d2bd070605ec9089200847748641be8891230e1fec33395bf0721077e1dd8f1a834f1064b48418b8cc230ea0c1c4330cb505f605a80f923a1040e35b86af068d03fe10c949a81d311b40ea885481cb0b2c071403b93260e0c747401388da03ac2208541030a1e7492f881b0ed6109400480a280231c0c87e400580ba5c5a001ced7000600140808edf05523b8c1528edd05563bc41538edb019a03a476980111dce004c3ac93c309e213ec31b8eec802700140808edf00060a9c76d933d2749004600182a91dc60a9476e82ab1de20a9c76d925322f1000e00293cf000619ac2368eed09221054773800501a6185c083850d0a35000e0088edb0006001406a8ee1066a0e1a008c0111db2079400280d50006004c98387588027004476c86171cda010416a4011800a034c30b8e6d0026004476b936300761d641a08ee501fe1ee4955881301ca02440498edd2f423ba2072c6171cda001476b936306823b940728069250a077c2078ee7224a49fa07fc00501d23b4c30b8e6d00223b5c9b1803b0eb20d047728103045e0b040b080ff0685040e30b8e6d000e49fa01dc0030c2e39b40748ed300223b5c00280e500d2004c6f992590076215416081cb03a6474c76a8eed1dba062482281a7264a5baa01dc091001e3b74a62822e802300ec76f800301d23b4c00280d50c2e39b4081801103a63bb476b936302fa1d643b19259104a060c77390b51d523bc20c1c00501d23b4c76b936303a63bb40e58ed501ae034c06886171cda004c6f9818b030621bc772418380c60e9c01c81e303e64cfc28e8615261905f600280e50c2e4be473640118022) (q (ReplayFast.packedGroup 6 0x41b425e86e52c911e3617082e5088614b40b1836d0e0a1e3469d8bb71b7a05fc96887d323c64a8c1b1878521ce0dc467b8dd50dda1cbc2bb8547097a14a46c7478d8cbe0b84221852d0e0a4b443ee889128061e34bd68d6a8f1b0b8422192d10fa64a8c32f852d02c60db4382878d112605fc3508d62912747047fa478d971e1a8633995c68c230e64ab887f50d425192170c6110a5a058c1b484430e0a1e345658acd158605fc0cc87a70f4a215c3fc970507262b541b886e505c11e36308852d02c60da422187050f1a318c64b8b4702fe48ec628879f0f4a1bb48f192a30ff20e4cb828371194e1cbc2bb85470a921a8c211836704ca4d7a3c6c61102c60da4221878d18c23b8464f816306d2260c44985bf10a222247d686f70d92326a449c705290d1e360bf923b0f461e7c3d388890f1a478c95188570dee224c0bc85b90b7e1a7c35080ef0afe15ec2a5836306ce024c21f8a228c230da41b6816316be14b45b08b5708861c14308852916b5184689e93c08887184437685290a5a058c1b4836d12821c2c54c8001130e25b44c18977120e05fc8cc86f9110e1e84414883b299e3ec49cc83bb0886108c63d819b013a118a54cc5291282058c1b6836915fa2a645868b5e95fb0da41b6852d128214a457e86110dda31747708c892332312c7d68c8498970da432292fd19052a661b4836d0a5a25042948afd0c221bb40b18c4b15862a64917918b23320da491f8fad15a148fe1b4864525fa2b3a625c94106d20db4296852915fa1844376813116ae48bc5b491991f5a2d9432292fd16c52bf66408479159918464a0861106d20db45aa8529189604c45604aa794760d9c1b88afd154e152257ec42304ca106a553c5770afa1cbc692494192820db4aa1852906da2504436c86d15d925064a08529027204bc97e8705281e197cbd68afc954b0de473b494192821b94296836d0a522a943828b9b074646643ea92c503fe180c8218b9c8747213c3fa83a307252a9609b82e506da490425e923f154e1b2437b8887105221e4a6785db0bba0eec3068aa4a483058c1b68aa0a47f2504203942c928314b41b689411dc22eea4a0c36d02c648fc3088705245e24f44a08b7b24821bdc3648bc30bc62efcbd6865f1729178e384821127f2178cb6952418e0a5e1291fcee1176948d63a087a9040d48be2be8a6aa3331be444788530e0a0e8ca0945858b0a0e4a52cc39901e25472308c16306da56043668369233248bc5c18b57097a565c91a86f703fe17f42ed8887170e20a452c8610a45f04e4630817f245d206e2be881aa45f1b3437b88870fd2453495e83710ec231aa8ccc36906da14b4ac0870502c61b3437b888f10a614a468e8d1b18ba16e49749199242f19d42bb92ac855b0ab40f48268a423122421c51fd82fe5ef23e4c841107e1fbc45087c8a3f356541c551e585960e2a73bc39325b64b524abc9571cee2e8c0978c88a3b309ac32c51d38d6e1ad48e5c169024d470613296aaa36f05fc71ac1391c69206e0bf881aa33334947049178a31b082c10b80388e471c8c5c5838316d52c362148b0d02722b2a866c3930fea1fdc3ea88892199462e64f91ed15a945e691793c0a24715dc9c64f9f9f3e5e6c098812f190d3e7e58a8aa902722b4a7b2d2bd188d24061bc87c9ae5e5c9a3c2c37322991c8e1bc837316f50f867c691631f9d058e2988ee51eca15dc1b6872302c61bb4294878509a21c2cba483690f9208441f09199224657d437b88870faa45e4575976718b50f869fc918b289e0bd41f047c98e461bb43e484072d02510cb5547c99dca3d942bb836d02c614a43c283692332240489195f50f923e7c8bc8aeb10da46323e4c6030c8a1f243208c76a2f345e4535906ca34310cca5e519d8d9e5efa8cccb7d172a29ac5c9517994d631ea891cd5518f204e48bc506d972a56a46ab4f9f98b631eca5d8c789ecb1c8c268836d0e162564190929508265622772c7052f592986256869c920350346b88d532aae31d20b1c4d10e161c2438285a52f823d940b147238e0a1c8c2d291988e4714a41b68a6112023b941b9837916f6238409c95570a621c8a772c36d0a5224041728a6109a21c2c1c987f50ff21f543f4885305fe28ec0bd859b0ab615dc2dc8ee502722eec1af8b729dcb36541af8cd6920329841b4836d0a520e244808c5906f23b945aa8c4b02a646745604ee596aa312c297815306b23e7c560490194c20dcc9b28a6106d20db4294838912023224658852f02a6255c0ee94f6920329841b4836d0a520dcc1c48153120214bc5698b672342321a480c36906da14a40a98a6106e60e240ee8901159a320423c8f8092030da41b6852902a6298413983890e1643a4a7b89011dca2b4c5308fc58da646d4bdf4ee5826214c46434901a9ee1b4c1b9890512022a64b8297bf1f8a3b943fc815d20da214c7fe85be94c30da41b685290712448c6358c4716ae31741c18a6118d214bc0a98ac3233b07748ce4a6186d2448c6238c6b0da60e0c38592010dee15dc44389590fd229828d0c3591f3f04c47cf512386da14a4268870b2246468271ad1d91c6946d63338862a3431e1438285312f5a3452891d12316d656a465a51238d9a1bdc8ad8887110a38243f4918307064af48919204a33b04c47c051998dca1f1a8c6cd172ac6316a8bccc791a2a) (ReplayFast.packedGroup 6 0x278c16d952d1292272e33189ca92d30874acb8968921f01d40398ffa919727b439d81df0a7252dc37f41df83be27cc39b88cb13c6197c33089cb2f5a2522465c1df13e61cdc2f295da858351a435a916083bf077c160853913da1b1c29689d50a7227b437b8887105212c403b80710a66232c4e784bb121e25a409b842107761382487c56f0e7e1b0c1b586372162272cacd89e28583077c03b8073098a243c4f686c72366275437b88870fd23dac2bb857d13b615a426892950582268a7b5c90f1ed627b28d9c4c51db3160c9e4490f898a14c4a31832683bf243c0ef89d50a6227b429684c52366124429488cb1db2273a8d9c53113da1b1c03b80710a521bdc46589cf110e04c441484e50c470eec21041df8c4614e4258807700e227b4299842103be273a311c623134613142c1832713da0e0cac146238c46223c42988871052243c46593e5139e14cc93d84c48c4713c438791b70c4614e48d951b786a646ce90c89eca3331b2c36689aea317195432d9185858a539a8bcd57101da05e28afc2e905ca31428a5c7010d2944f604b80e29b1758d46c58c96a247371c2be8dd2a1a3112c024839d081a5e9c1e24f0b811a024c78550b98d76413e2a884872e21404e0bf92028f871b2c85c449588d2110424a87c30149401e8be84ee9feb5964b7447cb88061f2a79bcf37200e11cc8054f3788ee11c48094f1d8982346a2d9c5b30b553b9635d84d789b2135c01c45b38b661ce43964ebf8be609b432b486590ca3afa73ec36927d101f68508f1d00f938d604c95028edb03b43b68e3a9b17329c2c68c8c9ac757ec6ea4c85a3a259448b04c4b8d8243425ddd17f230a55b25cfc07100a65e225c4c05707d52dfe8a58e8521bd2d7e16197ba96b746cc7754b478122023479b4afd8e7e15b42568aed8d3a118407b8a9a8f7b1cdc3de4aa786a22a3a551c6b30d6e18ea54dc46129b2117254cca991ae2198c61e4a998cc239f251ac6610cbe0bea511d7810b550b861b68ee505c1260e244942892ef09b42f9973a92831b9c2ce94f2922f05ec2c249078dce41aa40ac42322bd111e13683958be607f2170cb930cbe4bf45de416386da1c140b1852d05c2111c298839517722ecc40a87f910a64ba42dc9217178920561c9970506e21d845e2439582c614c41708395102a4bf46e3481585c2058c29883950e0a197cbd68d66872b05fc1ca8e3505c2058c29883950a52362c397881491271b3c2be8718902b0b842988b148f1b5e5c67f4757946a0e4a397c12f2eb5111e170852d088e14c469f444782c60b8422385311a6d111e17084470e5e14a469144478e5e1c141b6852b05c2111c1ca82db0d3a2bb4248812f25a2516c2df4447888e2e22397c36d072a550c8bc45bb82fe1e12214cc6102fe2d5a1cac5310a5a058c1b4836d08520b843828b6718d232740bf872f193a32943ab88150fea213c44e83950b760b34248869b0cce19d438d8cb08eaf0dc41bc876119611cbe1b4852d0aee1c141708163193a32942be8cb10dca1cbc1b88c69266a0da41b68b6702fe1fa441d836306ca1a8c132854b08464d7a214c2e10a5a058c1b485310f1a329464e84290aee15f4a848cb088530da417085310f1a10a40b18c9d02fe31a43ab8c6906e20de43f28cb08fff1fac41593c08f1b0b84298878d0852058c69b817f0a5a34fc4498d4d0ce65e443ff826508463fd48f3911491270b84298878d0852058c69b817f0dd21c143f2837114761fb4341872b0ffe15dc211904e8f1b1e3417081630a62241c7458892920f10a43c6975a9127373c96887d50fea4f8c1c9478d885204bc0b182e10a622ca40bf97bd0b0a4f8c59f46a1a78247ec97445e386e61f9c3c244a786e659d2214c2e102c60db41b48705094e2ecc5c18b5f05ca57145b88aa10a560dcc2149674894f1c141b682e1094e14c449d89370bc62ef432f86a11725129e1b4836d0a5a0b843c684a703ba224c5bc835906e60e4c83987f90712214cb2285b8912719cc431478d96c22ee4551852b1736152609b9178894f2d5c5c482e516ae2a6c9dd84478a562dfa170c52905c1110e497865f122d0b861708443094e4b443ed87a5088e058c2a4923b0f19152622182e1094e058c1b695570e0a152497e8b9c8f1b1c14aab92d10faa1fd43ed885307265c14a9f83711b1a0b34372872f0aee16ec24890c28a934b443ea87f50fba22443ed87a50cbe500c2a483932e0a48ec1b887611b1915265cf86a11719129e170844302c60db425392d12aae1f4c3ee92a3112214a468d8b7f1a3e05fca018ff523823482271ccbd0cbe32ca253c16306da111c17084430e0a14a4aab92d10fa64a8c8f182e51a362dfc253817f0dda2a9a253d2d10fb620b417293c1258632d2223c2e10a5a058c1b684471a662e1429491b71a39111e17082e50886058c22384e302fe129a271c2e108864b443ed882d0f1a14b40b1836d175e14a45cd84bd09c60eeca92444785c2110c96887d32546478c172852d06da1c141b1878521ce0dc42a4844716e62eec29486ed0e5e2e6c2bb92068a930b8422182e502c6129e25392be888f0b8422192d10fa64a8c172836306e2439c3ed87a523c61e342968705033a14a444984471f6215248918d9491270b8422192d10fa64a8c172836306e2439c8f1852d06da1c142948da11aa2))) (q (ReplayFast.packedGroup 6 0x24d4322873715011ece35c84ee8f070d5c4a4476785c6572a393c36d05311406ad085008c7f0db498245d1859a140603a807104b90e5e2dc94c1072d02fe05f807e86f71ce4b2e432786e24d4a089c11306f6234c299811306f6234c29480d303c21314089837b11a60c9c47a81df11b200a48c082f9110e14043f488c50ba215cc0a5836b038617560bd87848ba30c9c08988f5098a23648c0888f10a61b2c2e885b886f7044c19388f502260dec26281df0baa425429688d88bab01d40398371068a0dcc462450180e601d41a28371149a3b9c4608fa528a22364373958311f10dee2808a4d00e601d477385b506f6136c089832711823e9429d45d18226077c03b807500e601c48cd8fc320ee416474b88b12ae1140628085b503be044c069807700ea01cc03888a503c223147e1907720b23a5c366917f064657e4448847703a61fec40683968a0313c42da84db064e14ea1bdc113064e077c1bd850105f21bf426284db00ee01d403988f5005250242ea85770ba21b1c36686c911f223144778345149a1ca432145d1a39a1bdc4438885111e20a441d918310a6174447c868f11ba12f4a6783bb08923b7c46845d580ee01cc3b38525294e231425c84d10d9a0b8cacb917f11ba07fc443964310f20eec2fd8a0e8a0304ec03a80730a5a23d446c86cb230212ec44887fb0a0215dc31f87830baa48dc7ec45d5914a01dc039872708ee3fcc2ea83928f0703b4ab8472780fe4aa49bb83928c7f01dc03980711cfe13ec7604501a30222443fd888510621b2c280839300ea175491b85c520b1174603a8073240254341b885d08bab01d40398371064617461a288c486f7044c193955711e9044e19381df00ee01cc03880270036044c1bd84db02aa45cc8ed85c50a5a17444ca8a43026e3da47d084fb1f4d174629685d12bca01cc03a85d48ba314b48bf88870faa59f44bc83fb82c24e521bdc11303be01dc03a807300e2009c00d85d10c7e25cc0aa88af22e6476c93a852d07f6284c8c0888711221f543fd839306e20d144d691f502c20dec0998ff31cfe3f6423587828c7f044c2c745d592c625e41a2918106e242122e8c113064e28a42c7c5290a6600a2089c32703be037403a89db0baa4164a29858f02261744516863f135a0e344b4463f80ea01cc1a2977306e2273c51245d18d86174448789ac8ba322bc039807128a601d482c917f111e224442987fb0ba211dc31f852d0d1e131450b857f1f863a5c2df832301de07dc1cb463f804e006ca25815127ba272429d45d1a2fe223c429888510621b3483e85d10a76284c2ce8161142e130428045d18a5a16e426241138b1e1754a25812900e6276c1938075022641f42e88727068a18fa393c5d10baa044c83e858f13b6512c09483270e4e514431fc63f0a5a131488385b88c7f14ec8cc859d0dee4b645188885136212ec0b093e68ba3175403981130b1e009c4ed801b289605449ee80750d860c9c0ef80dd0ba241cc1c68ee7149a3e94b66853a8ba301d40398371068a29ac1b989c48227009c4ed801b0baa512c0a883270aee044c29d856f296217544ed8327022614eca2593dd0d861742089c5770b1e1754a25812900e6514c03a905900ee529c3b381130dca149425c84df105a223c8bf86f90c4218fc4dc476780ee01d40398ee72529044e03885d500e614b42628e970b1e512c09491070b7e03bc7e181d309e2514c23b807520b203741c6907305660c8c92788ab0df24a9c44388290225163e2ea944b025201cc038945300ea41644ed86c3064e077c06e8a290b1e0c2c3b384c50a763f0c74b87b30aee11dc0e994a711663e94ac689bf071a0c8c83948b3916a01d403984b91dce137c4df882f06461fec1cb88b303ef0a9c0fb47b3a89604a483e85b90a1e213c42694511052460c4df93c12a1a296c3478a928ecf1cfc4ed85d52896009c00d81510ade4f743b3458f93b61754a2593dd064e077c06e858f137e0e1c1b990728bab0c9c06981e10f6617542968a428bab0c9c4ed87b31452175409481df00ea01cc3e38161137e0d141b8941090cb1cfc1a147c782ea59fc3c547b381a607640f0856f06d61b0cbab87b30f8e077c9ca81611dc2291a3d9c0d30f651f1e06981e10a5a175409489db03be01d403989e3233226bc4d687538ea61bda2eac0d303b20dac0f0832703be037454783170b8a175429683870d661f1c4f388651dc22712432c1df064e03741c389e700e24e54432816106fa235a4f3c073148626fc549837914e1276e06989db0a6607824edc32703be037c03a807328a614a42998fc313b6290c0b084fb137e41f41a294510e4e16c24edc073098a3f0ca29807520b227544ed89e3868a51441b886c5211d276e8cc86f7111e214c4d784fb0b71275619193648ea71d4c91449cf8c4e461a4e5c14b06d65a444d9c6b9062d268e366953492d30df483949498a6214e401443279fa20374069807500e651341c685390a62131419389b303c2416483983231f85243e373945083bf077c4f388cb80ea01dca6441df921e077c03a807104c20b6c465807700ea2dfa465c949119601dc038864513c654b44e5490f9196077c03a807300e2273c1b883451346097c0ff890f0c8a25a44f1490f86e2243a4e7c667139e19d4465918913e5273e0ef88cb00ee01d4038864504c2) (q (ReplayFast.packedGroup 6 0xbac7df8887111e078493a85c510521e3c29685331fc23f8c0ba8a3f144a03bc23584f3007e04b47618f71073a13720bbc22d018603340bb818103be0814175888f0f1e05d401f80810eb249649ca823485d7232c10280d300e6009c00d918122fe28fc4dc85290a5a141451281e102aa263c09b8f62845b05dc0c082050226034c03b8073045a07847e38e531f8209447de81e505d646048bf816a85d74bb40ef422d830205dc46581df040a14b42998a3f144a46043658885106253c4729957082ef060410288cb01a601cc03881771cf21e440f088910a5a460451f4181840a1b2437b888f0f1e034c03b807302ea05dc01f822d1f8e078493a85c50b6a402480580ef08da0602116c2050d921bdc447878f02ea05dc01f80d300e6188411681e124ea16d480a823381de11ac0c0422d80e63f3a102c8cb0226034c03b807500e608b411988f5040a14cc294858f03c2290c1a88501137d081608988cb045a08cc47a80dd01a601d40388205145204dc4ca8351137e0bac0f0839702e63a5419183871d310e5e03b807500e613a2175c113119608b411988f5040a28a409a812d026e26541a889bf0dae22d403b807500e601c4033852d148612ec0b083971fba3efc73d83f324ea3f840778f710bc20bac53243978226232c116823311ea28a41028137132a0d444df852d1486058425d85b5026a04b436b88b500ee01cc033822b072e3f1c41b850324ea17144199009201620a4077846d286e3dc41de91c4872f044c465822d046623d45148205026e26541a889bf0456058425d8135025a1b5c45a807300ce0fcc31286210e8a1d6c1cb927f1f9e49d480a439786a226fc0bb89bd0f1508ce3c18112845b1e0c5434205840a1314296853911ea28a4521822d137e05843e3422d840a131411685c5022649d42968539148628a447a807700ea009c00d835102aa2654119878b02ea0e5c7c984fb1f2d0e5e1a8899509761b5403b8071072e10847d783bb0c3213845008826872f18847da42339052511a116c205098a14e42968a4311ea044c03b8075004e006c11689bf06a20554119422d80ee01d40398500840b077c2da822d0a6228a410285bf109e215c41487fb2782296c3479705152508b62c08112840b034c2da81e1022601dc03a8071004e006c278822d20be3de474a831102aa412417c804124fe1dec3ad80170f560814186c661041108b629888b511ea034c2da81e103be044c03b807300e2009c00d830d1d363f1c7c2831102aa413417c8351008226fc93f822d02ba0c8c3ad93890f5611b49ba8283072d0c3629888b501a616d40f0811300e2009c00d846b0c423e34188815506a226fc116830d20aa3a8c0209388861b14c44df88f501a60784039815d1f9d07de46580d300ee01d4013801b03b20c34298852902a20fec0fb8a8711ea28a409882339ef222c47c241f7861a14b426283fb03be14a4465806703ee08cc36495710dee221c44788910f42214c3fd8fe70b7216fc27ec39308da03c415481d524e2198c3b8423391de04c451241f7861a14b426283fb03be009c00d852902a213c406981d900ee01d403980711ec639d47bc8f8503ee441c2dc85bf08ee03bc27e8e530e863b0cab886cd046513f636486210dee504c44388810f4206620fbc0d303b201dc18681df004e006c29481511f0a01d47bc80731ec607dc4658113144a18841a89413064626b20fbc30d0a5a077c1fd85290a62232c089807500e650241ac86fd03ee289446989730d925d54a3c90cc83ef034c0ec8077061a14b426281df07f6009c00d852902a250247c280751ef201c473a80731ec6232cad49107131e22a42dc85bf0d92074c23b80ef03ee55c21fdc30d0a5214c448c893707f6240ca04955687f70c3429889370a52044c29684c5119624c436488b72bf21bdc44788530b7e11b42bb8885114e009c00d815109e2034c0ec807700ea019c1a8890907f6057427e817301de3de47c2822d0ee913f6484918301a607640ef807700ea01c474d8e950c4e0c8cab68ea51d3224f4392871f09f90fee089835112124e540ef430d822619041868783126d0c3632088b7123e0c3408981df0c9650241a883fb1211192e320891f2302221c414830d24522462320c30d0226203426285390c8223d446c88d32302221c44888290ff648a4a048351118a5dfc0ef4641861a034c0ec880d098a14e4465807700ea01cc4528a251452284c27481df2302223c3c788cb144a1b2445780270036054406981d9022601dc03a807102c2056c4d6835112e6502432091791cea3de47c283f30c95229618680d303b2009c00d8151101a131429c88cb00ee01d403981311ec63de47c288a5150e22c63108f8c914b04c40ef81132aae275475489af06a225e2406c1130b6a160601483570a750c3606981d91196044c0ef807700ea01cc03885370a66163c2628351061a26e44778a3f150e1b340b08fbf1cf23f1cab893c90b02394a186c58f0a6e034c0ec811300ee01d40398351061a26fc47a8a430a030584274cfbf1f8e18847e7430d8a66131403b80710d921bdc4478853061a13a4bb685be861b163c089880d061a1b24280480da77a1b242c7880d0a0314040ef480d82260d4406981d9043a085440689b50cc22512406c6c90dee22443fd81df00ea01cc9f6936506e2) (ReplayFast.packedGroup 6 0x156432680de82271aec088c0091f65037e2ce931681bb0024106968f0be23b92069c4351bf501de2f890fa80eb48242df40738012051cb704071801202cc31f82d705ba15d40e3913d094210b4b634067a7be05b2015c39d078500a609b915a804f46c479f401b8d825d4a009c565259d002600480271182004c46c801b11a612ec10288cb11de1b2437b88870faa4b1417281ff10f2177482188e8804f0024089820503be232c47786c90dee22443fd83512efe231200dc01b0252044c10281df1196002447786c90dee221c3f481f701a614cc2c7857303c20dac1a881c30baa231200dc113040a077c465800911de1b2437b88870fd207dc00d836b06a2231401388d30a6615cc0a585d52c4d009e004801311b2081446588ef0d921d4a00dc009040a163c460955711a5004e00482050a52234c00d85050026555c460401b822600240ef8205119623bc36486f711221fec44387e90de20d64462837322f60e441328279059a5f0c45e40138a5a1314004852911a6077c10288cb11de1b2437b888f10a6221c41d88290faa01dc03a80730a0a1bb4460940b0276004c1b88379069e23e435c868f252a23742bb84bd299e16dc2a2860715ad004e0ff800903be081446588ef0d921bdc44887fb0ba20e42004c11311960814004852d004e223c3c788870faa14cc096801b02c200a44d6835112e6004c099817900820c0a009c01303be044c4658205001214b401388910ff614cc014812d003605844d6835112e60e4c44387d503d608dc92c87590f7220943d88399115e28940ad86cb110a20c42da807700e2019c6f6874509860fcc74d84ff24ea3b34078846d093500a6096801b02b6058410286cb0226232c004852d004e221c414888503ee15bc009807700e2019c25d922902e604d401586c306d600a406e81ed046e1ec406f874507e63a6ca88870c81bf0d4445540dd9196002429681df040a4214013402b83be081446580090a5a009c44887fb0726081400988cb001214b40138885110e20a400d812d245204dc454898f026a12ec0ad86cb1076019c1b8802b12fe533c0f682370f621d141cf85df1f620d6c43c402b82260814378835903be3b844a0899c8037232c10280090a5a009c44387d50a66284c00d88e312f100a651f835128a9009e37b91810d9228fa004c013025a081446580d3098a07840048491004e14a401481290b7e214488388891dba2892014c0dd0b7e213c428882911121be490c917f0c422a3451289b90d1e141452b964f131d009e00480d303c204b410286f103ee037c29d80290302069c00d80dd099600aa004c4c501a6078409682050de207dc00480290302006c8c0888f10a6037427d80270b79037603b807128ea3a6a013c20503be002401481f70de2060400d918111221fec096815f01a60784009807108d60e64bb8924d22c63e3200dc013025a081408981df06a227544d7400982ea131406981e1002604b410288cb01ba01dc03884f10a52002474f8e9b08d63a8c3108a2507fa203c8858847026e263c28289b90d9a0574b2183232bf2166474c870f07150026278817501a6078409681f70326037c03b8173003605ac3d487ab10121e4c3ad904500123e2484b90911e3e26140d4909d204250ac0e5811102ed002629484f1022601dc013927f001201040de8f85062241320dec46b07ed006e09681730a5213c40ef80d303c2004c102807700e2019c013801b05f2055486686112aae3e147c481d105665dc4457933282d704b40b9852909e2034c0f080130226009c104816b002e001c0f2877b1f120c44828416b8026034c0f081750a5204b40b982090226009c0de822d06223e2423588b102d508b6828846b02d6188482a416b8a5213c410288cb02d6268c51241bd837a004a104c11300ee009c7c28311209a07940dec041061a4dd20bac07700e2188a015c5ab09f645a2009c12d040a1bc40fb80d300ee01d4038801303c2417c74a81731ef200ac831817520ba010c1ce877b09e2060629d814b005105d606981e100ea01c474a807720be08143788113004e13b4aff90670a760c4417c84f12092010495093610ef61d6c32280170f560822015c0d303c201d403b905f098a0814248841920ba00ac3ac880902ea1b248aa4175a9f242bc9e4402b81a6078403a841920ba01c474a8e0d03ee411471d8f1320ae06f4a488692802712c4096817503ee15bc2998075002608b4119817300563de48328e0d27ba170c386402b8b6a064c06f80750056171487b8f97034206c48178f310396044401e9045286e1d6421d84410f260604879423380ea01c474a85c51d6908b6096817503ee15bc299852d0b6a0814465807500e2074c27d8a3f14261b2437b8887105208b40b981371d2a379c4bc9511244d08b69e08593108a4a0c7a083f7097e1382009c5b50326037c03b807500e200ac8768eb120be05cc2e28f9321de06840d881d320563cb4088803d208a004ca1b875921d610ec3c98181887205de29e818482eb01dc03a817502ee11ac23690ef0b8a417a0bbc07700ea43b423b90630b8a43da0bac07700ea49d42e0905f08ee4192096c205025a1b2437b888f0f1e01d4039807102ee39ec03b8fdd01a63efc0ba81e124ea00fc2da82331fc104b603a807300e205dc73d80771fba232c069806711e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c0934459ab5e0a72215c4590d310f4e01c85c307a6183208dc42b0b61037627986408053046c06e8533005104b690c88910ff6221c3f4837910ea5cb49704029894222bc014812c89fb30fc3318d72825b0374af4893d01ba15bc39f812d1ef613f4af2866317a913f6af28c748053230406e88af0a5a3bc425088c5005213f445240298052347a462c73f232100a657a802918c922be25080dd2bd2230445789531166249c46249639722198c5a749539de21cfc5308afd059a108c219957112a523164628db492a7351c68f8b8715ea34ac69a81310b1a20f249ecc170cc6354a459cbf91153198c68844a181ba57a446088a9115e28d477884a0915f14b406e48a98c8a0374af488c1128113f636384a18e7e568453042d1895215c49a383d72f5a05769df961308c9037606e811b8e6e000433a815c81bb22bc08d8dd51a7603742948e8f1b55046e45986c9115e046c6a38a8314fe0b3e37b88910ff6223c42985b90b7e13f4ab8411b9dc2037445785291db234aa06ec6f10a7622bc06e8dd51dc234ea06ec8b30d9222bc06e8d47150629fc45495f909061bdcab88c3f111e224433182d1059e214c3fd85bf072611b41bb877081bb3b8437686c900022bd468f802918ca1b0c1a882ed090624f4553830f0252051c0a0820d0942046c06e8d350afa20f421185f12315037617686c30dda037249ec48317f20bb41a88d1f15ea2e1c8f68d3509a224f42bb967b0cc60dc468892810642301249ec2ed06a21bb449e9281069608f41c5493d85da05a419095b91f3122ce45788c11a863b846ef48af8c8a23044a988b30a523bc437b8887115e24f2498c65f160d22ce7708645118222cc49849538c8a23044a98b3d1b3a579449e49539dc21b1c32288c115ee348401489309293197c6bb49458cbe35724a0c66117f524f66578483126f198462149358cc230da498c66118ce120c5fd49278d8e55c448fc2cd257124663308c18921f0f7c04384209213358c6de4903883213ba47cc4cb0aca062408b855e91a7234c1a548f58ce61a52477c38511b923a636083bd0ba1237625284b501c523661c280e291a70bb419b816d022a0c5a1fdc3fb0d2922ae0a688aa8b971cfc2e5869491a31cfc85648cb8e061a5a452cb39114a3662462cb391b323aa45df48c18dd6090450548bd85ca07fc96448b789521a6245ac66117fd22ce3018874916315cc35c84f307be440a457c7d50c064b12455c145007122a66558d9900522ce2081c6eb057a0afc08148a7a58a29dc97048a5abca32aa444d0032e1d17b626985ec9103045c0a84851859a5a9240bc3832e9e15f40bf8816908f134460247258afa0b8cba788990e4a2272422c36d2b5920de2bb835e904f0584536480d82c2163453c45f986be178c2bb817b0181063e1c182e90d8e1bdc95f939d110e221409b87e90fbe17e40c7963e8f8f15b41a141df8aea077a342c6850d0e038a3c8d5090f221f9203bc2c300ed1ec636d86752b8608cc33a93a720d601dc16181748f5704bc94945a194465422119c5a104651ea68f5854a827741ac395813b00ed132626485ec8f2358841c3478381ae07622d4c5a901c51dae3b58441087a3d0a3b5d13308963d1a3a9c2a521911d1692281c68e870dcca1e8ece8e4b1f5430182fc894f0b94253471fabda18fa0d3c36d034d1bf6a4a96268dab052c553468f90220c6a004c009200d19760048e348c97002489e44d78012135a320c0091fe918e60048eec8c4b00248c64623801237ca1f2c00907c91866004932a8a3b002428e42138012084a20ac0090829046e004811a8c2f00249fe45ed801217b2308c0090ed5147e004851e8c1700249354005801200122f0c0092631177e0048f2481cb002407245d580123f6a2e8c0092df1170e00490f08b83002449345bd8012469a2cec00929f9166600496468b1f0024ba845818012185a282c0092039140e00497168a0300249ff42258012089227fc0092dbd13ce00496d889d30024b3744e180125a3a262c0092641130e004934a897f0024a8a44b38012428a257c00920f1128e0048eb28943002499344938012124a1fdc00920dd0fce004934281c700240714039801200e21dec00922f90e5e2f8965a870359ac42886cb1f710c4609c84f681a7002439b8675274e10cc31c80d3061a09ac85191ef1bf50c3633a84330c7251a44a986af058641aa069c00901c2035c06942eb8cea1cdc9a9872b0d5e0baa102c2e5040904b6361922681bf19d42ce80df025a4d4c175c6e7151213e214fc12f231d08de1c88265059a4fca11ac6752b8508ce00493c5095a1cdc851938e845b1acc35b82ef20d6470c27c420988465a02102c6070c02554a0fbd4cf07763b7a0f6c009274e19d439b86a70d520b6c83584f91f561a6c16184ae83d700241b68737232a0b6c9d993f30d5219d47d5826b095e1a6a0efc36d01665ae40e384232c2d00960bf8025237245320dec2650cad069e059829e830309043054177892201d20bac0090e6e0e04259956a82770b0c4a9813b297101de9af807709f105763de815d0d2905ae00486750e6e1a543de93a72d26195483786af20d5057e16d87bc82bb0024373942720de1caa0add42d0bae36fa09dc6b12e22413c25141358bd61a0c32e41338012135c7d18038825b158c2ce86b50d5e) (ReplayFast.packedGroup 6 0x100c03e43b587522a1a0dfc123013626e401183b529c2373420f92f3123a1a44131830b037d37361da94e10246026c4dc83a90842022407992b30ad258a24e2d18715310ed63598123013626e41d489cb076a27123a3c3830e8d0ed63598123013626e41da80352c1d36ee6e68dba927b24f432f866118012a1e36f942094c310dc1dc4a43af8a0a62501c673272123862f88f128d1f23841bc96be8b9b098c543825e8b971f6431e431594064f4a0c4d3b10312290a091c3150a720c5409185cb043a0c54258873f07121b0c8df88f50b9a41cc18e907e8b9712c439f86c30d1e298473c80870842097c9ac85cb0e19027e6dc8bc3188635dc04f8d9c96ff2dfc6ce4f65a30e36646e49537177d3d8e3308c44928358ec32286f711221fec1c88940862b0e240ee8315042a087475b9072880f3adc526431582460c543478a61080e39e27a1c1dd211529361c489e783ba41ca203c0870d6e098c12f82bb0486101c35989c5a43e14ea203c4072b3226ce348842091e72cdc349c6611579048e29981228d0b1ad473783bc8807442488e82771e9d0c7675789e71d190c5e1c48a4c8493044433996c082470c7410e821504920c5c091841f082e10744d987032cd1048e29482f102de1ae40ee8eab22e62714a6a8013024623ca124c31d042a0e242948537043a083418584e70806022420b82490d0a000452644038a5213ac27684e7063a0c2c0a28537041a3aac455821b042a1b0c20184210d2609843ec870d0d1a3a52342c6c3115617c434296c091e70e2401d88f28b3f0b6c2cf4f259cde147c74a4eab87123c9218ec31505de0c7475582db2766167c4558431268d3aae18e84eb0d863d0c20f8eaa9e870c74275831505de05349fb8f631eca1f64126869905923d0a7b2c31505de1b0c12d971b08163a527b1c31505de097c13187d905b23d0eb5582429e5b15b49ab48f381764e844794f2583ba4eb483948bba726025404b917300764e8445d450f8a1e1bba78fcaf5166e2ce411d8ae29e3b197c5814f13adce19520c4c0350aca10dc0c44f0b8cc22cda776d7af166d23e621b88f89dcf4b946e446858d0a18f2772cdcf1a0e367c0128bc49dbf14ec76180089dbb39bc3204ecd8862196a763d74b02213b0e20e82609b2358f42ad458b886a162a6c4c6631ae92dfe5bf8d912e9e36226ecc41d08c937361c78dcd0af236e26ddc38f1bb13616b1d86f68807100c1d996c08cd7361433590b50af236ea75ac6611b8d17b67ce85ec9d672ef46e391ed1b2d17b62f5954d0bda00e2758cefb1fd209dc7f74eab8d26098a406c38305d22032754d2b7188926ce4d984ee9d4b3a9430e8621227d3a9686b861b21c13a5632b86590136044273fc06112fd39ee01a802302a139e67f6831c91a70bb437588d29ca700fc01e80028b1b36cc6e3858d1bc138d635b83b89bf70c5418b805f233d2986530831c9be71b741ab86fe9bdb15a48584d73970e05fc69a442f885e13ca539c6e714e5358e65a962b16d61bcc09c8887105232d49148cb69aa732d45b78cd519be05fcb934d43a77e11720efd3c1299e04a40ef4a558132025452a829c9a2327c4259978b01c530fe0ff978c986f03bc03f4c1986e65e7a60bc6190d3528c6b518a3090cb158c432486daa8621b22e1c1490286170a5fdd4670a065b1a5bfccd719b6337c4498cd495af1cdc8c842d385a6329a42fc41f10bd2a4e39b83428a0b4fac2824a8d8e6e1a6a543c2bb04852a0610e861294ff2bd43308aae94ef2f6c3308cbc94e31cdc7ff4a6d86d218ca0a5c02927dd040e15d810280e30db403840318062052a4fbc73721f9036e06b80da937f023c78543d1899a0f423bac06f0ee91f0602087c090b71b347c845bd8ace216a1f2c9f707c9036e06d85bc8b3b4f542ce4225844a26fa535c3d72bcd2996571812f16e929860308fec94b702c43154a5780c20faa526ceb72261036606c838a948f0bb4375835104820d2c361816923561382521c8ab09c20c7251fc1612b9247c2518cf1d1a31077e1dd81de878f1c1414c40198032201c1e34a2d8d961b346724a2987ba5492512cb3915c60df457a4a23883e098250bc2a72891279e32289e6921356144844a138ff65e32507c6451955282e32f8cd093e70db4056862a93db56a466c49e79d563b1a4f1c6451639276e207852488b31b2422c438f871e15f4aa249c9805227224eac0291a02191468249cf88523d924e4ccf90c8a33da0aec4a90a5215c41eb815d268d052e0a5836b13960c5c4e2c3df079a13fa4dcc9bf043608344dc49bf86d60c3c18e814709fd01ce039831a93730dac03984ff062d1a3e177868e936b237434c49b197be198466c45058a0a183c35b965688b31b2c3668ce68857116414c4295852a10aa264c6c1099126be07c95ae935b32f47708d0093471cfc530499d8d9a0b8c9e8499586da42c2263d279098e1caa20dc88b0836263e344843892ff04640a84979815611824b9c73720521a04aeb80e28d030e14340977a92d30874b46421f843e083c01c402980524ae416f939112a7000428f492786d65b32457c36f0c6500a645791430051231635f85e52da122be378853b0052000406ec581006a007cafb86bf0bca03723e6cd090cc62fc21a6c41923510b4e1bc8c62800f0b4c003834d0f99229693c86948943)) (q (ReplayFast.packedGroup 6 0x6fc1bc8e86813f027c00583570a7e2a6247dcabd0e86309a470cb3719fe1d0c6d9485f8ce617acb25453f813e14fc42f88bb2c76423a42fd63b0dee22443fd839311651b1632f8661180d14fe04f96ab2d0219cc2f587d929fe592c31e86c507da1bdc44288910fbe20c43fd853f0e8f0e4c45d453f935a4d9457a8a3f1a550cd62ba88e0813f002c1ab853f013e3a3419a885f232223ec3a3891d1282198461c494192823d8a48ec4a92e8224724a0d36907261fcc8c188932d2d2476254857508664d1c230853b0152188a470c43327e2188a42fcddd19fe37846a28dd30dae0d7cbdf85770afa199c1608dc68a7f3adc29f800b013e0cd4b1d86f711221fec1c9885e910309940bd889a90bf58ec37b8885230619845ff8bf717b648048c3974f0aee199c1608bf48a7f002c04f83352c7626b437b888523064d9469d8d472402461cba785770cce0b0469a433586ae5aac33985eb0fb2592c2548aa32e824dac19a409f80160d5c04f8a991d6e14fc38dca35282622ea29fc9ad26ca22ca04fc00b06ae217c29f856708661c6c03d85770cc2027a29fc00b06ae217c75b88e100160d5c48e815d26d212a41c48941110225fc29f86670c36187434c824b21c925fe7728b3e9283002c1ab891d02ba12a421d81dd071214ec207850d082e421c74c90812112010c077927f08da4bfa440c1dd0712422a42fc91d02ba3adc25483892c76217c2b384331536035cb42807b0cce4d540bd86f7230e3d0c44389d50fd2453242fd63b0712077442f86f711221fec4bf91870cce1a6416689412115217e4d68f4526ca34ec5c3881b1a691c6e42f888109a25ee229fd3690d9e1774746871b113a198404f8beb18620ba429f497f872622d248ed6810ce63e7421684a92d0a5d0407148e19ba633fc6f08d451b8e15f41af48d78cc22ac2352c6a51ac922ee32f866117dd220667f8de106be351243fc3d72119217e6e98cff1bc23514a2e8db28f971d1c6a24335866a14ea3d9c9092692197c603476bae0a5efc3fa86670fd2527c44547478cc22ff237dc2e919851bbe2bb8667058119ee3308c1c8bbf197c58544958d1e100c4a88e8c880f0f3445543ab86d20a8210eceb3166d027e5f58bfd06be311203ec691092a1082005c07d06d20dac38587050016087404f84a924ba0e9e89082df15360c6604d83078912186210ec21d0c1e1adc18c409f80fa0da41b5809f00161d1c1c483a7268a0c1c29c81dd083a177a183c09f074e4d14005874700fa1b0c33d841d080e14b4106821b060e1bbc1d5467b874e027c9a2807d06d219ec5c480370752238233dc07d06d6077404f800b0e8e0e241b485df9176101c10684e109ff177c470440786320bbc2e643a780fa0dac2998a4d00fa0da49068eb684931254b34409f80fa0dac1c4870506d21c2c3a38249013e14e45408eb713cd0926254925d08ca0b7c958928f016a00842e6409f80fa0dac1c483690e8e002c54082491d6e1c1420392b9272212c42968667092a1084b348087049a0c64898800109fe0e9c21b867b013e449a33dca351e3d027e1c4809f153a42ec759409fac76461c7b29129013d12569df9279006e0ecc7894249801601f4385867a801701f41b5800b06261d1c37d84ed001701f4189874707120da41b586c30c26092440887b30b6a14e495c939109621734b01824d2e36199c043852d082e102444086ef12fe19340058eb7092a2a64896918722521dac6bb4495a29e42fc8ae8f4f2212013c07593c709291ece03e836b0492204418986130e8e0e241b4870b0e0a17349588417083e4bbc23282431d6e44c48968a3503ba420478c905b2106188486842498a6601f41b5814d06d20c4c0a2861306121d1c36185290f661f2c29b8eb704911f2e382841f0d290926294838909ce092400091308f673aac131825f02221edc32d8e95277e26ca3a3c07d0e0a0da433996ab11ea1f64a9046fb902210742e6467b8cf613bc106821b0d0919ee3d983188c8f0e0c1bc8cb289a71a1427741238cc62af203ec12310fe01f21d6c65f166d0eae25883ad08420eacbba43ad876246bcb3340d181c20e3203ec12300fa26e4b94857509a501f603e81232d0a008c01a803729ba17c432a8e95086e03444f4821505b609ac3e5824304b5034605c971b119603421d3c6b91c690346922962880fb048c03e80d1075a15d4b9489b9074e4644346845c875b048c1d689b909a719ec18a43ad824601f4068803707664d64789821505b6096a068c09b075e26e203ec12300fa15d406891910d1a11847388095015e26e401b8035075a3c4c10a8bfb0d2218fa1dcc9b90be20ed63238ecc81a3048c03e809b086226e203ec12300fa034490f86b30d5e27a4187820d1e2506fe6a0837319f9034603e812301a226e40df89e90d721adc1dc841d2ed1034604c801d005a034485593932e5214ec2b492b3294a3c920dfc123006214ec269807d006e06fc1d68f12837f17c41dc407d80fa1944791407d8246026c4dc83a913961b0c0df830f283e01f401b83a90a761b7437d83b488071d1c46b43b58cf259a41218691144501f6361864d0246026c4dc81bf283e0c3c10e83b50dd213c401b8651075219e4121807d0d22217a03ec42101e6094c333838900fa0c7451a89c52252377a03ec3891d6e454c8a7915d1e9e) (q (ReplayFast.packedGroup 6 0xbae0b9800280a7483417580530ce6233c7d688c100150c4e274845c80fb12a4576405380fa014c3c6871b05d60d2c294825984b209144d183ab047a05141898640869701f438d82eb0696477c0ae43a78b260ed21a5c07d00a61c6c17586f10d860514124c3130c6e14ea0a2c4a9151e489438583a7218501f638d82eb0492477c029820d0f1a086c34284ff04b200a403e92b904c20d2c18981450312107caf084fc86971074269407d84920bac38d878d00a613fc12c821b041a0b7c129936d069605142c98e95080e01f21a5c5330052489426984192242199c27e93b10a3d0926175871b0f1a014c27f824904b3086c10682ed0d861bb476e834b068e17c40b480d909c10926029820d04360964378853b1b4e1cfc124939089ff014c27f871b05d600a433d44d3a44a1c2c269467b848a4ae48ef81dd20fd13fe029824509fe430c38d823d062a237227fc6c300a6086c38d82ed041a1e3427f8edd0be208f41758641062a26e2320c2ed1bf614fe1c5928089ff014c12286f1257214ea272c4d714c109669a284ff07d5014e38d82eb00a60964294826385da0c3cb4692770d86098c25488110dda1c2c272809b0c9a190473f95f284c712a4890425980a61c6cb46870505da0bac18782d100a61c6cb46870b0e0a0bb4175830f24ee1e3412c84a924ba097cb018dd884b31c1412c82630c9a12a4272c70b0e0a1184b01925c84c71bc46d3912084b3204412c80291e26195c9df8667095208a40ab8ef102521f1c1dd86f3111a1fc4443882909ca098c8c38ec907722462131c67b1e89014e38d82eb24ee0bb40298263029a0514a0083150221098e38d80530dda5a3438282ed05d60c3c93b878d102239ec12c851d0a7e1ecc13191f9250205a40a8801d1f6e147a3d9c6590f3a448228ec2ed061e147229fc70b047a0e2c874928080a71c6c175927700a605340a2853f0f66107c12f47b38fb23a54131c41f04c514fe38d82eb24ee014c0a2814d0f1a164c08882ed2d1a1c14b99853f04720e2c88d453f8e360bac93b8053028a05343c6859302225a34382973305da0c3c014803904e223e474a86670a6613f61a29247121219843d943459ee613f2029c71b2d1a0bb4175830f24ee1e344088e7b04b2295c1a2801f00a6097c11e87cb04c6195c1c5853e8f971c1489092790f8d0d16175871b24ee0bb4187968d0f1a1bc436181511b4e045438283451cf6295c38291211e5e1f1a1a2d1f906891f1e210824d0d390ed608883b50071098e348826284b31f648e1971b04b20d12198ce950132044419880388f1b1c6c398c6810cea1cdc9d388dd0d291c6e30580248c53187c9b5460b8cea1cdc34a968502d6187c30545a78e6e43ec7ef87308b270364737853f82da5cf228ec2ed068e49dc971834b04b353a412c43b98bba18a21d5c36b0aea5ca41dc43678f0a22048bd42eb85d60d4401286750d86259c33a83610d5e13e432a87370cea1ef434a971b006e1e72175c351004a4e9c17585a70c321ef209dc7370cea1b944fb813a86c31cdc33a813a84d3009404fc6752721009690680252bd2027a012ceb7013e002c1ab86c3004a0d841b3836910ca29b447f863712fe0eacbd7826916f233cc8f68cdc84d309a4bca43ab966e33fc1348bbc86cf0d84005835706ce378400583571ec50d9e04f86c3124e002c1ab836106ce33fc3308bea86cf0d9c012800b06c2027c1ab826916a219845de426985d21b4c2da83930bc60d7cbdf87570fea1fdc0bd91ff02fe15dc23d82b50fd21f8cb988ecf03d2164c421928904d219846e38db30ac625621b3c00b06ae23cc1b0c09f004a280c1b093651a025eac6824361813e280cb1d802506b65efa163c6451ced009604f95e9004a002c1ab87ca804b027c47f82c715f6351c6618b8b116a21945368d39004a3492163c09f0e7e0b1c79187c704ca2502163ca77013e23fc53f952b058e45341b083670cc22d0a1b3c09f11fe29fca95914d02fe0b1c1b0817b2e62099438d866111362fd21b0c17b1a56166c6b9435b8cce4e4204fc00b06ae027c10a836905b63c8c9d983ab04ca0d84746851d037e09cc1ad837906e60ddc1ba89c713860d9a28ec6f72c76217c3e14367911e224442987fb0b7229642df435b837e00ec757809d06b61bec661917f110e223c3d087e910a60d9c28e863f135914760bd81bf00762e2c2dc819f02fe15dc0988d3901821a3a1adc09d2432221c44787a10fd2214c48e80b301621c8c2dc819b24f6067c2bb817b06b6100c094813107064de46a983d10a390d8604f8f2304ca002c1ab83610a7e33ec4238d3e8a7f0d8404f8f2304ca1e3429f876f19f914fe04f8f2304ca0d8429f878d9a8232ec3638fc92e610d86005835706c2027c791826513661e3468388478fce45ea3c6c84707261fd43f497310f19211e1c987f50fe61fe43f4918310a65cc41b2886f25d233cc674817b108d26ce6a28cc11a9a1b4cb9887ef11465d3c38c87171a6e15dc33382c10cbe34521b0c09f1e46099416d821507560d844d9853f26ca282c68049b39282351c4d6c65f1a2d250690c88870fd22476b9884e286c30994059838903ba0d8429f941326ca412c3018d008a7f421490c43618a7e1bec661902506c114fe9009187243215dc2be8667110e0b043f497311971027e75b809e837f) (ReplayFast.packedGroup 6 0xa43744311801618a4188865f059e00a4382878720da1b9c8358371043a504c68447878052316c7be871b8dce3ae483547058cc200a45be8b8f172a2d64373873705ca19d483586f92aa61cac1b88887111e08042bb94cb0fd2214c2db8e91082118a632f82cf00524b5444887fb0dd25c1438d43118cbe0b3c821870506210bee17d85c28623198422183110c520bea0bac73f0dce19d49d381748c5300a439f821d1aae27ec31442fb92e20bec63d431197960d1449e83110cea43d4601444388862e545a282fb8dce1ce417d474582720c0c303921a8e0b0b3c01492d511221fecaf487048e373424ab48c5a8e0b5c1445d46e9a5aa22443fd970516f9190609791588ba317ac2e8407d8e6e01f2314c6e705f719d40bac68102ea1caa03ec6c126720d82033c73700163124033807d05ca208c666413b827613e2167c6410cbe18a4000864505f61ba43668705059e56843de42cf8d9a35bc5068a11059d1c2e63b8fad18f51c1668b8fad1a251ba666686d59f5a334217dc64500161bc435986d506fa1b8c171866105f60b6c2d38229238e1f843ea86032b751b8e6398c772b06217c63746d58c8a343c689885f1a16191cac146b39992333442f8ed9198d18a6320865f0cc218a436a862b0d661b3437a88910ff657b43de46d597de057c68b407793ee01da359c661199232cc4d58bdd05b62a9466886750e6e3eb434d8ccd0922530ca0146a598b6312463986cd0dea5e7c447889106fa214c3fd803118f51a2e6288c5510be3eb46268ed918b1190632086450cbe1a163428a03013e35da342c6451406002c6898c77199a57a49c882fb0cce080c291467b8016027c65746418c52197c04f862b99a2306468b422b84564952314c70f0712002c37883590cbe191c89845ed977e1eac59c45c38cc2197c5e54505844614122d9c5f11d99169e005978285a314a4168445b80164a2a099c45b0265167e09c87fe8b27064c586451d97da2d4c5ec8f91157d13963308c0e8993198c63a4483977e0874655445b812e026c2ae442b8d4a1984b26441b8cbe24f43318bd52b522d3a1d3c36d1bd90dee4b0837912990d5e6c5946086a305cc7e3434b8cce4dfa1a3d70518bd0c9e2f2865b1306222a177c4c114010b5e7048c6a84d31ad42e1969084c72a5c7d442598ae6007c0a48744849332cc624956719a1087609c93b92aaa1bca10dc675111508561b88410841b4c543c341898cbe19845ee415d97ce198c665415783a6212a0a6c4e92185051e35d81fd077904ee2f886750b4e4d7a03bc6750e6e1b943b0841b00ee1caa09ac6cd05d24e6a06cc0d505ae0b0c215829d08b61a6a060c2650edd019e35b86b3083609ac27c4053a58232da018c5b90aee0c9c1c9402582560302005c71b06a20bb4005824100620094374834700a6026404d813501b1014e00582ed0dd20d4412095d102d2291c0298fad0a39014e0a684c88063002c012871b05da0d443619277041a086c2f64025801600c41ab8df30dba1c1439a802505da0904ae89225022a5c3a018c00b0276055c0a38031004a090417695d10dd60d1c0b6949511a613643858d90806304ec01882ed00160904ae886e30d8617ac03340318062055c29d4031827600c409d81470996014c10a836913d24fdc177818880a7014c906815c828f055c09d800b028e009417686eb048257441a3970f01b24b8c019801f022a234c3858ede828f002c371813b0d8608741768241028d08760ab87910015055e134800b0dd60bb409d82410d86051e2f58888828b1a0cbc8837b04d60e1a09dc00b06a200943f2861f070d01f637185eb280a42e46df400b80165734005966d0049002e0ab802506a2120c005813b0289002e005807d06d6055c012848306a22a9cb468147028208341d3415780fa2b5c005413b801601f436a8ad7004901f61a5802500fa04ec1a88483028b002c12c826280fb04ec00586c3028a092409d904306960094b46870b0e0a0514241800b00a6055c10e812900fa108c3308ea9186220f460d414580160d2c01283510906051209dc34b004a120c09d43ab8e6e19d49d384e9182d05762c9866102b90d2e005830f8cea259a116c7371f2905763c68bfc82770574005c13b06d60eac029822d0016120c4b4834a845b04ec1b583ab0d861cdca2b815f045a18a418744e196be0e2a09dc3ab0276002cae683ab0276002c24186408697573454c42f19d96378209dc3ab0d860bc409d8483042a27a473e86b705de0d2c29493a90dca39ec5cf85cc869704ec2418369075627a435b8215069609ac17886e5083504ee17886c30275106e1c3906a87ab1224395430b89ca00e2184c65b0caa1a2c9b542f18b660f54178830b02a2016420d83090c55106e11685b287ab16cc1d58e7d04590c2e2d982f105de1ae41d5830b03120da4116430bacda16cc1d583d506160c242cf83d500a616cc185904315310f5602985b305de1acc1d58e7d09c22a641ea841a8b6759b402983ab13d216ca314c3610c521a121d5c67b06a20eaa3c6c8fb17d51a1635784f88cf70d5c320c0530b67483454c459391c2351227fc675151913f62038af887ab0f5454044e184e2470c070868b0b661cca269c6570cb217c421c440786e62b9a029c05309060eae0128a930cea0b6c465434b9486196c32b8023131d)))) (q (q (ReplayFast.packedGroup 6 0x317c44387610fd2277a0dfcc9718a22d8463186cd02fe1bd48f08784837b1cdc11984ad26a64d449c741898886062410e81bd037e0c4460c8cf50e5e2ba2188c7232f3e2dea0dfccc317161bec366975515f506f636392d5110a223c8c18853037e0c440de96ce86234b544478853110a460c44387d506220d1c9e692e915e10d1eb7d8ee286231c8c5c1974f16d506fe96a88910ff606fc1c98cbb170a34cc0bf8896843b511437a88910ff6221c3f483112e0a327c5b485bb18b106f673b87130b710626221806702361bc4221806708665a04b1d86f511221fec44388290fd201ec2b38913037a0b5c25482fb23a20eec24a8347043a062444c86b52f710d1e3788495068e31ac1b38c58868f0d1c44c8f1b0b06320216bc4330ace244c268941522c20b5c23080ab0b82147c8ec42d78d1a476427441bd8886019c03d8567122606f210ec2d706ce087216bcd2505ae48a46984483aada1bbca8641bd883610cc2b384a90379110e033807b06971cfcbd642978dea22144438a31052e358c93686070bfa2432188c9cf18d50a5e69095d91969098e9e284ad0e7e15b4219841b037b118405582970a3e1a6a03dc067061e0c441a5806700f615c418882630dea22443fd888710761f544428661037a110c1eb93472442108c241926d05c617f43a6448397ca4fd45f1444389062f1a0dec4cb22c215dc749889880f70c44221831104c61bd444887fb111e214c44387d500ce17d4330807b037a1394241900d27da2fc2272cb43169a2d2c5a0837d0e49120e9f68bc880f7159c2198eb72e2a01ea160c57705810c4636386cd0621098e13180670e7e0dbc62544438dea221c3ea8661183a2d4c5ec900d17d9098e378866106b2054c131421d96f6087466f441b8ace10cc8f986a928d219e428f84e912f10d2e330851c862319845f641898306062413684d685f702c41ed93fa84935d941a593f4823710cc29483d7023640f20decbe525d22f8a0c4d46922c2199cb6541458cce06f2033c00b003607fc32f82fb028a019c00086452b2e333435986d480cf006c0ff926d003607fc3308b6d19662f74ad48cc50d820c4466696ab04ca019cab3862a828b197c0a286450d09051632f82fb003607fc936818908363334b55814504ca092220dc01b03fe0c46172882285f7197c624897118b60bec18886450e160df4371431185f6197c35242fbabd2170a09dc05f2662053a03ec57706e229ca00dc00b2086006c03e8c75027601f4821801b00522e443208b04827701f4821801b172231d4665885b160901f6005904300360bec1888443005218a455286e909ca01f420d86cb2a621bd4443888f11221fa442987fb090617b437386810ea241ac09d83711ff1120e24180311b1d106e00d90431b6a1b9cad4906b1afe0dc43a8858502fe368a03ed04300360bec18880290c522a9420d836f00fa0d12272c029176e2ea45df86e70cea1cdc835872b06e215dc27246e98036410c37487908c532e1c6958c650d960b942ead75515e9110e188844305f6198c014801b208617544578175195636d42f6c6cb0bd91756014801b208618a40ba848288871b1c18880290dea0bec7418442833304bc0cc44438052006c8218b871a56319417286cb247204bc57a431180160c4417d84432086006c516878d0baa1bda3c8d181191d1756447889110a61fecbbf85d48dd322443fd888f10a61ba23c6ca2d1d061bda3c3cce52b0633da374ccab006232822eaccf700623402221c5d506220bec22186e9208622bc00d815f1d5e32ac14f8b388dd3410c00d87871d1e33922ead04300360c4417d8a2d0dd2175437b8887110a223c448918310a61fec3c695a913da35fc6c79609006236623c6ca2d176e2dd45d48b9d2c120b8c25d8bbf10f219d42ed80c10cad1e1e51683790dee461c39f88910cce1a5c3fd88508907120c6cc46e985f6198caf486298036410c4b1893d17aa54c46114311a086006c5c384e30016319442d8af485f7002c17d86e906224e9c4b9431185f60c44821801b0dd218a4014871b22b204bc59c471b80522a92314c0290036410c497896302c625cc31446e980ee006c8218eaf1dc24d9468043118036410c4c682fb0dd200a44b983108dd3410c00d958118a518a65df83790d8e559cad592328bab328462986cd2bf24d94abe857706e24d4c65544438036410caf4896286232a9465542fb8016410c00d8c65170e2bd4097885b197a0b3e0149158851b058c1b7401b801618a432f801b06220b3c17d84430dd20a342b285d50dce1c6c373868120d604ec1b882650fce104238dcd0d02b641ac0bf8d1306e228ec382d1e12805175638d8d68851b0c4436082cf0e0a1e1c3c686e70e6e1a049d3867528fa04ec395828d2c6217523c6c6c102c651f23c3c2cf06221d469d886e700521cdc340867520d63b5c1b884b301c61a6c07c829b04ca5b6c208471b8e5e2c2a382c65f0e0a1b2cafa885f1ac11c16172975516151ba60148b7d0e362e52272c6cb0ea1110e1b78f7300fb1b9c03e42fb8cbe0b3c0148c5b0e3631ea00dc6290622197c82182cf0cc2110c17d856b0d8200a400d86e90dea221c3ea84e48dd31b2c8df817502c63582272c1752ece2c2a00dc36f00361392314c65f0c520b3c01492d511221fecb828c5b2ac604bc5754629859e) (q (ReplayFast.packedGroup 6 0xee412587c913463df23e4c6670d921ecc37a888f10a6329c85e86988f8f091c82147b3a086283a345c00b0de21a2c01483588d171b1c005824b048e08a437a888d111e1fc4429868b20862a9463283b90cce1a5c34c873f092216fc631468b80162a9463346118042551a2dbc09121fd16762db8bd68a1f0044307436783fe3022194c21326690c663698329113e481210fc137074607be3ea882903dd084e41487d50e8907be17f86a32bd502ee3228aa481130d34aaf8089087246a48218489064e4db434c4089aabe16741a6809b0d7e0c6434c869d0c9a1cec306860f0ce6018c04481ef228a140410f853a81130d9c1a683190d32557c34e873b0c9a183433980bb0136022410983591d85084e307860d00c61a7439d870304261844287855a817702241a683190d321934307860d00c6557c244869d0e0616741b3809b0d7e140434580ba843f0d3418c86990c9a44aa05dc5b10ab502261a683190d32557c1b3864d0b3a538404d821f2d66147c0ee860f2a46022405d8106843f087c30747ab955a198c56247919ca601fa3c6c5831d890c662f283190c1d19961c18bea86330c64332468b89b2087a332c5e52e3916761a6809b0e7e1a741838694898f4db434b43678e6e4d4c33a86950b3a1a5a11fc8c10bd639bc00586732d561bc41ac8367047e1f6416d89b486cf19ccb55863d2a42105c1b38698894b131c4848db483e3229421040d5894a17b2008c6650d161dc402f81f104e21cfc06a805b03c20042345d1a9083207c49b6868b0d3119960f8827126da19923b8c1f10016089a184c4332d720c223a8c8a310dd1c962c18723944e3e6a385c05b270a26bc39b94568493221c442883b23060922079c0f124e21dc4139843b01e51bf63bf880909f611dc4e094be898f2424773445188a21c321d8c3b1098d0726a8b81c88df7507c21c46ef9f123a7c0b98fca8dd301a40378ec08dc7107400444438d62110a36ac033003e089a359d0d708ee4372352c029231109a61ee82690c1911fe376847e87cf1af439a919487970bd41e543098bca184c219830887a757dc1f383d28d17193c32896f28d0b1b3cb3d467b8d961b246d6462b8bca51a2314c22714de57c230bcbbf195604e46cc45ed8a3e1a522e5c8a3258d06261bc857d031205fc3e445bb9b3604e45e045b7983604e45a8459fa8ce5b1c1dd84232a9115b61b69654815702ac0834565ac2a1bf228ec17f193911fe17a974687a311fc1e8420b85e6082a272c42d1ce10e561ed80af27f507ce179823903e64e1c1ca44438d6a1ae4444430ba92a110a0a4c0130292050c088830a88371b9c83588ef04590b5e0b182d7083512ae0bf859f1475110e2b284428417082c4bb4495a2c251a40c196610cb90d8637383608887132c6c84429885a24aa200cbfb0d1a53721efc26d02650f2e26a91ca863b1a04274822c84b302b412c42178e6e13a49c74065815a085c04383df0292019218bc03305e608e4b8741bf895206fc02982db27e65b1c3288698837f12a40df423388620f2c73841bf80a617d40df873f278a08cc32288d12e8208b447a86670cee185c2bb883913aa310cae7867a846706fc00580530de20d649e293910cf219dc257907e837f002c37885f5062e08cc3229741045a14a406c8359063a17acb558673037e4dac3ec841704bd0c762d68389063a36ec8974233862e002c378830f0a5203649a386f906b216b42118887110a452441d88310cc208ccafe934904762f9218bc6f1062e5d04005853b00a61bc42fa830f0c8a000442f833508020c74b1d86f711221fec4429183110e1f545bf8391059a1a64333918713aa2cf4b3e8cae8803191465f894f18cd0c5e378800b06b217d4187831687ab15d4057952e86cf4db412f4347886200e2188c1f300710c063308ab8826715a4b598132852f10c41e585f1080108ce6148abf18762fb48ea8c32843b12ac91e41ed8c0a0c020dfc5cb0cad06f620a83d4831305fc9cc411ba3121bbc44c40538016014a06cc5330235014e06c8189129e014a0c4c0530c8a00040c48067061e019c32285f5037a12a40f68433043a06fc119867310be1a643e195a084671bc418e8d0519e2206c4e441bf940614cc0df421d997e32e4501885f02fe32ec7ea8cb683db1914b409347037f56a466d41bd96d62dec5bb86730bd6280ca348b73245e2dc206cc067061e019c02980010c8a062406c85f5037a191425481bf03da087433996ab0d32099416692ca843b1bc418e8caf1936206c65141ed98d6318c40b8c60837f19149c88a030cce32bc5dd8c66837b191421984a92d0232bc11d8c6683133154501868a81b32d5c5aa8b65061e217c1b98a0316d22d74ac18b6080f70994bc7405380ce062403d81ed037a03640df805300ce034c2d084590cea1cdc119821c80a7019c06981bd03da03642d084590cea1cdc10e86f5111e214c443883b0faa0a5c2b8805305c649b42fe887905b648849c78491089e16dc2bb969280a732e40298b6a843b1164172821d0dea221460c8cf92c461774500421d99762e146998d3d1a5205fc2ee84c110ce477441f85770a96108cb4941bf8312019c069807b037a07b406c85a108b206fc10e82338dea223c44888530ff600c206cc7370cea058c3b0947d01b20e1a10ecc61188e10a43668fd50dea) (ReplayFast.packedGroup 6 0x4efc3a7860521c242a479786310c7107660ec84ed21aa06e486d80170a52112457f41d98372436c00b853703b22c2436586f7110e1f5400b8537161213b486a812921be002c0148ac523522b640f68b0483b313b422490d4837306e4294816b037a5c9481e41b989da06e400b847d0a52104c29b91a921be435c0ec879d299206dc30581e186163f6427d85b121b9076620f8ead002e136c27690d521be104c86b839d0f8242a48d4852909d6139c1db8037086e06f400584f9051618a20dec0170b5a2ccc86e41b98876136c00b841f09da3ab486a804320b2104c86b802b100e1d8c830807f1e5203b419290ce836f2c7c4f18b20827b1d6c401802a81fb107c7564017802e436c93a9058802f03ec00b81d920b1005e00b9059036e06e4715916d01a303ec0f090588143435c4c283fd21b219bc7524057897e0982027c41d21a9005e00b90d5027a013c7ec905901f638ac20e8ead02e63e3c0ec80fd2a2d013e00b90d5083a3ab4050905900ae3ca409e816d005a03cc0b880fb21be00a402790d9057e3a9431e80250a72545a027c441009d028600b86b680af1454794905900ae1ed47c780450b2e409c0ca813d038200b407984f101d6435c03780a128fe4362050d0590f6a3e3c0228597204e06540e0803301f6034486981cd06ba432415c80a081a3070401682bd097e545c06886e50e7206f202bc4f1027a005c86a8f2920b21bb423f82871f1e0114149819321be000401482c5097e545c29782f321ae015c2f7947f004a43642448ea485e712442469302858b3ca400b90d5027a0a1c14981931f1e011423f84f11c4a0bcc4218057a1be000407d90d728fe436428180571d5a4d8475282bf857e122492d4293a0b203ec0ec4287802e43540058281822a1f1a09ec0171d864352052c0eb148a028a027c03d24fe1d6c94880eb014650dc0c985b503b5005e794844b00920eec2488017009e029409e809b21b2117c1cf83c30016136c016801d12e2055409b8f8e827b3ab422580eb20b203cc97f8340814b005c7568f2900ab201c423404f802e3ab48678f290f9e112c3b48819104221cc44a827721c24324328917121b1005e794844b0092013c00e801f00aa42a486f8605014a433ca5982810ed2005c51b40a5902a112c024905907da0e7486883c51d4a20042c7880921ba428427d84f102da3f62027d0df009e3ca412990a90896029440294e3073a2052052c44b009203ac3b48287014903ce237846d21c2163c86e404fa1be002c794844b077603ac82c80fb219e096c027902701e6125c40f9291265204f2079c49120b211ac234846d21ae436486e83af0f9621ec232404f8002112c07580fb009e1eec44a849721b24384233846d01ca43748698415058a212a027c44b009203ac410881f100a4a4409e80a50326065413982771f1e43240a9877109b617d41e44019a1be03ec21d80b904e6013c1299373003242a486483bf0782079c91a404fa19e096c07982930ea50066129937321524324027860503ce0062152c08f219e096c07982a9054a434c3c190c88c9303ec98780290c92124c32e90d310970d748644649a1ae43847528649221d0a3e15c828f04e10ade005815281430234138865104e6438405082b724c5211e3b190449087047c98f481b88965a2c09e4815882e435a408c41d1d591ffe27890a081f7416407d810104c11f3e95490448f070a4c77446b7881e43522f0c5111fb10fce05993fb07be10cca348ebf0cb21ad435b86a90d5e09ac60283f30bc20a820e3c1c704ca55da30fc00b1905178e1b982368b77135cb6b803887bf061c26c8c04815b0db41508299015a0f7a2cdc1ff2085053630c814c824f1e0c3e7864b24b6049a1f9c5752d8e0fcc2ac43d3897a04e4aae43279b420c9c8d4402587a6211c012859b0ad2372c2b98d9b097a35244088de3001632b41e9861f1a060dcc11b8d750cbe377403b86751b6e46942bc8a511029166e6a488111bc6002c65683d3004a187c6818373046e35d41b6947b103500966a4861f1a060dcc0058cad1782166c6eb85e3072605ec0bf87f50ff2372c3ea885325a200942dd459b8b360f4a393c2cd04ca1c9a11bc7ff02524b443e987d525461fd411b84108fff15d4059836d122e071a30fc61f06e220446f186e707a635242cd87370cea375c907872a8c3f20444838de287a731043ff8c411b1220446f18a8b07a600cc30f82710435204642188108f8b161c3e2484390864b143ea884a908735241bc884308221fa4425c7f51095211e2cd8dd6908707fc132827d1882210c6ba865f108d210e17c81a71085212eb828d48908f4bf46ee48439a920de44218cac8b37211c2cd8d4906f219d46f148478b360dc439f8d4906e60de468194271bc5166e423873f0b3615bca6d88ff132a32b46ee82db1b3659dc96887d32546104413293f32f31166e423859b1b35211e360800b195a536c423459b9782002c65681392ec21f4c3ed92a3105a28ec0bd817f1b96166c9148db6908f3524421cbc1053e2cea41ec3e32351206e32f8ddc9023002c65647ff8cc237723f8ce8d037e3aba3f2c6d70d9e341a118c58304623e6a3e5c55521f51f2635a86b7024d1f1e27695fe8f672b3c345c65f15890ec675383b08773002c3458caf04521f1c65586c9048e1ecc37a888d0fe2))) (q (ReplayFast.packedGroup 6 0x6621d800521b24164220843d1e52435402e80f5204e006407788108033009c7c7800521b2435c238806f0126005c20e8ead007e01fc0d88758800b41640138f8f000a435402680fb0032104c86b841f21be013c870803d1555013e04d851e807b3ab400b97a8803303ec00b809b21b601ac00c804f21ae12149df803d1fb2001486a8ead2f464aa486d8ead01de01a407d805721a6074413080f3098a0abc864403d82e200f492d404f802e001486a80191d5a5e8c3b18825255203bc034806b009e3ca407d80611fb205b4a4a8171003e409c04780a1039e073486e90d3090e10541c29380814311ac04d80fb250a0a8c071848921c216dc15590c911b6433c21d937280c311ac0358051002e001486a80191d5a5e8c3ac877f255203bc03480fb297e43742e28595082a409c151808f03964a12028c027014a3e3a00cc04f1e52001486a809b01f6014420b90d721be01bc1ce846b00320a2c03083f91d4a122407280a121a61dfc05190cf05521f441399423204e073415240a38136005c07d82bf0b1e3f64a5f90dc81430e74400881d050d00660278f2900a2105c86b846b000a43541ce806f21be026c0138f8f087603d4813808f021a00640e781cb21ba19247ec408381f601440138f8f21aa013400b90a1051610ec05b80f50172064c8139525021a2c741df813e80d7001486a801701061d64bd1806b1d59020e278800521aa20243bf90a121ae143407490dc80d713c40278f29000a43540138f8f002e014420b90d721be01bc1ce90a108d60a2c21d80f5204e023c08680a300323f640e7851121b9013e00290d5009e13c4035808321ae107c86d804501d6112c850846b03264a0c41084752f0d020e20b806b809e027400290d5002e3ab4073806b0a1a437407491b10ebe49ba035cead09e2001486a80271f1e005c86b87910eb220243bf8f4101961accb8985e0809f009c0028f8f00d6409c0ca8045083e3ab400b887d04e6013a035c00521aa009c7c78017292a3f64085833b21ba01ac20990d70d660052035d4951fb20cec86e81d3004e3e3c085806b011a001486a804d002e03ec86d80eb014211b486b84850c96105c151924b010502862358015a97e13ec3c488131e8100160138f8f002e00147948015081e435c20c90db008a03ac0ca9059204e107475687910eb252547ec86fd06764372002c3a9004e3e3c00b80fb0142115c02e80b703261074756803f0832436c077807f0eb61df400283eb09b604fc052c10b021a3f64a4a9026800b017407d8457016e4e2c108800501fa50ac2b480a481fb03f420c90db083a028420790d71d5a03bc0a8886b08d6437c02e80fb08ae02dc243848921ba5acc8708ea50c7a0e3c33440a581f6115c9c58211000a017405b942b2d66061c05240fd80ba03ec22b80b7271638aca6d40a586da413c24390270136009c07d8e2b0a361c3420a85c904d643241ae90d309261c8432b8e9509a636448e9838880c3009c7c7810b021a3f64813950f292a1ffc86b404580c2205486d80271f1e011423580fd014a435207ec41d00c3436c0138f8f008a005c756844d00c103a60138f8f002e13c428a81651fb1028620790d700ba115c07d8f5927160ea427880271f1e005c20e84190a523ab486d90df07d600fc077846b042201fc0a880050eb22084084880901fa02847ec85112d6500561d484f10136005c07d808d081e107420c90d71d5a1ba486d90df01de418423581510eb2208440483f707fa005475280fd09123f6428890dd24b6039415180e921a503f600b8f3f236211ac77594bf204e437493487ca809f009c7c79027032a3ab401f8069021a023c00b90d507de436c20990d7073a21f483090df0eb220243a0910f03c64384326868d04ce1ebc13890c8807b040c1304027804e14cc15b8e2b004e00f479480fb00b2013c01e8f29004e06ec7158636809f536c05c403da0b2013c07e90d50326009c0d09027007a3f642969614807b174c75685b5007a436a0d8c1cb002e1dfc42a91c905460dfc18f838721a500f60e5803d01ce005c0309061087611043ac876321b21e4c41295010a7a50a4233849a809f013c07ec1b101d6039c07e90da8363064c01385b50362107c20b90db21ae11ac40d41b18326005c75683ef21b6174c82c4061a0c2039c1d24027804e01847159059036a06cc20f948e81073ab400b808282a33ab400b8868804f009c82c40a396b64282030c1b9056d009e86d81b9002e03ec0ec90d500c210742078ead21ae028c9a78151233e43740848fd909f6009ca5f40a3a1be000486d8ead01de435c00b8193036206847949027007a41843ac875b0f264a44051935d087643641d49419044a1f1c14081091fb2072c37e8185299a43720ecc1b903b23ab420b90d7001611ac0a9819303623ca402480a5889602920ecc0fb03b6005c0c981b107de3ca20decb051612191458341b98372436c26d8e2b09da139c27590d50a52076421d81ed1d5a105c86b90df051610347528465037a096c336840a837b136c0dc90db09ce13b486a852903b210ec0f68ead082e437c86b828b081a3a949a38489214259a439b81e103790a2e1ce880b2506200c4108287a9c642a412990cf01e2236a0f6c0171c5603bc02197a30eb61d8c401882500560f0c1e490d707360e7c86c90df0136) (q (ReplayFast.packedGroup 6 0x28421684b280230044652804700223294ae68c51194e318c0088ca517a65a743338eef02a1059633986dd0e7656d450d401197a600440b540cb8196264c1dd83e3191a25440134011802205945e9836f02a205f635f87370cea086ca3d91a508a2115427f936d0c2500460b28bd30cc2328410d8011208505965e9816b02ca46a20b5c661194105965e981510776329c36383e302ca48c4b7b416588665c0482141518cc631ca0a6c4cb00264fec2de81a91809052e17b8396827f5694821407f8e760f64aac84a900fd042e7cf8053281903660978bb880cf019c29b80d900ce14dc0858a29166d042e29b8067001614a459085331662197c58483d7268e049c2118a051651036655e866122862cda033c23f00ce450c014810b0a5214dc0a58459036e04fc37b88852306182c06c413f80ce00a432281bf1261019e8a180670a522c7408586f9110a460c57a813f10de2ce209fc067027e23b420d413f80ce042c29486f9228622144478891163a2b8c57a918310a61fecb048031167103668718b3880cf042c29480d9037e019c37c88852306197c08dcaff15d62b64b048b0b14e2235a06cc10b0df2221c41d80d902361cc42ef411b8a5215c49a384a912fa108c219841b164645dc59540d982161be4294870f02364d1c06c8423027e2bbc9178b18827f22148c18887107645dc4378af08237042c37c8885230614a432f8aff10de2baa085c5330a522c6c8c088871076042c8a18b2d0d82046c2b893470952108c2198301164a2c6c8ba8b33294651f208dc53322863c74596410b8a66450c5968f1d0a6614a458d86b50be617c447383d729aa04a44558a1d014902fe00580a581060294051cac5027e410c10c87aa81072b5405f810b01462b3c07a80830299028e041814d0236028c569410b817e2b5408587b301ea14c40a6410b958a2b4c08d8acf2086198c08540bf8a6e2b4c08d9143159d020e0418529158d020e2988ad302362b3c07a8acd0d7e1b1c4618ac30dee020c2f291a9017e221c4428ad101fa0eec1e78acb10521f7c26e85010d462b041ac91c71776103c742414d958e2b343878ac9293a12ec0a6873b02a22b3c13f83bf158a3bbc333872282a32b2438a8829253e47120a6cac915a6046c567929f1e3504fe32f8ace8237046c56a80a50d15046e56183791cee191408d4127a7f6132c00980b91809046e0418ad0821708645564103866605ba07ed7190c1d03ee367946c81eb179449992b90bca4f5407a93910c1a12c40448677130612fc2b194b105be124a07ac5e520864db432d40f3898e222a075cc4506f22ff2074c00b18990396bbb85be81a305fc2dc819b1f6215ec2bf839307320dd414285ce81970c240be40c186f2046a05fc4bd049102e602c81170352053a051c0a32b9a2b0205bc6810e6e13a434d40a5814a02dc0238ad2816f06fc56786750c5608b40b5919723510296461831c81471cfc25692ef11a21af446180a315aa3af433f814c814714bc56486d913460b34468866700322b0a050c6810625020e56188c115820304b55407f8d3a094c3069669076607c2037d73d07720d3a035c3df086652f4b638335015e04441da826f0305018625e81de80bb323c25c83bb010a32146504051abca3662027c57506da02cc0e381a6809b00dc0118226804f34740268051004e2e6c027800b19022c3c0ee8153025e3e3202bc2db27ad009e0138d7d0a620132013c0270e760132013c04d09e2009c60a836d0016320417186bd161e058402b8d9506fa29e4a2b8d7a809f013c6ca8057808e0132027cd1d009a013c028d5cd19ad013e027800b1902009c60a85230c064bf46c7404f809a009c8da8c14809b01346c7802725fa3052026cd93007a06fc32f8d50807b364c68e803d0cce011433a8d94808b0de4352403d9b2634740138c15143e1c6c6ca800b190200f46c7865f0d02354416d8216807b222c132904303fe4b143e9977b25460852013c6611b1e179433189331aa100661be946c802f0dac25b40158d921f92002c0271d5a005400290d9002e104c20790db00324352013c417002b00f420f8ead004e3e3c01f8015000a436486b80172f6100f600a90d7000a43640138f8f002e436c4c288130ec600f4756803f186d00f61498193008a3ca482c803d000a436400a90d7130a202c3be90db0a5a107404190de807b416486d804d01de00f2026c00521b2005486b898510261d8c82c80271f1e005cb7a803da8ee3ab200ac03d09e2416400a802701f605b40168121023e049a01ec4f120b2005400290d9004e3e3c00b8193007a3ab401f8051292a409c06885c50ba6437486d81cf0a8203bc3ca403d89e2416400a80051c5605c4a4a8443204e51dc29c854320b2001486c80170b8a437486f854100522ca200ad0d720b203ec7ec801509f61e6c86e4015802a001486c90d7074211c401e800521b2435c7ec8015009a0e8423883ff004e3e3c085801701f652fc77597a521ba409c869809709263a9486f404d800a43641d08471295900f6a55878080335e8c0778763104a2a1200ac0271f1e3f64085800521b2435c2389059002e38ac21d801921b600f486a84451e52025420f8ead002a437424085c70946013427885ab2e4a1c2cb05404d809a3d04407881323621d8c05f9712807b3f6400c841921b5) (ReplayFast.packedGroup 6 0x43ec2d585af006a507c0a592451e063c14328832f23d109be8d686bd137e4cec2a986bb050a16ac2d7852b00161cd413785e514ce27944c58a21043e23aa142c08d0126123c24585eb1ebe3d4c478861b1eb90a061f385af090e12049ec427186aa3d1a136c9d706f22922133c36d0d7a099c39a945704ce1cd400580b304da3ffc137c27104de09fe32f89fe84df023c049826f1f6109c632f89f884df07a432f896e84db099c39a800b011e024c97e8a53131654143f68fff107e3ec4510426786da595439d8fff0166023c049826714c628445178fb11082197c3f78a832a0a14144cf426786da595439d8fff0166097412d884d25d227fc32f92fd14a5097604780930122278452780272aca4aea12dc08f01224a8c12d89dd2576298a12dd2a323c6023c04980912222152a12cc7ef0b9509260c885d70dbe155c292423d8cbe2732116cf311ec2189c7aa422b928e089e36996d4844b198407a88ea831f063c3d191d71056089409c9518844b02949f2897a831f023c04689bb031d0676a82819c843707a47d84205a4ce54120f4c8410fde54120d0c137222506760058996831f067409880a48307080ca99407b899e132c2668107034200e203bc07700f6063c0c1962b2c5a221c0df865f1a1232cc25d89510bf626f20dec00b18b9063e03d80772c5a22148c18183037e014c330865f1a1e2fbc65990e314e2345a0c1c07700f604d60df811b8cbe342a087c00b18bd01ee32f807b00ee06fc08786450306500c44287df2306221c32285dd0d92014c0c981bf0cc2046c5ee8cc91ffe21bc39b8cd082371fa41b9917b0f0a5de44de8135055a13043cc818e821f01dc0df810f0236060e60c8cc68237043c36586f5110a460c03d8077037e014c11f8ccd1ad61d0c08d410f80ee06fc2fa86f1021e08fc66687430379043e11f8d5c80f701dc0df807b0002191432f810f1a9e3574663800b1f5a31bc0c18d60821f460444388290faa06fc3008603238a4b140058c6c80f7197c0058077037e198437c8887110a223c44887df10a61fec08781e9002258dc62482250ede01ec63b41e980ee07a40df86f9110e20a46628cc7040a47120f4c6f9110e22143ef888f10a622443fd821b00a60db43f487d503d1086e0df8661180e2f74366876f044a21c4bbc410f837e1be444388910ff619844429183021e014c1b687c30fd21f540df821b0c8e5d6210dccd118f607a661f95ba821f303c6038bdd2c12300a03bc65f00ee06fc330821b1a2e343c65985291a12486444291830c8e432cba78589021e002c62d410fa43222143ef88870fd2014c0c98183082221d48ac91892c7e07a415885fd0bee043c16a421b843601dc0df866110be58ec7708cd11aee500c4438885111e22443ef88530ff608963f483732ef245ec072822b0721086e03b81bf1ade217c0df8cc906fa0b1c6b54077837e01da07bc5751ce2119405780f6842b3f9c4824211a5a202920f8d2d10021052e005814a83db197c6e34107806e17cc08340e38132038a083c26d01c503de04d834681c7195c908865a81572314294934503da02aca0a81f0816b3e7c7bf40ab8dda05a417a802d0156038c05a8385047a0d3a05ac01f015603dc05a88c50a524d14296841903da0f2c37684d502d2276c2d794e1297903de0b4802d03da0f2c37684d513b602ac4628529268a106420e82f5031a153c2aa846101c612cc11e834f04ba124c14a40ab8a5a07744628529268a106420e802d01ee12cc05540f78a5a077420c841d01ee041c016861881ef14a4462934508321bb40b4841d03da13544ed82f5003e115c07b821508b61a6492e90c30e3a0c6c8f2834f250218b4108802907723bfc8ac42158a5a077420c8529083a23140f680330d8629bc10880291c390846278840f0a5a14c40ee8f9f1f0a3e247c38e751eee0e84020877a83e306341e541ed89da0ada0f1c5e72d6107866ff870c83bf24d46e841d9978604e46ce41d180c6116a0e7c73b2b39073639d91948397002c1ac41c7a5fa5c020dcd0290d02038a0dbc0290df104fe8eb813e836b1b2c379888f10a649ea0d9c82d2d0506c609886a0834f1b2cac540dda7aa03720d0c36d04b1065606f87b08207047c081418f839654020c1c645031d05f6369876a82d70db4688415f904e1a8c41a40f380524b52065c0f3208502860bf88c925750186414883b00c100460508ca30022261c065815f02d632940c1802902f9060e2f5867328d25aac1359509016e168416e85a882fb028465180cb02d632946318aa5194d05ae3398eee82bf032c0508ca30ce6004407f8ca1037e218c65240cb98e6032c008407f8a6201fc42440a18142057c01495cd1949057e008815f194e318c0b58c510dae5efa0b5d15f18c6314465386d7014218741be8756814305ac0508ca5194e1b3c63182d32eb105ae0508537014a14c46468011194e318c01384bb02d60db4b2a8d8b106a5734628416b814a07740b540a1808e02820b5c02702a611e47c640a18022028463980cb8cbe4bf465040a1994a1b2437a888710b200444c380cb2e9a0db42ba80b319420b6c15085dd037e07fc05040cb98c632943648011130e1bd444887fb02d632842f286750436032c0be94a30caa0a448cb861282d7014c0a8c6e70d0241ac916821681431a0430483bb042e))))) (q (q (q (ReplayFast.packedGroup 6 0x54144b541a5811e02348f580c5011e024c7d8854d034a058c29a8a14834b031439e86bd0e1a3cb42b589f881c303840628105001a249404780931f62153448d852b1241052e082800d011e024c0a5893f124a4454070c8410fde03820a5c1051fce096c3cf4105801a0414092814b127e002c48295050fd2037c49480c50e6a1b6c1d1414b820a03140a581a5035614d453a41ab8016037c008820501be002c008812f11c906960a5808f011a069400580df0022564c01341a5820a023c0468a2f034a1fb43d289bb02cd0696082950502cd052e08280c5011e02447f3879f254654141b283710295067600589748297052c0b3c00b133d052e7f387a710ae04acabf4125801a023c488800b024904160068167122204140a580c50d7a023c046873b267247cc4e889cd0cbe279482182232b2625aa0ccc65f13c9059e047809102ce03840c8c7e90fea5c120a5c00d06d2058c0a5819101c224843f787508323023c04881679fce1e7c95192ba829700340478911024b25aca8287ed0f4a06644664105818a0034047808d020a24444f0873d0ac60d0c4b595050fda1e944dd853513a10416047809106f24aec092810500160042082c7ed0f4a21940824125801a049449480f504c624b432f8914824b0a7c472853901890416006821481c30034047809125762442062c00d12723f9c3cf92a30339003600689ef0016265c070895b011e0244a8295330fd207fc3fa871f1412197c06240e1801a023c048800b132e54cc0ff8203018b410c53d400d8a720032057c1372b4d022e09b8026801b022c0068355011e024c0468f47020a40ea045c08b001a02bc1c486bd011e024c04680c5138e0dcc81f8f4b035a06bc97a40c5811600340578389011e024c0468379207e04147a540af811e024c4fa89e1134a0e0c95e87ed0fde20fc4519115240a438c4ee85772d6e275a006c08f015e15dc06295cd001a269495e92df2195003600595cd018a02bc2bb808f012200341138964801b00340578577018a5734070808f01225b54a9986cf0da607fc10188f1293626da070c08f012208aa062c08b015e5384ae689f50d7a023c0468389138e0dcc783873b140e406a057c09101c20314057808d020a3cea062c0e1018a5aac47840c58a62185407080af0116023404893bf029603140b38a49020a04945a34167811e02442c186cf2a36275a0a5c0e1015e022c30a93bf029604160d78104829702340488b470c4e3c9c0a592dd1e69052e046809104da049627d94951de504160d6930a81c30384328873b0d2e11f408284c481c31944adb40af815e1944057800d0fb2023c04695b712465c6c010816511e203247808f110c3a3c3a064c45325e502be39d901f0d7a023c04880ae818b023c04889e114ea546c367816511e102be5039018811708d436d906b018a003406480e10e52024404790370116195c04780910bd623c49df90310c3640d2045c0e1203e58e439a86bd0116169432b84d30be615d438680af076a06ec28887c881c358e436d86bd011e02343ec86530ca247a4a5c84c3209e154405485ab1e023c4428c86432a163c22064c0c50db6003435e80c90ca2570c8f485532971032606280e12c721cd436d86bd011a0244064855526761bec2ba870d034a3c52064c08d012255fca8f838706aa3cca062c735001a1af406280c9024a00340478093012240cc161892b0126023c0489033001a04948e181fb03f21f64816868311e21cd436d86bd011e024c1d890410c42411a092c6db20d5038639a86bd019306b40d7870c818b1b6c35e8093011a024479c89bf018a55fc8f485530c9e462a062c08d0126024479c82711511003635e8093011a0244133856d029608b479c89bf001a55fcae1924526760494b0f400d81c2099c116808d0126024479c800d1e965bac261400d812608b4046826703563d7c2b689bf03223be40a58f5b001a032406280c704de1c4c27889f506e608340b341ab8a62099c0468093045a26fc8f28f4b0ada064477c814b1eb609b427d8f53137e0234049836d2616105c0d58b3305d639ca070c56d04ce08b40a5836d2a96594c046809301223ce407089bf248a049499d81911df23d6c35e838b1e960924246864f1ea61aec27d86df04d90926049808d1eb63d7c8d287131506197c508422d829615b413386bd011a0a040709639091212141c582910526064499d8557085a194c35d82490dc21b7414288f10f6e0a1c1164281829615b413386bd0502407c14882950db60f9c99d86fa852b0db4046809123ca3cd4b298091011a407c0c88ef31e76175c1248b4709f609b2148c26702960db4ae1829125c60a72148c08d04ce024479e814b2b863cec80f856d06da3cd4137965304910a060a5856d04ce023432895c305021b7c37086dd071223c49df87b7052608b40c882908527052cae1856d04ce023c049808d1e1a3c44783826f0e2614ac4fa8a63145e0dcc7d889c710821fbc782950506a6267a140c65105020db4b294291850e0a12140c56d0d7a10e437d8035248a0a02145c4912b6d0a1e136808d04de3d5c27d8efc850b02347a68f491dea13ec51c8a490afa28ca140c14b2b8615b4133808f011a3c34788853104de3c1c8928f0484df1c4c1368a750af2298a0a5c56d235a099c35e808f011a0244140826f090e) (q (ReplayFast.packedGroup 6 0x104c88f8023005a047c090811d208200dc02dc33d0a2e05c201bce590d76193c88682771ea603e4067835d22a1008e209911f004605b4209911f1cb209cc2858517006e443413b82751ea6430404a805b062100de28b850b082639648c24023806e104c13980f30a16145c06980231cb209cc13b82751ea643043bc81e308b503ce01b92af22a25254820835d01a75b94886403f88f611dc01a803f24ea426a04dc47708f6026c01f900e813700d42bb817f006a11dc01f81670d223faa01fc413006b11cc23b846d08f6030c01a8ff72022405c804803f1ede026c0808043081e401204dc3af013638149df85130a1214a432681191d4e18e41828fd72cc63bec13d8104807f11b423d901708ee402423990111c0a030c01f80d301e6040630a863502163f82079d3bf0c9a3a9a069c46d08f6405c23b900908e6404423380d31f96026c32886790a3e27f40808eb081a73eec3288fe901a6040c9df40d381e6034a081c6511fd214c40e580f3865e0d7480040d38d0e1a0c1ae838d200100d623b846d006a048c01a847308da030c28a840f01a6450489a83af277e010c94d861501e60012069c46708da11cc069403588e611dc236847b08ce399c8a39165006a145408181830c5e41a40b841838d621ad4b2f83390c7505fe2098f3682cf059c3288fe482cf09cc13b82751dee04fc7e9414b882644da09fc05b0191049629881ca824744e47b68e5b0246142c28b864d0d760ccc08f81c08247396c32681712c4a05b2085c0810eb2496494381058ca23fa2079c0810eb2496494386512209034e33980358a2a4efc8de8e63006a12743b24087810e1b8a065cf9f0052042a063d1490c4244ea062cde101be374a048caf901222c241d685e501222c243319523157902466d08090817b19d439b80ca81232cdc05e8b3f0cea02440f586928123031c00580a505ca02445948aa902fe031416692cc818f0dc4bbd8406818b02445948aa902fe002c05288f7016e13f42c240bd81222ca400580a5017a47f455440bd86f22cdc00580a5046e1a4a048c067001602940488b3f162a02f427b89f7164102f605e8b3700163e7c062974d01220c3459f40c59612048c0488b3f017a2cdc39b83a6817b5ebc0488b3f017a198455e8a7101a502f60488b3f01be264c29d40b585ca28049ed87d30c0e4b12049c129009d02463878091157a024c785856911ee57dc2c0801f006a061c26c85bb180a179427080888127024455e80931e16002c0528883114623dc07a83e9166257dcb9f886f1d165ef42fc8039164204a40bd83cb15cd024e00580b5014902461bc800b014a024404980b59f3e3a2a049c00b014a08dc584865f25fa2cda048c88311460244598886f0a522c82048c26301ea3bb2047c15303ba02d2046c0610b3e213c863400f8d8e1624afc400d801a024c44381b701e60234048808f25960b3400787bd02cd003e048808d011e45ec3f591d7001a4b2c04988870d9a1f84bbc80bd001e031c06294032b7a1d72062c091011a023c8bd87eb027e4b2c16687bd1505023e00589650122023ca9981ff208603144db865f135103ce006809322d5031600681bf136d024e00580930fd20234047809125761e141b2899f12ca0dc448340938fd25412046c00d011a03d44f28093037e08f2049c00b001a024c4fa80f3110e1fa40d54093801625ac04680f513ca023c04881750306252a046c00d011a166c4f280770016166c4f28093001902861f984330d1a4f62049c8c111e21c140d5408d8126221c005896b001a565c04640938fd2002c0d5408d8df200a44d2400d824a024c006808d0016250a046c00d012622fc006809301420314047808d025e065c3d191d7279a57344a3400d80160284062800d014a3f9cae687a3118e475c33095bb0b3623aa006c10500160314006814b0022085439d87a70f4a215c3fc95b282970284047808d025e065c3d187a523ae1fe4181828307310416112810501420314047808d025e19840cb87a323ae4f34ae680f5136d041600580a1018a14bc0c7853512e9038690a92e081430034050890b2b9a0312050c00d0016241404988fd011e024405082832a650286006809311fa002c48282e3011a024414481ff0406410c4964093818a003404981050016052c050852b01c224944948905124207a48bb40e1818a0284295800b020a0384ac88fe681c3023c049808d130203844bd40a180160414006808f012602340508981120a06640ce40a18296031405087350db604140cd81a114321cbc46a41a1ab1e293c4ee821f11bd066e082800d011e024c492821b1235052e0628535018a023c049814b0f3e478c951819b1f62152c260852f1429066e00581052a0a26020a5c00b020a0034047808d029624944c089bb1431052e006808f011a066c00589051236068445c40a1820a00340478093011a0284531893f029628bc0ccc4bd0f51052e06280a1001a24fc0828a63011e024c046852b1492038626087a88143052c08280c5011e024c0508a4f0332009c070879f23c615342958a3881c33f9c070419989b60972050d2fd01c2041405089dd14a606641b4898106f20a7c46f4199820a0314796827e8143031439e80e10d7a024c04881a5035a066432f8a3d02c61c342b58a21097a02820d6c08f0126130404687a88357) (ReplayFast.packedGroup 6 0x37d42048e150c0a521470b87cb0962176206bc7070e1237f40e18173292a380206ace1d0d7a02440148f50819b384c010c6a90e024464a8b9721095e035c06a40058cd601dc252400190be0004010825304ae38840028e4b082e107c722885d1c91000601086bd019a0004012809102aa07fc12f8f51020a38cc6f780411bde0b64355861908ce036c734819d1cbe4a5431383371cd6395434882b303aa042c732410580421af40668001004a02440aa82d9020a379c020819b0c32067643b848d2295066e2788e2d14961a4471880ef0eee0c1c717410580421af40668001004a02440aa81ff04be3d44310861d03360cdc30c80db033a010428a8e611ca2397434882b303aa041472d419d9bd612346f8419b8d7a0334012861d0c42008416f8001012205540ff825f1ea21a9c356834f0336398424994d28337033400082d90e02066c43b86948337008435686a70d7a03340008025012205540ff825f1ea20d3c16f81b923c9055616d81550336094470f86210c3a388c714848d0c31066e38386bf0e121c0436086c304be37a400286d50c424d6c7228a9103c1033601086bd05b20b6c35480cd02aa066c01486910396195c9b5825e83370b7c8a5895302ab389c1288e4a819b00840ff825f1ea200a4719831f05b613c406686911cd60ad4a5487b91026104c9bd8e5e819b07946f7860b0d7e452c732866701de3dd43ac876324b2209411794eb019a462424b843b068900ee3548e6e80030b6c35f86bd0d8600044d394d71c4d0086125824d05761c1c38487010d821b0c6f4819b04860084019815503c2070470181730c160e2401d8e428337092c12686bd1bd2091471080411c960b7c15d84f1005200940cd85151c8a186c7268691084a392472380ef0eed066e725800103721ab429f40178442005a046c57d011906662be84bd22cd02ee0db88852306221c3ea8029258a5184ab38045017608043e24197897a15f40fb4085810a0b5a0cad5f90021063e3448428831715bc8c94183859a07fc05640d981b20042051cc531932323c8ea80a282ff143c193407f80fe011cae6838880ff05fc03f82512085031e063800480ff01fc044873b0dfe1abc0e3860e82ff1cec1a6869c82df0e24044970082cf199c75d414b8e6e1a5c39683fb0e5505160db96a8824b1b3c0a2955a82474b1400841218052491c008857d008a3182068c1b711221fec4478853110e20ec41487d50f4200d4b6492c5002231ac5b4899b01a2533a027c04f1b624bf4090404f82462c7c0928025036e221c3ea8d2d0016324409092c525a207fc094812f1756013c4a2413f855203e2092d5cd024725140918db9024a01dc0128d2d00163244673812107ce2eac1b9829f163d04960918db9024204940298195004904960918db9024204fc0928d5c827f0f9c0df80248247339c696800b19220484091813f1aba178c5d59607163d04fe0928dac8247339c4a281232b3e34b2091cd2d06fa120cba78da48243309409f8123163e30940058c911a5a57340908ce6827f19846d84123804a002c0918c90824b197c07a8db082430b8c09282fd05fe56f4b3e81ff025236c46c09273024104963ea87f52efd048e0918ce7036e221c3ea8f672085048e2cd95968243198c6ae4057824a347c0918057001631741018bf105b604844e9813f1a4601dc340865f042e342209fc04700ad049605e805780ae2fc4aea85e50c1a0f643318d0880af015c0ff81230432347a02bc121004e349402b85831a3215f468d8577024a348c4e982d7003602b42b4858b0965015e09282db1a46015c6908d250d9e04840138839239a199c2488698824b015c6908d250d9e0484013813f024a073c7688862824b002cae68cb5024a07fc62e8bf10406410c68f413f9a4a048401385830a623462092c121004e34942988d190e76317451587148247048409180771a46197c684866117e21cecbd64123824657346914123836e221c3ea92c503790486af480f52ba9015e09080f51a3e574c090873f00ad04860b296810ce6348c0908d1f27f25c7c34c844f01fe1f32090c8c100ed047e0058c88823b062c6ea411994d22552006c00d0ee9042e0069388820b0034a454103801a3ff2080c00d250903e6006927081e712ec2c1916681a7096420840c9808e00d204dc60b0069025632f8d0c80b7002c638404f809e485438f40358016327c0118dcf0a6e14c46c68da9276e2caa011c03500b637240118c330cc636846b4405b804619846194023804600a497e8dc9006f57a403b402380464bf46e44023812a1bc469c80231b1a07fc02d82db006d016e02d8066806f18fc01b4095a1661be202dcbb5025e216c1678cf4807f04dc0f740239b9e008c01bc65f1ad1008e26d86f1006e002c0114037801a00dc3308c331b8602cc0df80290df2431434f888f10a610ec52f85bf0b72504cab880f108da075474040378e7e1984bd68c32806b002c64f40239b1a2ed464f81392aae373a00fc035013600fc348847308ee09cc01184130ca2007c71c8e41012a09d409f8e22803f11dc2398023082600dc06483330ca2193402d801f2dba05b2064c47708e6008c20980370ca2193402d801f024a05ba00fc273003e047c09080c90d7602566fc8e3904ee390201bc651222e09cc88089eb04ea04fc85b40238296))) (q (ReplayFast.packedGroup 6 0x3262011c001003e008c023873b232a00d402d4047806a19840058bd0806b011c33080b7012a16d404d801f006a0b8c1be80d5104e14ac0344035806a036a04ac0cd0192007c29a8095003d03360648035003e03c403f80cd01de361a078c0350136035467640ef803e02dc09b80c90a5e4ed403440db819a007a064c661008f011c298801e808f00d4078809b008e07fc03885e919c101c6171837d2e19011e01180c901e2036c2b9807106da011c04d80fb19c2368cad3812901dd03ee07885e9013503c6064809b003e00d4676853701a903be32f8d590166072431f40db813602dc06a8cd524263382038c0c9013602dc6158071183e484c6098537003d01c604d801f0a56573403840c9803e032406d852f183d036e04d80c9006a2f8c1be82e3003e02dc8f885350fc2101460940c98002007c39e818b004502de00f80c901de2adc05b8663160102de0778ab7003e036c79680b70406229c16684ad218502de05b801e81b7036c01a8b2715be1794b0680d481df008c00f80ef0ae63b4a077c01f00465af404d80d5006a2b7a06dc001003e008c330865f156e073458040d581aa0df400f83930fe6460cab68667051601d206ac37d004e2c943eb967c812b01fc6de407197c6304c0578ab6808f01fc00f4035ab9a007e04d8023006a01c400f8273008e025469a957d19dd007e06d809501de007c97e80d481df025497e8d3481b7025401180471859007e1bc80350d8e008c00f96b52ace48cc06bc1ff0e4d007e0388095003e4bf4677401f80e2035c06d803506f20b9400f40db812a30bc97e8dc481af0b94b55826503225b1204ac00100e200d40df85f5004601dca6d842a80e300d40148071012a2a945fa4095806a06dc0388023008e19847418d3480e34bf4038800b01ad01c60118035036e221c3ea92c525a207fc0948071006a1c6c04a8d3481af00d40148aa518c103560058c98819709f4b984035806a359c0f692fd006a19f2023c5e502fd00d601a8da11b8d00d601a8d3706f2008c3308c31046e011a03ec49f09c9011e0058c9c806b00d401181eb006a30c405e8eb48047008c03e8091008e02de03f8b26808f198403e80472bd22ada011c0b700a606dc3308891008e01f45788ab7110605d401140b7808e03d4593807d808e14cc03e80cb008e02dc03e8047001603d464c407d80fa032c04d871b00a501f6065800b008e31845c1807d01ae34d40db8887042614cc02b40cd80fe33ba065c0cb0a72011a065c09b00162ecc69b8c9d025e3a2a05bc0f52bca361a03ec0f5008f002c03e80d5019600440238035016e313ca2e85311915032e03e95cd00fa011c06a807d006a032c5d78b7115420b8c1be95a7104e03342958ba4819700d4077807d01e233b456f80cb19c214ac66a82130fea036a065c12f019503c601a80d500fa002cb0395a706be2ccc295859281df035403e807f17622c9cb038cee81b700d4b8280d595e2035405b8cb900fa2e0c0058c610ee614ac69340d5816e32e403e8047006a2e0c0058c6100ae04e40ee815307120e0c7c040b7ab9a01f6005807d18c22e0c69b80b701ae00a43208af0816f002c63080bd006a410c0ff887480fb01f46e08baf0016004405b914301361c6c06b40b7ab52009a03ec00b016e327403e800b017a00d4552817d0052313a05bc2e5016e07fc96287db0faa214c3fa80d52e0a5c3401a837106e633cc0958a7281ab4b143ee8891036e035c05e8875006902de05b92c50fba224406a81b72086035a06ac0b7258a1f543fa82e52e0a5c3401a837106e6035483540b781b62ecc0788dc7040630c407782db14ba00d432f8d670cea13fc05b849119e60dcc03a40f1976603bc05e803481df0de414f809081b7006c424807d81ae06dc44887fb111e214c74185b9072601f401a40d78082014c67740d58dce33ca067c03f109d033609781371731032e93d9157109d01a603f8da28083010418f8053001631941718b870d9a1752020c03b061e00ec00d8675274e052c3de86af2e3900ee005803b110e45fa01dd57d063e014c6558bbf0faa47d49e680670c2d00ce0058caa80331b3448f835b00310086254823a803f008407d83910c3a007a010c6c70de20b343ab82290c3a169c0ff955a803f1fdc3f1963e801b03c42df4001801a00043809038801b008400680010e0e1c04bdb92b92d86120400f86968043000438387010d561a7434b84b500425d2428f402180024ae43808697001a4acc3b08040803f1ca416585c0801b032c01d8033001a49d470d400d80021c0434b8419082612c425a86bd0d82369c27894d302b203340068e3f1c8238f4021839d08ee0fdc40987630102008470881db0b32068c71b835d1c0d003600f8477001a393c7a0922b1c75003623b80ed03aa0aa4006401f81da01a472b8e511c76075415492a90eda007c08040cd866e4e4c06740cb9c2649d4019404180661af43608da6807700040198701096a1a5c4a98dee80670004bdb4021800203b40738df6800300ec35f86bd0d821b0c0108e1d0002054c0658dfc8003008406682571bca008406680d51c3a094412580010e0e1c2435e86c10d86382c70680d70a76036cb3281c50066010407784b11c31010602086bd03960c7c8b7828f1c1d036e00086bd0d8214ec36195750e0e1c0408b81a90f8e) (q (ReplayFast.packedGroup 6 0x12c6a2836d01021cdc6f0805b002d012e0258de10e6e02041b680d8809736cc3688d4506f2012c077c4990e31012e0058ca905ca35141bc8569032614f42bb859101de1f543f482ff05fa5b141b1810d0096079c0bd81850aba1e5c3d6820704e610cc54c40c5966e2ef4062872f003d03162da8b37177a04bc06292d10faa03be3fa97051a89039e1e3826b02d5005e0738d710a52365c0708dd32e0a1fd43fc883b10a6005c00f9123097a151421f91a2802f14a437684d1166e365c6e98a7d0b7200fc2bb8ca92d660bb400b809a81cf14a46e98b372e0a03bc3fa87f3003e1fa48c180e681c333fc00583791ba6064c65480e10afa5d3ca379679113a228c0ff82830fd230f41708a1281c332a41bc801f06be15a426885770ab605ec07b80e1254a060c54c40f7995203c60bd8d4501c208dc9528283187903be6cb81b1011a2ef2073c4d1180a45840bd85771201038607090e681b7378406cc30d153103560058ca8819b197c64740c9819a032439d80d51a561984bd68bf28193032406ac07f019b34bc0638aee81274b1496881ff0125032608d8d2a818f033406380c91a55031e06680c713b209a2066c0cd0016317c0db88870faa238c02b40cd826a34ac00580cd18bd032637880c8819b58ac82181ff2286570402b40c98cc22fcc69780c714d6046a063cb81018e182c6989219110e1f5402b81311052137c35182ff021d031e5c080030036031c02991431a55031e0ff81b7110e1f54005961118bd0006000818a818700040e840b98002464a05bc00103e50276000836081370004089408780023b72040c00128ad01f6000863680f30004205405f80024652024c0010a01010e000870c8057000435d40038a6e000a002c6d90659000e41e800b000614cc0158077000a14a402f804114ca314a015c00b0122000c2948533000a010c00f9347084600ac39b968705a100ae0248a050055017e03b8041145a456c62940058a660f9400240599a7636ac76d8cf6800b0c3c0024055800251f2002c0030a52010c2d68004809333ec6d7880d1bb50016002838903961fc48974047995233fc6d987731779010e1eb814c8057324c3978bac80134efc81e848b0b61000e25485330002002c294857107ae5d2c023946708ba010c43f8431005623048a18003036e221c3ea88850092004433d81f10246077c910812903fe280427780090bb617743588239186a34ec0a3812d0ca2259c08e404980060f5c02385290ae25d2c22e842d043a010c218887f005623048de91d1003e108c01481a7009e1b2400581b70052108c0d39143111e214c3c788870faa22142dc92e90aee012409484ef001212e435886b5047201543988c9480ab4b1450081ff0bfa07f46da865111b21cca024c00b042205e403c8420808f010c1eb85712e9621fc22e88c123a2007c211809d000606dc44387d50f4200a400585290a66011c1058009025207c40d3804f0d92067c8ad8b5c808f0f5c2b8852908ba10c4216887f118246f4b0940438a520f5c2b8845d086210b446091bd121d00ae35c84f300b25352001c533001614a42b883d72e96000c093807d0a6e12a473883d5046622c44608025237a1cc421085ad0cd600ac35a8ec702865352015c02b29aa050c07b823921f219440fe8255018d00ae35883bd04720c5c87c82550ca207f2001c00b07ae14cc093853700aa009400180490a520c7c0ee8043005619ac3738046808714a439885ac8057002c0158417049e4264853862120c900ae1eb90930ae214a426d843b1d42010c02f80b900b2408c8dd80b721323f341ce802b1002201c3bf87fd0ec6509493f83f5214a109c229909e80bf424c021843b08c63c849df9045027a426202ac0010016000c30883d10a5215c41eb974b0a6e0c7c30a85eb0dd6060412088e9173e14cc2d6866b00be01640ee8ea120ca414c79080e70a41000e00f800b0a5215c41eb8537012214cc27781dd0972000c20980b7030211742d6866b08463e2c33880d8800714dc02480550ae20f5c27784cf0a5214cc0ee809100063a6c7c2816d06a101562b883d709de1ae4ba5841f04aa093c043887f088e4ac2001c5370ae20f5c27784cf001614a429981dd003e024426d800301b2015404d8a04800702447c1816d073a10ec73a80430056200440387fd0ec64114040927f0006030c377842708a63e1a02acc93025e2eb2024c5290ae20f5cba585370122012429984ef03ba1ac42678317010e05b48b940498002007c29b800b0a5215c41eb974b07a2024426d843b025214cc27381dd20ea012404e8059029e17440848115016e41dc02a8079083e11740bc84230f161e843ea883b033e58040f840b787ae15c429484131a85015674b80431f860c7c0158801100e1dfc3b188ad24fe41f43a4907a80930f5c83a84db087621fc78b841f0826012474b907700aa00aa04dc423268d0256644957b174501a62b3801e80b70004a6d40478cea531a011c04700462b8cabe8af48047182c01188910ff6016c02b93ed19b1016e3058023007e221a023c60b1a022ce44ce8d9880474864744401f803e14c40114035897606cca234023803e14e4005802315e2026c0118035008e160c69940478046349a01ac0231a4e008c00f8d3318c200d429b8056806b4874a234023804600d400f800b00fe) (ReplayFast.packedGroup 6 0x441c00f92190cc6221c63a882927ca4b5c02e84de801f0034022800b18ca09cc005800d008a262400c80330d8e182c01d8c53005206dc447889110a61fecaf48011032a03940078587073204fca094045a5fa00646d0801b041e00cc3639219110a460c02340338c16003401985e50016322430683bb12a2325406e800d0066179482195231b4205ba00cc08f0ade1cfc05c860b001a023c07a803300162f5463280450032314a022c73f01ea002c0068045095a1322047c00b0c160034047803325fa2f643318da118f5023e0058011001a3b84632896d1db24bf42c08c5f118a00da044d6fd009101ee770805680ef02cc02f836d014101be25980e680ab22143ef88870fd200346a38e9d1a01014e00687871a01011eb80808906e2470c19f8716807b264400f40378bca02f449980c48063132c26686b501c601ea006c65f008e00c401b803d001a014c1b6852900aa345c6858633036a343a029c053007a00dc0068047006206dc4478853003607fc29480291a2e342cb5a8c5b06d218cc93d8d0e808f00c401b803d001a002c62d8a71011d00c60378055007a00dc006852900620b9404780771ac2016c11f8d6f028a35dc442888f0bba208c429804703fe007c16d812b0159023e01e8053003622f40db4077801a29c401b403180de00c40058037007a003463d817514e2014a018c06f007a01dc0db888f1122214c3fd800b18f600c40084085830e589a037caa500ab00dc014853300ed00de0068037001606dc443805503fe1f5401e865f00de4b1462d406f807a01540ff81b7110e197c30587d50e364b1463d4055801a00f430595e900aa015c32f871b1aad015601e860b001606dc4478853110e1f5432f8085003e01bc02a92c4810b00f4006801b06da0b6c150829913e2029c378826b0c4614ea037cc7b25d2004202ac88710525a5201ec00d007a01540df81b7110e012e3f487d5012500f6001806f0c16015417c81bf0de202144368957007a0de4025403daa5200f2042c055059e06fa037d5e9001901160db88910ff64b84af7804480c3159c489808480ab002c0df800d0416015416d88c100c2027c0478263010a0bec2198567085e135c6028559092a0c8491186af00dd023e02a818d001a06fc16d800b00aa018404f808f02c6296c03e80110a52082c04b8265012a0484025866706e25374376803909e60f2c0b48c7f069102560db8887003e20a43f480d12d2a025204fc681042d025e2d981bf00160154030800d05b6023c2948163053a01f414c80b1002207fc31284f301a20f2c0b4804b18fe5c2a047c00b00aa007c0df800d05b606dc443883b011e1cfc00880970242199c45b409796d24b0464a408faf5a0032030c1b7110a460c00685f5012e026452a93a7278a26844b6889b051a0d5a02ac00d06da15d40df820b001606dc44887fb110e17d452a805514d6023c1ef801f00c2015cb828c88811f0b6c31f89f300be1004312404b836e22148c180290d4a473caa08667009501ae2ac801e808f1b2c177400d80160034023800301a9011e0068053017619840db88870c16011c3ea806b16a65d845ec406b801a014c05d8661036e011c44887fb00d65c145e4406b801a014c0db88870cc2084c7418b42801b182c00688bb013e02a40db400d8cc201ac00693a712c100360358661013e00345ff8681031e0eaa006c5f5013e023c330806b018206dc44887fb02a20364006801f08665a04621800b0bba1b241ef8661036e22145ec8a01097202dc1ca83b4801b257c0db88910ff6223c429802928260e642dc837706ea00342bd80f881b31ac435786ed092a30a41c0801e818306dc44887fb17ee04640a8811c80d7023c330809f036e22443fd80db107620a4254800300d62fdc02292e10cce56fa035c1b7111e214c014857512fa01ac00f922f032e015a035c06b23a2030406483bb12a2015a054c5f51d060d12047c09f011e037c187809c811f12c406c852d01c239b4047969901524682047d3c5011d03869e284b10e7e075c2f640d98ade12c404f81b711221fec33088bb01b252c42bb888523064e4433394711ee503660eb839907260b341bd851f2d4d027e03b8a03037e027c3308e9301b222443fd874681b7221c0db80771406027c06cc1b71b0902ee05d800b06de01f400580d580a6006c0ff81b7110e1f5496285c28177014c06a800b017503563308bf700a606dc44887fb0d8a15c4005836f2e0a015461d40c582de410a05dc661036e221c41487d50de2004401e87451699023e28f93908103000c0ae404b8582007a023c0570c162f3405d8c1c802f351406a80470102378417880171b66163436880ee802f011c040801f1bc2005c8fe8bbc802f011c040804b1ba60b94178801f1bc2038400b8c3d11820094449889d0faa1fa4962827d2d89012e0238081003e024429385491b2d011e02386e70122002c654804b177a04bc6a2808f1ba64b443ea87370745023e0058ca900960312023c0910016012c02381cb0016012c06c837107e214a404740d9801632a40258bbd012233fc9e687d50fea0e4c6a2404b801632a4172804b003e02449dd8d9701b2000c54c40d98122002c65482e50096007c9dd8a711b2d0206178804b177a035414f8b368097012c268800b1952020454c899301b6301417880f08103)))) (q (q (ReplayFast.packedGroup 6 0x39a000c0090c16000401780138cbe4bf400340018002002404280970cbe0054003800d01ea03fc8218027004a07fcb81889280030024009800b001a000432f800701ea0252000c05d00b20de439f800109560152009c017001a005402e83790025005632f80070446410a009c57d24160172004c60b001236840038661002a004c01b86d10036008402980370152404c0398afc8043280c01285dd0cc2011400984bb11fe02d4006401b802a36840038661006e002402080130bd200ea00ad5e90a7600260108da1000e182c254885f004a177400a801b02c601f40048031004600a400597ad2e82003438185e300560f4c00c40099b42001c00d816300fa0084305809d10be009400a85dd0952002c16d97ad2e82003434c870305ca199c9b8889d10f200ac25e8027008e205c0258008805701cc01e8979011d006e30580211b42001c42f8025002a17743308045006e028c00d82e9007614b40208199106e00f2010c6ed1b42001c14b86610c1612a442f80250bba00e40198045007602a401b86cf00420034172802b0aea0f54279852d00820664024807300ee02cc04d402b8c16029a010cda1000e198401984a90dda0a5c17680870092031c01580c307b617cc08880210155021e3058da1000e198401b885f004a021c47f80410afa1a12043cda1000e198430580370a5a035a01cc00b02c63684254829714aa0b6c52d97ad041613cc38180390d32021c32696c701561172053c2f90076029c745803681af0114020818900a503568fb8279114d034e2bb857d0079034610c8006818f01a4039845c816f0b8c3698756815b197c02a40958cbe198c00392fd0081023e03085c0811b002c00640898b060df40af401f8ab6007a03bc55f003d01ce219801e80cb10d400f40618b46007a028c569003d01362b1801e8093134400f402186d601ca007c60b1b310036305802100a2003400786610cc6001c03280f50022031c2dc88530ff25c12006c0510c16008402480650cbe001c07a85e501fe004407e80250d9e00342f28095015a5efc2f4817d0cce023c044804c8093182c010800d0092098c056404980a20034008860b004202b42f48061011d0036028800d012a182c01080b7000e198432f800f00ca016c03b8011003e023402485290bd2023a05bc5e51b4201943319523001d02b600f80ad00a202dc4418840816f064c02883792026023c14680b704ca5aac01286cf01a2199cb4f40d18cb2108c7d891150092149c00840b786f20d943f788a301a6034438c857d002203d403e80b7000d034634f871101a1034e1bc951b26e21a7c01282090a9503462a38841107e1fbc4508900818f15dc2be8583003e264404740c58cbe0172060c09f0c6502f602e832900a902ee32f802e816f197c03240b3830e007a058c09d005e019402c805d00c602042c196790f1a035c0694091853e024200bc2e527760242003c007002d02460038090815b001c28e40a9800e03aa053c0070b39028e0038664804b001c01240a1800e2a6204fc00705c102760038e8c812f001cb784095800e2662049c0071275023e0038c92810b001c6aa4081800e333a03dc007181901960038c7880c7001c6af405d800e345202cc0071ad901560038b9280a7001c5a84051800e31a2026c00718ad01260038c86808f001c66e4045800e306a020c007187100ee0038bfc806f001c6224033800e2572018c0071a9900be0038d788053001c6834023800e367a010c0071961006e0038bea8033001c5e24013800e309a007c00717ad00360038b6680132e84003c00f0012001c001801a800f00840038009001e00340188041010200c40038009001604ec01880290016001c0268009001e004c0318a6f03ea00bc01180190092182c79581dd061610741f040138062003c0098003003306dc003809d003100c68d483dd001d001e00395e905b6003c0118009003608642948041001a00a43de8eaf00a5001eaf4800903ba008c00d821905b60104139907f20e2091c12a90671d460a9c50b80ed000d008e001800e803300341a28e831165002600c95e9001e006429485730de202e40118009039605c439b800f003228a40068529145a1bdc1c48eaf00a63fc40338161018e3a0c6da4009801e00641b690ab0ae60194294820b006223040048149079a13b404280388063003c00c8065041604cc001836d0ae602e401885290e3a1594198814305ea1282011c00f003214a451480230e6206dc4478853110a460c00684a50b7234eca308dd48047003c00c836d2156019c0018107003e14a40068a290016019413985730de2072c51686f7110e221444787d50fbe20c4429805901464b1496881ff02521b8c2e6861502b64ba402a4019801e000c00c860b001a008c77088b28047003c0018344804314cc0074019801e000c18a8269001f003c97e8018801f00340078af50c162ce41bc80210045003e019800f0c1600340284033801e579403d4021805239da00cc021036e221c3ea801903fe4b140074019a0860062010c037003300640068d1f0c1636640198cd9004224f2019c1b70032003468f860b1d06366200cc0190066008e007800d004500ce0db800f026e00cc7418a7e8067182c0068b388033555c007c60b0016003400c80330d8e01145b1861f001e2f54041940d2a6e) (q (ReplayFast.packedGroup 6 0x6c36782e30bba21e401b803d804e015a01bc529019247c40334027897600ca00dc01d0bba0b8c367837d287a5c241af83930fea21e427a8031003500160138004806b032425d8048800b007401785dd05c61b3c33380490062032425d88790fc2001401d8aae805f198400ec003005e199c00e8039115100ce01880c8805f0df43f3801d019601c200ec667003a000c01d8bf8803b199c0178031003900be171866700060df401d8abb005750f48f8401d800600ec611401b81921b3c1be86610bba0b8c333801d07221fd43ea887905fe12e400d802902520324b038137007630445a4857312061a5200ec0c90d9e0df4330802700da50f4b84835f03a60b8c1c987f50faa0bfc2ee88790206199c00d960700ea0072013c37d016d006e00180290e1e0324005803b01062c7455a82030d2e0b343df40098012006c33080270056007c5f2402b8012006c330802717b600a401586670d2a1a5c24882cd00ea1c4c2b0402b8012198400d802717b600048ce8be8804f002416d801b0bea009c01b84e2804f197c1bc8009000200ec333801b004e467466640278012001c24880290036002c1a5805f00ea00445b9829f15c1007623d84f5003a12f400f80258042009a00ec57702ae04dc010801c8013005c0018008803300a4173401580a200f2004c02f003e008401980250016010400c80090192015c76a80111a7a34ec2ee803480130064005801f004200cc0048011004e003417196070ece010caef8ba70cbe19841dd8d5b2bce3082004c03300320df40058025002a0084044967b0aee15f40048d7f18fa581c00e4009801602240578c8f0cc22f3c00382db083e00241304019804200cc00f800b0032336467b8ce52426314a00cc033003e002c00c8011189a00ac52040198066008400f8019004e4edc671401980520064330865f17c25eb46634019a4260062020c01f004200940198015001602940208add15c62b9456d85dd097602d2020c00b014a00541718041008e2bdc029c5dd005203245798057097621e438a40478052002c05280470cbe1984025858315725eb4581404b80522ad4bd68afe8083002c0528b1d15ea2cb42c180468067010400580310066012c052804d992a1d0c62c404b804200cc018804b009a2c5c59c8ae9164612ec2ee86d7016901360208021006600c40268ceb1b060b8c09b84032ce901360108033009a4edc66f404d8e860102025c025001600c4010804f006636746828b3d0ece32ba020c04b019200be01780408097012c3058afa8097012c3058cc280970094305800b1a9631ac6a385dd006a01260108056808f0b8c1be967928de0d9c18c404598de31ec624808918b5010e67b93b51b5500060b280008083487c000403d9da6000201dc863000100e67778000806f5dac0004033a89a0002018c531000100be36f8000803b0004330865f0e760074600803d182100760178d4f171a014400e402f80be01a400e8b968033000400c873b00fe3364330865f17be017c662401980322dba016c019153d00ae1bc96ae80531cec0004025a8e60002011c5350001008629b80008033006400b801f0042009c02b945d24f621348c18f9b0cce000403f886313610086305801719be006458b8773023d007e29c80008033000400f80190006573466c401f8032000402b801f0042581c03f800e8043000403f8b10803f000403f861e803b058c021401b86aa000200cc001003214e401340198032002c00b80570c16322466f8957094d006600095cd0032006c3308c10803717d402b8661127a2f7c069835e8033000400c801b2b9a334a00dc01d0cbe006a00ec70f00ae034c90580012b9a1a3a00dc0012b9a331200cc0011f8a015a00bd5cd0001005636786d1009d00360458010801300043db976b039e218c25a82c91816090c14d88451529001e0e78000800701fc000c00322860002001c009003600640018007000214a432f80a100c6005480980c1002d002600c801b0006001c00085290cbe0284031800900b6005a004c0070cbe000c05080010a52018c00c801b0012003200cc0030c16006200ac01b0006182c1bc802e801b00343058003000e02ec00d8003000e0054056401b800e0314001c0030001006605d80068013002400bc5e900b100561bc8090802712ec368874c80131cfc02683428003002c00080130cc6002430580a1001a029c01b85e50a1e183c01d96ab111607fc0b380248027002400080a10bca182c017807b00160034307805d03fe0352000c0010012182c00980172086005200bc013000200243058219002b001c32f8085005e02341bc81930179004e0048012800300040048017002a004e009805c802f027c04c801d005a024c9d98e9500a201e200ac0010012182c00a9043000e197c017805506f2014402d80b900b2006c5208062802b005c004860b03fe007c02a80190cbe0054003800d0bca03fc8fb81250049007e00080090c16016c00f8021005e01642f48062803f007c010c65f01a1007e0ff860b005e02041bc801f001a0b94b86401f8dda012417682210136050405991ca802f002c00b401b8092006c030806e80370144035806500dd005e1b9831f013e00243058001001a4bf40038a550cbe00bc02a805100b602c405c804906be15dc035801f00ca05ec95284b303fe) (ReplayFast.packedGroup 4 0x4601880230c16005c0038011026e1d9c20180312aa20322008c0210062001c01182e30c16005c02b80111b0600ac010860b0d1d003e01080230c16000c00b80070062009c0168767001d00b66da80110191009e59c8af5144a0014b4d400f80ae004400740238042182c00b8003004634040038cd915c6001401f889d1d5e4dc2011c60b0052005c01197ad0cc200245f64023802e182c32f800919a10046002969c800f000c0118017014a182c018801f009a008c0088017004e03a4647837d0cc22f3c0bb8006804f008c0528011002e022462987250cc2199c01d8bc68047008c5e480030cc23192011d5e90022008c305803b18d6199c118803280471244003401d804200b200dc0cf0b71001600286670012005c01d803900060572002c00b0036001433380390006319432f8c5a80370014005831f0e1e199c0418031000600e49c8801101120334022400580360014313801d0bba0b8c36780230e260c8c01388791066141c0194027807a14a401a402380360b8c36780270fc2227419580310192008c27a87188047006c00e8027113a1b3c17187e1006203242ee95d90fa60bf430392c723e24f6c02b802315e5009e00d802f003a199c01b87551146009c02b852900460324963803b17ed009e17186cf0bba009c43c4037803a))) (q (ReplayFast.packedGroup 3 0x2fa007c0050016001c305800f00260054018804f0976137c41787dd23ea005c68240138032182c49b801312910066001860b1bbd002600482e306fa1b4c330865f0096160c00c80f30bfe59e200ed5a7001100160058004801b0084006401580420762009c02900bd00460108b12801f00846ce40058042003c2ee80230c16001c00880270026015c58b801d000a148c01582030982005455940138042009c01885dd0dae0b8c305802d15f6014c00995e90fa656f4557402d804e12ec2ee86d7005612ec171860b00521d2c9ed8abf077e5eb4585402b800a2184b5040278062182c59180c9000a148c101865f0095) (q (ReplayFast.packedGroup 1 0x3c0048031009e0044009800b000634f46e88007001a0072009c5830016006c0034011809217a40124009800600140078031165e2bdc59a80110012) (ReplayFast.packedGroup 0 0x801f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38916 : (runProg 6 (evenMask 217) (s38916,get4 s38916 0) p38916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h46 h54 h64 h76 h79 h84 h93 h96 h100 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7260,(R u1 Z3 1)⟩,⟨Z873,Z4526,Z873,Z873⟩,⟨(R u100 Z1793 100),Z5258,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u54 Z2572 54),(R Z6174 u16 16),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3841,(R Z7453 u16 16),(R (R Z164 u20 20) u36 36)⟩,⟨Z1088,Z4690,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5375,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2860 120),Z6755,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4057,(R Z7645 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4851 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2212 u44 44),Z5498,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3200 126),Z6919,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u29 Z611 29),Z4283,(R u29 Z611 29),(R u29 Z611 29)⟩,⟨(R u29 Z1565 29),(R Z4982 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2406,Z5756,Z2406,Z2406⟩,⟨Z3424,(R Z7073 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7302 u16 16),(R u65 Z22 65)⟩,⟨Z907,Z4567,Z907,Z907⟩,⟨(R (R u100 Z1867 100) u116 116),Z5278,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2623,(R Z6362 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z268,Z3885,(R (R Z7477 u16 16) u116 116),Z268⟩,⟨(R Z1128 u118 118),(R Z4743 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2059 120),Z5397,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2941 57),(R Z6790 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4087,Z7718,(R u65 Z428 65)⟩,⟨Z1352,(R Z4874 u76 76),Z1352,Z1352⟩,⟨Z2234,(R Z5612 u96 96),Z2234,Z2234⟩,⟨Z3247,(R Z6943 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z679,Z4312,Z679,Z679⟩,⟨(R u1 Z1672 1),Z5019,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z5789,Z2435,Z2435⟩,⟨Z3452,(R Z7130 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7377,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z4603,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1928,Z5305,Z1928,Z1928⟩,⟨(R Z2664 u116 116),Z6506,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3986 u76 76),Z7546,(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z4784 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5441 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z472,Z4120,(R Z7754 u28 28),Z472⟩,⟨Z1385,Z4921,Z1385,Z1385⟩,⟨Z2310,(R Z5637 u96 96),Z2310,Z2310⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨Z700,Z4364,Z700,Z700⟩,⟨Z1730,Z5049,Z1730,Z1730⟩,⟨(R u108 Z2485 108),Z5821,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3522,(R Z7191 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R Z7417 u16 16),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4646,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1974 u118 118),(R Z5344 u96 96),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6650,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4020 u76 76),(R Z7596 u28 28),(R u71 Z332 71)⟩,⟨Z1235,(R Z4806 u76 76),Z1235,Z1235⟩,⟨(R (R Z2160 u44 44) u58 58),Z5473,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3048 121),(R Z6891 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,Z4252,Z7820,Z503⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z4945,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z5724,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7035,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z4443 u96 96),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u100 Z1754 100),Z5213,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2522 57),Z5862,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7222,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7273,(R u1 Z7 1)⟩,⟨(R Z888 u20 20),Z4547,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1808,Z5262,Z1808,Z1808⟩,⟨(R Z2584 u58 58),Z6270,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3860,(R Z7458 u16 16),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1097 u30 30),Z4703,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),Z5381,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2865 117),Z6767,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,Z4062,(R Z7658 u116 116),Z387⟩,⟨Z1320,(R Z4857 u76 76),Z1320,Z1320⟩,⟨(R u108 Z2217 108),(R Z5598 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3206 126),Z6925,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4289,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R Z4989 u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨Z2411,Z5763,Z2411,Z2411⟩,⟨Z3430,(R Z7077 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,Z7323,(R u65 Z26 65)⟩,⟨Z917,Z4582,Z917,Z917⟩,⟨(R Z1897 u53 53),Z5284,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2635,Z6398,Z2635,Z2635⟩⟩,⟨⟨Z288,Z3911,(R Z7491 u28 28),Z288⟩,⟨(R u7 Z1137 7),(R Z4749 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5406,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u121 Z2951 121),Z6800,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4095,(R Z7734 u28 28),Z440⟩,⟨(R Z1363 u28 28),(R Z4881 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5618 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3257,(R Z6961 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z683,Z4327,Z683,Z683⟩,⟨(R u65 Z1692 65),Z5023,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,Z5795,Z2444,Z2444⟩,⟨Z3488,(R (R Z7135 u28 28) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7398 u16 16),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z4619,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u54 Z1936 54),Z5316,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6550 u28 28),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3992 u76 76),(R Z7568 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R Z4790 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5457,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6850,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4202 u96 96),(R (R Z7766 u28 28) u116 116),Z484⟩,⟨Z1390,Z4928,Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5645 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3322,Z7002,Z3322,Z3322⟩⟩,⟨⟨Z704,Z4368,Z704,Z704⟩,⟨(R Z1738 u36 36),(R Z5195 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2490,Z5827,Z2490,Z2490⟩,⟨Z3545,(R Z7196 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R Z7427 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),Z4652,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),(R Z5350 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2846 u53 53) u56 56),(R Z6702 u116 116),(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4026 u76 76),Z7606,(R u7 Z337 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z4812 u76 76),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 Z2173 108),Z5479,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3058 121),Z6895,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R Z4262 u96 96),Z7831,Z535⟩,⟨(R u126 Z1544 126),Z4951,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),Z5731,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,(R Z7043 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R Z4451 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5217,Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z5990 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7233,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7278,(R u1 Z14 1)⟩,⟨Z897,Z4551,Z897,Z897⟩,⟨(R u100 Z1848 100),Z5268,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2611 u118 118),(R Z6306 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R Z7463 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,Z4708,Z1107,Z1107⟩,⟨Z2030,Z5385,Z2030,Z2030⟩,⟨(R u120 Z2914 120),Z6774,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4071 u96 96),Z7675,(R u1 Z398 1)⟩,⟨Z1328,(R Z4862 u76 76),Z1328,Z1328⟩,⟨(R u108 Z2222 108),(R Z5602 u96 96),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3228,Z6931,Z3228,Z3228⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4295,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5006,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2420,Z5769,Z2420,Z2420⟩,⟨Z3439,Z7098,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7336,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4590,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1903 117),Z5290,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2656,Z6430,Z2656,Z2656⟩⟩,⟨⟨Z292,Z3939,Z7506,Z292⟩,⟨(R u7 Z1145 7),(R Z4773 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5417,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,Z4102,(R (R Z7739 u28 28) u116 116),Z453⟩,⟨Z1369,(R Z4887 u76 76),Z1369,Z1369⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5624 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3261 u125 125),Z6968,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z689,Z4338,Z689,Z689⟩,⟨(R u65 Z1700 65),Z5030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u79 79),Z5802,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7406 u16 16),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z4624,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1952,Z5320,Z1952,Z1952⟩,⟨(R u117 Z2761 117),Z6574,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4006 u76 76),Z7582,(R u71 Z318 71)⟩,⟨Z1196,(R Z4794 u76 76),Z1196,Z1196⟩,⟨(R u121 Z2121 121),Z5463,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),Z6871,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4212,Z7776,(R Z488 u76 76)⟩,⟨(R u84 Z1422 84),Z4935,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z5710,Z2332,Z2332⟩,⟨Z3333,Z7010,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4431 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5200,Z1743,Z1743⟩,⟨(R u108 Z2497 108),Z5838,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3551,(R Z7201 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R (R Z7442 u16 16) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),Z4668,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5365,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2851 u53 53),Z6722,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4031 u76 76),Z7618,(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z4830 u76 76) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5483,Z2189,Z2189⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4272,(R Z7846 u116 116),(R (R Z544 u76 76) u79 79)⟩,⟨Z1553,Z4958,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z5741,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z7051 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4464 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,(R Z5237 u96 96),Z1777,Z1777⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6026,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3613,(R Z7248 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7295 u16 16),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z4559,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5272,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2617,(R Z6330 u16 16),Z2617,Z2617⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R Z7471 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R Z4735 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2054 u56 56),Z5391,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6784 u16 16),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4082,(R Z7691 u28 28),(R u65 Z421 65)⟩,⟨Z1338,(R Z4868 u76 76),Z1338,Z1338⟩,⟨Z2226,(R Z5608 u96 96),Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6937 u16 16),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4308,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5013,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2427,Z5778,Z2427,Z2427⟩,⟨Z3446,(R Z7108 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7347,(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z4595,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z5296,Z1919,Z1919⟩,⟨(R Z2660 u116 116),Z6466,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z296,(R Z3975 u76 76),(R Z7525 u28 28),Z296⟩,⟨(R u71 Z1158 71),(R Z4777 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5435 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6823,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,Z4115,(R Z7749 u28 28),Z459⟩,⟨Z1375,(R Z4893 u76 76),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5631 u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3293 126),Z6976,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z693,Z4350,Z693,Z693⟩,⟨Z1706,Z5040,Z1706,Z1706⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5810,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3506,Z7182,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R (R Z7413 u16 16) u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z4631,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1963,Z5326,Z1963,Z1963⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6630,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4014 u76 76),(R Z7591 u28 28),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4802 u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2128 121),Z5467,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4235,(R Z7785 u116 116),Z493⟩,⟨(R (R Z1443 u76 76) u96 96),Z4941,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2342 u125 125),Z5717,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,Z7022,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4436 u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u100 Z1750 100),Z5207,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2504,Z5846,Z2504,Z2504⟩,⟨Z3568,(R Z7217 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R (R Z7447 u16 16) u28 28),Z141⟩,⟨(R u54 Z1080 54),Z4686,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1996 7),Z5371,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6749 u16 16),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4046 u76 76),(R Z7630 u116 116),(R u71 Z364 71)⟩,⟨Z1288,(R (R Z4836 u76 76) u96 96),Z1288,Z1288⟩,⟨Z2206,Z5489,Z2206,Z2206⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6911,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4278,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1557 29),Z4964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2402,Z5752,Z2402,Z2402⟩,⟨Z3388,(R Z7069 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),Z4515,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),(R Z5241 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2564,Z6074,Z2564,Z2564⟩,⟨Z3618,(R Z7254 u28 28),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7262,(R u1 Z4 1)⟩,⟨Z882,Z4532,Z882,Z882⟩,⟨(R u100 Z1794 100),Z5259,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u54 Z2573 54),(R Z6194 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3854,(R Z7454 u16 16),(R (R Z165 u20 20) u36 36)⟩,⟨(R u54 Z1089 54),Z4691,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2013 71),Z5376,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2862 117),Z6758,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4058,(R Z7646 u28 28),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4852 u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z5501,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3202 126),Z6920,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4284,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u29 Z1566 29),(R Z4983 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2407,Z5760,Z2407,Z2407⟩,⟨Z3425,(R Z7074 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7304 u16 16),(R u65 Z23 65)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨Z1871,Z5279,Z1871,Z1871⟩,⟨Z2625,Z6374,Z2625,Z2625⟩⟩,⟨⟨Z269,Z3886,(R Z7478 u16 16),Z269⟩,⟨Z1129,(R Z4744 u76 76),Z1129,Z1129⟩,⟨(R u100 Z2061 100),Z5398,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2947 57),(R (R Z6791 u16 16) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4088,(R Z7721 u116 116),(R u65 Z430 65)⟩,⟨Z1358,(R Z4875 u76 76),Z1358,Z1358⟩,⟨Z2235,(R Z5615 u96 96),Z2235,Z2235⟩,⟨Z3254,Z6950,Z3254,Z3254⟩⟩,⟨⟨Z680,(R Z4318 u96 96),Z680,Z680⟩,⟨(R u1 Z1675 1),Z5020,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2438,Z5790,Z2438,Z2438⟩,⟨Z3454,(R Z7131 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,Z7383,(R u1 Z39 1)⟩,⟨Z969,Z4614,Z969,Z969⟩,⟨(R u54 Z1930 54),Z5306,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2665,(R Z6534 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z3988 u76 76),Z7552,(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z4786 u76 76) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z5442 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z473,Z4191,(R Z7756 u28 28),Z473⟩,⟨Z1386,(R Z4924 u96 96),Z1386,Z1386⟩,⟨Z2313,(R Z5638 u96 96),Z2313,Z2313⟩,⟨Z3318,(R Z6993 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z701,Z4365,Z701,Z701⟩,⟨(R Z1734 u36 36),Z5050,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u108 Z2486 108),Z5822,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3524,(R (R Z7192 u16 16) u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7418 u16 16),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4647,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1975 u118 118),(R Z5345 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6654,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4022 u76 76),Z7597,(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),(R Z4807 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5474,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z6892,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z514,Z4254,Z7824,Z514⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z4946,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z5725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z7038 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4446 u96 96),Z811,Z811⟩,⟨Z1755,Z5214,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z5868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7224,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,Z7275,(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z4548,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1817,Z5263,Z1817,Z1817⟩,⟨Z2596,(R Z6294 u16 16),Z2596,Z2596⟩⟩,⟨⟨Z194,Z3861,(R (R Z7459 u16 16) u116 116),Z194⟩,⟨Z1103,Z4704,Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z5382,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2866 117),Z6768,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4063,Z7661,(R u1 Z389 1)⟩,⟨Z1322,(R Z4858 u76 76),Z1322,Z1322⟩,⟨(R u108 Z2219 108),(R Z5599 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3209 126),Z6926,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u79 79),Z4291,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z4990 u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨Z2412,Z5766,Z2412,Z2412⟩,⟨Z3433,(R Z7079 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z7325,(R u65 Z27 65)⟩,⟨Z932,Z4584,Z932,Z932⟩,⟨Z1899,Z5285,Z1899,Z1899⟩,⟨Z2651,(R Z6410 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z289,Z3915,Z7492,Z289⟩,⟨(R u7 Z1139 7),(R Z4750 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2069 100),Z5407,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z443,Z4096,(R Z7735 u28 28),Z443⟩,⟨(R Z1364 u28 28),(R Z4882 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2271 108),(R Z5619 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3258 u125 125),Z6962,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z685,Z4328,Z685,Z685⟩,⟨(R u65 Z1694 65),Z5024,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u79 79),Z5796,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3489,Z7138,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R Z7402 u16 16),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z4620,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,Z5317,Z1937,Z1937⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R Z6562 u28 28) u116 116),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3998 u76 76) u96 96),Z7569,(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z4791 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5458,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6853,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,(R Z4203 u96 96),(R (R Z7768 u28 28) u116 116),Z485⟩,⟨Z1391,Z4929,Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5646 u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R Z4426 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1739 100),Z5197,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u108 Z2491 108),Z5830,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3546,(R Z7197 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R Z7428 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),Z4654,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),(R Z5351 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6710 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4027 u76 76),Z7612,(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R (R Z4827 u76 76) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2175 108),Z5480,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z3059 121),Z6896,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4263 u96 96),Z7834,(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1545 126),(R Z4953 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),Z5733,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),(R Z4452 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,Z5220,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6002,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z7241,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7280,(R u1 Z15 1)⟩,⟨Z899,Z4554,Z899,Z899⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5269,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6310 u16 16) u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R Z7465 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z4730,Z1108,Z1108⟩,⟨(R (R Z2051 u36 36) u56 56),Z5388,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u120 Z2924 120),Z6776,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4072 u96 96),(R Z7676 u116 116),(R u1 Z402 1)⟩,⟨Z1331,(R Z4863 u76 76),Z1331,Z1331⟩,⟨(R u108 Z2223 108),(R Z5603 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3231,(R Z6933 u16 16),Z3231,Z3231⟩⟩,⟨⟨Z652,Z4296,Z652,Z652⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5010,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,Z5772,Z2423,Z2423⟩,⟨Z3441,Z7100,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7337,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z4591,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1905 117),Z5291,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,(R Z6442 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z293,Z3947,Z7513,Z293⟩,⟨(R u7 Z1146 7),(R Z4774 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),(R Z5432 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2957 121),Z6812,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z454,Z4103,(R Z7742 u28 28),Z454⟩,⟨Z1370,(R Z4888 u76 76),Z1370,Z1370⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5625 u96 96),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3263 u125 125),(R Z6972 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z690,Z4342,Z690,Z690⟩,⟨(R u65 Z1701 65),Z5034,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2453 u79 79),Z5805,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3501,Z7160,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7408 u16 16),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z4627,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,Z5321,Z1954,Z1954⟩,⟨(R u117 Z2764 117),Z6578,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4010 u76 76),(R Z7588 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4797 u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z5464,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),Z6884,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4226,(R Z7780 u116 116),(R Z489 u76 76)⟩,⟨Z1424,Z4936,Z1424,Z1424⟩,⟨Z2334,Z5711,Z2334,Z2334⟩,⟨Z3337,Z7016,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R Z4432 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5201,Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z5841,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3563,Z7208,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R (R Z7444 u16 16) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z4670,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5366,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6725,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4032 u76 76),Z7620,(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z4831 u76 76) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z5486,Z2200,Z2200⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6905,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4274,(R Z7852 u116 116),Z548⟩,⟨(R u29 Z1554 29),Z4959,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2393 126),Z5742,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,(R Z7053 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z4466 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z5238 u96 96),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6030,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3614,(R Z7250 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R Z7298 u16 16),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z4560,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1857 100),Z5275,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2619,(R Z6338 u16 16),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R Z7473 u16 16),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z4738 u76 76) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5392,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6786 u16 16),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4083,Z7699,(R u65 Z422 65)⟩,⟨Z1339,(R Z4869 u76 76),Z1339,Z1339⟩,⟨Z2230,(R Z5609 u96 96),Z2230,Z2230⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6939 u16 16),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4309,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1659,Z5014,Z1659,Z1659⟩,⟨Z2428,Z5781,Z2428,Z2428⟩,⟨Z3447,Z7112,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7356 u28 28),Z35⟩,⟨(R u84 Z947 84),Z4598,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z5297,Z1924,Z1924⟩,⟨(R Z2661 u116 116),Z6470,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z298,(R Z3976 u76 76),Z7532,Z298⟩,⟨(R u71 Z1161 71),(R Z4778 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5436 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6826,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z460,Z4116,(R Z7751 u28 28),Z460⟩,⟨Z1376,(R Z4896 u76 76),Z1376,Z1376⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5632 u96 96),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6979,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z695,Z4351,Z695,Z695⟩,⟨Z1712,Z5041,Z1712,Z1712⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5816,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3517,Z7183,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7414 u16 16),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4642,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1965,(R Z5341 u96 96),Z1965,Z1965⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6634,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4016 u76 76),(R Z7592 u28 28),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4803 u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2136,Z5468,Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z6888,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z497,Z4247,Z7786,Z497⟩,⟨(R u29 Z1459 29),Z4942,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R Z2344 u125 125),Z5718,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4438 u96 96),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u100 Z1751 100),(R Z5209 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z5852,Z2507,Z2507⟩,⟨Z3569,Z7218,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z152,Z3837,(R (R Z7448 u16 16) u28 28),Z152⟩,⟨Z1082,Z4687,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5372,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2856 120),Z6751,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4048 u76 76),Z7631,(R u71 Z365 71)⟩,⟨Z1296,(R (R Z4837 u76 76) u96 96),Z1296,Z1296⟩,⟨Z2207,Z5492,Z2207,Z2207⟩,⟨(R u108 Z3103 108),Z6912,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z599,Z4279,Z599,Z599⟩,⟨Z1559,Z4965,Z1559,Z1559⟩,⟨Z2403,Z5753,Z2403,Z2403⟩,⟨Z3390,(R Z7070 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z856 65),Z4516,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u36 36),(R Z5242 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u54 Z2566 54),Z6078,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3619,(R (R Z7255 u28 28) u116 116),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7267,(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z4535,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1797 100),Z5260,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2576,Z6214,Z2576,Z2576⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3858,(R Z7455 u16 16),(R (R Z166 u20 20) u36 36)⟩,⟨(R u54 Z1092 54),Z4692,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2016 71),Z5377,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2863 117),(R Z6762 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4059,(R Z7647 u28 28),(R u71 Z370 71)⟩,⟨Z1317,(R Z4853 u76 76),Z1317,Z1317⟩,⟨(R Z2214 u44 44),Z5502,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,Z4286,Z621,Z621⟩,⟨Z1597,(R Z4984 u96 96),Z1597,Z1597⟩,⟨Z2408,Z5761,Z2408,Z2408⟩,⟨Z3427,(R Z7075 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,Z7314,(R u65 Z24 65)⟩,⟨Z910,Z4570,Z910,Z910⟩,⟨Z1893,Z5280,Z1893,Z1893⟩,⟨Z2629,Z6378,Z2629,Z2629⟩⟩,⟨⟨Z270,(R Z3895 u76 76),(R Z7480 u16 16),Z270⟩,⟨(R u7 Z1132 7),(R Z4745 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5401,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6792 u16 16),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4091,Z7722,(R u65 Z431 65)⟩,⟨Z1359,(R Z4876 u76 76),Z1359,Z1359⟩,⟨Z2241,(R Z5616 u96 96),Z2241,Z2241⟩,⟨Z3255,Z6953,Z3255,Z3255⟩⟩,⟨⟨Z681,(R Z4319 u96 96),Z681,Z681⟩,⟨Z1680,Z5021,Z1680,Z1680⟩,⟨Z2439,Z5791,Z2439,Z2439⟩,⟨Z3456,(R Z7132 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,Z7385,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z4616,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5312,Z1931,Z1931⟩,⟨Z2668,(R Z6542 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),(R Z3990 u76 76),(R Z7555 u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z4788 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z5454,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R Z6843 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z476,Z4194,(R (R Z7757 u28 28) u116 116),Z476⟩,⟨Z1388,Z4926,Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5641 u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3319,(R Z6994 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z702,Z4366,Z702,Z702⟩,⟨(R Z1735 u36 36),Z5056,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2487 108),Z5823,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3525,(R Z7193 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3800,(R Z7420 u16 16),Z87⟩,⟨Z1023,Z4650,Z1023,Z1023⟩,⟨(R Z1976 u118 118),(R Z5346 u96 96),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),(R Z6682 u116 116),(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨Z334,(R Z4023 u76 76),Z7598,Z334⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z4808 u76 76),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5475,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3056 121),Z6893,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z515,Z4255,Z7826,Z515⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z4947,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5726,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z7039,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R Z4447 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5215,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5970 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,Z7231,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z7276 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z4549,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1845 100),Z5266,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6298 u16 16),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R Z7461 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,Z4706,Z1104,Z1104⟩,⟨(R u71 Z2022 71),Z5383,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2912 120),Z6770,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4064,Z7667,(R u1 Z392 1)⟩,⟨Z1325,(R Z4860 u76 76),Z1325,Z1325⟩,⟨(R u108 Z2220 108),(R Z5600 u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6929,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4292,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5002,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2413,Z5767,Z2413,Z2413⟩,⟨Z3434,(R (R Z7080 u16 16) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7326,(R u65 Z28 65)⟩,⟨Z935,Z4586,Z935,Z935⟩,⟨(R u117 Z1900 117),Z5286,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,Z6422,Z2652,Z2652⟩⟩,⟨⟨Z290,(R Z3923 u96 96),Z7495,Z290⟩,⟨(R u7 Z1141 7),(R Z4768 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2070 120),Z5410,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2953 121),(R Z6808 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z444,Z4099,(R Z7736 u28 28),Z444⟩,⟨(R Z1365 u28 28),(R Z4883 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5620 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3259 u125 125),Z6964,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z686,Z4330,Z686,Z686⟩,⟨(R u65 Z1695 65),Z5027,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2450 u79 79),Z5797,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3491,Z7139,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7404 u16 16),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),Z4622,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 Z1940 54),Z5318,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u117 Z2757 117),(R Z6566 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3999 u76 76) u96 96),Z7572,(R u7 Z316 7)⟩,⟨Z1182,(R Z4792 u76 76),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5459,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6864,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R Z4204 u96 96),Z7769,Z486⟩,⟨Z1392,Z4930,Z1392,Z1392⟩,⟨(R Z2321 u61 61),(R Z5652 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3327,Z7006,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),(R Z4427 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),Z5198,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 Z2493 108),Z5831,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3547,(R Z7199 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3822,(R Z7435 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),Z4655,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z5363,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6713,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4028 u76 76),Z7613,(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),(R (R Z4828 u76 76) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2177 108),Z5481,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3060 121),Z6898,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4264 u96 96),(R Z7835 u116 116),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 Z1546 126),Z4955,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),(R Z4462 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6006,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7242,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R Z7285 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z4555,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1851 100),Z5270,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2613,(R Z6318 u16 16),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R Z7468 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R Z2052 u36 36),Z5389,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6780 u16 16),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4079,Z7677,(R u65 Z415 65)⟩,⟨Z1336,(R Z4866 u76 76),Z1336,Z1336⟩,⟨(R u108 Z2224 108),(R Z5606 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6934 u16 16),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4306,Z657,Z657⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5011,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2425,Z5773,Z2425,Z2425⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7341 u116 116),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4592,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1911 117),Z5292,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z6446,Z2658,Z2658⟩⟩,⟨⟨Z294,Z3967,Z7516,Z294⟩,⟨(R u7 Z1148 7),(R Z4775 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z5433 u96 96),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z455,Z4104,(R Z7743 u28 28),Z455⟩,⟨Z1372,(R Z4889 u76 76),Z1372,Z1372⟩,⟨(R u108 Z2280 108),(R Z5626 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3291 126),Z6973,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z691,Z4346,Z691,Z691⟩,⟨(R u65 Z1703 65),Z5035,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z5806,Z2454,Z2454⟩,⟨Z3503,(R Z7170 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R Z7409 u16 16) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),Z4628,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1955,Z5322,Z1955,Z1955⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6594 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4011 u76 76),(R Z7589 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4798 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z5465,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6885,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4228,Z7782,(R Z490 u76 76)⟩,⟨(R u84 Z1429 84),Z4937,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,Z5715,Z2336,Z2336⟩,⟨Z3339,Z7019,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),(R Z4434 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5202,Z1746,Z1746⟩,⟨(R u108 Z2499 108),Z5842,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3564,Z7209,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R (R Z7445 u16 16) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z4671,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5367,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6733 u16 16),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4042 u76 76),(R Z7621 u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R Z4832 u76 76) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,Z5487,Z2202,Z2202⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6908,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4275,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1555 29),Z4960,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 Z2394 126),Z5745,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,Z7062,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),(R Z4467 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,(R Z5239 u96 96),Z1782,Z1782⟩,⟨Z2560,(R Z6042 u16 16),Z2560,Z2560⟩,⟨Z3615,(R Z7251 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7300 u16 16),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z4562,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5276,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2620,(R (R Z6342 u16 16) u116 116),Z2620,Z2620⟩⟩,⟨⟨Z247,Z3882,(R Z7474 u16 16),Z247⟩,⟨(R Z1126 u118 118),(R Z4740 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2056 u36 36) u56 56),Z5395,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6787 u16 16),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4084,(R Z7703 u116 116),(R u65 Z424 65)⟩,⟨Z1340,(R Z4870 u76 76),Z1340,Z1340⟩,⟨Z2232,(R Z5610 u96 96),Z2232,Z2232⟩,⟨Z3245,(R Z6940 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4310,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5015,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z5782,Z2430,Z2430⟩,⟨Z3449,Z7122,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7363,(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z4599,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,Z5301,Z1925,Z1925⟩,⟨(R Z2662 u116 116),Z6498,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3982 u76 76),Z7533,(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z4782 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5437 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6833,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,Z4118,(R (R Z7752 u28 28) u116 116),Z461⟩,⟨Z1377,(R Z4897 u76 76),Z1377,Z1377⟩,⟨Z2295,(R Z5633 u96 96),Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z6981,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z696,Z4352,Z696,Z696⟩,⟨Z1717,Z5045,Z1717,Z1717⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5817,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3519,(R Z7188 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R Z7415 u16 16),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4644,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1971 u118 118),(R Z5342 u96 96),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6642,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4018 u76 76),(R Z7594 u28 28),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),(R Z4804 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5471,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,Z4248,(R Z7789 u116 116),Z499⟩,⟨(R u29 Z1461 29),Z4943,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2345 u125 125),Z5720,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,(R Z7025 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z4439 u96 96),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u100 Z1752 100),Z5211,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3839,(R (R Z7450 u16 16) u28 28),(R Z162 u20 20)⟩,⟨(R u54 Z1083 54),Z4688,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2007 71),Z5373,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2858 120),Z6752,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4055,Z7634,(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4849 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2209,Z5493,Z2209,Z2209⟩,⟨(R u108 Z3107 108),Z6916,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u29 Z602 29),Z4280,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1560,(R Z4980 u96 96),Z1560,Z1560⟩,⟨Z2404,Z5754,Z2404,Z2404⟩,⟨Z3413,(R Z7071 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z859,Z4518,Z859,Z859⟩,⟨(R Z1790 u36 36),(R Z5245 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u54 Z2567 54),(R Z6110 u16 16),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3620,Z7258,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z7272,(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z4546,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1799 100),Z5261,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u54 Z2579 54),Z6250,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3859,(R Z7456 u16 16),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u54 Z1095 54),Z4702,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2018 71),Z5380,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2864 117),Z6766,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z386,Z4060,Z7654,Z386⟩,⟨Z1319,(R Z4854 u76 76),Z1319,Z1319⟩,⟨Z2215,Z5508,Z2215,Z2215⟩,⟨(R u126 Z3205 126),Z6923,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z632,Z4288,Z632,Z632⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z4985 u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2409,Z5762,Z2409,Z2409⟩,⟨Z3428,(R Z7076 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7322 u28 28),(R u65 Z25 65)⟩,⟨Z915,Z4571,Z915,Z915⟩,⟨(R Z1894 u53 53),Z5283,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2632,(R Z6394 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3899,(R (R Z7486 u16 16) u116 116),Z287⟩,⟨(R u7 Z1135 7),(R Z4746 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),Z5402,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2949 121),Z6797,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,Z4092,(R Z7733 u28 28),Z436⟩,⟨Z1361,(R Z4877 u76 76),Z1361,Z1361⟩,⟨(R u108 Z2269 108),(R Z5617 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3256,Z6959,Z3256,Z3256⟩⟩,⟨⟨Z682,(R Z4320 u96 96),Z682,Z682⟩,⟨(R u65 Z1689 65),Z5022,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z5794,Z2441,Z2441⟩,⟨Z3458,(R Z7134 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R Z7386 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z4618,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u54 Z1934 54),(R Z5314 u96 96),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6546 u28 28),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3991 u76 76),Z7556,(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z4789 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z5455,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z6848,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z483,Z4195,(R Z7762 u28 28),Z483⟩,⟨Z1389,Z4927,Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5642 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,(R Z6995 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z703,Z4367,Z703,Z703⟩,⟨(R Z1736 u36 36),Z5193,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2489,Z5826,Z2489,Z2489⟩,⟨Z3531,(R Z7195 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R (R Z7421 u16 16) u116 116),Z88⟩,⟨(R u29 Z1028 29),Z4651,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1977,(R Z5347 u96 96),Z1977,Z1977⟩,⟨Z2825,Z6686,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4024 u76 76),Z7599,(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z4811 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2166 108),Z5476,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3057 121),Z6894,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z519,Z4256,(R Z7830 u116 116),Z519⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z4950,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z5730,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R Z4450 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5216,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,Z7277,(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z4550,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5267,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6302 u16 16),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R Z7462 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z4707,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5384,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2913 120),Z6773,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4070 u96 96),Z7673,(R u1 Z396 1)⟩,⟨Z1326,(R Z4861 u76 76),Z1326,Z1326⟩,⟨(R u108 Z2221 108),(R Z5601 u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3211,(R Z6930 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z650 u93 93),Z4294,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5005,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2415,Z5768,Z2415,Z2415⟩,⟨Z3437,(R Z7097 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z7329,(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z4587,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5287,Z1902,Z1902⟩,⟨Z2655,Z6426,Z2655,Z2655⟩⟩,⟨⟨Z291,Z3935,Z7503,Z291⟩,⟨(R u7 Z1143 7),(R (R Z4771 u76 76) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),Z5411,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,Z4100,(R Z7738 u28 28),Z452⟩,⟨Z1368,(R Z4884 u76 76),Z1368,Z1368⟩,⟨(R u108 Z2274 108),(R Z5623 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3260 u125 125),Z6965,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z687,Z4334,Z687,Z687⟩,⟨(R u65 Z1698 65),Z5029,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2451 u79 79),Z5800,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3498,(R Z7156 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7405 u16 16),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),Z4623,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1951,Z5319,Z1951,Z1951⟩,⟨(R u117 Z2758 117),Z6570,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4000 u76 76) u96 96),(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨Z1184,(R Z4793 u76 76),Z1184,Z1184⟩,⟨(R u121 Z2119 121),Z5462,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6869,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4210,(R Z7774 u116 116),(R Z487 u76 76)⟩,⟨Z1393,Z4931,Z1393,Z1393⟩,⟨Z2325,Z5708,Z2325,Z2325⟩,⟨Z3328,(R Z7007 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R Z4430 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1741 100),Z5199,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2495,Z5837,Z2495,Z2495⟩,⟨Z3550,(R (R Z7200 u16 16) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R Z7438 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),Z4666,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z5364,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z6715,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4030 u76 76),Z7615,(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),(R (R Z4829 u76 76) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z5482,Z2187,Z2187⟩,⟨Z3069,(R Z6899 u116 116),Z3069,Z3069⟩⟩,⟨⟨(R Z543 u76 76),Z4271,Z7836,(R Z543 u76 76)⟩,⟨(R (R Z1547 u93 93) u96 96),Z4956,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u126 Z2390 126),Z5737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z7048,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z4463 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,(R Z5236 u96 96),Z1776,Z1776⟩,⟨(R u121 Z2548 121),(R Z6022 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7243,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,Z7286,(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z4558,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5271,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2616,(R Z6326 u16 16),Z2616,Z2616⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R Z7469 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z4734 u76 76),Z1116,Z1116⟩,⟨(R (R Z2053 u36 36) u56 56),Z5390,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6783 u16 16) u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4080,(R Z7690 u28 28),(R u65 Z418 65)⟩,⟨Z1337,(R Z4867 u76 76),Z1337,Z1337⟩,⟨(R u108 Z2225 108),(R Z5607 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6936 u16 16) u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4307,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5012,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2426,Z5777,Z2426,Z2426⟩,⟨Z3445,Z7104,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3724,Z7342,(R u65 Z33 65)⟩,⟨Z943,Z4594,Z943,Z943⟩,⟨(R u117 Z1914 117),Z5293,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6450,Z2659,Z2659⟩⟩,⟨⟨Z295,(R Z3974 u76 76),(R Z7524 u28 28),Z295⟩,⟨(R u7 Z1149 7),(R Z4776 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2076 120),(R Z5434 u96 96),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2962 121),Z6820,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,Z4114,(R Z7748 u28 28),Z456⟩,⟨Z1373,(R Z4892 u76 76),Z1373,Z1373⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5630 u96 96),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6975,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z692,Z4347,Z692,Z692⟩,⟨(R u65 Z1704 65),Z5036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5809,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7412 u16 16),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z4630,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,Z5325,Z1957,Z1957⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6602,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4012 u76 76),(R Z7590 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R (R Z4800 u76 76) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z5466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z6886 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4232,Z7784,(R Z492 u76 76)⟩,⟨(R u84 Z1435 84),(R Z4939 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨Z3341,Z7021,Z3341,Z3341⟩⟩,⟨⟨Z799,(R Z4435 u96 96),Z799,Z799⟩,⟨(R u100 Z1749 100),Z5206,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2500,Z5845,Z2500,Z2500⟩,⟨Z3566,Z7210,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R (R Z7446 u16 16) u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z4675,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5368,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6748,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4044 u76 76),Z7624,(R u71 Z363 71)⟩,⟨(R Z1282 u93 93),(R (R Z4833 u76 76) u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2204,Z5488,Z2204,Z2204⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6910,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4276,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1556 29),Z4961,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2401,Z5746,Z2401,Z2401⟩,⟨Z3386,(R Z7068 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z4468 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),(R Z5240 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2563,Z6058,Z2563,Z2563⟩,⟨Z3616,(R Z7252 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7301 u16 16),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z4564,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5277,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2621,Z6350,Z2621,Z2621⟩⟩,⟨⟨Z267,Z3883,(R Z7476 u16 16),Z267⟩,⟨(R Z1127 u118 118),(R Z4741 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u100 Z2057 100),Z5396,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2940 57),(R Z6788 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4086,Z7712,(R u65 Z427 65)⟩,⟨Z1341,(R Z4871 u76 76),Z1341,Z1341⟩,⟨Z2233,(R Z5611 u96 96),Z2233,Z2233⟩,⟨Z3246,(R Z6941 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4311,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2433,Z5788,Z2433,Z2433⟩,⟨Z3451,(R Z7128 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7364,(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z4602,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 Z1927 54),Z5302,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2663 u116 116),Z6502,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3983 u76 76),(R Z7537 u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z4783 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z5438 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,Z4119,(R Z7753 u28 28),Z462⟩,⟨Z1384,(R Z4903 u76 76),Z1384,Z1384⟩,⟨Z2308,(R Z5636 u96 96),Z2308,Z2308⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6983,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z699,Z4362,Z699,Z699⟩,⟨Z1729,Z5046,Z1729,Z1729⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5818,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z7189 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R Z7416 u16 16),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4645,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1973 u118 118),(R Z5343 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6646 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4019 u76 76),(R (R Z7595 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4805 u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5472,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6890,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z500,Z4249,Z7818,Z500⟩,⟨(R u29 Z1464 29),Z4944,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2346 u125 125),Z5723,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7026,Z3355,Z3355⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4442 u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1753 100),Z5212,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2521 57),Z5856,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7221,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3840,(R (R (R Z7451 u16 16) u28 28) u116 116),(R Z163 u36 36)⟩,⟨(R u54 Z1086 54),Z4689,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2010 71),Z5374,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2859 120),(R Z6754 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4056,Z7637,(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4850 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z5497,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3119 u116 116),(R Z6917 u16 16),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u29 Z609 29),Z4282,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u29 Z1564 29),(R Z4981 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2405,Z5755,Z2405,Z2405⟩,⟨Z3422,(R (R Z7072 u16 16) u28 28),Z3422,Z3422⟩⟩,⟨⟨Z864,Z4523,Z864,Z864⟩,⟨Z1791,(R Z5246 u96 96),Z1791,Z1791⟩,⟨Z2570,(R Z6130 u28 28),Z2570,Z2570⟩,⟨Z3627,Z7259,Z3627,Z3627⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38916 ok38916)
