import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906378532012039) (lf 8781650087062056714310) (lf 57349)) (node (lf 32438747504683) (lf 1008905280631341108) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906513099) (lf 1035947769116541018) (lf 15906513099) (lf 15906513099)) (node (lf 132507057660081) (lf 134703731900490) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 139275) (lf 7084360458003596869660) (lf 139275) (lf 139275)) (node (lf 3557187603) (lf 8486529194683838267446) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415303) (lf 1130491476795719692) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952545) (lf 828753600028393480) (lf 17248952545) (lf 17248952545))) (node (node (lf 5972860937) (lf 8412724189696705167388) (lf 5972860937) (lf 5972860937)) (node (lf 1414162721943142426) (lf 8043681241621995257920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087631) (lf 1130511268676403222) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 828753600833699860) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 1026915281094344748) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 8855464086054305038408) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 1130514568150859812) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 882806693175001126) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597573) (lf 105560230330379) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1008906378532044854) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1035953266674679908) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 1130525565012131902) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 8412535038512355262492) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 1035933474257109050) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401685) (lf 1130512367516958732) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 7674728314962298044424) (lf 3514795) (lf 3514795))) (node (node (lf 119857237680274) (lf 810742498980167724) (lf 119857237680274) (lf 119857237680274)) (node (lf 12886466742) (lf 8412679173491640680512) (lf 12886466742) (lf 12886466742)) (node (lf 6510288929) (lf 1130500273828397082) (lf 6510288929) (lf 6510288929)) (node (lf 3359031) (lf 7010483406417541988374) (lf 3359031) (lf 3359031))) (node (node (lf 10773132750418740527108) (lf 900818886352912436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575462789314) (lf 1026940568519524436) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121098341) (lf 1130512369261789222) (lf 8121098341) (lf 8121098341)) (node (lf 3285391) (lf 7969849217236121141290) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 8053751815) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 900819986669961270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 864776895999770652) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 125351037141050) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1130496974890811412) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 864785692092792876) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545776) (lf 8855464081656258527296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1130500274231050272) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 8781532967083465801750) (lf 3473729) (lf 3473729))) (node (node (lf 125906229502117) (lf 8855301945472603127860) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 126451891093588) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 1103490771766001706) (lf 1941733) (lf 1941733)) (node (lf 3539321) (lf 936856486981271620) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4899086345) (lf 126451891093515) (lf 4899086345) (lf 4899086345)) (node (lf 62126769446957) (lf 8043744286519220420662) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 1130512367248523272) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 1130534363252768862) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 963856087936303132) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1035951066443415610) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 1130534358286712852) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 972878683977744396) (lf 3178785) (lf 3178785))) (node (node (lf 999903581619568790) (lf 1080958476085788716) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161600707) (lf 8043744296414825070664) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 1130534359092019232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 7969849211738563002400) (lf 3342667) (lf 3342667))) (node (node (lf 12416508069) (lf 98963160727604) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013001) (lf 8855464093750886432854) (lf 119311039013001) (lf 119311039013001)) (node (lf 110620845065368920025317422) (lf 1130512369932877872) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026906483658555403) (lf 8781541996272953114686) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 548869) (lf 1035927976698888203) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1026919679140855860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513093) (lf 8486529217773582450784) (lf 15906513093) (lf 15906513093)) (node (lf 1085498367919390896) (lf 134704671424600) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385035) (lf 8264952078723155656732) (lf 385035) (lf 385035)) (node (lf 12282405043) (lf 1035927976967716918) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 1130494775330652172) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323008520) (lf 8486529180390187106332) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12685058221) (lf 8855337980866691924032) (lf 12685058221) (lf 12685058221)) (node (lf 15101321435) (lf 1103496267982045206) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 828759098391920660) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1080958476085968940) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1035937873511891016) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 1103512761596231716) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539301) (lf 972878685722574886) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106663500726404) (lf 109956800512011) (lf 106663500726404) (lf 106663500726404)) (node (lf 1351106279510409228) (lf 1080963973643714614) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1080990361923174502) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1130514570298343492) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 819740902141902876) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 109956800512058) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 1130517865075179532) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 7969885227341442498568) (lf 3211529) (lf 3211529))) (node (node (lf 2214830107) (lf 819749695819005996) (lf 2214830107) (lf 2214830107)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490649) (lf 1130512368456482842) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 6493992586751244533782) (lf 3522871) (lf 3522871))) (node (node (lf 10773348927599370608644) (lf 1026919677798334516) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453701) (lf 119854821228628) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361844068073572) (lf 1103500667102363686) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3457393) (lf 936849889374634032) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 1026943867054456839) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 8412616117599299239990) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130494775062216712) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 1130522267282505802) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556941829) (lf 8412580074508629049372) (lf 3556941829) (lf 3556941829)) (node (lf 11437512780695877238806) (lf 8053751866) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564376776) (lf 138001058529300) (lf 14564376776) (lf 14564376776)) (node (lf 3326223) (lf 7969660049559096819724) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 8486367059599694495788) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602263833815416992) (lf 1035933475465379904) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 1130507970812559392) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 972878684917268506) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 8043681235024925491252) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 8265123247394833252438) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 1130517867088445482) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359103) (lf 1071965575314260038) (lf 3359103) (lf 3359103)))) (node (node (node (lf 106507) (lf 131949449314315) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 963870383869182006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105589) (lf 7010429355525432049672) (lf 2105589) (lf 2105589))) (node (node (lf 14429642899) (lf 1035913683047972892) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1035953265466703930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 1103472078725873686) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 828744804740546580) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 8855401020266358947884) (lf 4362346513) (lf 4362346513)) (node (lf 8338874188302428700867) (lf 963880279473832008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1130496975964553252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293521) (lf 7969930276531855818784) (lf 3293521) (lf 3293521))) (node (node (lf 12416508041) (lf 8265105214304626065460) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211819656) (lf 1080981565830152278) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1966319) (lf 1130517867491098672) (lf 1966319) (lf 1966319)) (node (lf 85769960259591) (lf 8781587032269226901566) (lf 85769960259591) (lf 85769960259591))))) (node (node (node (node (lf 286731) (lf 125351036928011) (lf 286731) (lf 286731)) (node (lf 11544125602) (lf 1080962874132480052) (lf 11544125602) (lf 11544125602)) (node (lf 114362766885004) (lf 1035951066711900256) (lf 114362766885004) (lf 114362766885004)) (node (lf 974947) (lf 134706147819630) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 8855247889082935050268) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 100063612059702) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1130500272888872972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 999900281473581064) (lf 3252619) (lf 3252619))) (node (node (lf 10404224881745549475850) (lf 8855473069064303984668) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564735) (lf 1008911876090396736) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1103503964563554326) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 972878684514615316) (lf 3260721) (lf 3260721))) (node (node (lf 15235080355) (lf 819754093865517108) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 981902372551442516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720617126) (lf 1130500274633703462) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3228009) (lf 8191327237512327004198) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483101701) (lf 109959216431115) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 7896071254737473241142) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 1103458883646619656) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056403) (lf 1103512763743715396) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 981870486714007580) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1026930672914726970) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 1103464382010146836) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))) (node (node (lf 1946329101) (lf 8855256905078282829868) (lf 1946329101) (lf 1946329101)) (node (lf 106115691421857) (lf 981890279936835648) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 1130534358689366042) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 7010528442413815775254) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 98964100038708) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 1080987063388209236) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 8781505959779352690736) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 123153356161031) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 963870381587464246) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 1130522267685158992) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 900805693018800156) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 1080981565829988410) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087627) (lf 1130511268542185492) (lf 6376087627) (lf 6376087627)) (node (lf 3424537) (lf 6272568601973985820684) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 8486403088396713525292) (lf 1564833) (lf 1564833)) (node (lf 5033746499) (lf 963880277192114248) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130512368859136032) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 8781415878990712094752) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109417990) (lf 900818888634728500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 8855419057754612645974) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211047) (lf 1130534359763107882) (lf 7584211047) (lf 7584211047)) (node (lf 3473791) (lf 999917876880851032) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155085) (lf 7895981168451274506268) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 981884781439172662) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151126) (lf 1130525561388253192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 828744803935240200) (lf 2007229) (lf 2007229))) (node (node (lf 2214780949) (lf 8412679153700431380508) (lf 2214780949) (lf 2214780949)) (node (lf 12953526453) (lf 126450951569466) (lf 12953526453) (lf 12953526453)) (node (lf 794653) (lf 1103475377260806166) (lf 794653) (lf 794653)) (node (lf 3227943) (lf 828747003763834900) (lf 3227943) (lf 3227943))) (node (node (lf 15100813469) (lf 981879283881033772) (lf 15100813469) (lf 15100813469)) (node (lf 11953940559313576148996) (lf 8855419050058031251528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 138001058660388) (lf 7449927751) (lf 7449927751)) (node (lf 3408215) (lf 7969786163542802956324) (lf 3408215) (lf 3408215))) (node (node (lf 12416589961) (lf 8265123228703135580212) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 8486511200076538052698) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211025) (lf 1130525564072607792) (lf 7584211025) (lf 7584211025)) (node (lf 94566053412875) (lf 7674737355146901635140) (lf 94566053412875) (lf 94566053412875))))) (node (node (node (node (lf 548899) (lf 8053538823) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 900819985864540214) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 123153356243040) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 7379517370382741323804) (lf 2214731785) (lf 2214731785)) (node (lf 1387137825643986964) (lf 963875879145439290) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7674701293364533772296) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 1080949680529866780) (lf 10537361555) (lf 10537361555)) (node (lf 4362592303) (lf 1080969471202066496) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 1130491477735243802) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 7674701299961603538964) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 8486322028001467220020) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 117654858416212) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 1130507971215212582) (lf 6913040457) (lf 6913040457)) (node (lf 3391851) (lf 972878685991010346) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 125351037141003) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 8486367065097252634678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948553) (lf 1103464381204840456) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 1130517868967493702) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 85769020981276) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 109959216431162) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1130491477332590612) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 6272559594774731063308) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 981879282807029804) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744801) (lf 8855446067257749012544) (lf 141300197744801) (lf 141300197744801)) (node (lf 1013431976446263456) (lf 1130494776672829472) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 972878684648833046) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 8265006135112823734324) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 1080989262411497556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 138001058709546) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408249) (lf 891817192172601406) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 125352379449351) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1035927976699134006) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 1130507969201946632) (lf 5973385285) (lf 5973385285)) (node (lf 16577650871) (lf 1103503968992739416) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966046916740) (lf 8486403079600620503068) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015642841239) (lf 1035947767908483130) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905995) (lf 1103500665894404116) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 1826971) (lf 981879282807242796) (lf 1826971) (lf 1826971)) (node (lf 13624713411) (lf 1035937872303784008) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103500666699710496) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 999900283084193824) (lf 3162443) (lf 3162443))) (node (node (lf 15503646887) (lf 981883680853753908) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125705) (lf 1008923971389489238) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960527) (lf 1130507971886301232) (lf 7449960527) (lf 7449960527)) (node (lf 810733698323546123) (lf 7969876249829001691198) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 10537246853) (lf 8855211860285916020764) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 8486511180285328752694) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1130484879725854732) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652382) (lf 828750301493461000) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972959255) (lf 8412697168098940895260) (lf 5972959255) (lf 5972959255)) (node (lf 32439015923739) (lf 8053932090) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 134702523662358) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7231844334202947633172) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1008900882584829996) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 8855446071655795523656) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563297027211302) (lf 1130511269615927332) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244383) (lf 828755801064947750) (lf 3244383) (lf 3244383))) (node (node (lf 101166211170440) (lf 8412724202890844700724) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385788735498) (lf 8855464095949909688410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 138001461477438) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1080962874132037639) (lf 8191291226307494019142) (lf 1080962874132037639) (lf 1080962874132037639)))))) (node (node (node (node (node (lf 90117) (lf 1008906378532012043) (lf 8191327257303536304202) (lf 90117)) (node (lf 58827831877675) (lf 8486529193584326639668) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027415693) (lf 1080983764853407834) (lf 14027415693) (lf 14027415693)) (node (lf 141303419117745) (lf 138002266783818) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 139271) (lf 7379508363183486566428) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 1026920777712959542) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1103472078054785036) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952513) (lf 7010528434717234380808) (lf 17248952513) (lf 17248952513))) (node (node (lf 5972959241) (lf 8486511165991677591580) (lf 5972959241) (lf 5972959241)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1103490770423824406) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 6494019607249497178132) (lf 3375405) (lf 3375405))) (node (node (lf 87650737709102135901454371) (lf 1035922479409578028) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369543813) (lf 1026930674257133640) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941351) (lf 1103496268921569316) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 891813892429758502) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 1080969471201902599) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 1026920777309962294) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1080989262411546724) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1130534361105285182) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 8486322014807327686684) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 105560230330426) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 1103492968776024076) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 819749694074175532) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8855401031261475225664) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 138001058578458) (lf 6510223393) (lf 6510223393)) (node (lf 3408183) (lf 7231844335302459260950) (lf 3408183) (lf 3408183))) (node (node (lf 10773348927599370608674) (lf 98961684119604) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 126458200129735) (lf 1035947767908483156) (lf 126458200129735) (lf 126458200129735)) (node (lf 7584129097) (lf 1130514568285077542) (lf 7584129097) (lf 7584129097)) (node (lf 3309935) (lf 8781505956480817807402) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 8053751819) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 7896107283534492270646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1103472077786349576) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 1103496271471706186) (lf 991351) (lf 991351))) (node (node (lf 3556941843) (lf 7896071240443822080028) (lf 3556941843) (lf 3556941843)) (node (lf 11437260579116744491030) (lf 126450682986554) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159866687688) (lf 1103478675661520916) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244303) (lf 7305577262904345001996) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 8043645201829859950636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595545760) (lf 1026926276210622528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 134702523744288) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 8781650060673777647638) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565637) (lf 864790092555223092) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 131948912394324) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1130512369530224682) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 972885284000301124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 131948912394251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 8265105215404137693238) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 1103492968507588616) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 5460866824533992112136) (lf 2105595) (lf 2105595))) (node (node (lf 47832446984211) (lf 981870486714220572) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 123152416636986) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1130488178931875862) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277089) (lf 7969849200743446724620) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 94566053740588) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8265105225299742343240) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1103473179177041956) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 8781532972581023940640) (lf 3178833) (lf 3178833))) (node (node (lf 11208532105) (lf 1080962874132299828) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819716) (lf 1026938370838528086) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16108085478) (lf 1103492971191943216) (lf 16108085478) (lf 16108085478)) (node (lf 1035913683047514123) (lf 7969903271426765963326) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 286727) (lf 100063611633675) (lf 286727) (lf 286727)) (node (lf 90068884532267570048622602) (lf 1035926877456089140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027366541) (lf 1026943867457142880) (lf 14027366541) (lf 14027366541)) (node (lf 9445818464107209818288) (lf 138003206307928) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647175) (lf 8412526031313100505116) (lf 647175) (lf 647175)) (node (lf 12148170915) (lf 8855473083357955145782) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1103475376589717516) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1026906484061798428) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 900825486644019264) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1130517865746268182) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 7010555462912068419604) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 94566053920812) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1080973869248757832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 1130534359360454692) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 999900283486847014) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 1026930672914726919) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 100063611666486) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 126451891126374) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1103496271069052996) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 864776894657544220) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 963880277192015930) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 1130525561656688652) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 7969930263337716285448) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 8043600165833586163756) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 8486484164185122619456) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 1130514567479771162) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 7010501420816051503126) (lf 3359035) (lf 3359035))) (node (node (lf 11611185315) (lf 1035926877187293236) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1026943867054456916) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445350457416) (lf 1103503965637296166) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3482023) (lf 972878686393663536) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 1026943867054456843) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 8486403093894271664182) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1103475376321282056) (lf 14430134467) (lf 14430134467)) (node (lf 974951) (lf 1130525565817438282) (lf 974951) (lf 974951))) (node (node (lf 5704687637) (lf 8486367050803601473564) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503480342) (lf 981902372551442490) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159866687688) (lf 1103486372243030036) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413179532) (lf 864785693569187884) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1597507) (lf 1080969471202246720) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 1103489671583268896) (lf 7181459523) (lf 7181459523)) (node (lf 3342661) (lf 8191327230915257237530) (lf 3342661) (lf 3342661))) (node (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416009) (lf 8412697199984778100822) (lf 5436416009) (lf 5436416009)) (node (lf 7584211051) (lf 1103500667370799146) (lf 7584211051) (lf 7584211051)) (node (lf 3383707) (lf 972888582535184458) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 6715389547731715719196) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 8265123229802647207990) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470487) (lf 1103500665089097736) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105581) (lf 7674512142180183867400) (lf 2105581) (lf 2105581))) (node (node (lf 118209782145171) (lf 1080949679992766492) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 125351439925306) (lf 106115288719541) (lf 106115288719541)) (node (lf 745557) (lf 1130493676490096662) (lf 745557) (lf 745557)) (node (lf 3227941) (lf 7010438369321756573716) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 963864886311043116) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1103478676735262756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673))) (node (node (lf 12416589989) (lf 8412679166894570913844) (lf 12416589989) (lf 12416589989)) (node (lf 972891882211803272) (lf 117655798104150) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16108085478) (lf 1103500667773452336) (lf 16108085478) (lf 16108085478)) (node (lf 85769960259595) (lf 8191327250706466537534) (lf 85769960259595) (lf 85769960259595))))) (node (node (node (node (lf 548875) (lf 126450682773515) (lf 548875) (lf 548875)) (node (lf 1409195) (lf 98964100431924) (lf 1409195) (lf 1409195)) (node (lf 129756332376204) (lf 8855473106447699329120) (lf 129756332376204) (lf 129756332376204)) (node (lf 974899) (lf 138004682702958) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 810733702887145500) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1080963974181027894) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 134702523580428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 1071957875511640072) (lf 3285391) (lf 3285391))) (node (node (lf 10404368996933625331722) (lf 1035913684256079900) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356244535) (lf 1026926274868314176) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 1130525562327777302) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 999900282278887444) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 8043600170231632674868) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1008923970718318676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 134702523793446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 7010555475006696325162) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 123151745449991) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 8043645207327418089526) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078771728) (lf 1130480481410842632) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 1008892084880883740) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1035937872303685690) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 1130485979774369812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 819749698234925100) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 8412724209487914467392) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441441) (lf 1103472079396962336) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522875) (lf 8781415873493153955862) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436579) (lf 7379562419573154644020) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 123153356161108) (lf 5436416071) (lf 5436416071)) (node (lf 1630363545429098570) (lf 1103478677137915946) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539315) (lf 7969930285327948841008) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7231862348606289805445) (lf 123153356161035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243495) (lf 981884780365381686) (lf 4228243495) (lf 4228243495)) (node (lf 981902380672499858) (lf 134702523547656) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 1130525566220091472) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 8043681221830785957916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505339063) (lf 117655797940282) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087579) (lf 1103490770289606676) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 6493929530858903093260) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 8855337969871575646252) (lf 1826977) (lf 1826977)) (node (lf 5570650179) (lf 981894675970031688) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1130514567882424352) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7010555469509138186272) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 8855337974269622157364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 981902374564741206) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 134702523875376) (lf 7584211023) (lf 7584211023)) (node (lf 3506559) (lf 1071975470918910040) (lf 3506559) (lf 3506559)))) (node (node (node (lf 80999653353768227677749252) (lf 8043555121041219354652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 8855419040162426601526) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511405016791359471638) (lf 1103512759717183496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1941693) (lf 7010438362724686807048) (lf 1941693) (lf 1941693))) (node (node (lf 1543675913) (lf 8855401011470265925660) (lf 1543675913) (lf 1543675913)) (node (lf 105565532897460) (lf 1080990361923141690) (lf 105565532897460) (lf 105565532897460)) (node (lf 696349) (lf 1130496975025029142) (lf 696349) (lf 696349)) (node (lf 3260711) (lf 7010456383720266088468) (lf 3260711) (lf 3260711))) (node (node (lf 15101075617) (lf 981879284820557868) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 981894677983346760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1103486373316771876) (lf 7449927719) (lf 7449927719)) (node (lf 3490135) (lf 855785095276511268) (lf 3490135) (lf 3490135))) (node (node (lf 828759099600830600) (lf 981883681927544884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500754599946) (lf 1008926170412744794) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210993) (lf 1103512762401538096) (lf 7584210993) (lf 7584210993)) (node (lf 1026919677798285319) (lf 7969885260326791331908) (lf 1026919677798285319) (lf 1026919677798285319))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053538827) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 100061195747382) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1080987063925211232) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 1103496270666399806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 819740899725983772) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 981890277923356730) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348821) (lf 1103489670241091596) (lf 53332287348821) (lf 53332287348821)) (node (lf 3416479) (lf 7969849198544423469064) (lf 3416479) (lf 3416479))) (node (node (lf 14698127515) (lf 7379508371979579588652) (lf 14698127515) (lf 14698127515)) (node (lf 4228341815) (lf 105561170018368) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1130493676758532122) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 7969849205141493235732) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338083) (lf 819754095341912116) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 1080981565829988436) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121098343) (lf 1103489671985922086) (lf 8121098343) (lf 8121098343)) (node (lf 3441003) (lf 1071957877793341482) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 126450682986507) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 864791191127326774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16175079633) (lf 1130485978969063432) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056518695862450) (lf 1103500669249847366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1080949679992553500) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 117653516222522) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 1103472078591655956) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 6493920523659648335884) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 1026915279751823404) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171377) (lf 1008911877701107776) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909216) (lf 1103475377931894816) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375425) (lf 999900282413105174) (lf 3375425) (lf 3375425))) (node (node (lf 12148056197) (lf 8412580087702768582708) (lf 12148056197) (lf 12148056197)) (node (lf 4899528713) (lf 125352379449428) (lf 4899528713) (lf 4899528713)) (node (lf 16175177957) (lf 1130507971483648042) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 936853188446388286) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 125352379449355) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 100062672355382) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973385237) (lf 1103489669972656136) (lf 5973385237) (lf 5973385237)) (node (lf 135805122822326) (lf 1130525566756962392) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 98966516703364) (lf 900805694495195164) (lf 98966516703364) (lf 98966516703364)) (node (lf 105015642742935) (lf 119853881704506) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1103503964429336596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 1564823) (lf 1008900880974118956) (lf 1564823) (lf 1564823)) (node (lf 14161584323) (lf 109958277005384) (lf 14161584323) (lf 14161584323)) (node (lf 6778806309) (lf 1130522264463933472) (lf 6778806309) (lf 6778806309)) (node (lf 3195211) (lf 1071957877122252832) (lf 3195211) (lf 3195211))) (node (node (lf 127005875298467) (lf 1008905279020630068) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013061) (lf 8855446079352376918102) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960495) (lf 1103489672657010736) (lf 7449960495) (lf 7449960495)) (node (lf 85767544340487) (lf 8781532989073698357310) (lf 85767544340487) (lf 85767544340487)))) (node (node (node (lf 11610988677) (lf 774704905868115996) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 1008906379203444790) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1103464381473275916) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640652350) (lf 7010483398720960593928) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5972877321) (lf 981870487788011548) (lf 5972877321) (lf 5972877321)) (node (lf 1414164371814629418) (lf 131949449314362) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338139) (lf 138001058545686) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 7969714097152671875092) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 8486529189186280128556) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1008916275747618888) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 1103490771363348516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 828759099599880230) (lf 3277151) (lf 3277151))) (node (node (lf 101166882275464) (lf 8486511179185817124916) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698504387) (lf 1026940569861783642) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363537) (lf 134703329247300) (lf 141303419363537) (lf 141303419363537)) (node (lf 1080962874132037643) (lf 8781587036667273412678) (lf 1080962874132037643) (lf 1080962874132037643)))))) (node (node (node (node (node (lf 155653) (lf 1026920777309929479) (lf 8781623070961850581072) (lf 155653)) (node (lf 58827831894059) (lf 1026919678201331764) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624713357) (lf 119854821359706) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731837136) (lf 134704134553680) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 385041) (lf 810733700471226396) (lf 385041) (lf 385041)) (node (lf 3959840803) (lf 8855464076158700388406) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248821441) (lf 8781415865796572561416) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323024916) (lf 8855446047466539712540) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953559213) (lf 8412616123096857378880) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756520526) (lf 1130512368188047382) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440941) (lf 828755799856988180) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 1035937872572366920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 1103500666968145956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 909828290939273254) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 105561169854475) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458380) (lf 1035927976698921014) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 125352379498596) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1103490773510832196) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 819740901202378780) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1080969471201902650) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 1130514566540247052) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 8781532959386884407304) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 7084369473998944649260) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 963875881427320896) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130507970409906202) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 7969714098252183502870) (lf 3424567) (lf 3424567))) (node (node (lf 10773348923200854310916) (lf 981883680853540916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126458200121538) (lf 119853881704532) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121000009) (lf 1103496269055787046) (lf 8121000009) (lf 8121000009)) (node (lf 3375473) (lf 8191327239711350259754) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221568645) (lf 1080981565829988359) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 8043681236124437119030) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495))) (node (node (lf 3557007381) (lf 8043645193033766928412) (lf 3557007381) (lf 3557007381)) (node (lf 11437512784544503578662) (lf 7114227770) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159866687688) (lf 1130500273425743892) (lf 123159866687688) (lf 123159866687688)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228692) (lf 8265006130714777223212) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595480224) (lf 1035933474525855808) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181475939) (lf 138001058627616) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 900818887158333492) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899512329) (lf 8053932116) (lf 4899512329) (lf 4899512329)) (node (lf 1941677) (lf 1130514568553513002) (lf 1941677) (lf 1941677)) (node (lf 3219847) (lf 972886383511928902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490004101) (lf 8053932043) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 8486466144289054965814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 1130514566271811592) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056429) (lf 6493920521460625080328) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044238822162438) (lf 1008892084881096732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 1080987063388209210) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 1103469879702585366) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522851) (lf 8191327223218675843084) (lf 3522851) (lf 3522851))) (node (node (lf 4362346525) (lf 8043744281021662281772) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 8412679177889687191624) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 1130494776941264932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211601) (lf 7674737335355692335136) (lf 3211601) (lf 3211601))) (node (node (lf 12416589991) (lf 98964100251700) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 8855473100950141190230) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16108085478) (lf 1130514568956166192) (lf 16108085478) (lf 16108085478)) (node (lf 1080949679992307719) (lf 8781560010671462629438) (lf 1080949679992307719) (lf 1080949679992307719))))) (node (node (node (node (lf 548871) (lf 105557411708939) (lf 548871) (lf 548871)) (node (lf 90068884532267569981440010) (lf 8855473082258443518004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906513037) (lf 8855464099248444571744) (lf 15906513037) (lf 15906513037)) (node (lf 1153054011731607728) (lf 134705074077790) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 647215) (lf 8486313007608072929308) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 1035927977907241014) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1130496974353940492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 936849886690279432) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 8855464061865049227292) (lf 32437539397651) (lf 32437539397651)) (node (lf 12684992669) (lf 963875879145603136) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1103500666028621846) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 855785094202769428) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 1080958476622889004) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 109959216709704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 1130496976098770982) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178857) (lf 1071957877524906022) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 1026930672914726923) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 7379562420672666271798) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1080990362460094566) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1103500669115629636) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 900805692213379100) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 981894675969933370) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 1103512759985618956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 8191327221019652587528) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 8264961094718503436332) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 981890278997311552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 1130517866014703642) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 828753600967917590) (lf 3391803) (lf 3391803))) (node (node (lf 12148056227) (lf 98963160514612) (lf 12148056227) (lf 12148056227)) (node (lf 4899528773) (lf 1035951066443415636) (lf 4899528773) (lf 4899528773)) (node (lf 1621361844068073544) (lf 1130525563401519142) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3359091) (lf 1071957878195994672) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 1035951066443415563) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 8855337975369133785142) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 1130534361910591562) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 8855301932278463594524) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 1008923970718318650) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163400) (lf 1130507970007253012) (lf 15034163400) (lf 15034163400)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079))) (node (node (lf 1319067) (lf 864785694508711980) (lf 1319067) (lf 1319067)) (node (lf 4765294659) (lf 105561170198592) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130511269347491872) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 828753601639006240) (lf 3162439) (lf 3162439))) (node (node (lf 10847144907794593103878) (lf 8412616116499787612212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286921) (lf 8486484176279750525014) (lf 5973286921) (lf 5973286921)) (node (lf 62129856929871) (lf 1130525563669954602) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408255) (lf 972891881070067792) (lf 3408255) (lf 3408255)))) (node (node (node (lf 352267) (lf 7379472334386467536924) (lf 352267) (lf 352267)) (node (lf 11216124835161333678096) (lf 8412697182392592056374) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1130522262853320712) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 7969660047360073564168) (lf 2105533) (lf 2105533))) (node (node (lf 14429905047) (lf 85769960718364) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 1080989262411497530) (lf 12416639157) (lf 12416639157)) (node (lf 745501) (lf 1103473178237517846) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 7674521155976508391444) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516209168) (lf 8265123224305089069100) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042054213) (lf 8412697192288196706376) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 1130500274499485732) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391829) (lf 7969759141945038684196) (lf 3391829) (lf 3391829))) (node (node (lf 11879620745) (lf 8855401024664405458996) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 1080981566367072342) (lf 1663051) (lf 1663051)) (node (lf 1958118) (lf 1130522265537675312) (lf 1958118) (lf 1958118)) (node (lf 94561892663303) (lf 8781623061066245931070) (lf 94561892663303) (lf 94561892663303))))) (node (node (node (node (lf 286739) (lf 7114014727) (lf 286739) (lf 286739)) (node (lf 11544125602) (lf 1080962874669400116) (lf 11544125602) (lf 11544125602)) (node (lf 129755929673868) (lf 1035951067651424352) (lf 129755929673868) (lf 129755929673868)) (node (lf 811091) (lf 1130511271360757822) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 819740897981153308) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 900825483422728250) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798002144061472918) (lf 138001058463756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 7231979435594699227144) (lf 3293443) (lf 3293443))) (node (node (lf 10404369013426366930954) (lf 1080949679992946716) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4362592315) (lf 1035933474257272896) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 1103512760656707606) (lf 6510338129) (lf 6510338129)) (node (lf 3326257) (lf 1071957876316946452) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 1026938369496236116) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584145509) (lf 138001058676774) (lf 7584145509) (lf 7584145509)) (node (lf 3342697) (lf 7969786166841337839658) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 123151745449995) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 8265006136212335362102) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1103463281693196296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 1130514570432561222) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1026906483658801180) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 109958276907066) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 1130488178797658132) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 864785690750566444) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 8486511185782886891584) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345375905) (lf 1130493677161185312) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244351) (lf 7010555464011580047382) (lf 3244351) (lf 3244351))) (node (node (lf 12148121765) (lf 864790090139303988) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 1035953265466703956) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 1130500274902138922) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3252619) (lf 8191327243009885143088) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 1080989262411497479) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1008906378532257846) (lf 7449468967) (lf 7449468967)) (node (lf 5973385299) (lf 138001058430984) (lf 5973385299) (lf 5973385299)) (node (lf 16577781975) (lf 1103512764549021776) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 8265042150715703230492) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 1008926169741606970) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586635) (lf 1130512368053829652) (lf 6107586635) (lf 6107586635)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395))) (node (node (lf 1269911) (lf 900814491527741484) (lf 1269911) (lf 1269911)) (node (lf 6644392003) (lf 1008916274136907848) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 1103496268653133856) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 855785095008075808) (lf 3293511) (lf 3293511))) (node (node (lf 12282290339) (lf 900818889574252596) (lf 12282290339) (lf 12282290339)) (node (lf 119311039013063) (lf 8412724221582542372950) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960551) (lf 138001058758704) (lf 7449960551) (lf 7449960551)) (node (lf 3539327) (lf 7305793463174249873470) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9887580933094851559428) (lf 8412490002516081475612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174817457) (lf 981884782378696758) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215052822) (lf 1130534357481406472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058959936815292) (lf 7674521149379438624776) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5972877333) (lf 963856090218020892) (lf 5972877333) (lf 5972877333)) (node (lf 34638576115755) (lf 126451891093562) (lf 34638576115755) (lf 34638576115755)) (node (lf 1567305452923551772) (lf 1103478675795738646) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 3309863) (lf 828750302298767380) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 8412724198492798189612) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910847266820) (lf 8412724213885960978504) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6912794663) (lf 1130507971080994852) (lf 6912794663) (lf 6912794663)) (node (lf 3178845) (lf 7969849213937586257956) (lf 3178845) (lf 3178845))) (node (node (lf 101166882275492) (lf 8855419039062914973748) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328513094792527882) (lf 8855446081551400173658) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856716849) (lf 1130534360165761072) (lf 62129856716849) (lf 62129856716849)) (node (lf 1026919677798285323) (lf 7969930296323065118788) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 1204357) (lf 1035933474257109003) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 963870381587251254) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1035953265735155812) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1130517868430622782) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 8043600157037493141532) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740197) (lf 1008911876090232890) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 1130511268005314572) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 8781505937789120135176) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 8412526040109193527340) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935570990) (lf 8043744292016778559552) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332689952801) (lf 1130494776270176282) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 8781505944386189901844) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 8855256909476329340980) (lf 55528894275619) (lf 55528894275619)) (node (lf 117661167575234) (lf 117655797940308) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584145481) (lf 1130511269750145062) (lf 7584145481) (lf 7584145481)) (node (lf 3457387) (lf 7231979454286396899370) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 131948912214023) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 8855301946572114755638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 1130488177992351752) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007269) (lf 1130525565549002822) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 85769960505372) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 119852807913530) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 1130493676355878932) (lf 8120967257) (lf 8120967257)) (node (lf 3326221) (lf 828743704692031500) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 94565114003500) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 8486529200181396406336) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564843680) (lf 1130496975696117792) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 1071957876451164182) (lf 3408193) (lf 3408193))) (node (node (lf 15369412773) (lf 8486367063997741006900) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 126450951569492) (lf 5436416069) (lf 5436416069)) (node (lf 1974509) (lf 1103489672254357546) (lf 1974509) (lf 1974509)) (node (lf 3449251) (lf 972881985465417790) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 1080990361923141639) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 1080963973643927606) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147481) (lf 1103512765085892696) (lf 8121147481) (lf 8121147481))) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 119854821228602) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1130525562193559572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 7969759128750899150860) (lf 3293467) (lf 3293467))) (node (node (lf 1826967) (lf 1026915279752036396) (lf 1826967) (lf 1826967)) (node (lf 15235326147) (lf 1080973869248577608) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 1130525562998865952) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 7231979448788838760480) (lf 3260747) (lf 3260747))) (node (node (lf 126456052375714) (lf 1026919677798547508) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455598217) (lf 1008923972329013334) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927759) (lf 1130511270421233712) (lf 7449927759) (lf 7449927759)) (node (lf 85767544340491) (lf 7674737351848366751806) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 11611119757) (lf 6715425576528734748700) (lf 11611119757) (lf 11611119757)) (node (lf 3959857203) (lf 8855446061760190873654) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 1130485979237498892) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640521278) (lf 7231844327605877866504) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214764553) (lf 8855419025868775440412) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629402) (lf 900825484228100160) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338135) (lf 1130507970141470742) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 6272631656766815633428) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1026915280154820652) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 8486529204579442917448) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526567) (lf 1130512369127571492) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 7010555472807673069606) (lf 3318163) (lf 3318163))) (node (node (lf 101166882259080) (lf 1008905279691817012) (lf 101166882259080) (lf 101166882259080)) (node (lf 14631395522) (lf 1035947768177016922) (lf 14631395522) (lf 14631395522)) (node (lf 141303419363505) (lf 134703463465030) (lf 141303419363505) (lf 141303419363505)) (node (lf 98964099989515) (lf 8191327255104513048646) (lf 98964099989515) (lf 98964099989515)))))) (node (node (node (node (node (lf 286725) (lf 1026920777309929483) (lf 8781650096957661364312) (lf 286725)) (node (lf 90067113590792198824411146) (lf 8855464075059188760628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906463885) (lf 1080983765390327898) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837104) (lf 138002669437008) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647185) (lf 8043591149838238384156) (lf 647185) (lf 647185)) (node (lf 3959840787) (lf 1026920778652483638) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 1103473177566429196) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303352131776) (lf 7010555456314998652936) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1261056275651919880) (lf 1008892086491807772) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559197) (lf 8486403099391829803072) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195735) (lf 1130514567211335702) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457325) (lf 7010528441314304147476) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1035922480349102124) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8855473093253559795784) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1130525563267301412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 936849888703545382) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 109956800512007) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 100062672142390) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1080989262948466788) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 1130512371275055172) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 8855256896282189807644) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 105561169854522) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882121) (lf 1103496267310956556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 7674737322161552801800) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 7379517379178834346028) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 8265123235300205346880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179345) (lf 1130511268944838682) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473719) (lf 6272631657866327261206) (lf 3473719) (lf 3473719))) (node (node (lf 10773348927598900822020) (lf 1008905279020417076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 1080983764853276756) (lf 1646665) (lf 1646665)) (node (lf 8121098313) (lf 1130517866820010022) (lf 8121098313) (lf 8121098313)) (node (lf 3408241) (lf 855785096081817648) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 119854821228551) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 8265042165009354391606) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 1103473177297993736) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 1103500669518282826) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704491029) (lf 8265006121918684200988) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 131948912214074) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034163414) (lf 134702523645972) (lf 15034163414) (lf 15034163414)) (node (lf 3293455) (lf 7674512144379207122956) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413228684) (lf 8412580083304722071596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933327044768) (lf 8855473088855513284672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806307) (lf 1103486373048336416) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 828753601236353050) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113556504708) (lf 7896107282434980642868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 131949449314388) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 1103496269324222506) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 999907981276201030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13422895236) (lf 131949449314311) (lf 13422895236) (lf 13422895236)) (node (lf 11216124835161333678124) (lf 8855401025763917086774) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232775720983) (lf 1103496267042521096) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056381) (lf 828743704423596040) (lf 2056381) (lf 2056381))) (node (node (lf 12282159251) (lf 1026906483659014172) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 123153356161082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 1130491477466808342) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178789) (lf 6493929535256949604372) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 8265105209906579554348) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 8486466154184659615816) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 1103475378200330276) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244369) (lf 7969885240535582031904) (lf 3244369) (lf 3244369))) (node (node (lf 11879637129) (lf 8043744285419708792884) (lf 11879637129) (lf 11879637129)) (node (lf 972888033719779464) (lf 1035945570093285462) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16108085478) (lf 1103496269726875696) (lf 16108085478) (lf 16108085478)) (node (lf 1080949679992307723) (lf 7969930293024530235454) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 155659) (lf 125351036928007) (lf 155659) (lf 155659)) (node (lf 11544125602) (lf 1035926878395613236) (lf 11544125602) (lf 11544125602)) (node (lf 129756332376260) (lf 1026943868396666976) (lf 129756332376260) (lf 129756332376260)) (node (lf 1153054011597390000) (lf 138003608961118) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 9961593105863934033926) (lf 810733701947621404) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12282388643) (lf 1080963973644107830) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 1103478675124649996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1026906485001322524) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044384964764) (lf 981890277923520576) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123160269373654) (lf 1130522263792844822) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244337) (lf 936849887495585812) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 7379517383576880857140) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1080973869785677896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108012517094375590) (lf 1103478676869480486) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211625) (lf 7969849215037097885734) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 109959216431111) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 864791189650931766) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 131949449314410) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 85767544586268) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1008916274136809530) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 1130534357749841932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449))) (node (node (lf 2214830101) (lf 819749697295401004) (lf 2214830101) (lf 2214830101)) (node (lf 175926222913568) (lf 8855419045659984740416) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441489) (lf 1130525562596212762) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440955) (lf 6494019608349008805910) (lf 3440955) (lf 3440955))) (node (node (lf 15369281699) (lf 1080962874132086836) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 123152416637012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361844068057160) (lf 1103512761730449446) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3391859) (lf 7969849220534656024624) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 1080987063388209159) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 900819989085880374) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 1103500669920936016) (lf 974903) (lf 974903))) (node (node (lf 99516339626131) (lf 864776898415689756) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 1026938369496236090) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 6051207673089068548108) (lf 3293463) (lf 3293463))) (node (node (lf 1319063) (lf 900814489111822380) (lf 1319063) (lf 1319063)) (node (lf 5033730115) (lf 1080969471739166784) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1103490771094913056) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 7010528447911373914144) (lf 3211591) (lf 3211591))) (node (node (lf 10847144912192639614982) (lf 8486403092794760036404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 981902373625217110) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 1103512761998884906) (lf 62129856929839) (lf 62129856929839)) (node (lf 3441023) (lf 1071971072872398928) (lf 3441023) (lf 3441023)))) (node (node (node (lf 614411) (lf 774704903452196892) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 8486484158687564480566) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 1103503963624030216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 6493929528659879837704) (lf 2007277) (lf 2007277))) (node (node (lf 117659959222418) (lf 8265105201110486532124) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953526455) (lf 125352379449402) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 1130494776001740822) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 7969669061156398088212) (lf 3211559) (lf 3211559))) (node (node (lf 12953329821) (lf 8412697176895033917484) (lf 12953329821) (lf 12953329821)) (node (lf 11953868501719538221060) (lf 981894677043822664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 134702523777060) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7010555471708161441828) (lf 3359063) (lf 3359063))) (node (node (lf 12416491657) (lf 963869284357554228) (lf 12416491657) (lf 12416491657)) (node (lf 58829979639883) (lf 8412724223781565628506) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1103503966308384816) (lf 1974385) (lf 1974385)) (node (lf 981879282806915079) (lf 8781650082664010203198) (lf 981879282806915079) (lf 981879282806915079))))) (node (node (node (node (lf 548883) (lf 7114014731) (lf 548883) (lf 548883)) (node (lf 1400994) (lf 864791188308705334) (lf 1400994) (lf 1400994)) (node (lf 129756332327052) (lf 1080987063388291168) (lf 129756332327052) (lf 129756332327052)) (node (lf 811059) (lf 1130512370872401982) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 7084369465202851627036) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 105558753935418) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 1103486371706159116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 7305766411889671651336) (lf 3318163) (lf 3318163))) (node (node (lf 10404369013426299748362) (lf 85769960898588) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4362592311) (lf 105560230494272) (lf 4362592311) (lf 4362592311)) (node (lf 6510338081) (lf 1130534358420930582) (lf 6510338081) (lf 6510338081)) (node (lf 3375413) (lf 7231979442191768993812) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 8412535051706494795828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1035945568885194836) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121016421) (lf 1103486373450989606) (lf 8121016421) (lf 8121016421)) (node (lf 3359083) (lf 855785095679164458) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 125351037140999) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 8412580088802280210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1130484879457419272) (lf 15101206729) (lf 15101206729)) (node (lf 1859763) (lf 1103496271203270726) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1035913683047759900) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1080973869248479290) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901717) (lf 1103469879568367636) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 900814488306401324) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1008911876761583680) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564909264) (lf 1103473178908606496) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277119) (lf 855785094336987158) (lf 3277119) (lf 3277119))) (node (node (lf 11611185285) (lf 7896071253637961613364) (lf 11611185285) (lf 11611185285)) (node (lf 5973286983) (lf 125351439925332) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545428901930) (lf 134702523826218) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375481) (lf 8781623053369664536624) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 1080989262411497483) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 1026920777310175286) (lf 7449600047) (lf 7449600047)) (node (lf 5704933397) (lf 1103486371437723656) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 1130534362313244752) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703378) (lf 8412616103305648078876) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802102669463) (lf 1026940568519524410) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107521051) (lf 1103496267847827476) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 7010483400919983849484) (lf 3195163) (lf 3195163))) (node (node (lf 1564827) (lf 963864884029325356) (lf 1564827) (lf 1564827)) (node (lf 13356277955) (lf 1026930672914825288) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1130517866417356832) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 972878685319921696) (lf 3342663) (lf 3342663))) (node (node (lf 15503515811) (lf 963869282075836468) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 8486511197877514797142) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833871) (lf 1103486374122078256) (lf 61030076833871) (lf 61030076833871)) (node (lf 810733698323546119) (lf 7674728344649111994430) (lf 810733698323546119) (lf 810733698323546119)))) (node (node (node (lf 9887652990688889487364) (lf 8486276978811053899804) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131954281685164) (lf 8412724203990356328502) (lf 131954281685164) (lf 131954281685164)) (node (lf 119311441748167) (lf 1103463281961631756) (lf 119311441748167) (lf 119311441748167)) (node (lf 7449862207) (lf 7969669054559328321544) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214780937) (lf 8265123215508996046876) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 131948912394298) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1130500273559961622) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7010483405318030360596) (lf 3326247) (lf 3326247))) (node (node (lf 123158188531868) (lf 8855446056262632734764) (lf 123158188531868) (lf 123158188531868)) (node (lf 13490495683) (lf 8486511190180933402696) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 1103489671851704356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 8781505953182282924068) (lf 3211615) (lf 3211615))) (node (node (lf 96768164659336) (lf 981883682867068980) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175328519692063694858) (lf 1008926171352268890) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7583965233) (lf 134702926594110) (lf 7583965233) (lf 7583965233)) (node (lf 1035926877187244043) (lf 7969930297422576746566) (lf 1035926877187244043) (lf 1035926877187244043))))) (node (node (node (node (lf 1335429) (lf 105560230330375) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 981884780365168694) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8855473108646722584676) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1130522266477199422) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 8264961085922410414108) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 1026926274868150330) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 1103490769752735756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3482023) (lf 7305793433487435923464) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 8486313016404165951532) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 8265105220901695832128) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 1130496975293464602) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 828750302432985110) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 819754096281436212) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457260597442) (lf 1008926169741606996) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121016393) (lf 1103490771497566246) (lf 8121016393) (lf 8121016393)) (node (lf 3539307) (lf 7674701312056231444522) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9463472261) (lf 131948912214027) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 864791192066850870) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429430984) (lf 1103469878763061256) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007221) (lf 1103512763877933126) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 7379562406379015110684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161687) (lf 123151745450042) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901705) (lf 1103473178103300116) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 7010429357724455305228) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638221) (lf 94566053527596) (lf 103914654638221) (lf 103914654638221)) (node (lf 7121298999747529801888) (lf 1026926275271098432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214162190496) (lf 1103478676466827296) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440961) (lf 7969849206241004863510) (lf 3440961) (lf 3440961))) (node (node (lf 15369281669) (lf 864790091615698996) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 1080990361923141716) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 1130511270018580522) (lf 16175177901) (lf 16175177901)) (node (lf 3506553) (lf 1071961177267748926) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1140924421) (lf 1080990361923141643) (lf 1140924421) (lf 1140924421)) (node (lf 35737416605713) (lf 100063611879478) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704818709) (lf 1103490769484300296) (lf 5704818709) (lf 5704818709)) (node (lf 206716307161176) (lf 1130534362850115672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3691175955) (lf 900805695434719260) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 1026943867054456890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 1103512760522489876) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 7969786150348663422988) (lf 3326235) (lf 3326235))) (node (node (lf 1827007) (lf 1035922479140995116) (lf 1827007) (lf 1827007)) (node (lf 13624729795) (lf 109959216529480) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1103512761327796256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293515) (lf 7674701306558673305632) (lf 3293515) (lf 3293515))) (node (node (lf 11879637157) (lf 1035926877187506228) (lf 11879637157) (lf 11879637157)) (node (lf 119310502109321) (lf 8486529212276024311894) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927727) (lf 1103490772168654896) (lf 7449927727) (lf 7449927727)) (node (lf 1026906483658555399) (lf 7969885257028256448574) (lf 1026906483658555399) (lf 1026906483658555399)))) (node (node (node (lf 94568470126724) (lf 810733698726395932) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187619) (lf 1008906380142968886) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881943) (lf 1130488178260787212) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014103650366) (lf 7969714090555602108424) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972959253) (lf 981870488727535644) (lf 5972959253) (lf 5972959253)) (node (lf 1414164371814563866) (lf 7896107289032050409536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087639) (lf 1103489670912180246) (lf 6376087639) (lf 6376087639)) (node (lf 3260715) (lf 6493992585651732906004) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 8855464070661142249516) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 1026930673317609544) (lf 13490495621) (lf 13490495621)) (node (lf 127008828350631) (lf 1103492970386636836) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 8855473103149164445786) (lf 14027415749) (lf 14027415749)) (node (lf 132507191877809) (lf 138001998348358) (lf 132507191877809) (lf 132507191877809)) (node (lf 864791188308672523) (lf 8781623065464292442182) (lf 864791188308672523) (lf 864791188308672523)))))))
set_option maxRecDepth 524288 in
private def p39845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e0ad8151010633ac69a80f71ae207a462249718246049403f80471979020e0a8815b0106350467b80f718a207a46ea4083840a432c84190d102fa0944036815102ae056c0af86670cca08ec330862f0c4e086c0418971059e0c840ee832304ca1624385904d0d121be410485b11a0e015c8544971a1a6020e041809f014625c46ab84031aa5434e128806d21a61c2c34486bf19f6383c02b842b011d434e12882690bea33ec703805712e2100c70150d182a2055c0ad815f1b6a347c6798dcd1a7a092c03580570856027c04786bf0d121c2c6dc824b059e0c8419190cf8be609b2864c7a10db525c6128806d0cc210942d8897104121bec34686c1011e027c68c84dd1ab9420e0ab8027003e199c33290cb04760814331866103aa075c190832300fe057c0ad815102460ff41a481e90c0e420c8648cf719d6338c6838d13043616c426e8970a193015c85485b1219226242e88982a19316c433090c90436346c6c384dd0be6300a864cd4101ee3142841d08319e535e66bc8c45075e35f2854c25100da37946c08d531c96086c04f842b2129420e69e8db51a3e37346e2809f049601ac055842b09ba0032102c6670cca081484190a92192433611d90cb831a085a864d0a92186384a863c17d00da102c2018e331c9a00f41a7801aa18b15bc1c950c3866642ee1678320a15336c48618df5218a081485d822d1ba20934036805902be3984845808f0d861a443789097057242a2862d0c31bea05446b0809918ea056c86290a9a1520c82862c6330c4e07c417250c3a106362c6d8817b040a08640ab8d3100d6430c860809f02a23582861d08b02be3982860c24700b2023c84a86c306461a4419086f10572072a841d0bb040a086411782311ba237d4036824502be056c0a88e611a2e35848458057013e023c36186910de2420c6d89095212e0c8c15c8320a10742ec102822f1ba201b41188df5048a057c730908b02b6345c02b81511ac2027c04786bf0d121c2c10c82650646420c19047ef8fde1bb284dd0952116426a85fc7c30dd942ee10290b902a235843338665217609040ad8d1701ee07b463a50bd8f8a1b5a85dccaf040a42e40a88d61012601a410c86610456085c6c58027006a055c698812700e61acc34486d502be056c1fe8e611a2e393405584dd022542e63338665216f08fc85ac2432167061c10b474d8f861d3227cc41b00b6023c35f86c30d121a443b18751085e13e41c550b1811e1d7636b86938f8a1b02006c1130dae1b6c34686930d821d74047800d07e508161028e12a15f1b6c3d0875c840b05446b082051bea0ccc19082d11a2e07c407b8c74840b084c6e882050436362c6b081ef18ea056c856c0f71a2d42ae36688718f421bca3f7c7c30d4d081643886610fde084c6e886310c4e057c0ad815702a2398468b8d3101560814726904d1c82125c2368964a1530ccc70950a79cae100c65750a58d2e1bd2851c1750a7921c633386630cc218c4313815f02b6055c0a88e611a62358427f84fb09ba423c726904d092e21c44b38147080614f2850d04d092d427e3e687998f8e1e6284ec6f5011e1a5c363509b82a6398284cc2d1066a0c8284bc17f039542561329093811e424638587c30d7d21ce33080a304ca1c2c34486bf011e106420d87a8840b34c46b0908f211601ac333866109ba25c449c820510e6044c0a386d70db61a3434986c10eba0fcc047834f014238cc2058e56a11f048c092812719c232bc846c04700fd422e330842708461ea6720904d1c991a7e34f87a8a11318bc31381d90b15421e4b184eb12e542160de8f68a1070b3c7095061886e1812394c5ed0c0d1a8e351872883234184395418f831e064431d5081a0da1a9635287c8a0ff190c33e505da0ba1caa83ec27d20f7197c14b90798f7241de3e38718a0e718fc839469d8f761a7439f83288d4b1a943db865ea0eb0c2c33a507385120ac2838c6430cbd06260c48028a0df1a9439d506d8c9e19f2835c16b065541a6352873b0655419e19582c720cb1cec390c7cb0e411c6e38d832b0d3a1cfa831c7c920c31f2c38b505f84f60a5a3d8c0e1058d1b4e3d8861a8d431a84369505d8f961eda82dc1750a7d416634e8725058d1dbe3e5876ea0af1ef438d5055804600942ab50538c5e188480e505184c605a4197504f8c9e0c5c162503d883617dc81e504d86be0ff27b4c63f05e20c0c1574f659eca3d9c1d98f689ecb0f1c1db8f64a097412c75583b31d51412e1e383b71d4d00060038001048e0734824c269208f1bb43e1870aa08b0c1433a5043873e19541ce418b8f421b320c4c189031618ea247c655073e123a820c3e100cd114e05a8452a07f18a431a8490a07b002400083b3071640d681a8430a0770f7c033503982a640c281bc0af01a940d63a690338f861d8a24ac4950c56123a29ac5350ce940c663284dd18e140be31f81bd0ad940b61e7902b86ae0e7a814c3d7073d409e1ee8066a04b0f5c1ce50238896113431c8623055e06ce0e281b3005140861868674a03f18c4311901d860e19d280dc18d041d1e0e3e38782a033161480440bd816a02f40a250178cf640563db90138f961f22808c6470956197a807d00f1762127c5ed500f894612bc5cd500d8c92197a2e7c65f0c260a522e6c5cd0b9e023a805c28306260bea804c18d03b9) (ReplayFast.packedGroup 6 0x450c84951478d36015c8a38d3d1aba354412284272125451e02b9145048a424c8a180f718e1451607b8c4ca287109c2118c61223a38d289dc6610c5e189c6778d8d1a7236b42c78057048a027c82690930846368a344c42708461a2265ad13b196a31e40928c7e996b04b40938cb4a27732e468c812b190144de04f8c80a24b44ec89781510392084c3178627226e0254051809f0bda32046ab91250b1d32f665e80f119d544ee897815104261a6c89bc24703920164317862702be17b42f485ef02ae163c86b8387226e424c86a84231b9944de12380590bda17a42b785ef209243c2897c2590101446e13e911a8d2f1a5c89b8c8ca23b198482690e181ee341286ac6611b8a41346e14d69a25a00b403a485f8f6a1bc234bc221043a35a2348c7b50d551a266d1904d1b41022e02b808f21c20392040c083040a198431786270102056c348808b1b4633bc897904d0b2636848a18d8d00da10a402b824b0cca198c30385f30ae24474849408b82b6020c34b913b0d22056c102808101061994331862f0c4e022c0f786070b161a246838c6501ee05446a9468983de016412590d50ae61a242f9885f0bb2424a88dc29503220bf2886c7cb0e551a262b991430be644746268cf301ee4432045c6910102020c10286670cca198c31786270c0e162c0458d81228617cc2b9823b1ad2447488d408b8c5e187c332856703ee199c8a28689228608ec2f9808b043608846e18c8d0aee307c2ae84051b7d450e3308217004e0ff2344c17b00b2092c8999143039a17cc37686890e160544134809f1aa54516330904d228617cc2b9808b183e42e42ae803f1c520f4c03351438432086c8a0c2131b8944fe1ac8416a1ab026c04a90d5080630ca89ec069044201da89dc6910102020c10286650cc618bc31386070b1644f489d512d8cc24134896513b8cc2368c82685f31b4215c4614469b813e026c6204691840a1a442d8869b0102020c89e50c1968a17448724691a27e44ec34d8059040a1094037808104964304109914102a234f404786c30d221bc407b8c4d03de35a42b9817b03994506109809f221b054469e50c1a2761a6c02c8205084a01bc040824b0cce199410c90c1047607bc62685f30136424a860d0b904321a6c102842500de020404186650cc618bc313821702a205e40ab90c1013e3464303858b0be615cc886513f8d360814212806f02b60204041913f19e6084c10b8151043205e4673809f218144fe2d8913d8cca198c31786270c0e162c2f98573185144ee041815b0d2f054434b513988ce2f3a89bc21b190944d602080668d37020c6ca8205010602040ad91351b1a16c418891371a720cd419082ed0cca198c31786270c3e181c2c585f318522bdc6178a1121ca165c13e832b18461cf42b3869b03321c6414a5137840a020c040815b226a36346778057084a01bc125809f0be6424c10d8d6503de03dc624513599de015c212806f0496084c10c81511a7243b604f90eca267368c2bb8e348d6b1f1435a5093a12609a2898c5711b4144be05180951b4e100c644512d9c72100c650512b8cc234746958577209a34a23c0d0130f0144a6024807ea24f01b402c817f21e2082437787c50df5449601f912387ae019a86fd0df0de144860ba8348a23f0164878511d8d1a30a2886c07d2219446e4c185cb011544660939117811e01d488ac6bf0f861aca889c03f00fd444643b888d033e2422887c5cb15e144363308bff15e6043c488510b80ce199c01f80410291442621284291c69441e3ab8699811e1a6436451058d86023a881c08f0d7e1b0c34486910d4e1d4437cc6f900c54406047838d0d8643fe3da8750a1fb1bd43be8754a1f7016402d8da0a1ef05e410b50f182fe0732040c15b010137a62d884dd07ed1a361018af2810333dc87b808121e2081487780831b220954317862702be055c0a88df11a42350405580a1013237a4628869703de162c2b9868c8d2f199c33186330c4e0b941a483208d1b01646b6817b039a1bbc37a868d0d2e1a2c3aa90fb0696006c01e840b1bb943ee33083fd205237946f090f986a211b41c950f7840a43bc0418d9104aa01640ab8d2100d6023c36186910de215cc0e6817902fe085c6da50f58aee0e32878c20521de020c6c8825500b242e464882131b6a43c40bf825500b21b0c34886f121e715cc0e650f180d2054404780931a8143be3308425085237948268de0a1a316c41a884dd07f132562d8835107e9022e4c285d51311020e10290d101060544333866301160d2419082db02be3754128806d192a087404a8e0f19f610ac02b90ed811e1afc344870b0be609a2045d0b90426078416781e906420c8c0af815b011643b40058c8118fa03dc61950ed9a823144854c0f719ed002e036821d012a002a045c661011610942158429215243ae8268e3ca1a3020c85c821321a20812874cd29209a34aa86dd0db011d439e039826521bb1ad43e2870c8107020c0f0808302b605440f190dd19f51b2e3da86caa1cb2d2c2ea8b46a1c719943318606a1c31b2c86fc7b50d85437662a80f71a89436e363826b0e271a5c38946f980120e32005c24b0cc2099484a870b0016015c02d868919e6341437c904d041243662d88d06a1af01ac0368d1ea1ab028c04d8c68a107420c6b850d382764232841c21b1b71)) (q (ReplayFast.packedGroup 6 0x1994191894b12fa0ba417190cb102925f6191917b22ad252e49e83151295208640b8d2505ea08043338663130634744108341068a0bbc4be49839a4a199c33190cb130629c449e831512964126177834094e3199c3328a70930734943338665130629c611d81e11a4526268bd8aa2930745f449e497d8cc2053c0a9817319c634bc15e8a7109f629ea497c059212e072c87b8d1e9043205c497882122c924be68e8d250c66189c67182e9057a45ec51348219a3a016417a8d21102e349412482010cc218cc3138325013e2a8c4108b2d22f64254174850102ba34ba40bc2f5040202040ab8d21102e347402c8247125e0c842f682b902a215bc2f48d1903a217bc04f9048925f0bd410081571a42205c04083231a3a091c02c866102a2057c68c914b1a5e027c8268d2b00de108c84a4817a24a199c33290cb227620560f0823a85eb080440a81570402205417a83210666348a17ac201102a054468c86330c4e056c671881705ca07c417a481782b6338c0a88d1903ce0bd240ac815102e349418a8815102e3494497826f22f609c4319862712fa07648b082e092fb17948608d30925f205c69288150c3e18cc31786270cca0c5418d894b125e09d4177898905c2077c0ec8567130616544be4817902a18cc3138155102e0794174917922f609bc8bec31b125d45ee18d8315147545e640b81550c66189c0f282e90cc245848bc8a7109d6296a8bcc81504b20a0c8b382fca2c318bc30f81eb0cca159c8b081e50c4e252c59f8271169616544d68b44a2cf0ca4837d06f0e5545861378275131225f42d0898a902f055440a86330c4e0b8c40b826f22c224ba40bc6330c4e0b8c40a88171476458618d8df8902f205418a8df8902b18cc313893d04e209bc57b8aa3102a205c0aa916705c645828b3caf70c3e18bc313866503ca07ac2b38aeb0b2a2bc44d6c5e90b15205e30f862f0cca348c0f5856715f21684575481582ae205a100c20102ae080440a88179a46054468c81f102b645e2100c8150402187c319862f0cca205c6928d2303d6346c2b38aeb033e26b47b482ed22c72a8c8abc317144d266e0ef82e0902f18cc313815513360b8c5139163102e2a8a4cdc1550c3e18cc31786270cca07940f582e90ace289c575899b154609d457c85a115ed266e18b9166902b080430f86330c5e189c332899b102a05548bd91571bb245f45518317144e0ba417681e1135a35b42b3819f15d545f6333866322d5455e333866322ae45ac5515079a0f20a528abd17b02aa18cc31386630cca098457b9157062e289c17481d90e51455e10c821302aa33f46dd821b043a35d464c81ef22b2455c62c517b82aa199c31986270cc60d041718aa322c3289c40bc3171bf120566918d21133634941248201102e205410c82131a3e086c8b08d1b187a078404d8d1d02fe083437e86fb0f6a1f14378870d212e43c418b856f0ae609b469885ef0bc9266e10c821302ae266a8bcc2f519c545de32684fd0cf926fe13e8294840308048b389bea2eb37e40f081e51aea086c6ec516782ae08641098dbb02aa33f46fc9167043637640f88c5922e705348b8c0f71a9145be8968e18a2db38642128e22a2cf37e410c8d7503de07ac62c8dd922ce326410e8dbb22d3061c10a516782aa33f48ac915781e633324dfc20104323494109899b9a3e056c0a88ce31a32348c8b082f581ee30f2100c31b0402266c39587cb0e2e086417a8315137e45561098db8937f187c317866522aa0bbc17689bf052a06642b3916ca2ab187c31786651476455414a819922cd0bd610083110c66189c17a499b8c66189c8ab831104020c0414182f584fa0bd40aa8315133645a40f0915505d228ea4cdc6330c4e45bc8aa8f6905c6266a8b7c6670c3e18cc4df8a3b05da0aba17ac2190426347a100c20105ea0c6c18a916f1a4645840f081eb187a347469080550136425c10e86f50dda31fc3be87c30d5e1c2c13685f71a5a102c69383c50066018a8b7cd1b1a46187c31786650ace45b451d8a83033e45528b6c2ef05da26fc0cf8b3ea2cb053c68c42f586360bd28b1c6670cc6459217ac15505ea0c4433386330c4e198c18a916322d207840f582e9147645ae0a68344a2d3055433386330c4e198c8b4516382aa199c31986270cc6458c8b4c2e3147645960a68342a2c718cc8b182ed1ed228ea8b1c1550c3e18bc332916313362a44321916522cf067c2b38a82a2cb0a5438f87450f82197c25b8a5aa2c7187c319862f0c4e199417482ef03b22d342b38b450b2e2cfa8abd15705fd45768698348a2af455c8ae8157187a348c8b0c1f103de348410d8d1aa2bf0284047515d8432349462c815519fa457464c911322b204d466680f11a91457610f821d1aea07b46ec5157a2ae34948ae814d1a9145760aa915b81ee33f28acc661016204dc090515782ae056c0a88ce301ee34628aac2ef05e2266a8a9c28306360bf23e4c7cb0f9241fa8a8cd1f0b6234aa818d0311879453e30785e8a24b449412c86670cc6453c8a18320a29f449489d86330c4e45360ad82e4a29718bc31391498b1e17b28a3d0fb1b1a370c2ba81d0a277096404086670cc644ec8a1c151069144ee19081d90bd944961098259224a02040a8815b02ae057c2f685e921ae17bc89d81e90b0a1a6c8a38cf31876339c689824500aa) (q (ReplayFast.packedGroup 6 0x2ac03580550cc247b46a891eb1aae149c287846301ca1b343d086f3238547ae0a98055013a106c8f551ed82a601ac02a8661209a11ec6a9850f07de149c6ab809d23d7023c36187b50de2470a8f4cd2f02a6346250ec2bd236e094c18880dd0ffe189c31884f702c247a433b831509f613fc6988a21143a17b42488497073214c450c83cb1a5947a68db83150a0302ac03584f701ba189c318850109f613fc0458a21143a124426080611431428607b80dd0ffe198431986270c62347469c815102a60ba46cc8dad2142478c26e8da3209a0ff46d08497004e11b410b8d8d05ee479e18b8a1ca3c70c5c8db50a181ee34e40a98dad0d1203740a88d990c66189c17487ff1a3a01ac02a866123c636c42f485ef2142363410b8213004e08641fe8da309ba47941398d910136092486d51e58cc228cc18d8a9aa14303dc69c81531b5a03740a88d990ffe347433086270c620bdc8f28a9b09ba13fc6d190a11531479607b8d3902a2366412791e31b6217a42f781531b5a1a240b791e51b220cf46ca51e58ffe347403580550136436c10c821d043632248948d64a3c703dc69c81531b5a05448f0c6771b31477e12791dd85ee0c728edc6910e1d47661e8839ca3ab00b401991d51931252e0bc817f1295475e1ab839ca3ab102c70a51d388c6144428751cf805a473a8e8c56f0bd9473e0938072a39b17b46fa51cb849e09146ec4d0f9902456465c47ff9a1e05340ac87ff237d472621084251c7a39848dcc5850bd946c673090f98b62392a3ffcd0f0ffe053487c80f71a711a263308688a1f3343c0a690f90856109c84591b10bd943e6687814d02ae45c48658d0f029a43e48dc51c784ae374287cd0f90ea21ed4361814d00aa0174036824f238e023c04c869b03ca35028e3c055049e351404c808ea38b0c941364d7980aa01743308d81209a0ff46be834b06b211b46bc838aa18b198470c904d07fa385c013834b08da43140ee50f9a1f2343c0a680550cc203dc6a9904d07fa35441a5846d07760e2a87cd0cb1a1e042c100814d21f216c48dcc0f71a79460e6c581e11c2543e6687814d230617b402a856f21f246c62c280f71aa1460e07b8d60a0d30ebc1c64d0f82aa056468991ad02ae33f43ff8cef219633cc127814d19ce026402a806d011e1b0c3da87510d7e1f0c35390690df301542f685850ade34141dd86f8901b147421a47ff829a05640ab815500aa20346878ce719fa344c04c8253235a1ffc8d8808f0d861ed43789173a12e072c87b8cf28fff05540ab8d0f19fa094c0a68ce701322034319862703920ba402a86670cc60d1467b83250ffe455a687c14d00ba46e468780990d363502687c80d029a05640aa80550cc245cc1298d0f01ee32e46ae91590162320409080690246470c37a877d2305470e84b81cb238343dc69e51b9829a05648dc91bf81ee35728ded0f71b9946ee215908aa37345cc8dc80f72375437e86f81d0a37720340aa81570c66189c0e482e9029a056431786630cee13fc27d8d610bda17a42ff858f1aae14f41e58a630732291a8dcd173101a05540ab86330c4e0724174814d0cc246dc33b8a3301ee09d42f48d60a36f198418a8a1ea367354c8268d508e6f1e8439b51ab9a7a45fc69a480da35605340ab815500aa199c3318ce719fa026412991b3068a46a41929157063620328abc155029a339c0ab8cfd064a056468991ad011e1afc3e1870b04da17bc8ab51b382aa056468991ad02ae33f4129814d19ce026402a86612362023c35f87c30d6646cc63e802d1a1e32cc0588121024601d28dacd0b1042345a8d9c155029a339c8ac80fd196546c6036806919e646be8cc8c7ca35b198421184271a0e413468251ab829a055c15e9170a2e7055c8b951a99bb20af467b46938036023c349868aa34f1b1c10387018efa1c028d2c15b05c1468e6b690b31b6946861688816a33f467c698517f830e45fa8cfc2f71ba146761fe8de48e931ed43a4519b8d920e443abc7390ead46661168212a22b4454047475d85ee023c3ae8110a067023c21a90330d7d465e6da82f71bb146568b2832ea2ff08ac10a4d0f81e645fa538cd0f14e1464e18d8a8a935b18bc31389aca3230bdc088518f813202446a08d3522d632028c6c6910d6d462e17b8206a31301b41035187829a052a8c2c3150651460e36386bb011e107421184271ad2354a8c0c7cd0e5b1f1c39646ff8f421bfa8bfc0fd19cd45f63b587390d7945ee38091798efa1aea8b5c231225145963dd873e8d331a643b551618e02006c3be8694a2af05540ac85e92277344c834c6771a2d356e00e803f02960482687cd0f19ce040c61d4d0f81f603e46204a719a1e356c07b8c6c904317fc2f4481786660c82395d0690e551eee3de87ba8fa71b1c047477f9a4a055467e47738ee61dfc3e9476d8f8e1db240ac0f1052d0bd613e82968403198410082f5102e20840aa88151bb233f402b814d1a92027c0ac8e2114e236ec10b90cb004e36641fe82471c3201bc21190930bde17a4893c5f31c4529c604f806d048a29c471185e90bda17bc2b79093224e109c6cc85851c2d29c62158a70a1db0ff470c4a71848a01b4876498383c237e24a5c2171b7520560aa86670cc620544a5916b1311252e33386330c4e199417482e321960784177823b1295205633386330c4e) (ReplayFast.packedGroup 6 0x154330904d07fa3414012802106960d642bb8d0100660ebc1c6874f0ea21f143da868b0d86006c04780a9013202446598ce718fa04ec06a405f80160574677831d0ffe338c035815f19fa094c0a98ce7013218cc31382e900aa1984317805f064a25f48f18cf70102345c2f685e90ade17fc0e6858f1a161bd4826877d1a0e1b1c20c808e81030c743ff8ce300d6094c04c805501021bd43be86c7011e0fbc214911d1a0d020612990f280bf002c0ae8cef063a1ffc671806b02be33f4129815319ce0264319862705d20154330805f039a15bc19385ed19ee345c2bb8d05209a341c212808f0d7e1b043e187c50d661bec0408cf305ee16c41064327863a1ffc671806b19ce026467e80550cce198c12c83451312287468b85d723810c760bc817f042e33ca02fc055001605740af8cfd0ffe338c677815319ce026402f806b04a618cc31382e90cce198c37a86ed0efa1f0c363870b063a46a41a2826d131217bc2e685e91a2d0c760ae800b02a6339c04c87ff19c601ac677815f19fa094c02a86f50efa1b1c04786f10f6a1bf435d86610c5e189c0408cf302fe0bdc10685d91a2e17b42f485ff0b1e342c82684191a0d02063ff815d19c601ac0a98ce70132084c8cc8219239e31f202fc06b04a619848b986f50dda1bc43be87c30f6a1b1c3858735011e0c7417b8cf3042e084c013821907fa09946838cf7084a10648da400b80aa18cc31380dd01ee4284193800b0622094c15e82e90a02017c1aa80910102054c51d91c319021bc48cc87b51a7a1cd48ee4081857a0c4406e87ff02c2426c05582bd04a6015404082f714e207440e5856f02f217b410b86771ba129c633086f50efa1b3c07284fd09fe47940b98a6a86ab0af428080ab00d6094c18880dd0ffe0154538816121360d540bd81cb0dea1df436386cf011e140c0724a71857a094c28080ab01ba015402e866102a628ec8e18a710dea1bc43be87b50d5e1b3c39a80e5063a118c17b850f2356149c0188d570796018a8bcc661084a10a48d9509b86221ffc0b08e0f1be20cf48f29179142d017e07b90a1064e002c15e80dd0c66189c18882e90a02094c02a8259013621c402f8a3b2136398251dc2bd0a020c44333866302a60d148f291eb1475426e03582530cc2426c6e682f7143e47c4513509b8cc2085c109802704320ff484a84251c95017e02a8253057a026c438850100d61ffc02f80810cee426c8cf892f8432084a438c5ed0bd215bc2f7887103a1140612987ff23d224bc37a86ed0efa1f0c36386af0e1619dc69885e90bde1404690809b04d914062f487ff00aa17fc696809d083a0f2c047800300c50d5604082f723460d5419e91e5021e13ec44b817114690d566dc917f1ae102063308501143d002e3ff80811a4a03dc6a490a112960374319862705d20e4c8db832700aa463c6fc800b06aa388c8ea91a9013628728eac5e90bda198431786270b1e413470c84dd15362cb413882131286080c6dd43558ffe3494035894b01ba01543308255085647048d48573039a1bd43be86c70eaa023c1aa80911c32326426e9199165a16c46dd51c184aa015404d808f0d7e1b0c3e187b50e161bc413681cd0bde17242b790c080171ffc692806b129601540b7833d2352026c1238a1d1c4610ac84a8219042636ec005821b193244a46ba4a1d848e17b42f4856f0bde0734438d04704d9020607b8393236e0c9c85087ff02a234644388081048e093412a8d411a7a358410982730bd1020602a8d450666350404d80811ac217b42f4856f0bde09b438787b50de2073487891c08d9b085c69e40818b8e0202193c0f70ffe28741c983271a4a054468c439382a6057c6a4432781ba03dc50e91b706464284319862710e20ba46a4918f064e091c12682550d9a46a2193c94b00d6015433083271c3a027420e808f0d7e1b0436187c30f8a1ed4353875b0de207342b785ed1c4615dc70b904d1c3213741f9834b00120d4e1cf83a700c50c9e6a4918f05820aec4a580ab00aa0d4c0e686f50efa1d541aa8e1908460c9a1aac661209a0ff470b834b08da109c1c943538ade17b42b98e22864f01ac02a86c70d2a023c04d91d5064e006c39e835306aa1ebe3e387af0c35463e4a580ab00d60154330918f03961bd43be86c70d9e039407d846d1c3e385c8268e1908461374047809d09fa38742988a6aa31f091c12682551bb21b366dd86cd1c4521c685080f702a20c8415c805f048e093412a8d411a7a3584366c21304e217a202fc05501561b346a984dd084601ac06e805d23861bd43be86c70d2a1b3c36e808f01ca044c34d809d00be29c4231846d0246355c6a8918f07aa05ec1ce834b00351b36330904d07fa3544013846d042e039469e86cd049a21c484b51b79c4205446ae4a1d8646428407b80dd0ffe015431986270622094c15e82e9236e25f450e91e900d647ac8f78df1013647c633091f103a21bd43be86c7011e0fbc2ec8e4b1cc241348a551ef862203743ff8161057a094c02a917923de1df437a81d123e315bc2ea85ed1cc147be055806b00aa1abc36e811101f6048c7078e5b02ee07ac2988d871ca600c41e5809d00c545e6035825300aa0bdc0878dcd042e084c8cc8179043232ac0e58091005a01cc8bc86f4a3d70af412980dd00ba054c8f58a70a3db086410351eb82a6)))) (q (q (ReplayFast.packedGroup 6 0x8fc201826b1b9a370c6e2815f08421a24849426b8cc61994005860f0cce432c6b4823f080617b42c2805f0bde1ffc86b8055048a1aac0af898304d60c946948d2b0842436a355c00b0bda16143ff90cb21ae015471e8e4b0842424a135c2450cc61994005860f0cce432c6b4823f080617b42c2805f0bde058c3ff90d700aa19841a28983064a0bdc86d826b15362a8c387870d07de1ed43e28e350d561bec1dd8207000e018a6b4c00b0bda017c0b186670cc644941a28983064a24d418d81d91249260e710815d22b51dfe19286f985ee24d202fc1630016432c3ff86670cc6199402f841d0856108c21390a1211643542f685850c1e38d420183ff225a10e40a3823f1c4e049c10e83c510d9017e2f786630cca181c3ff800b2196435c02a805f0d12023c19386bf0f861c2c8e289828d13472c1248dba864f023c84986bf0f861c2c8e28dbb043635d202fc00b0ffe432c86b805500be42ec1918327048a1dfc04743278016056c865808181ee33ca02fc00b02b6432c02f82451b71017e3ff800b2196435c02a808f0d7e1b0c3e187b50d4e1d4407b86f880171ffc02a805f0102056c0a783270bd217bc6b4800b1a3a34e46cc8dad0d1201ac04c808f0d7e1f0c38590eb238a3642875c081029e002c69c80990ffe34740358d6900aa017c6d68689011e1afc3e18763064e17a42f785ff1b4e424628e83cb0869002e6b483270bda15bc040814f00be1ffc02a800b212234bc6ae806b013243cc87a8df1064a28740bc817f21d543d62f485ed0cc218bc31385ff0b1e394c82684191c9543ce04786c30f6a1bc428090f1237943ae10b8dcca12335a419385ed0ade02040a787ff00aa19848488d19013242848748217004e05e41fe850100de34aa874d0d71a3e05fc28050a18cc2108c21390e8a12335a419385ed0ade17a4040814f00aa198403590910d9a42742808423084e46ca84ec09b013a35042ff8d568d9b05e40bf86cca12301ac0058d69064e17b42b785e900aa198431786270132163c1c3904d212205e400a817f042e435421184dd011e1b0436187c50f6a1b5c378811706360742848c5ef0a02073420e84230dda39143e185ff0e1647146f2494b811e0c943bfd09104d9002e6b483270bda15bc040814f02b6017c00580550efe35244a58e2100d60264280909b8cc2108c2138e19209a385a6b4c3270bd202040ad8d6904a6091c1268dbb0b9a37626b4c3270bd202040ad8d99049e09246c68d910b9b09c410943278102056c193835386a6095412b8d9886a736c41298e22864f1734040814f02b6017c3ff8055064e36c46988d611c463984845806b011e1afc3e186a70dce0d4c6e88217042605e40c382191b1600c428080630b32069227cc27506890d4e3ff8d3100d60154845808f0d821f1437d86d70cc20bdc0bf82070432423c0888115002e001426e8e4d209a0ff47208359223238cc65783af080613e472b43278b9a02040ad805f0ffe19841938dad1c4234bc1a98dcd05ee35a4212842920d343ac7254d6986a637340bf87ff1a5e01ac02a8661011e1b0436187c50f6a1bec3a8820d0b62392c82683fd1c7a0d2c1ac8577147741a471743538ffe34bc03580550cc2085c0138179030e0ff46c38e4b00621094280808f0ade15dc35f8e3d0f860d4a193c5cd0102056c51d83271ad2478484d815b0cee252a84dc42b00aa01ac04786bf0f861c2c0ad85010cee36ec6ec8213043217441344d9d89ba37926b4c08102b61ffc33b8d24864f198c333808102b6053c51d834508561ffc03683271a3a349468c8d2102fe0c948e04a3b885617343ff80550cc228ec1008d1d1ad2435c68f9151011e16c482683fd0d8644ac694834b06b21ed4693875120d135a63ff8055042e4664013817918fe01a4016808f0a021afc2b785770f8634a41a9c6a706a528ee040814f02b628ec33b8d48947710ac2e6805500d6023c19386bf0f861acc040815b0cee01ac6dd8213233208648e78c98864f10ac2e6805500d6023c36187b50de21d4436087c50eb61b5c35f87c30d6602040a7815b0cc20c9c82683fd069628ec1ac842d0806426c6ce909d1942049c6b44d9d80d636746448033024e01d284ec0550aee43c284dc0551a7235446a6857720d128ee330808102b6053c215805500d6023c36087c50dae1d6c19383fd0696413436187b50ea228ec69c8d571aa20ed487a4a3b8102053c330815b08560154035808f0d821f1436b875b064e413435f87c30ec619dc70e8e170a3a1aee1da842e864f01ac215831d0cee386426e85b1064d0c76330831d1a91175e2d88ada8b9b02040a7815b00be1ffc33080990136024404e8d191a9235746b08d411902355c8cc84031a7a0c766a982f70b62137456d408180be002c3ff805519c633bc689806b063a46b40408cf30b9a345c12a85730a02026c04891af19ed173600587ff19c6017c689808119e633bc10991ad063a01ac02a85ed0bd215bc1aa8501048e09c467b4501a13a0732040c00b00be344c8d68cef063a1ffc671806b00aa09340408d170bda17a42b781cd0dea1df4363808f06ab026c04e8cf70bfe342a040c00b19de093402f8d13235a1ffc671806b00aa020468384dd0b6219dc67e815119ce026404786c10f8a1b5c3ad832787f2005c094811281030c743ff8ce300d6) (q (ReplayFast.packedGroup 6 0x432c86b805501ee340463e8ce3215b00cc88c4e278d5610a42138a3b9cc2054c0ae90ad1ac11aae02f85e90bfe1aac213841b1ca6054c0ae8d5701ee342a355ce2700be17a42ff85ef0bda15bc3ff800b2196435c02a8661077643043558a3b21de0e441c6846d06960d441fe8d07029e354a877d0d70ea21ed4361808f049e10c46e44a3b80aa002c86587ff21ae17b42b78e270776430402f85e90bfe17bc87781531b9a28ec72950ef8d56015400590cb0ffe435c2f6856f1c4e0eec860805f0bd217fc2f78d3d1aae28ee1278435011e1444364875714751aae02a800b21961ffc86b85ed0ade389c1dd90c10bd217bc88190ef086a144451d87510f6a1b0c047824f0d5528ee02a866107220e3423183510a1e28ea877c3bb1c4e017c2f485ff0bda15bc3ff800b2196435c877510380aa002c86587ff21ae17b42b78e270776430402f85e90bfe17bc40690ef9b92093c6f450c18cc21d9c3b587b50e721d44364838d011e0d2c1a8824f07fa371281ac51d2065389e02f85e90bfe17bc2f6856f00aa0eec71390a92182352470e814f19fa11b481a8390a1db1f0c3b18430a183017c00590c302a23512854c393236d389e71384f702be260a713c05f0016389c71090c31c1d389e1dd805f0bd217fc2f785ed0ade0154854815b01ee389a854c6611c3a147421a87670f6a1d441c6834b06a243b2713c16300be002c3ff81610107430c67d405f80be020c6ec815102b642a46a040838016432c02f8db50ffe348433386630cca0bdc04190ef1bea17a48dc860f1bc20eec21384211be237940a984031a8210e40a38c91024e22b2041c00b2196017c6da87ff1a420bdc33080831bc241346f291b91bea2d2e2d890ba926f093c17b80170032045c1f8820c81071ffc00590cb21ae017c6da824f00aa023c36187b50ea219841dd8083071a0d2c1a8919c810715bc2b891cc80bf1ffc00590cb21ae198c332805f010617b42f4856f0b0a17bc307842d16960924860814f02a624dc713908b877637a2713c7ff0016432c86b824900aa023c36087c50dae34a471e8dc31a0a0bdc05581172126137410e912d1c6924de33186650c1e10b400590cb0ffe199c8458d291c7a370c21182f71c6a44b420183ff0872087411f8e27078a24da845c6630cca183c00590cb0ffe199c213842123d2373472582f70776100c21c8cab047e422a860cb4b0492198c04185e90cca002c30785ed0b0a15bc02f87ff2196435c3338d191a7a354417b83bb1bd210846a98403087208fc640908b843a24da6f4c05522052d2e041800b0bda16142b7805f0ffe432c86b805507262d2c69e8d491aa23574122815b0776109c673808f08da466a5a5c05f0726020c00585ed0b0a15bc3ff90cb21ae01540a7815119fa1a2470b8e21077611b421391070721020e02f87ff0016432c86b805501061a245a58de90016432c041868900be1ffc86b80550cce198c8459127011e43043618d191a7a0d143da82f715461d442d89174a24f109489350c182a6017c005808321961a246f4908b0ffe435c02a808f0d7e1f0c38586771b9a383c0f090c11b0d422e3ff800b2196435c02a8d611ba2054c730908b011e1afc3e1870b2306430610d82649bd3002c86580830d12017c3ff90d700aa19846f490c11a6235848cf814f02a6345c73080ab2116023c36086c30f8a1ed436b8751022e1374726904d07fa39041a5835908da0e2c1d78e32a18301543ff800b00be020c86586891bd2435c860916f0b62449c04786c30f6a1d448bad12700aa198433b85d51476054c6a9904d07fa35441a58359071a0ebc6a64a3b80aa1984725904d07fa38f41a583591475449e33091790856449a8b9c0ab09da0442860d0d7040243048b7cd3d228b054c862c6771b99430633082f70cee430486286fb0f8a1b040479179224f10a40a99068a213413472550c58cc6199410582610c0e2bda860c6612177135c56d4de9a196435c5a5c3931a9234947118dbb1c42053c84d8cfd011e02ac36087c50eb637a4439d09b011e1b0c3da87510cc23864862904d0572385c236808a8ba7002c8658dbb0ffe435c02a8661006205f400d8209069616c4876405f8016017c2f480831696174c19291268ba7017c00585e90106198c3338163068a2d2c85d90cb0d121ffc86b80550cc2199486085d31a6237448cf877f15362a8c11f909510e60fbc72b84031c99174e3ff800b2196435c02a85d2a1831ffc00590cb21ae015471185d38ba6425285dc5e9224e09842f4800b21961ffc85d8aa31312467c0ec90c0a17717a400590cb0b96374410d91829697198c33381630016017c2f48083068a432c85d9109154a2d2c1018dd11b7644ae33b86aaa23b05740405109a1960c948ba8dbaa177002c865805f0bd2020c34486630cce058c1a287ff00aa19948848325217634940388127028e08fc43c5109a1ae436c5528b4b0bb2467c71150bb864a388c85d841f084a10a48b750bb8ffe002c86590d700aa424a02fc6630cca017c3034d69a21239042108e4c84d738840ae8cfc80bf017c1358d69043642ea879c6bf011d42ee00590bb02ba361c0f08e0ea1d7100c70c50bb81ee33ac0f08cfa9ad3002c02f90cb0d5701746e6815d228a33ca135c6630cca002c30785ed0b0a017c2f787ff2196435c02a86671ad2) (ReplayFast.packedGroup 6 0x19843138631092e05845a58204810709ac0b3805f0ffe002c86590d70d821f1436b81130156020c67e4c9584d6059c71386ab0ffe002c86590d700aa32540478081193b057c6dd82511c45020600590cb0ffe05841028251010234f264ac16710e613dc0af8983072521ce135805f00161ffc0b090c31a8a03dc13586611a26137468383fd215a0d64680426b82ce389c35587ff0016432c86b805501ba056c1358dbb1c46094404786c10f8a1d6c2e990d11c31174e3ff800b2196435c713805502ce1aac7118dbb04a2023c33083fd215a0d6470a410d82ce1aac1c387ff0016432c86b80550cc2189c318810f021a174c0b1814f02a2054c8548cfd092e36ec711846d04a22f3c2d88872969709446798dcd08da176c5e745d38ba6056c02f800b218628ee6a280f719f5174e09181671c4e1aac02f87ff0016432c86b80551b76388c6a48251024a049c0478ccd19321b048b5908d0f8a35d410c868b0df6174a0b3ce270d56017c3ff800b2196435c02a8dbf011e1b043e286d70df625c40b3814f02a62d2c51d8c950222321400a80a90156081c659821903be434c675821f18f9325600590cb0ffe467c17b91449697435c5a58117015644ea5a5d19f05ee431251dc1230ffe002c86590d71c4e01543558dbf011e25c40b38153029e28ec36187b50ea21b043e286fb0dae017c0878c85192a32740ef8b4b19a208641038d2702fa33aa668c6610cca01fc010804b07fa103a5a5cb4b0cee32ba64ec07102562d2c33b8ce0992b002c3ff90cb21ae017c71386ab1b7e0154047897102ce053c0a98c85192a28ec36187b50ea21b043e286fb0cc219940ef8cd122de349c10c908d193a38cc2094d278ffe002c86590d7040e082c0be8d8b1b0e16c46bc4cd18016017c35587ff2196435c71380551b7e023c4b8816703be28ec33386630cca01c41208cd102e6181413b4cd180160e1c35587ff2196435c71380551b7e023c4b88167029e00b40a986310c4e125c51d8cd1074e0ee41da84c51ca133463ff800b2196435c71380550d5636fc65ac08f0d7e1f0c3538062990b43146e849718d561ffc330917907fa42b41ac8d2682cf25c40b387ff0016432c86b8e2700aa1aac6df808f0d821f1437d86d705ee044400a8207043232124b8ca3b0ffe002c86590d71c4e01543558dbf011e1afc3e187631b9234f41da91031b9a147421741678ffe002c86590d71c4e01543558dbf011e1b043e286fb0dae048c2768167196a25c417b8c95022e0054054820719a20864671c04b00fd25c669e81251981059e276812314761ffc00590cb21ae389c02a86ab1b7e023c36087c50df61b5c02f816705ee338c08b90ef002a4304103821900fe25c41da8ca882cf28ec3ff800b2196435c71380550d5636fc04786bf0f861d8c6e48d3d076a059c217516f99e631f4675908d223b05f48f650ef824e34f469a817d043e081a860c00b21961aac6df8e270ffe435c0278047192a3272719c35907f9338e0ef800a9477002c86586ab21de1aac67191790ffe002c86590d71c4e01546df808f0d821f1437d82f71c66081c10c8a3a9c671aac3ff800b2196435c71380551b7e023c35f87c30d4e001c1dd8062947728ec3558ce322f20bdc642c3bb12e31ffc00590cb21ae389c02a86ab1b7e023c36087c50dae1afc3e186a700be077c0318005005a00c40888d3512e2321264ac055218128ee3558ce30ffe002c86590d71c4e01546df808f0d861ed43a886c10f8a1d6c0a78153147632547178e611c960d3c8c74c9580aa19dc7198e4d1a2e0ebc1a7846d071528ee0a9814f0d56338c8bc82f70ffe002c86590d71c4e01546df808f0d821f1436b868b147600ac027805100962d2c33b8e4d1a2e362c1a880ab02fa006a5a5cd1319ba32ac055812b022128ee0a986ab19c645e417b87ff0016432c86b8e2700aa36fc04786c10f8a1d6c37d86d7147605e410691b122ea0d448954a3b82a61aac671917905ee2d2c3ff800b2196435c71380551b7e023c36087c50dae00a4052811722de1aac67187ff0016432c86b8e2700aa36fc04786c10f8a1d6c51d8c951c952d2e3558ce322f21ffc00590cb21ae389c02a8dbf011e1b043e2875b0dae0e1c317863106960da488e82f722ea28ec5a5814f02a6344c055811109da045a5a5c2f70cc2466c0ae8b4b1c95466e17b866123362d2c683519b8ffe002c86590d700aa023c36087c50eb603dc6a9918f8b620fd28bac2f7070e1984313863109ee45d40a784970cee345c726846d09ba2b2a8bcc00b21961ffc8a8c20122a234c28bac31122ea102c8bc8127063a35828bccca5195e13741fcc5b107f145d617b811522df1374895c6771c99447600590cb0d5643be6e8914521dd440e00590cb223943be00590cb225634f26dfc24f238d338e71386ab0ffe002c86590d700aa19841fe83ff0806338c6e88dbf04ae4306856808e99c700840128e270d561ffc00590cb21ae0154127808f19c642b433b8e32a15b1afc3e186a700aa42b2671c7ff0016432c86b8e2700aa093c04786bf0f861a9c67181531c5e42b601983af00c5338e3ff800b2196435c7138055049e023c35f87c30d66199c0a38ce31a9a3204019807501aa32d2671c24f1c4e1ffc00590cb21ae0154671815d1a5e38bc8568caa99c7093c71387ff0016))) (q (ReplayFast.packedGroup 6 0x274042820b04d60bdc7118091225a38642d88c991c3a385c086866107aa2dbc20583c51c2909ae005805f01360274042820b0102054c0a890cb0ba5082e2f491b91bc217fc71c410d80be024404e8085225a02040a981510136002c086820b1696059c042808102a6002c02f809b012202741058b4b2196020c0a8810d05ee053c18e84dd0b6238f413580fb1cb509ae02f809d02a6394c0488cab07aa2ad420583c51c5d082e2f491b904d638e2042c08102a605440a7805f013a024400590cb0cc2189c3188387092e082c04285d306aa0bdc56d8acb0d9216c435583f88d9339842368d1686ab18c43138387092e19847108cfd1c46387464c846d08060e4c5e74085841602040a9815100be0274048809b06aa1aac1fc84dd010a37c2355d0a70cee32ac2018e5287f339340b3c6771c95021600590cb00be024404e808102a609440a8835505ee053c18e80ab041602143ff90d706a2137473085b102ce077c6c343559c42387464c84dd21d50c766598c7d0806342a128cdcd191a372426e84031b89082e318808102a6189c0a78387092e054402f809d0136002c86586610bd20d54105825107f217fc8cb831d1be10fe63308e1d1ca60fde17b831d88da2b2a128c00b2196017c04d809d0bd2082c040815302a202441358e1d05ee0942135c5ff192237c42018d9c84a302040a7805f0bd20d5431881530c4e0e1c24b809d012201747298ca909ba11b41dd8e45155610141f2420b9b6a17fc6e4408180be026c04c800b1a8202048618d448103017c04c8091190202746ab84031aa602041a7840b1a99020602f80990122320404e8d570806354c00590cb1a7a02046b085b10136350404287ff21ae352418e82f71aba057467380ab02ce077c69a416780aa00c40be91610419020602f8099213a17a202fc00b0ffe1984040805f1a5241348dc917880bf020402f87ff0016432c86b80550416059c0a7815102a63254355808f0d821f1436b86fb0eb609ac8dc866104d641342e9825107f202ac08b82f707ed094668b82511c4509ae6828dc31c2e094605582f7022d059e10580810ffe002c86590d700aa19840b3815f02ba3254128826b0f52413464e86c90dae1f14360808f194245b417b8adb01ee17646b046c98226045405582f719f909ae128816702ba057c10580810ffe002c86590d700aa19844c186c910e64134650916d01560bdc56d81170bb21b646b0826b0f6a049c20c868f195e395c863918290e739046a88d69083e049c89646c993060944005808102ce057c64a815d0416017c3ff90cb21ae0154330808f0d821f1436b86fb0eb61b24439904d07f202ac08b82f722e10fe667e8d07126e0fe2439ce1705ee21ca4c1cc9d02cd0946005816723721ea20b3c00b2196260c0b38081192a0814128805f218636e24c1c1670016017c04086ab04161ffc86590d700aa023c4c190c302b628ea4c1c6c10f8a1d6c37d86d721ae19844c181150226005c66682f71c2e388c82683f91c31333636087c50eb60fcc86a49838cc2174c36489831c2e41341fbce190b620fda4c1c66105ee21cc56d904d0cee43e2364cd611c46423c17b8219022e005410345d3990a36ea0b3c00b00be020435587ff2196435c02a81670ba61dac0ad8739192a1b24047420b8102017c3ff800b2196435c02a86610416053c0a88153021a325404186ab05ee023c36087c50dae260c82691731967344c26e8d069697398426e826a930707946ff420b8102002c330820b02be057464a89830f5241348dc8ca101ee2d2a650cd17084a341a3d4c15d0f51325664a824f04a2385c8dc8e22992b432c6dd8dc3237236fa4c1c4ed041605740af80810ffe002c86590d700aa198404786c10f8a1b5c37d8c95209a46e464e898302220054055820d21b2345a4c1c20b193a057c27b82f71306352264ec00b2196440c69e4c959a0a370c70b80ab23212d2e8938d6092e31ed4347487382463544092812719aa32848b5908d223a35f2105c20b10e646fc68948738416198426e87a9209a354c07b8d068f5302048708d508ba7017c00587ff02c2430c04091b91bfd082e005805f01021aac86580830ffe435c02a866102b6043417b824f011e082c35f86c10f861f143b186d70df6059c0888015041a174c71e8e61209a43e22e9c0810ba51aae33086ab237638f48e491088d5717a48dc85ff1c7a107471c420b8246002c86580810106056c086824f05ee1ffc86b80550cc2023c35f86c10f861f143b186fb02ce1aac71e8e611aba413409281271c96337465585b1211a086410546ab821a174e26e867704d719843d441678102017c00585e9237217bc2ff8e3d1aa2424471c410d8cc2385c710904d09ba3862041d0d509ba3732040c7ff0016432c86b80550d56389c0408d311a3e25c4128808e8103059c355800b21961984086808301022b6c135815f1b76388c2e983938b623862135c661021a020c0408adb04d61aac1c387ff0c5e189c0b082050baa162456c408184d6059c040815f22b60e4a040c10d04d6389c35587ff0016432c86b805510e60204047487390e6043613581670d560e1c00590cb0cc2189c318816302a2054c8548dbb1c46174c67e849708da38642d884dd179d020e086826b02ce389c35587ff0016432c86b8055192a020c0478c9d070e) (q (ReplayFast.packedGroup 6 0x2894514840f0b3a0f4c50c48b99ba236342b989708b9b18cc313808305d20d540b383870c5e05842e69199042e009c85490c10baf162c81445cd990a0bdc84785cc81070d540b38387029e057404190c107ae442c033801f007e085c3308c8505ee22e42eb86771162395c6b048b989ba2d2c6ae8cab0b62049c45c45cd8cc2289c50f85b11695020e0ae814f06aa059c1c386652182173464c808321162a2626e86771af9173631986271cbd0d560b3806b0c66189c41085ed0bd215bc2f783551b4601641298a8905d2341c05582bd0b9a0bdc0bf8af103a6392c37a86f102a61df43da8d530dba1cd4088816523b917362e68dc495e30af4055825300b2198417b817f143e074c27f909d0de92a267228387029e05746a98e511c96329404786bf0f861d8c40683a7077a0f1c7148e490b270d5c241839c86ab17a42e686330c4e0d5417485ed0ade17a4410816700d637842c98153215225c417b8a8919de369c69c805701561064050808f0d821f1436b811102462b2e1388cd09513054c0058a89057a424461d4a8982fe01642f6856f1042187c330862f0cca289c50f81d3081e0fbc37a835700961df4363808f1c7a0f4c0f68567070925c60a9806b1b9234f46c68cf308320284364c059057a33722c9c6330c4e0d54174882102ce002c332863102c242a42c98d51206200fc20783d306ae40ec248839c8b2717a4410816f04e633421aac5e90b9a0574410814f02ce0e1c0358de106aa020c17b83930d9236b40bf85928d93053c333866309ba35442e9c1f10685164e02c815d029e17b42b7882121ea357472d8e528107198c29e86611b9234f40418dcd0a3a29ac18d8ad48727198c29e800b0cc240c46388c691882147456a435582ba2084331814f0a7a18cc31380ed05c207c4005903118e2313417b8aca82cf059c18ec00b20d1059e313914b0c5e164c319831d1b4639348998a89229639340ae8166863b452c1a986270c5e164c6b490fb00d6199c3198b6f05d20d540a985d3063a07fc8bf91990426085c0a3821902f20e4c3648da119de34e464e8d6506a202ac09380350126006c4b880728d930af46828ce718fa15dc049850087270e4c8988573072719845128a6f021e228a18ec6270c5e164c578831d1b42363417b85b10725174e313862f0b26199c3308db11a2e390415e8575144a29bc8cf810f2332051c45143558c66189c5b782e922960d542e986c904252dbe313914b0cce18cc331814f02ba43040f882e1068638e46a84a8985d2341c15e8a2515120bdc18a85cb1b8a28e46668a8a863b0af418e82f719e52bc66e182f715e129860058c4d05ee2dba364c6c9196642b2364c6270c5e164c33086c91b6236846d684dd0ae229ba364c6310c4e125c33084d714de29842b986c91c8143060058c750cee31c2856c26f1aa125c64b886b6a153199420950a7a22a01da84ec77d0d9e0392848c1f119f5423e65985d71aa219dc19e8e129967137465982bd1b5941a68348c589c47225418b88aa863b0af46828d171c4e0c725b7c00b189230ec5b78c749b87198431786271b86164c71184d714dd41a60f88df89a4f18cc31382e9001619846248c3b18b240c46934e57824e32ba6bece610cc6395a1aac2f71afa16c433b83549afb189c31785931c82398426e8d7c9caf14f48348e5695ef16c457b508b89ae175a834c66105ee19dc56a851d1ac135f633082f70cee35f456c4e5f83e20b8272dc0a10a01394672280a11aa538f60058c41014231a26f0cde1049e09346cc4de19bc236ea71cc4dd1c1d045e103801502fe045c6d184dd1b5926b64d685e49c4f389c68b4e2f8a56124a344d1cb0d1236d2713c5b119e5388e6e885771b1937861298d8c9b7f023c87686be9b3b1d343534d7d8aea36c26bcc3251535355e10e89389aa3478c8f24d29864a4792693c2f7057a287a68fc2131b75344e3318665229d342e3308c030baa2ffa680c60f0bc933f6047875b0d81175e3308e3d1b9a398482682f70bae392a670c37707c92b2e3308ad509fa2b2a66ed0df011d33561269096999b09cc1094ca98e9e1d6e3e2875a994b198420e841920d1328602a808f0d7e1f0c3538063000e140264ecd8d2332322264cd199082532562f785d1179d2bde5e785d115ed2f3e8878af296df0af4578c5b1144d2ad61df842e94770c9455149838876183a355c06b0d5524de2fa843090e705e428047ff88c6022a3d4c24904a63642355c0ab057a022a1c9c57115e10d566d68e610c5e189c71e8593063b15dc578426b840a388a105c055076a0e32086c09b084e15d48454085994a08fc040c21d0efd018633083fc80bf18bc31390cb2291002e3ff805f0136024404e800b1a4231fc6968403104245e2005c05f013a024404d800b0cc202040a88153010a44b4086820b04d601847108e4b1cc20bdc2eb406184d6043402f8091013a0214896808102a2198418e8adb00c219dc1c94061821a198418e800b00be026c04e8085041602040a78d171cae0184565846709fa397c2988ad480c3002c0868081029e017c04d809d010a082c72b8e4102a61984313863109220f540308aac863b09ac005805f01360274042820b021a0244896808102a605440a786610c4e18c417b8cfd1c4638642d8831d092244e470f431d81020544005805f0136) (ReplayFast.packedGroup 6 0x38542b587ed00be085c1eb801f00cd1fb66ba8dd90cce19843328dbb0476086c2ae896e8df7011481345d79bb2002c62c81ef1aea05ec12380590cc6199470e80a30a0215bc68044d78bee424a0e6c081010638640e684d70bad1b5e71084dd0baf09ac6ec862f0c4e198c33286070b1617cc68541cd9bf237646a4809f1b32091c02c800b18b207bc6ba817b0bd217bc2f6856f039a1bb43e1870b04d2086410d8d1e86a74744280408186a6054c04043f985ee2272040c08107f2175c1a9808101061bec36b86771b5a18bc31386630cca181c2c585f30ae6439418a8bce8df718cc3138e6109ba35440a782e88baf02041fc86630106199c1a0835301021bec2eb86fb0dae18bc31386630cca0bbc303858b0be615cc8c98bce8df7002c30f86610c5e189c331866518ea36c473081ef09ba0bbc303858b0ace1bec15e814f1a2d1bee5378a730b2a29b22e9c21b12710d4e04080830f5201ac33386330c4e198c1a283531b4637947268d5300b20c9404f912b1c9605741748d0713120af450b82f70bb2172c6e2892f21b50d4e041835302ba18cc31382e90cc6199c1a285d286a7020c04083530daf37d433b8df08d8b198454d8aa309ba16c473046c18aba307a2e9c4d71aa10d4e04180812182174c1a98db10baf19dc6d645d39ac219dc6ae43538cc6199c1a28661064a0d4c26b8b2d0b96438c5974353813e01643d4806b1cc246ec26e808f06a634a436182b90f6a1bc40f781cb02f6362a1aac0590399081e3338665216a084a08bc00b18ea313462085b105ee28ea040c6650106020410b811702f2009c00f87a90c6618bc31386630c62053c0a985ed0bd20ba42b782070c1e163c82084912049081e0a9814f001631248188c71187601648f181cd01560af453841178cc6020c3328081042e05e400f862f0c4e17b42f481170bae002c6248c410d3601641928a1c822f007c005862f0c4e198c33285d718a1020604186330c4e17b42b780811b46371408b814f02a60ba46838af11c95045e6e2817f00b237946a98325013e2872040c5e90bda020c319862f0c4e198c3328081029e054c1748117040e1b04693420782a6053c2b787a91b1a3734679805909ba02ac15e91e314e2074208bc083022e0d5436290a8822f199c332823f0c66189c174800b0cc231346da8d8d1b9a33cc26e82bd06a624ac0f78696810317a42f680830cce18cc31786270cc619941a2811702ba0ba4040820705ee174c360c03f0baf183c891858e8ba7002c6248c51188230ec19282bd142d081e0ae85d28103198c3338083068a18cc31385ed0bd2045c0ae82e91aa215bc3d4806b0cca08fc0a385d305ee175c1038d3901023222103c05921e205fc02c86f50de21df43da86c70dfa083410383ef043a44dc04745d78c66189c1748d911a8246a44b88c908ba71ea46da8d8d1a7a33cc02c8325013e0af443845cd8cce199411f800b189a1b0462841178cc6199c04183450cca17342e986d705ee183c08b88b91b5a13742eb46d78cc6199c04183451b1a045c0b340859b8a3794333866501090d5617b80830f5201ac33386610cca08fc36b8355043a025449c87ed127a13741f78dad011e05fc8d346d7801619848188d5718651b1617b866102a6002c333866518a237c426e835303de08ec6b68939043e324401f90d3204e41046628ddd1bda117455e46c1801631040408c3284a31b14047411780b2198c3338083068a1ea403585cd0ba6094417b88b90bae13746ae8325013e2a8c1f7808f0d821f1436b86fb022e086c6c381ef1c1d175e01f86630cce0d1430f86610c5e19941a98a9b064a409c0f7856b1a9a175c69a48b9807e187c330862f0cca37c426e8353204e07bc6ee856b1ada175e2ae8ad684a300fc03886630cce0d1421687a900d636d469e8dcd04a2027c6948423011e0ae436187b500ce1bc41eb91468ba7199c332823f028e174c17b85d7117213746ae8081195522e63308a9b12720c9410e8c808baf19846a08c911be2049c26e88b08ba719846da8c8d1a7a3734093832509ba23122e6c00b0cc231346288c4120620bdc6bc43558cce199411f8661192232ac26e89390d2e07bc1a9c6670c66189c33182e10682354218ec4c100cd059e331853d0cc236d469e8dcd1b920c9426e851d164d020e0418d251a563474037805904a6059c8a88d3122fe466410984251a3631fc10c8035214e024c33b91e882cf347412980591a5601bc41085ed1a5a15bc20c831d2332085c63f817902cd0c7669588211a5a10642f6856f229634740058c3d0c6618bc318831d012e028463f8d19007e0d4c0a78354863b094c02c90e88107020c18e43558276019c0f680bf072e065c01443538bd220845654167812e1402041c083001631940f88e0281070d541a981670c5e189c2e68153010645fc8cc8217004e174c2eb806b0016312463a8c41188a30cc02c8425006a024c88c45d38106466485440838b9a054c319862701060ba41aa835302ce298445c83d70ba625f601f8066913b16c48b145d38c66189c1748a610cce198c0a3889d05ee2bdc2d8897d0ba62a8a57bcdb11ac232bc68b82bd12e3049c44a489d8cc236346468cf31a7a0af409384d7113922e6530862f0c4e198c33286050b1622e417b8af70c5e189c2c586630cca18146d88d17057a))))) (q (q (q (ReplayFast.packedGroup 6 0x21433383411aa20fbc090806f022e059c3d48083040e37541358d452166027c1929095142e080c0788cc084d7017c332915908261bec20a420782aa339c67b809f22ad023e02f814d00be0214047800b18ca07a46d181ef1b0205ec70c87a902aa341c02b82bd03961bb43e1870b0c66189c1748de5021608043338663068a354c04f8325142e099410182192281023e1a981e903de05340aa811700de020c6cc8d491bb235d4123809f02f60564710909b0a0215bc2b985ed04d5020e3318667068a055408b86330c4e0ba4037810b04021ea46a883ef07e217340418d411a7234d415e86cd23861bd43be86c70d2a023c04a8d0f014e0c9a041c7a902aa045c04191590ba6027c19290950432084c2eb40838ea2081c04183250d2e4252041cc911ada36d410f80828baf03c465e821b1981174e0788cc48b9b05546738cf719d6027c19290950432086c1098cf286a701bc085820102aa002c33386330c4e198c62c8c51187605341248057068a1a6c6208353064a084c865821905d242541f78d288727432c02d881f1a0a46e4713435382aa002c6288c3b18820c941a980f1186d0d4e0058c4d18a2199c330866522b230cc11f821d128605642688c70810b002c04281e503ce3152193c0390035021602f814d010905e6012801d07ba0e120b3c16719f504860058c54810b002c834805f0c66199c30f8661010a0d4c0f881ed055e05e48cc82170046048406c814a82f3017c04281f1064e07b41c9817887f302c406c4393810a07c41a9810b04020554313863100ce0f5c1f084931c06198421b850f190a16c470943538082199c3308d5a864f017c042882103e207b44d68271042605e633386630686017c0aa86330c4e0ba46f08e030c5e18cc0cb8d5102aa045c08582010cca01bc1f783f11b7233ec0b38413081e456401f8d9502fe425c37a877d0d8e1a5403383770052029400d8179197200e469a4179a2be381a0b3c2bd1b29045e02b805919dd0216085820102aa002c6248c65188230ec02c825300de0af40408c75084a16c4626821322fe466410c8c451866024c041c035214d02060378059001620846348e3d0832023c36187b50de247440e9817902fe085c626405f8016017c0408c3d03d2348a040c05f0016020c040805f2196199c3328085022e059c0f481e30476380c0a982f70cc2375470784dd1272086c6b84167822e0bdc042808100be432c0058167064e078462a43278016314433386610cca311411d85d282cf002c81c411780be432c0058c4d03d236e2042c05f03ce002c0f28c548103020402f800b010731640f48df88103198c3338081068a017c865800b0cca020c6328de51aa63714042832505ee2a8c08b8e4d0b96181c5524117807e344c35f85e88107198c3338081068a017c8658665022e0d4c0b3832701060f5c0f1823b0bae432c33286d7082a0fe40ec902c8107017c04086630cce0d1408b835302ce0c9c1c990cb0d12187c33086330c4e19943188d690b9a07a40f18083055e08ec88981450efe0f8421b86c501b11dfe333805f0102432c3448663068a045c1a983271ad2173433281e30476175e88591128b9b0bdc86590d70c5e189c0f481e30b12175c2e686d78cce199411f8df51ac21a5c3bf43278cc6199c1a290cb0d12435c3328db51ba234f4212809f064a078c30385f310460c9a0b3c35300be02043318667068a045c865861f0c5e19940b3839303d2078c2b386d70cca103c1e987ed86ae0e1236bc6330cce187c157866504760e4c85486670cc2189c33186650c62444c207814500ce0f7c06c853f0d8b02bc36b45cd992a17320b3c16715120bdc6f88d5d064a1b121a9c05f0102198c3338345022e0d4c2f483930d7d17362e687511a8202546404751813e024c64846bf8872019a2ebc05b1bfd173604786bf0f861acc2e68d411ada32440938035043e01ca2e6c69721250e4e332803f008a10521a9c0811a25045e865800b189a314462085cd05ee045c19291b91a2617a4630843908162a541d68c5c8103017c005839300be002c1a9808100be079c2eb46d78926143a2f2c3990925175e865800b0cc231d462685b105ee42ea040c05f00160e4c02f80810bda15bc2f485ef2372208486590d70cc2175c6e28e451ca238d4127805b08360ecc04786bf0d861f0c3da87630ea210d48e983908baf017c2f6856f2372208486590d703ce002c6268e3d18d23184127841900b60d441d991008103017c00580810727079c62c435383ce3192040c05f0102079c86040839c1e19dc709408180be432c41081e70016313417b839280bf02040a9805f1a5601bc0418d251a5e0d4c33b8d3086a734942eb8d231a3a348469790a1001630f43d481ef1a360d4c04a8c7f007e019c1eb914a86a705ec1a945d79a5e42846928d1d00b21ea4690800b187a198c3328d2d0146348c0f78d1b0c1e05ec28081cd8ade1792040c05f1a3a0164695806f010634943d48d210402199c33183451a320c9404f808122a234c4212808f0d7e1f0c3859095238a08642e488730429020604f8d25064a347402c820101020fbc69482b910e1020603780810bde17a2040c09f00b2252a02fc083010238640e681530dae054c02f435380b20d4a02fcd9900d6388421184dd1bf2002c62c861f0c5e19940f785d70df6) (q (ReplayFast.packedGroup 6 0xb0c30982ca992313741f94c8d843a01cc8bd91888eb31d640314c898b0a0772642d0c90d7201d2640c0ab0221319601a8c6498ff00b403a4c7da31a01ca63ac5c10ac9029e05380ab1d6131c6028802898db154c32b863a98d310a42b8838c98cb088403b90dd04d13186144830b0561317682b873e98b3080c2e58fa298ab0c6c8404c5180fa052a626c26f069131260da82ae81b7112427140d781b6007406b48618b9619ea3f1c7e310c131161af839e94e3185c2af49f38b76183a426c6f1052920ee31b856a8fef058c29d47e390761ee439689f3109a1fdc53887e298830c5417f4c3d8cb2125a61dc65905c530de34182750c0d30ce18181bd056d300e0a9853697fb1a0433a4bcf8d0210f429f4b6f84f60c5c163483ba0e212dc41d4b4b860619d2597c28905652cb618182b090271b6c38147f78fee204a40ec72f20ae0bd2404c4f709c51fde035806d0602454c17f827d10120c4418a87f7103a0bac185868515ef05d41a14af18aa200a256dc6730cda181256bc68304ea0d22565c37d082d2ad63dc865e867f18f419f4aa38d0619d254dc5510a9e00a2544c1710a7929c6279883a94c345941954a3b84c2089250ec27d0601285e037806d12e127ce277883a935b09bc1a049898f76197a4b8c5450b7125be02c875521fe4294882801106a92596339840e92970d5c8ec4943a27e0ff249ec6b50e9d24e61a883bb071a24be6ce8062925700cc04d83c500c522e622484e0913b171420a42338892141c2704231a1a604ec0238233046121ce23380e485af120c1ea80ef05ae0e72438c07d028d1bf601880628d2b009405980b5074a16062bd85810c7508360bf824d05ee083437e885f0d2908c611887c28d2b0af434a42d7859a0b5c411c36306c218ea3aec06d049e1d7240fc30b055d205e3f78354901b0f8421f47378e6e477a3d6c7ad039d1f2e14482ae8c070f6403345fd8b7a17f433a46018c06180433a47c78a86157a3e2c2f702211f0e06a80db01660aba3dec34d07151ed63bd83848f670d5400c838c8f5b43f41c847ab84fa0bea11bc29520ee1cf41944235846e08d433a47a988da03923d1c023038d1e8606781ad00511e761ab83a48f2f018c3f786948f2b1a4403147938c7e0bca17cc575069a0e3211ec43705f108e611e867304711e4621c860e8f17012411a8787827e01fa3c2c02301720ac40e3477f86fa170482985648efb1bfc195477b86ba0d6c31d47758e421c5a3a5c095006a08843a5476b85561d8602680d88eb31aa435a807485cf196417042df85be18b4173475183a243f41c6400d80de00323a5c06921cd140602c85008e8f016466e410d848e0432247c48f09211d16036918a8e87027455a4739883a203239ac24923891aae12986aa8e67028c81e420b8836082a005c00b2061018e02a8062822301ac08841cb80b2072a03bc06900ed08260368208822701ac089438f80b60e3a1c6c05b071901ce034807287eb01bc1fa438b80b60e2a1c8c05b072104560358114839f01640e741d380b2074a0e8c05903a1039602b80e487e701bc1f9407580d201d2106c06d04191b4e3de86d28e4b1ef439246d18f7a1b4238fc7bd0f09006e3da801a8e331ed43c846eb8f6a1baa384c7c321e51c1e3e1875883071d140c146ff8e8a1d0a37ac7450e651bc63a2871e8ddb1d1438446e98f561e72372c7ab0f151b8e3d587868d1f1f2c34746db8f961e5a36bc7390f291b5639c876a8d9b1ce43a546c78efa1e8a362c77d0f251b0e3d0877a8d7f1e84371468b8f8a1a2a34dc7c50e8d1a5e3e286e88c371ecc30d468f8f5a186a27ac77509e9060e372818280371a3c00d468b8d16006a34ac05919a9159e31e8566856718fc15942b58c7e0ad2271c66109c5139633084e489cf198427344e18cc213822b2c63d0ac915b631e856c8ad318f42b4456b8c7a15aa158c63f05610ade31f82b6855f18fc157408187da0202344c35f0739187e022903a8baf002c63a45d3801631b22e6c00b18c90fc60058c5087df002c6264393801630ca1a9c00b18790d1e0058c58867f170433a43278f561c1a17cc6810c1d0996182823a840f0c242e2823a840b092404f832504c908062e2840e82cf1bfc36d411784a601648ee90970de21ed439a4083868e19b419f408180be055c02f80810642198431786270106059c13a85e91806162c08b820482cf020c100805f0102059a041c05f0102205c691805f01020c843178627040e09d42f4808284d713f44b2420780be059e0af88171c71020602f86330c4e02048a641178ba22ff2047c7390ec1020e2c582050b96342a040c05f02a201bc0af8083011e07c415c80810402020c02f833302be054412c8311001619846209031189a2cb456d82f906521cf43e3871905da20544f940818106017c0af815100de0204047d17f2332084c10c81f1001630f46209031188a30cc0558035024e024c03981130d6602163e186d48103017c0a881f100163124626824d0b62020463a408380be468400581f11875017e0478e030106053402f4083811e37e402f8085011e0484037810b0c66189c0aa82e30402198c33383411aa20fbc04190cb03c61a2408b86891baa351402b809f064a420c84a411780de05546738cf70b9a0c941c9408380be042c319862702aa023c17182010cc6) (ReplayFast.packedGroup 6 0x442e0cf829aa21315242ea85b29a37346c30251038b8e30da880c163209543f612c823aa1f707642c750ef84e243ba84ec317213943e61b38556a1eb303c24d8be2a1e719542c450f187c601141f4477d8efa1f52877c1b9047543b618b8a52a1d7190c3258c20a0f309ec83c50e985ea0a5c13d8a22a07b0c1481e45918b22197a873c5a10b4a274a872c5a10b4a23725e5c4fd1795438e0b290d8a1c316842d18b8ca1bf1cbc4c4c6431311437617782dea1b70c4c53050d9862e298250ec10b1439435e012802101b143562748b10a1a309ec14c50c782c60caa862c6350b11430e2258028a183465432f50bb84e2090a85ac64f062e19ea857c0c102160522856c36707f9425e3429096a157195424650a983221eaa853c36706b21592850c6350c521232697c37d1a5d427638d905ea13710dc29e5097886e14da84ac64b0ba219e2848d091178508ae0fd822b03f13c3e78a85f51e1d42462e88bbca11f172c2ea8b86a117172c2ea8c12a107172c2ea8bbe972313ec27e8b908b2316443dc5081889a18ea5ebc4ff17ad41d622680eb187941a660c84fb1809419e0518dbea0b313ac5f7504b8d0214f2822ca1d032226fa3e4c7c90cbd40f613782429c9b39345c5503b86fe105a6e1cdc3201915ae37487d10cf5070e1c181c30ad540e621c837d07c93c4e7868f150cee3c4a66dccdb199619dc66f50338ba232f2818c383082d409e2cf8c089fef0c5488d4ff3837215b27f8c8df0b4223727acc36d19313d161ea858c9def12b4257849b16d13bd618d91531de7460433d4eed895a12bc4ea43f5813a0fd2088c42502210016124800498ab193c62a47a183761e823c2c0af0f09330602c8cc0859702741654e538c8e394a76bc035227937661dd8dd899a310a46684caf8b2e32ba76ac09700e91e462de87908e8b093c3a2473981421ce239ac09f0e69390620c8e409d530c5c8364c3385e230ca753c15700bd012602481c69d3f01ac0368a1c9ceb11ec4a54227833e089a735c01d004a0e12730c6370b1d397e10d82049cb716842cd8ae89caf16842cd8c1c9ca7127c22184729ca3168c2ce85a7184139362e885cb170936ee82583bb1b752e062ca85a30b422e225becb8317022df2725c17b04a6072a724c041206d39162aa80289c830d3c1f94e3d807a0ef42ae83709ba30c343408dd09c7300846ad8e3585120362714c18503b9389e12480a30bee40ca252c4a1094a12ac5d94e2180420e7235cc5770d7138761f990af02253866311861d092d385627183fc8d4b1a9433c4e138a5e19d23a5c4d302250686110817b048e1d2c70983230d6e1bac42f81a103960a4c15c82f29c2708840394e0f84c20cba6f8c3c51be1381e09f86749c070f147124dff8b7a159a6fac65905d136d66da8e9f077a3a9a6dac3b31b6937c61e58ff09bdb16ec69746998eda1182219c699086537960bd81ca9bc3080c8054ddd8c8e197a6ecc3c5079a3fca0bfc17f0a013756126911e9ba316fc33a4dc59b8a3aa26e6c4090ce9372604085cc9b8b0eb47514dc38f7241dc82f4dbb87960f347fb4db5875a3a826d8c54d0acd36b631a86290925164683b829a8b1b1644314858c8c0318040fd4da78c8619e26d1c5c500fa105a6d0c17b0f29366618a907e9b230d441f94d8d8b76159249ec93d00e908de13d82369b17476c1344d879d1e03e47384d8181e239c26becd7d01ee03f47744d7d9dea03cc78f4d7983a642ac0724d759cea03c47354c85990a044a6b8c0f71eb135b62ba8573200135a61948d658dfe1f52628c30d18a1358683b8296991b03dc07e8eec907720ec1574795848e14023afc6350c72065a380c34d07560e2a36ec17b0d7309541aa43f5885e1e543b3411187ea1784363875e800b0bdc10e86b90222001400a8c8c8d731b7486487010d721d140038072991b09146464d5d815603926adc44b1aaf0d9c31d460d845a406a304c6090cd618326a9c4490c26184427184e102160fb417e8d010b65354608583ed09c9353636d87169a93042c17e4d4587da16ca6a0cd41018a032c4734d419116031c4ee4d3d8d0210ec29f4d398cb218ea69ac685208934c622484e1188a125a697c54d0ac934b618685c500fa08fa1c0c379070200a2695c317065521367408f81075e3e0a3c4c84d0f1134a60da82389a4f06d415b4817902e018a692c76f08e1348e18182ae8d270d443494d218636316268fc5bb0ce9347613a860e9a37171c33d4d19837a159a68bc4b71a27032c83d4d0f8dc61c722f2c6550bc9342e82b89be9a0f1ee483b89be8ca7194c3d84d0584060c042da8d018dd21cc266ec02d1273108449c4cd599aa3372351c6490d45335666a8ef702563b5a67dd0590f9d337666e8f448d470b1c32f86a30f812d2e31f8b4a99ef11242734cf38c920a0c14b8775058d33be31f907499d710dc29f4ce78c920a0c1899066989b0c146264cdd9de604b476a4cd5824a049c75f41958326065431d4cd18aee0e42666c0db07f9331603784230e1133061299104834305ec0d04cbd8c9619ea2e7c73d0e7e41dc3dd85ce9973010c0334cb38d0216f43034caf8b4a16845c34b818b36167c2cb8b80995730042758bc0994b13ac60347c98f921eda64ec4eb16e532662a2855e94c329848064c959d9203ec75742cb88360ed449783908587))) (q (ReplayFast.packedGroup 6 0xc6c95c52d38cf64b4c33c4df582be143c0ae8df4a5a742d418a8a2109f6287a8fdc07d08252ab631c82e095572ab427f8aaaa3cf0c548f351f9a3f6297a59dc4af143512b68fc8b0b163612b459d51f9a3f212cc2578b02a58f42d4963867aa5a33ef47d583251ead4b3e18a82faa59b2e4c27f8b9ea5972a5c18d8a2ea5930c5c963c31514554b160768c3ca5872cc427d8b3aa5831c943e740b3816602d431d52718c8649c295fc29105c14af60a98144a57726fc18a90a8a5732c7454e52b7862a40ca95ac45109c54ace4f284ef14014ab69568b1aa56312dc2558b0c895312a425a84a116d14abe5e384a117d94ab62508b24a557250c20952a9896e12fc4a752a7896e12fc5ad52a5896e12ac4ab52a38caa162a254cb9d09522d7a950c963094225aa94fc0e112654a76249929b82ba123294ccaff01c228b294bc5970b42283294ac64b17cd4a4e4c3819f141d4a464e1819f12994a3e50a85a313a94a362a285b2a51707ec65c81f4a5131664616528785e22b5a942c0e11e71346e32187cd1a354a0e260925aa27f191c89f52818cae162a93fd261055d49f618b8328a4f702640314ceb898233aa93cc40d0a7949de4c6819f142949d63279273862e172c13091d8a4e319343278a68a4df0304230526d9aca19ea3bec3170efa42d23adc75b0ec949ae2518b94a4d3195431d8e458aa6391290ac5552429499e0cf913ea4cb46fc014515f865210e48af52638ee611c23e4c6430f912e8e2778ba29a3b16f421c8d1ca2c31a0c8b04989a2ee26243e747898f123262930c1ad037600a292fc65703b2154c1cb858ea4bb193c369525b87320f8a92cc43924af16f420b521b889631b284fc5cb2436427c2da5255981e13bc5dd5253a2fa10ba359c7070d65494609b8410a49f06ec15a4bc989d62f2255ac649156944fe89f845908b646ba926c1ef0569492e5f784eb1755455e18b85cb22ad492612d86c384a21b0c282524797ea13ac5d84d6984c235a2922c96d09d6256a921c079029549062778bb6a47f09ec0658296a47b042c0a247a3809a1e8a91dc19905692f4627d84fd17a1256627484ef12b109ae27d826aa4733aa48319118963b13ec58e456b8ad648de2a285b4a46b2fe42758bb8a3ff13bc8ff522d89de48b277bc4ef1ded48ce62e8296a46313bc4f051f789de47da917c27703ed48b62748ba0a457183c0f683e4a45305140a39227808e036280bd0170cbd2e965d28bae897712ec5af5225837a15a2911c44b0c75488606881c50569487e1c08564a43b172c85a521b8b96193c33c521988924752904c6552411485e1cc83e8a42b075c2c752138a9a15a2908c39921e5483e32b9208a41b16ec6d8520b8b7615b2904c3990b1d481e27b9188a40b06fc2b6519d89722eb2535c4eb09de29aa8c1d183233940c62e080792061480e327867aa40315242ea85b4a3ff13a45a951fd896212d45bd51fb94fe12b452751f9a3f22c42776ceed13aa280425689e49ddb47ec77684b9138947ee4e584b313b547e625c8afc9fff29542598a46964f13bc2758b2687132dec60c8bdd182a0e242ea8ffea3e747cc8bc91f789d2276277bc4e9174d127624e8ef7097a12945ce449da3f247dc24e51f997262ecc2538b54a3ef127c2598b62a3eb2d542758b6aa3e745e44ed449d96f612745ee51f18a9217242da51ef8bd216224f3c4fd09f6279a8f6c34303d60d128f5c151028947a62d389ce93a328442d389d0a3cb272c2d389fea3c712ac25f8b62a3c30ff420a51df837e15a28eec64320f5476e32b81d90a9a162a58ec4fd163947666b4867aa3ab0e742c74d2f8b8234ba8e9d0b5062e35a28e8c5cb0b66184433d51cfa2260f928e6d1cd174b13bc2748ba4a39b463c5d751cba39616842d38b7ea397308c2d28b8aa39309840cf8236a38f171c3034bcb89f62f2a8e2c5491841470e0f3858ca38329d418b8b30a37f195c2aa863aa37b2fec2748c0ea37713fc27d8bdca36f09ec83d51b58b8e16340f38608a36713fc5ea51b18aa206bc2b351af9a1e32628d6ca0109e2224a289c31723561484289832b1aca41b28d5c317201a43643db8517202641b2853c5bb214d46a62ea9109213e32f268ec6831a39469e52984e914a9468e8d184e909da23928d1cb9f09e2238a8d0c19f062e08da8cfc58d03ce0fa2862d0c5091944de12c9136a1ab4354587519d975213a45d9519b974213a45d55197a212427c8c4519589d62cc28c9c4f3121d23de27988f6a323032c2c8518f89d613bc5f948f789d613bc47b518b80a20e128c4c5d50c9619e255ac27b0f5e2ad28c1c4ef09d62fda8bcc4eb09de27c28bac61d0c4216228b9c6c50ea945c627e8678a2df13bc44f516d89e22eca578c56d0ace0e0c57851638d061e428b0c2750681457e2e391229a1f343c14d515b8b4a2d528acc4492255455e6b490b4a2a31534698514f89de2cea8a5c4ef18314526277890694e31e0c83b829b052a117c5385147833e41e683c900ca28b13bc463514189de2cca89fc65f0f721e0c83b8c9908be0a6a89ec4ef13f144ee2778888a27310ec29e513782c60cba899c43b0a6d44c621d8604a25b12cc806512b8caa0e64246512788721812891c2590c11447e2c681e707c944760cf911984f60a526abc3651aad44562c681df0c11443e24f84af17a9) (q (ReplayFast.packedGroup 6 0x4460738110871337646e2411183c2143c24e8199099a0b4c18885ed022212742668b9117a60e2432184eb173e41ac58e44538b7642b42b243f78a1e0bcc1908fc31f7a3a3c7e883c51555023e8d885650a9e00a41cf84cd01d236b2002d053263a16ec8d8837b0052023c31a854d0ac2001495a811d09ce10140a985ed15b504360758dac800b043410a86290c6e18d401484cd07ee0e8408c90ad0a1e127405284cd024600147e28fd11f963d24213835109ba3872002c0e70a1e127426685ef000a0c44167806703ee09642f68111093a2f4c321865f0d3a2caa088cfa51f220934088426ba3fe47d2002c50f093a133409182e903ca4b342058ed9000a09ac92243f7821a03ac980410d83ba4c52047c5bb2362023c10a85bb23624c74829837b0052114408e84e707fe101495a84f70ace0664052812307ee114c7a586890219114e28692b487ef13dc2dd8567033202941cf810d02be039c2f693190c11043626682f30642043416eceed095a48e47ff410d9f9a3d247cc8ee11f8a3ef420d806b0f8a093c04b805b2161039632b81d9017703ac17240b99ffa0eec756408f8b76159c0cc90531cee16ec8d882152572159c98e905306f600a405284cd024618f4047856f0172143c7a582f306423d247cc8fd11f7a1f1436c885f1baa3e240ef81e31dbe3eac7478fcb00aa026c98f40b9889a195405d80eb01720bcc99040bb889a0ff4248815f02a6017c65c80b31cd9023e2dd91b1263a414c1bd8029099a18f404780e5017602e4073865a81cb0dec04783a10a1e16ec8d892b90ace4c748298029014a1334091863d01ca4b5c086862b0c62114c16982dd03d6077c97442dd82a217b47b6814485a70b8c0f082e8821b143c2dd8567099a18f40868cb90ba618ec16e82d31f123ce47e88fc51d1e15d423683bb16cd04362dd8567099a16ec8d882150a1e3b7c0868f491f323ce47e88fc51f7a3f2c26e83f6821b17b40f781e10b764c642878199099a17bc6b68161021a2aac1c48b9117a6058c595859f09d64bfc56c40e585e6039479c8fd108da3f12047c5bb2362085495c931d20a60dec01480a5099a048c31e844d0d9603ac05c83fd05e60c8402f8fcb1e923e647de863b0f8a122424586df1fa23f14047842309ba3642365c44d08c602940728659260103962dd91b1042a0bcc1908f491f323ce47de87c50db21b2c07282bd03ba3e22953d2d725c90836179832103ba3d247cc8fbd1e7208347c44e779dda12b425d92a9254e4bd473b531983d64c6232dc2f30cb64c86705863aa57316ec8d8931d06f604640145003a5a64ae45194d6d82223e941278fea82233e947fe90071f22400c2ba835102212cae6b6859f165613a459a531f88461d7298ec5bb07064812829c5bb0c7a0c1c341827520a619d4307856508160ffc792815100bd3d2e32b81d923a93b96183817515ad00167728fa51f6a3d2c7f58095000939be07e80f11cdd4c6e0f282e8a6330b7c0ef8567262f18dc31482e2a62b0bcc989c06703f13f8e3218fe28b07160c31d5311860e05d40a5530f89ee14ea986c4e102b2139a8fcc6570b1d3ffe7ff91f88aa315440d88566a617052c0a380b10ec146ee02780d897a746ec5e98bf6a613112c1b452238cb2488a0e2d165065906ce0e281b298db0a24636512584063102111c2030445360628380da9afb35f473c8d811ccd35366a685b487270fc48928392a60f086c194530384361eaa853c5c709ee19fa840c65521013e5627789789ee3465458d4f6d8cda181a76fd0a707f93b7633093029db33b647ca8edf043e3dc276cced90436088476e4ed99db208747b64923862e0c544915305862a0bf2981d2d71a71251627789449adb35b45814adb8b7615b457883ff023a2b6c0a352198c564862976c58d25461a2295ac11d256934e62248d38a537080c17d519180a21592892c213224a08741f74ed5806e3b525cfc9f123222e7a792c14702964a6c0588157009e017c777c359005139de73b8aaf09662afa73bc4af25d939b673b8efb1cda03dc7774e77a60639dc07e8f24a60703c40798e7ea5cf4b9c4905301873e124a94dc02702ae0186030805e9fff3ffc25c92f68e371c6c14a52958e5a1ebc26d82fc9fc7193494a41b3861606ca4f7c629253636b21c4c73d0e7e41dc3dd90711fc60e244df84fd13dd2dbe3278b6ea5ff0c5419552fd87f6103a519ca3309f628d297dcfbd1fa219dc7e94775a2321dd45b752f98236138a97bca41148e12bc52752f584064aea0d9c1b325ba4bd28fed2c923f94bd606782b0a5e70c5450c514fa29e2c6a7f1cae709fa2b4a6b6cb1d160e35b47c841118b620442555cfe3062a2aaa978c6db0b694bbe1ab92dca3c712f48f152ed89722aa2975cfaf1eea086c7d052e985ca02ec31d52e79362080c50952e58cb24202971c5670c6e0aba970c5670c6e153c2a882b525bf033c01452dd85160a3401452d7851e4b5a96dc48508f218ea37ccf4925a23e6437c8fbca5b3142c82552a9a55212ea96bc29100514b362f68608a56312dc25e8b54a02f190c80b4fe3963a2c0a086cfe31d363ebc7c78fdf00de0432352c6430d4947f6553831b147d14967dd85251ea946968d282e497a713f45e94b9197224b3225dd1fd09762eca956d2b125594b5632c844d052218ea95cc67b0cf2) (ReplayFast.packedGroup 6 0x166c503536d813a026c6f3535598064d529b5c1750a754da627888e0a6cf05ec9b2c24706a94d8e34e8ca6a6c310741fa493d812e24f476b41f383ba07ca5ccc8ff09d623b24abc50d09c106360c68b99097e255c958535f89e623624abc49912ae4d76334935b8a6e4d460a9853e92af063421d89569733255c5cc83b7078e0f341e09351087612ea9a8c63d1c56319c71b92c9808a1fb2961c63d0fd92e6622d8b5e92af2e6422d863d12ad2e6631e845b173216942d38bb8973318f4500cb570b422d724abcbbb178e168c5af418d831a255a27cc63d26a5063624c93510e4e187431f8623031a2e64500929d18064d6c24880ed02b6055427c80db05e638346fb92c925854d6e24c8c030c3a189431f848702be0ba427c82f301ea33e227cc6710cd213e29abc06506fe0faa601c61d0c46054c0a78490973312646018b9902e24d56334934d8a1614ea0c6c49926a21c9c9aa818d26ad1c9e25b84990c7a4d3c60185790b2e1b9625e8baa8af312f45d6418d830a07541c381c9093218f4334866f0c7e4d344f28bbb14be2f0413d85430b2a194407a810105922f1c3938c030dca06342bc855d0b8e310c1eb8604a69b126431e863f08ba4d340c68c03019628242ca8a14831b06140c681d50cd219bc500935b079e0f4c30781e50202314a9adc6710cde36f46bb935b04ea08ec6ed821b21754d6e31f82f31bf54d5e24c93510182187431286710cd2188c0ee80ed092205640a9815f028a30ec5cc81e50f21280631e93530c7e032c2588a00973318f431f8d4126ae2e649acc8ed0196224a9abc4b7269d4d56311861d09324a729a9cbbb178e16545e053518c3a188c1cc929ca69f18f49a7859b0b422ed29a7c63d1772165c5df4b998c7e2e642ca8bc7019a28525ccc63f17820334507495792ae116c5ce495788b618f4334866f0c7e2e544eb85a10b4a2e6c5a884390c1e09c413a8b9912ae2c340cf92f51575300e334843d18062f3a9a6c63f0196283a9a5c65705d10c0613e820306014d261789160a1fb0c4c805832903fe43f226fc47b0d110d961b284df07f94d1e0598028a54f06e42e18566968b4a9c0144aa18b7618124a4c949168a080c55053458ce6051a9a1c5a112114d063308674a67f13ec6d352638c9a498c33e533d888619348bb84fd0936498a99dc06106b2017a99cc31b05060bea49bc41f126d4cde37786b50d394cd62e0856ca66702c405a84e2a6630bb43e5532f8876103a996c67102894cae7dc85751efd4ca65f384a117814c9e12981d0a64b0fec1b44aad8c562ab2991c2470aea25ba3a8c57504a61d42990c655242a468c014531f95420c6c51c53198122018a8b3d00b0626459a7e8c2ef1fa14c566b28d2a8e2305b435f87109b0f361c08180f71e714c0685e8112a5d30c1c0a34195832a083a972c3cf23ad3ab61a88421071939be14182fc9ccb3ab47378e64a53f4a7c4b552d981e23af2366c0450df6019c1ef853e8d7b1b3435e52cd920605ac46552b9829e0512954c04101b14a96077801d00cd4a861af83a4a50f15cc36e86f70dae16aa4b7c96f071a004c00c8500a46716ec61b42658b7e0992910c6730c1d47fe05780ee9ac3032c6b04d8b8136362c03151f580a2071a4c4c4a31311477e0de854d055e19cc2b351a38aa60e6c2c751438c7218b424850bb92c612c44bc50b1897a12dc4ad50ada54a4a82636c63f18d91dde2828113217a1dda851cadf063629da835c50304a1414e18f80829edb0c0c7b64ffd860606f47b64fd183b207d2394c2750d0648343944fcb889a124a7e2c1d905be053c0414fc3a2860d027d2c58507cd3e4617590729edb0bac3e54f3b860a09cc34183448eeb193c3ba4ee796663b862778b1299f7193c67d906c926f028c49b4cb580aa32d276fc0a304d210c436a87148e03109c3804ed788420d441c543398152044a198c339066219d2756c0fd01ee3b9a624cc490e793a467c482bd1f7939de04d80629c3b191c83e4dd99a320ba26e2d06305e935c66b292fe9a930a0c6a44d6d9e7635c47484d1986221f22624c72d173f09f417e4b678216454a595c27d0d1d2c76141831305892b6e2df868304e6181a56cc195042d227603e889c95570c0c94348f78616488236fc68521451b2e47b91a2838717140e1469d812a3b5a2a8c5c30aa1068604881a08cb7010c0c4456186123122246c56523620e02245c3090ce9122613e8453818a41ea1fbd23325fd0e262f68604841b153468c411985220a3c2a6925f0702477c96b40b79e223a3c0798f38814b13ec83640058b76001418581bd0ace18dc91092e0800b16ec002830d00fa06e485d408f862a4762002c0050876029404784c8814b1a040b8853e811f05c496c4005899a414c98e85bb2362048c2ac80051bda15b42b281990c6e18a42a78215073e023c052849d00524ad408e815d0bda02dc088c15f05a502de17983211f863e647e28fbd075a3d2417b820d156617547e940a58c5218d4266848d1b5a00a427b80af01d602dc05282f306420b747e18f991f8a3d247888fbd069a0eb43e2803b0911023e2dd80051bda15942a7839f2362085431486370ada414c98e85ef0ab24784014808f0232114c266897d093a0e241fb850f014a048c0888fc31d1e3f147e88fcb1e9200cc1a684dd022612261b886cd0dbd)))) (q (q (ReplayFast.packedGroup 6 0x11a4757408781163adc12380031cc61bec0338cb92716007c010802b1d6a05ec04383550dde1a5c0d282190436084475c40878ade15d48148ec2802b392c75a400381163adc043801501323acc0a78eaf02a63b2c0a88ebf0d9e3b0c04d8ebb0006164c76683d50a6217fc21f46cf857a15d41dd846d0ea200643d64015810e022c75b80151d8615d41dd896f05af094c3aa401581163adc0438c7918ee1b84762806f192a164c3678ebf1982217c00a8eaf09060e7401282d71d79005612982bd0e8e072c2b780150ffe0e8a370c6e1192b0f542c946e186be022c75b8c7918ee311434490430ade0ffc7608033078a018c35390bf1baa3ae4826844915b1021e1c68ecb08463b1404383c5274d021e043838d1d96109c76186e10d4e108c762806300664e9a385c08d01163adc2ba842703a23b2c0ae815f1d5e0af475f46e1a17e02340458eb70dc215bc6ea835521ee3ae2370c6e11d960e360ae815307191b8627b84231d8a31141af92a107aa32540aa8ccc8117022c75981cf029e05340a981511cc632547588ecb1d7e000c0358ecd1d7a07940f08ebb1d6a026c12480310dc23b1c3858cb5084e108c7618ec50b0a0f54622470b878a0eec7608ec30b0a40b2370c3cb0dc1022e04580f70006164c04c8eaf1d9a3af40ad815502ba07840f28ebf1d623b2c75a8ebb049201ac018870b198a3b1c6ae8ec30776109c65a4d5d8b0a0f5424183a2998b01541e5841d1c4d1c2e07b8eaf1d7a0b540f08eb502aa3ac403581e51d76056c75f824902ba3b2c0018ecd0132144428e8ec70e16397c39a8eb90bde402480c843f0ade3b0c1d384271bd11c2e02a870f0e161a44662892b279121ce75981cf1cc5205e1e5809d0dc3107465a451b9d92164c73181cf1d6603e428d8eaf1d7a05540f481f11d623adc75d806b00b20c9404f93c70dc204a40b645939d923254081814f1d65000e001842b1af23b2c0ae8c948007205c75b80031d5e03dc759815302a23b2c33b8ebe800709540a78eb30132040c00185931d91205e02a805d1aba205c3678eaf1d7e05540a78eb11d6601ac04c87091d7a1c2c4394d79885210ac20f84251d863b2c7638ec507aa137a2c9c3a707760f1476185931d8135766ae81511d6603dc045c08b1cc535760458e631d7e03dc75981530cee3b2a439c1e51d760c9486748179cc6095c3aacebf0d9f05440ad838d9d66074e07b8eae839f004c045c1e91d79004e75b808b278a3adc2ba80131d92187c76083ad069a054c7658427071a1d5485287530316073c15e81511d7d073e0e780150f51004e75b80131d820f040e98ec3069a054475f8153029e3b2c7578427057a1d42045c08b1d85074e0458eb68027187c764804500ce1bec1e98ec700263b0a053c34f1c79022e0a88ebf029e094c0a9814d1d5e3b2c75882bd014e022c36790a51bca205a045cd5d10e6118c76483d900233884033400f80ae0af400791050116217c00a81d2801f003c0088d78a79b17d483353cb8fde018a81ac41d2069205e40b8eb4a7934e9c76253c784921c229e1c06d049e44129dfc7ef03a140961af902498e31dec63846b98062146604e806287631ae41c640138762106c02d93bf0026054c0a88ecb1d7e146471393c2a77f0ec420d93bf071611a49e2c14f1d5d4efe1d8841b21fe1d9c9e08ebb277e10d29e1cebb278307c475e4435814617dc21a53bf8a32054c76553b58aea0d521d8c3b507620ea47318ec90c3e3b028b9c21b04d11ae68b985aa82ff01b40bf45778aee10a487f885f071a006435c53a787fe3b02001c57300064ed240bc1ef1d79000e0018011102d207640e8b9e8e23081419287109c5f38bc24b44bb89764ac625f92b0a0e70abc839937d809a0352372c4b70dc94c7e2df827126f942ee589831515813ca68fe8f1f924a165c769c935146e0c6c54f4935862e0c545114925a63e0c5c9d34481890211dc31d49239246249418d89349c5338a40fe4e799eae39e407d8f1e967747f47698315275a0c5c59d4ed3a59612bc51a831b15393b3e767821f04363b4a767cecf043a3ca2858d0b121754ef60768ed98cb2124237cced90df14eee1a68c68a773120c9dbc0f319f14ed612a8ca09b3f367c2b985751c7d367e6d785711b3d45f68be8430a587012c96153b387660f2c62f53b191d2032c44653af862a4e1a9d6c315062e2882979c31725e54eae0b2877ca7532d2c18380d6a74f0c545124565879e15929d2c27503f94e8e0ec81faa7431704106539fa01a4174805539d837a483298ad3151d511eee3dd9010a24f16f48934eff843e087477f50218b8a40826cec02d1b3a4c629cdc62d0c6e1622978c22304064bc438153999eaa03dc79b539781e63c329cac4090a690fde13e83f69be30eec6f8469388421a4a394c5bb0e514e4e31b8568a72317046d8538f83d2163a730c62d1cc14e3636b86f6a7173ad42ae8ec0a7131a0c5a549ad860a26b2578c5c115e14e1e9c388b309de22ba9c3c4f1270b13cc55f5383889e4c329c0cb1109e223028a4d14911d94dfe27884ef11cd22c645884ed09d622ba458c8b109e62af29bec309036a08ea936c31524da4bfa9bdc3151893312497f5379845a444a9bbc3ed25194dd631f8a1501962f1a87dc6210c3a0e6487d53738cd219bc30753718c7a18fc9b7d2971406) (q (ReplayFast.packedGroup 6 0x13cc46949d9804a0084069496f92de031c065889092df23ac06289e2925b24b447180c513b124b606380cb110d1296252892d096e12f45c94579896e15e24b6c66b0ce60d02496c4a5125a2f724b3c437082d24b625284b1173921ce5e684fd17e1200e5e88bf4816f02dc4018ee9020239c2401c0fb01ea399a400c62b0c720b8a3abc685060e2bda126ca0b0b3628420bfc24d02fd1c266c38e788c83042c17b84e707da46a2245c27b08a5095633082098c7e122a071c7090caa195c31580e304aa1d5c1048abf0c821ffe83887b90e5a1eca104c62b0cae195438480e3041209543ab849f20e21edc80987ff20da1a9418d8d2f000a2b942e58ae28fff18ac32b86550e12038c12a875709ee1ffc18d8d2f000a2abc2d38ae48fff095431584e10412127c83887b70e42195c32a870901c61d5c31490170b8e1ffc0e480e105851ffe69792ec8eaf2eac56f90a3221e41c43e487b909ee1cb45b384e284ab038c925865504aa1906697849c84ab41c43db901304121c2434b825509fe41fc18d84eb157d09564b68ad50f721cb499c820317e50826384865504122c7c0718bd517b21a5c4b38acd0406459c1308d2f000a2f6a104c655159a1c2418d80e30caa2f545c986410c5a421434b89e912ce082439687ab04062f62104c7b9096e197a071c6550c82038c3dc865f202212dc5c94167813e424a071c70902461954320872d0eae1ffc40082830636200c24f844320e21a8c3e490170f5e1edc07184ff0a8a151c39082c504aa4ce48a9820902ce044a401c709100219543ff872d09d61c2418d8283024612dc35187c9202e037c215877722a5200632a87090ffe20045668443096e41c43db876f0e12190431580e108e213dc97c48018caa2f2425b90710e12200427f8ad49003110c3db876f0c82038423847ff97262afc3d6c31b0506038425586a28eaf1cb43848757175e1d5455f47578e1241dc88e872d0caa1d5c4f4849f22f21c2431587b3134d1d5e3ab849f20e21edc3b784430f321cb438486550cae190431587ad0f662b8c26380e108e213dc95a84e101de0fb479c928d05e219dc1908f3e8f67454c18d810b10121f223d6c4eb15aa4ce4101918e8eaf1c24396865517b22b343aac20326711d460b4842b24911d1e83883170e171f0480b86ff0b8e448c19447098cae19545318a55093e1c2453b85a10b4a29f45238d1d087216f483887b90f0629ec385830d00fa368c138824306d6066464c470b94f628d4523843920e21f0437f8801100624b451093ad0642084c1019185202e3e7c12d85d927991c2632b8d2f148e00142d38a7c8def09ec6b087b920211b868a484f322d91b3e03f84148d9317148fd46bb97a619e2355c6370c520b822e4c5c90a924bc234bc5c3037236c2301c41d0e11164e06b8d7c8b070c1c55141a5813e06922bec3070689146e0208602872317fc13b438f86063e421c6cb7d195e2e045c742d780660efc28c41d3848a45ca0e5c0312795069612591048117091c20d83b30aea10d43b390ff10be1eca044c3bb18d1021e73b80070395005615e81ca802715fc2c3863a801f15f42c140038026398c00783a700063b1c0338045077a3b02009c00f00060f2c763400f80063b1c007841d1d96004c1c68e628027000c763800f08323b1420e8ecb002a3b0c0098ec907b2137a009c0031d8e003c20e8ecb02ba3abc0a980f91d65003e04380131d66074c73180891d7e056c757800f00063b1c0d280151d86022c75b80f925b23b241ec8cb903e23ad46d08eba8113021c0e98e63002a3b0c0448eaf05ae0f64241801085f3008403342d782ba146c765408981163adc0018ec7034a003c12986c8801f000c76381a5002a3b0c0458eb700de01ac0448ec51d620d7c0aa815702b23abc75f8ecb001e118c233839d07b23b220e9c0131d660b5c0358eb102aa074a16bc0031d8e0694043808b1d6e0b5c650401380063b1c0d2808701163adc009814d02a2398c7588ebf00d6094c65041a5813a028443940878ade022c75b85730bda3b3200ac0031d8e021c757814f1d66028420d81551d6201ac0458eb700b2056c75f82530e121d8c0ae8ecb0a3a005435d8e62802b022c75b805900063b1c0438eaf029e3acc050841b02aa3ac4035815b1d7e094c882885f21fe069400a8067057201149528ec108c6073e1d487bc834b000c763841b010e3abc0aa8eb100d6022c75b8059029e3acc050815b1d7e094c88290ff02ba3b2c1d390350bde0be47648465072233442b785eb1d99021e0018ec70836022c75b8059010e3b240e78eb3014206942368ecb02be056475f8eb104a60af4035910521fe217c07b8e63002a0be61d383df05f23b0200ac08b1d6e32e400a41a580063b1c0e78eb30142106c0458eb700b20e3c75f81571d6201ac2c981a5220a43fc1d98390834b022c75b82471d76073c75980f70349164e04585751d6d0e3e0018ec7039e3acc20d80a101163adc1298575001d073e0018ec70836022c75b8013029a054c0a88e631d623b2c75f809d08da1aaa043c0031d8e106c0458eb708d203e47598013029a05447318eb11d7e02743554003810e3aec00181a5a782398a043c0031cc6073c759808b1d6e091c04f8087074e0f841eb83dd1d923b0c7608575069a25bc38584270dee3b2c3ab815d071e) (ReplayFast.packedGroup 6 0x2792029c18f061211243388667061a36040aa8507098219646988b6b046630f41af866d01ae4b5c8d181b708060ffc02981f11d9522ce0aa815703b20b7a44fc0d706420bcc8fe852182aa053491842358cda4a240c7c305061a0c240c7823509e21b8427788af0a42230211ac4f111263ac42578884831f0c24186928f061a063c9c288b2831f063c32c8305061a195411a84f3120e231c481889f0b364b84482926508b60bd211ac18f0caa18a45d98bad254e165c5d5418fa35a0c141869145061a0c240c7928f031e0c34184913b09e222120c7c30d031e13c42778521115d063e224818f09c613dc18682351b320c5413e87ff237e1f343ea90770dfe0a5c195845b024a239211ac30d270d063e085818f09ee08d48d6518195ca166c5704eb3958e166c5614235860a0c34184823509e213cc8c08eb31621460618489da9d671ffc9c34235846a222445988c70fff36648c09170846b451427788850a424e1a0c7c449061a055424b84e106be1ffc2488eb307a20e641ec830901ae0c140bb83d50ce2199c33686730b264dac96b8edd263608d4339856d031d4c6e0ab931a831f19c433381f7031e155a9b5c1b700f6014a947d13b13b546b618686e09d6711240aa84cd09213ac694788928fff0c3422481550922126408583090ffe46b4758899525c2269a758c30d06120c1494747ff860a0c3424c8eb10ffe4e1c86f92e114691ffe24c844915ce1ffc5d94eb189e24dac45e88a9119e3acc758536b89e24dac324865f0f721cb42789153235622aa9b5c89521be225a9a7c3131cdd4a3e278887f1d6a2202873d0e7251d1ffe27987ff21be1b823ffc8cf0ffe225a89dc4f322754cbe9d79144a43f27ec278888ca28b4e042799144852318dc148921e846b08d420b5319983612c45e350dfa1be45c2978c6710cce004c174488f911e41c2970c64f06361f2432f84f70f72036c3968b66a5b3031406588ae9d630c4c1418eb11d514a960b183f6a51343dc2838537086e47ea942c5072031499618b864f0cda19cc38b907720261cf433d83292493171c12c8606a47b07a417452319e1a3d540788f36849f094c1278f78a433190c2445205917e05ac46a51fb8892036c0aa848e9b8b37146cc4ff783323fda8f8c12525fd46fe18a87c8a34736042839173829a14f223fc47f02aa036a8b8c315173d4596316862522c94396872890ca2db18b48b2c6330c722b628a4c41f07e944e622284ff08dd44ce18d9176a2470c6c8364eb782d63ada5e6c1bd179900561298014a20f19348b850f787f64e0a792c6351e492b2e2e08aca9b2310846c846b987961ae2877c68526d528162e28a04839f106c0e742558b8a09525bec65516f9433e2c285e6872742e41c950c58b7a4cba27cd34f09f109961398264a18700b498c47018caa468a232c4650e0142960928338a1470f8489a4e179c2e1984826805e9c73196471c506586164b82632c09518c93c9622792189d87199c7924e41813624e23c2c01d0f0934e63308d3889533b0c2544e298b8643ba5b5c28f237d2d865b084fd16d51d6e71481fa831301340c4474388461474720875b0e85418e1d693baa05b170421b902986fa103a80cc68122653ade97f91651d6d347e1898a10942718f468f49fd864e08a2126c24d246227f2126c24d1425284614186528c0b057c3ab424d8c0a09345084f91818248f27adc2ef0ead3cf61cc90c4940b0df47f949d183b24372126c9d1049a16846978a049e5f12ac94249e182ea3ba2302c60513c13c9e0b29011111f459497f46058c0a13cc44781711dd31a0489c460588761a042de8605142613dc2e38ee909321a92774c68126a13b467688c2d0baa30ba768c5cb0ba230aa767d3991d113a4e7ad8f3d01ee3a4a766c50d25f13b2e10b82389d93131c21e84c895af0c148b0815115ad3b1e1be8d8c9d8b1a145a54ec3897e12ac25b8b509d83013c1c24da19b423b3c7684ebf85da035a292c5251f793af60e4904e853309f414c4ebb9e9a3cb407b8e809d73419416246bd85061eba1b7c03706de1af403a4eb5862a41c43e487c10a2e3ad275bc4bd20e1148618a86431d6619f43e487d50a423ad637f92fe9d6333ec3e687d520ee1bfc75882f49d6713dc28b80db02164dea758c0f125fd341e68390709d5f342c3cd442980b610a273cc6ab0b1539c625b8b569ccf2b242778ae69cc72f1c72fc4ef1835394631b8291051e0e046c64e4b818a032c4604e2186fa4cd26f4c04f21ae0e126d0c0711d9e3c9c1108f2e9b0f208c1ce4d79803e008c06a4d5d8046009c57883849a0303440678e4499a3013c3da4cc5a762031c06289de9983172c91b4c9188463242497c147008e0512349c92f1dad01be0378692995f080c8f84ca1816a430a64ac5b51a020bea642c28918da4992518c63f25ba018431d4559a3ce28c21c6c38d1ca215642d2859f183d15667288559184d31e628492f88ab31564728928898ef009c1074429a77610a48834bf5806e024c0938c848ad32a6c2b44bf38b7a2ff2246c48d23622a6c1c0920497bb446483190b497b30c2496e82b4979b4e4c8424bc987322e060ec858c96fb154c1cd85888f97159c33987ca963f09c42df898295ef0bb41448aa383b24692531c5c50411282e18481b52661266e18182891eda0bac4cd834091a7))) (q (ReplayFast.packedGroup 6 0x2d7a979d2f327ae28b29ecc5f71fcd4f5e979831b15294f561f684e6a7a7080c12653d1840625c29e7c4ed148948160949204a79b13744715187a30e05229e5cab92776446a9e4cb8309562d9289bcc51226e48c23afc1d70ebd4eee9dd89d4a6b30c349ac53c783f24f160228066a783055495c536ba6d62ae29ddc19f12a94ed60ab8151151210349a251eb82ae47aa9d8cd7905694d4621d935120314ebe31f8bf28323064488e53a989e22d529c9d39316a9235627984ef11a94e9e2778b02a73301f4628814d02914e5e19481ff04b234b29c9c4f111a14dde2e39376a71713cc456538789de2aba9c2c7230ca54e0e27988d696a723442768b52a70301fc01083fca6f713cc46e48d389d6234a9a3c2f104de06d49a3536b9562168455b478780961e1a9acc5c500fa09029a6ca4d0b42293a9a3cd27226a07f298dc4f70dbd4b8e32a84caa5bf19cc9d4517b8b82105a3a2c13b01ad01ce01a821f02fa01cc8bd8744a503034496f50618d0241820edc1db250107060e085c325c53b162e08ec4a61f1a0c4f95307833248c2890c685060e4482978c0cb20f94b862de9388a5b303dc0788c34a51f42fc3538e76a51310dc1f2500b86264c1c805526584b248c287ec5c321f948c6186807d0b8a090a748ce911e71349622180e11a49488e34085bf041148860b490c10136042290cc37d18e9482e0cc8e20a39709f483b89bf0f5e06642a08dfea35b009445987a12661454633786690c0d4386605820315bd3ede2f885f71f6d33ce57d85a3157127c68e58c2521c230ba4f3c9e719e627c284ecbfb09f6303a5f8cbf109d62eb264ecc9d16bd405632c84931b5a18c431c8b44a00b16fc11e4b45a4462d127f6c39727350dce3a7869b06e53ece22e803b06e53bfe330863b1dd7114422780289dcb13b45d34ed78b8a259a765c5cb1fd9126e8078c1b17da126c5e34eb989e62f1a758d3971d11388e03190c3005e000a693c3091a4d37168458c169b23114405f4d71a07e4a8a698c17b276933ce27f89e89953403480a90b498c301049a34c49823e143406d4c3d88921242528ca51094212dc5344a5194a212ac52f4bb388a20352529c41f2799287e77f8002934b40142f98fb2925b261c4c685951301238e6c88ca91dad1ffe21d87fe91670bb4630489f85e23b9244ac62d0c6e162a3ffc41319c6103a3ecc10b18911f5e75c832a8acb09c43368673037222cc7f9418f86261cac9a74053831e014c18686ca831f014c18683090fae12640c787ff113e0c4c2b288c70fb21cb47378895125a116c471492d862612643ec872d1cde03fc2699314912b043c49645658ffe063c44f82830fae014c18683090aca269414b87170e420fdc07c8b6e8acb1ffc0c7889f06260a0c029866d0fae126418683090ce6192444a8a531766058c97f926d143e339c39f84f701ba1c9429b8495207e0b1421e83990aca15cc94b8a02976712649a647d98cda1cf43e6832b0fb23662529c7d7097e1f5c0c787ff113e2254029830d0612220c27689c8932706e4138920b116715444f9840b1d952256189828319e60a5c83b873d01f20caa3ffc18f061222cc18680530fae22545d984f713261ffc6e288a909da29d23ffc993187a03345298a5f024a1ffa5d9c66d093214ec0b18bb31326294c61ec45b1135294e0668a53021e4dea5d9c3f71327264c276887c9733142c9de4b299cd203ec7754b0f8cda488250fc31507ee0cac39d901320fe2692459c309061a1f5c0c7889f1166231c50f84f7062a41fc3ea86ff01fe4bfa50fc30d0612231c32c87d7093219b429d80ed02a2450c81f82e903b24a9c483ccc50b2e3502459c89f031e0c54184830d00a61f5c06b8659093219b445984f70a7603b40a8914318763bac17481e901f639a2459c907134a12dc4598884934b27dc2768892920f37141fb81651731231627588fe91670c540b284ed13ee35c483f48b19602169459448ab873e36b20c7c30500a60c340c788c509e62c3a0c7c30d060a13b40c7489f80a60c344584895943e13b444a41b7913e388a0d5c1ab036e00a244fc3150636225a443c585073e10f42f547d982c64c3a3ebc053061a0c243eb88870fb22e6445886430cbe1ee483b82f521be46fc269892c910f1f5c1848053061a221c0b2889f115613ac4d248ab82ca13b444789f6913f279444789a2910f059406283f7116121fe2768ba88fb3221c27588848faf014c1828309061a1f64462818f89d62302029c30d06120c140c78d810a0e014c3eb849910fe233c455888104fa392c8ee487f89321f6627989b5152e486458d47d78cda053429d4235963613cc4674053831e08d424c8d810216144418684cf08c60c2402987d90fae031445947d78fae437c96c47d980a6063c11a84c109320c241868d8102aa14442678463113e241c3ebc87f0fb21f5c8388315237e223c3e09017085605a437f86c304964612483c309061a063c6c0810b046a126402981550982227c283867120e2477486f87b90c3209e413d88af115a1db4230889506da196469c91511169227e44f88b382ca223c27989a2913f0594283844909e641c4447909d23ba1f0450d82790dfe196461e832b1a620c449784053861a063c11a8309098236040aa8507060a227c32c8d3111660764029815705d1231e9ac80c7018a) (q (ReplayFast.packedGroup 6 0x2c860e28bf916422c4c5908b95158212ac62a4b21838a2fe425b8af719f626ec59080cb1c3a2a7a67dcaf703b2195c25b8c5520e21f0437f87bf0d421edc3b787b90eda190c2d3881113522b3c0658d6108862d7c828859108c209e41888319007a0ba406e8471020e140c65a4c55862a2d7a5fcc2ef148f0c7c3ab41c5838a30342cd8c09148e2f240e28bab038a30342cd8c0915ee27e45ea864716c34bc456f444b8896191431f865f09d61edc5fc90130cc2356c611920709c12d5e08e8d9095ef195c57b4a03862226220e2c1c509de2ee20e2c901038a0c2c2cd85a711664cc43d08b7505da0a2432b81d924be0b8418f8b60838b166c0e28e5b1406190c9788bb4838b169c0e28bc926d6273432192f116ad2f262f48bc8838b071462a89eb159e190c673d2f11729315625e8c5496f7195c4c48b7b148531560ec865705de13f435287c916f7171c1888e7896eb13bc5da4b7389de27725b4c0dd2695173e2e78328838b12f432181c5153e26ec9788b12838b071418a8b6389de2b025b0d36b1d6e2c120d5c1d90cae0b8495f925f25ae01949d181f9035609da0e2c16b03892d7e83887c10dfe405c2f98328838b405c83885f303892d562e39016969713dc9994b0183b2195c557c28923492a56144838f142202bc1724a4983b2483a523cb750b4e3032521c4fd09461a92508d2611ed9235646a8bb492034dfc48084f31755260e9bf88db89e6240246ac4f31211234e5bc88d189de2d7245fc44b24d122b605880d4906323549c9482f833249923a5c10f10da043c41682370e96043c5c1882f1572227c4ea8a4f063620c44aa93cb223a042c38b8d810e4228445b448318cc237443118c78905f043c64e4237821e08dc416cb7b09de2d7a11bc10f10da043c41689d516162ae41908a4f06362e0c41788310e964e0c5b9866108760bcc6fb8fbb1ba225549dd823717ba096c529482d821e20b4436d3d711bd20b631f874b021e0c2c9c193e716e520ae2de8c368eef1a042de843b1a35150e13a826b8b7a260a087c74b04d6043c468886d0932234c94284a8821f1ddc087826b0e9620ac2a1882c90db23549d44543a0e21ee4396915302160a0c3db87210c920c6c16281c918aa13dc52188d301b613942718689088218ac31a86bd0b1e150c2a28b84905b1d2c135810f0eee20ac2798aa8905741c43dc88ad0636405c2e38adb0e5a21b499c820311b51f5e18193488ef3141c61e477784d6209a282c6810a75043e135874b0eee20ac25d92f314922344523882d0a22126445f82830c920cac98a926d19ce063c3eb873d0b2e10ac233810f0e5a141499c877910be3752523c8d1148713cc5ab48d1896e234245fc1631a7920ae3bb826b1132290424f8a43279d1dde13588270c921ddc32f87b90e5a4bcc19084cd02ee20ac7b0920522a51dde3bb8826905b13cc57e47778c924bcc83887b90f6e1cb4390882b0506454c1638777021622fc94c810f1b022c023bbd0d902ca1ddc468482b952a438c4564827913213cc520448f8392171c951426b905a12ec3a58827105a291c5578c5509ee41c43db90131056123c135482b8c9220ac33092e1169644cc4e392f116a12d2e3d68b6295ff16f45a54aaf905a2abc2778aa8948f20b450cca4109de291a247c0db0892123c45c482d904e1d2c50c8aff105a12642548b538a1643ba416c175105909960ff826495ff2d4c55484b702ea4fa43e44a19904e1d2c57f8a1896a70c4413a8ff095ff190c5a9889f131d20ae5b084fb09fe2d8a413d2f70c924bcc9c38827105612b45818c550cbe262427b84fb0f722bfc580872d1a92036a415c82b1d6e2d52415c12309761dde141900d18aa32a435187b908563adc3d680df0e5a13ac3bb9304904f4e1c3a592f325ee209c4154829833e451c3ba80f90e35209e28882830246209c57e84b70f5a403462a90170d461ee421580df09d61cb43bb8e6e904f144414193eb1052209c5ad8545252a12649f98cfb01f24c529f9c4f720314a563d682830c92403462a8ca9111e1ee421585db02d24a5436153eb896e31549f5888e96ff058c774482b96ae20ac582482da7d23152415c82d105614445bf93f1896e1eb462a8ca9111e4fbe21585db02d24fb627586c2a70f1d2c97992f715524fb49c3448f899a055424a848f073631129f6ca95096e43643e493eb82c64fa29edc30d10e14bc625b92f0a5ef1d2c50c8643145a4bdc9ed8b53131d4fa627b8ee896a729045a992f0a5ef4bdc75a8a46a7b70c2c31f93db27cf19845f953e5840615aa9f1c20319814f861378ff18d0a05d42be474b8e962e3c55c8a4f0636193c5c18b5f27063fc45b9538389d62d7a9a6c5cb25193fc69a686f51fe14d363ea886117193fc618d864f22a6042c2778b7b1b022da45c6844310c2151435e87cc8e9728043a5938309e63fc2521c4991ffe290c6c08507046647ec0aa835f0929436e9c18b5694934e2c554474ba6d64d34524874b071905fe18d82830c8632a480690db0f721edc3e08c550e5a1c8437f842b26720b148c2809f02fd4f7e3e688608e97048c327831b050615bc32f86a318aa1ee43db872d0e4239bc17d82c50156375437790bd0e952d4e25b8a408c0b181487748d391a62d4a9a6c4b7140129269a68a48a7bb02ac3bb53db948213ac52253d789e6) (ReplayFast.packedGroup 6 0x2e0444a83872696037423a433983020ce45678eb717a90ce62b7806f0bde0e9c2d5878f217a048c83887b72026234456f90df1c3a1b1c19c48d1a1762622237c4a524be195c0ec8ad1098e2ac20c0c1d90cae01bc0c082ef04ea2b5c7e893a30086099c57b81c684cf0a3c0d5c31f05c106060c08267228216949d3418184ce23440d582ed049a44f42d28181138e280c4e541ab84ce076432b8aaf08de16940d548d18c8625142778b6084cf26dc468826705da13bc4dc48d1936e234425b864314024bc454c49b791a2099c1768945049a0604188865703b212dc80b87c90b8e13dc4f3858b0c6a055c2714501887218220c0c1d90ade151426384b70c8641c43dc87c10f321bfc50b84ef13d2269c2218315237e223c8c287af1f1e405c2158169048e0604280446f939611bc4e34945896e190c2f0426795ee01bc46881d9165626dc26384b703b215bc2f782b91f12251410c82711f56091c0e8904704cd251625b89eb033e2512595caf7098e12dc92f81d90cae2db4558831116e62cac9d14b7384b20ca4277873f0f7627a25b6c4c7096e497c0ec865715622b461888ad11657019496b914c95a307649d181f904b206642e74ab183b23e2492f83a70cae15bc15c8fbd05c20b7c99392d7217e00ac032814f0d4e3a3c93d8f56936f26dc23789b893d713bc6838a9c91a32bdc4688b7313f12346065910f09de2f5470e8ade835727e423789ea80df01bc0d58ab1071a23442cb85a1177e165c2d087f9098216842cb84b70c86178494b937105120bb418588b3103e46b470587a11c7213ac1198bfe91a301bc55885970b422342558c1ab00de16942d08bc916ba190c25b85e115ee439a4e6cbb109e223aa482c4f31121111627784f3120906ae03785970b4206ac22288f392221fee2798bbe888b06ac03787fb252e0bb414485a10b2e2f9480887b90eda12ac1c68445061622cc40f91ad24fe03040688bbf035a13ac2218bff08c23bac6c847fb80de16840d5859717ca12ac5008bbe8ff313cc48841ab8ff206ac0ec865700de16846a486aa8ff301bc2d08643052627340d5806f0c86031425585a1140241f456346c789fe36620d5c1d90cae111403785a103560bbc3fc86c717f24394448925f15291fe65fc88f28d8f12ac0d5806f0b4211145fc86c68d33080c7cc41ab80de16840d586990fa712dc5cd46998b422bdc4f6864317361786065865f0b2241ec3dc855d0c321a620d5c06f0b42178487287d3035622423e9c5a109561b1e50088ea8bc3111403785a115ee2ac44e089af00de2bdc87385a120221ee44f184370f821bfc3db90130e5a12ac3fd87f90c8e165c44791bf062a4614275816302d213dc281867b049627d429e92b521261f4c33692290d8e042c89285e095632ac403740c9895603244474ab1895616845588a0116312ac62d08a011562223c5634ab18b42280441f883d01922b1a0ced2b5245103266ee87c10dfe1edc80987b920ee191c83e89bf1b320c548c28ab10192030c0ce85030cf60694223801a940337743dc876d0c8e110c0658a010b212ac64df855b16551dce3b98c12888b01bc2cb85a1088a234660985a10b2e1dce2778bbe888b01bc2d085a5088a2de42d085a511a11aae27989e288df110c27e84a30cae11ba222c06f088a1684558446f88de18dc35582e50622037499e446f8c86195c8fc858b070e171c23787731b4d2ac6177865703b2497c54a8643139a2dec4ff8bb125e22b924e6cb9b13da4bc4568444595ee01bc2d08445089727344f1444580de16840e2806f0b42403c83887b90eda112c5ed8bb10886032c2228a018aba1182225c44b1d6e2b1a225c44b139b13bc4ff444b89de2f6c572864725e111162778bdb227e305a0e2cb1909de2ce2037c1c511ae01bc22281c5183e2ee425b86450cb233ec5038289061622cc17680cf089649fa222c1c515ee281c5dc864319f507162cd89cd088a166c03781c5139a0e3448484c114020bbc3024a01939a166c59e859b1cb6315425b8bb4939b169c5b6864315ee273450092f115612db65e4806e96cb208c1f34b218bd21632037c06f1642235e48684f3177101be2cd806f164224242cd844589e62ed2037c6570b4e01bc2228b6503b20bbc92f8643159e2a5467389ea888b191c03786570b4e2c840ec82ef1ca6235c9b593c9091227341448a9518da11145b64c6d8cc23c946364e5385de195c0ec925f152a191c7298e7909e6277273cc4ab0c8e13cc2448ac09ca7239c44592f1116901be0378b2111e213cc5ca406f964201bc2d390da888b13fc22282e105ca0c4406e92629a930a2417691a491f313cc27588f880df076432b8b21035601bc4ee8b131a82239c0b284ab202247745af87bf04f20c4435082e901ba0412037c4f3119201bc44541ab83b2195c14482ed05ca056c0d54d1b89e6222a037c443093e191c1498ddd1a821ee43db87bf0b2241ec3b687990ede1a8430b8279050209fc27984610fbe00f45af922106220c6448582e90b9616cc06e806f1ca531764df8c5d23092c86590838d038a190c6a48be1038a48d425590110f721db468d8a0705120c2c45991ad05da49fc060844f1772110c2308d9186d610dc1fd925109cd35262cd8bdf17f2166c59e84ab18aa396a590cb2117c22bdc50386471a372ee467dd2f115d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388498e8ff3135201fc207848d1ca2131c32d8a03022241d2501d04d08f64ad24d4c5bb082d196e2638ec70a9e18a431786350c7a03ac241865b207122ae1dd8e7e8df30594966456d8966467216dc68306220ccc8e39016847326a403780050b76133445591e323624c74544817713d608e475f806701ce39b211cc9a9115601bc2dd91b1263a27ac00284cd151205dc8f18a95015e08e465c8a02847301bc2dd91b1263a27ac05781550ada4f1c16d90cb140625f40f382390df12a560378005135213345448177263a019c3844a898bda48ca501ce8f1e2203f47ab48ab899a26a403785bb23624c7445580eb13d700a454d837b1b1922ae98e85bb236218f44559015205636324f4c56d06f62bc2088c6590221275e27186ca938f4ccc36548ab8a9e22aa4d4c9a9136e01ba4d4c06f1bda4834028837b25ae133425d89a900a2153431e81af168926de6f6854d06f63d2a4d4ccb90ba5251668d89dc920f415405948f18d022c7a477d0710f821bfc3dc872d062a341c981918482d312ac25b8b94818b12dc2558b9680df01bc0b480c50d8d2396260848691c312642434833967a167c58246c78bda1e3a2efc5a5204d17762748ba2895f415496a4169906612bc363816911c22ccc5ea90110f6e404c3228adf062a19ec2ea8c0a82d312bc3728463106612bc36388e115be21244258b3317560c5444791bf202e05a42ef85dd27d9238625788e11d6e2d8a470c6c71dc120ce25780c5106512be25785970d8e031403788e115c22cd42bc83398c860c5480b865f0b8e1f0437f8339230923862cb80c511c213bc75b8ac291c3165c36380c5115d234627888e8918727ec27789de9163240c2798bac915f13bc58a44af818a16942cb8b77095e2aca41ac4ef16b112be2d28597018a1b1c5838eb5095e2d62363c06f0d06150c3634801974213b447346c7863e20d403780c50fae0bbc13a916101061b1c0a9814f21ba20048dc92c5060e199c34192df1d9212944838f1091171f5c0a88aaa906b20ac037483396ea30223fbd1b317dd1f7e2248ecc8fbb05bc1a146c78d062c3c1a0465da3764aa41f545018b7a4e043ff446f9f720b2c74442cda4d62eaa140d0f11c8909fe27584ef15a9031632b806f03b20314380827f05de09d40fa93a300864b5c0d5427f84fe01bc1668499050212f423784878d024d42140c0c5090e076414082cd09324a8c31a8b9885030314243850b00de031424385c70d020b3432e849905020c4433d87d50dfe1fdc195428183b21b1c1409142890f0b3413f92b0859b01bc28082cd090e1e3e34085bd2261121e28082cd00de031413f85c70d4a13dc24388b109d61c2e57e85a51625121e3408d81087645ca166c27f099a195c0ec80c5059a22542c684870e150b3613f846f018a41c43db90130b8e1a9499f84f71162133422493bc85030b3414045018a021e3c03780c520e21f0437f865703b222542c684870fba0c445bf832a8fbb195c0ec80c500de22542c684872696120c80c478f80de140434085c720e21a943e084f70dfe1e3c13547db8d0209aa3c7c25904e20e44880832e8a03031413f865703b2140444a858d0f1e121e27b84871bb11e3e06284cd03b21c2e95186352779140606281d90b8e405c18885010d8f03b49a54501818a09fc2e386a509ee405c188863905020b342668ed88503076407682de84ff03140ec83991cc209fc285850d1be909fe524863507324b12082c9a10b4a26a2062c0c509520412133c15f0a750416062806f04ce041414085c704fd0a0603786a509ee132480c427f83b2195c84488950b1616343108d86818b01bc133810515ee0314140827f0a02220427989b48a03128c140c4b70956275a13fc0c500de099c08284fd15ee1a0413f8643050222140b290c104b209aa140c06f049a1a0483884f30f72222c3cc85bd050103160378267018a4ab4062806f04ce041427e827f0c8614045898941033e392c2c8450189e6232450088c284ff01bc13384a30209031613f806f04ce041421e80c506221c2c83844fd84e2401213fc06f04ce041421e849901931a049ad40c58c8601bc0ec8267020a41c43df86a10946032413f80c511c109fe2f080c511e103260378267020a076425190710f7e1a8432183a704fe031447387db0fba03244574281a24e4ddc3ff427fa0e21edc3b787b90eda190c03781d90ade17bc22184f31402358406587e10b561f7c13c828104fe1644230878f269600f434580dd069a11ca251c43d0d022a2427b86a50b8e16f4830447582e22f3a133c2ef04ea2b5c7e893a31972010c17781d90cae497c54a8267038d114e4e585a513f106064e285a513b90416082845303022bdc4ed4453830204142298af713ad11be59985a5160504160828181161a04140c08b1108a707642518452820b0604082846f172a16945a8446fa3c606040ec845322b606045d54453a0e21edc3b790130c86262488384fd062211d2082c4a508de01bc83887c10dfe0414188915f202d0ce612c8500820b41c43df86a10c8606040ec833902ee1b1c9b488ef018b03142298165020a09e45b446c7a0e21edc3b790130c86060436384c711ca3afc06281651df50ce60c0833910662e4c75b8aba906741c43db876f2026190c3638833157e20d406446c783b2441c27e84758b8e) (ReplayFast.packedGroup 6 0x2d02029c57d020a014c2df81b504e24c7c121897d219607da447c6810c0d20ae96e88118bd22df20b3d00d0f821bfc654842b21b2059c93e480f8c92201613d8d168afb1a8c321810500de0604402874b0b4e15f2402c80f10221fd683887b920ee1edc390864313ba122c47387f5100a1c2a408c80f04e216fc408882b137632a42e386070d0246ac229482ba0e21ee440ad077247d20462df865515b62b5c2e382db0d4a3cec27584f7029e05cc27784cd187a2fba407c06f0c86265c52b8807a5e2288a402d05f16de03c486c47f58b7e2b5c16d816f1e750416351810508c606042b7893b11161dde49d806f1da62014415891d102a1fd428888070eaa1cb43bb4807953e20444078ca921b24fbc3e44805946e201c4028a571506288c8df8eb7111e4fbc80b493b80de043c2d389f1150a25fc576900d20ba1d5248ec94702fe24ea415c06f021e1694560817f0e15205659f817f15d51fd68a0817f23562b7a3f9cbb909de3032082c1050d47060425f8e70820b041403786a3021e0c4480b85c720e21ee4396882b14191a8e0378320830301bc2d2874a820b01bc3a5846300de169425f9071020a1edc80986a3030209344cb87f50fe626ec65490d91d5246ac9f746a380de2b54321827b20f641c43dc907700de3b4c351881501964364385410580de16942d38643020a15f65038a8513d22ee2082c06f20e21ee4396857d049a265c48e8755020915f60378ad504f61a0c13a864320f635040b7857c95ab41c43dc907715a3295c06590e8956f09ec0cf911d17ba48e43ba87170b8e13dc06e87211d7a35c2536c09f0d85290e2758a6c941b169c2d2806f13e22a144bf875515d927ee722858a93d309ec68949cf95e6167c55b495f8a9e1f2a4a9c59f0b36254a4acc5651c5123a64a7859f12bd234e4ac92448f970dec63a47bb81660352366c5790b3612f2167c1fd059e07da30cc5c113d11226244859b23d112264e9859f141906be085830081770fb4884406f891206bc05d806f0d9a166c30c87bb05da0a247fe81bd103e477c58a8eb311d23c9c5cb47bb9562277a30cc6cd00de122425b861905da0a240de91df1c42273a30cc4890d9a166c30c84b70f7626f462a89aa8f771b342cd84890c3212dc27789fb00de13cc44689cf0d0a1dfa366c0bb00de1eec17682891ffa06f45058b2f103e1fe43e586730cda18d4817804f01aa02c4057931704ee057c0a881fd09c61b3436547bb80de02ec0d78489156228344f6859f13a60df4506824d0baa112c56a87bb0f35122646985a70b3606bc05d806f0c32190c062865f0f6e404c5688bbd172e172c4308a4306222eb4759859b091231544748f5b162916de10183011aa216da56acc75205a15046a24ad1818a190c06592f10b2206647108ab2957712dc2c848d391a602ec30c85e3052606bc5e190831736290c2558bb1202e1a9418884f715762c6418a8ac695770bbc3ab80d712de3c4a469c619035e02ec321806f019612dc56888d31576482c2c848d3896e032c3218be52022110c2c888d30f712b4627780bb0c32190c97891809577167c05d8b8b0176423c037863d0b8213ac2798b7111ba198441a8b09202e0c5455b48358d0a40723bcc3e52542103a30cc0bb156201ba0d7c61900de02ec55881af0ef2166c2d38aba8c3301bc05d8ab1035e18643bc84b7106a273a567c3110ead273e2d3859b00de273c7fe8b0718aa2aca3fcc1bd26611de603780bb0c322ac43bc85e313c62f0c84182ed141625841098ac704063e6a3bcc06f017606bc30c8ab10ef2167c279883513a623741768289037a207a3bccbbf141a0bb414481bd103e1fe2322c2ef04de448230cc06f01762ac4322859b0b4e06bc30c8499096e1de45ac46198c8a169c2cd81af00de02ec5588619157720d45ac461980de032c321907123ba16443dc861911a706643b68aba906b13043bc4645835e01bc05d8ab111a6167c3228499096e2d743bcc6590b82099c24680eb0ef1191605d806f1562234c32288350332197c2c887b9019641dc4df8eb2906b06bc03780bb1562234c2cf8835096e38845ae48358c8a197c3dc87b70f32404c5678bc3221246241f684d110692b3e32f87b90eda032c83d8619157711841b5933491a72efc0658643096e41f4579483584662e9a0d7c06f01762ac446981bd035e112c2cd88c2835f01bc46981af033220d405d8ab10cb22aec2cd85790c861704148848d01d60b4c1888591202e032c2e58bbc957702ec03784bd11a606bc0de8199106a2ac42e08291091a03ac3b986450b220304065896f17622d5c77b48d3906a388403744bd896e12f45d84835817601bc55888d30b36169c41a8b7691a71dcc2cf88d2956317a48ed4aaf837e06bc014426786fa10dc816904d07c508e6133834281cf02d48dd40bb80de16ec05d8239047a3944073843d0d0216ec1c440e78b76123432b920d03b207ac0734a9586162ff2501c4c1242d264e284853c847301bc05d8681132601bc05d800504721b1a073c0e705c908e632b8ded0a9a07641bd91d5241a16ec340843b0c1e45ac6f680510a9a18f476e89430ffd02ee11c80bb00dd26e694088b28cb7269c18a89b882231be459a40bb9ca216ec1be8d2f1d8e388421c8629091a103c08883eb07c607bc0f180bb254104461be85bb0872)) (q (ReplayFast.packedGroup 6 0x6bc918825904de150c2cd8b8b1612423c8e9454380a61fd43248b87170a12b458344b38912223c08788f110621226087821900a601bc2d285a70b3e1f8c2448c1f15162efc614885d0c7a170c95384b30c5e1dcc2798911106a059c5a34489821e23c408780530912150c2cf85a5176a09c40dc92308a870014029884a8913043c2df805300de173c2b282711fe606e471482432012102c0fa930f05e5114e4688bac821f15b4394810f00a6238425b8898835f23642cd88dc821f1ca4037856d00a6043c12684891236263c4d084530d02150c4d9410f8e5215b4029810f1092226402987f50c92209c0d78775236e115c2cd8ab50a922e2a0d7c0530fea19240ba830710aa166c4a981af171521565c281af12a121260878729111d043e3948053021e20ce44c805326be166c9bd4827939e166c55947f580de292c2cd8a4c821f1ca42b68681104e043c4a78aa916b6114c2a18afc821f1ca4413864900de043c9c591b70cbe1ee422b91ca8eeb2e144a88ab308a62c1a394c56d00a6169c2cf8729093212cc2438bbe8e531ca42cf856d00a601bc1268489123e26ac4cc868108a6150c4de47298b3e169c2b680530e521dd432487f5139e26146148453168e05d418381ae8feb1dd413580050fc3167c2d2805312f63074574845310651dd62cf85a70b4a014c0378a81000a2a2a394c59f0b4e014c47980530eea167c2d287f5176a1ca43f047f59b861fd4066872912111dd62cf806f0ee915b625d856d1092271427789ca909315b4424885500de043c0298dc320f2066444785c10ace150455a845711332d642cd8b5c911f01bc43bc005021d21560378a18909315b4418482780de209a2b6c0530b3e15b4029884910aa167c2d38053000a1dca43aca5909de29e242ac59f0b4a2ed4425c4ef0bbd21262cf8053243e014c2e7859f0b4e01bc3ba87730e521f843fac6491b8641e432f80cd0f721f0443b88b711961cb437f900a8fc3014c5de8b1511d2114c5614729a0f20664394477594b213cc45145cf8b3e169446a41afa0fa197c06087b9028a1cb40d745639be236d2253c947167e1d5454f42dd946e29dc75b8a2284d71a0c2a140dd916a0c6c80b405380a61a5c02993a101ba0b744a789c500de29042538199223209ac5ad40dd80a64e8406e82dd0b4e278c0378a5d00a64e440cc84bf20f10b7616e8053037a129a256c31724fa359443042dd896e037425682dd00de158c48d89b3131e274c130900d0f821bfc93e456380a612b416e87750ac601bc4938a2d04c217046d8819925e6173a3bac05301ba12b43ba47cb8a0e47ea16ec4ad0fc201bc02980dd095a169c16e854d133a270489687b709d6404c4fa85c10f9636c455792b509ee3aa23f0c4b30b4e03743ba80528f2b305c59c8a7d12ee114c57247758eea158e2b190788eeb01bc4988a3d11de28a216ec90509660b72385c10b00e24ba2351c4ef14f90b7616e856383324e42256c4b7094e0374029854d0c7a12b4351870b18ea158c27589c90cc220d427791e48e17066431e806f20f231d42b184eb148a198441a8a188d4701bc0cc870a895b03742d3806f094e0664029863d095a1dd427589f50cc213bc35189fe8eeb18f483c84eb14e619842778a7d0d47170441a44ad81ba169c0cc806f05ba2412253d39100a50b7683c84f3114d0376029869701b9041638b8721209d0376029920d037a1a8c24c84a70d461264029920d020a0664002806f090e195424c8fff05ba12b4776877509ee037461e86ca8d47014c90681bd0d451dde52a84f111351a8e0828053241a1a8c0cc8ded00de001431e8321061e4cec5f9877713b626d475a89a28eef41e45178a1b11de24a2351c053273a1a8a385c4f3113241e444146a380a6001435186810e1612cc418470b80a61a8c3408005241a0664037818120f244ea351c053000a0414187806f064237b499d8a1284d71c5c886875515510416341827504d6014c6f6868304ea27cc1ff80050d9648346f680510b7646c408289ea830313cc8b741059dd6047c273405380a601bc082874b13e216942d3818117c22ee4542885710aa1a8c10c870b1682059e18b8ca902ce1f22385ca85268e1bdc50346a380de04143a585a500a6060449d410580a6041424c84a7890e127216dc3170ad506062d284a709662e52082c181020a16fc029806f05b61a8c52b8b950e1609c418b8ca91312171c4478baa8d4704140c082db0d4616fc10c85ef0c8609c432f87b7202613bc3bb8ca91d52171c30386811816212c42481668eef1f6c59946a380de09c427787db14ed0b6e16d806f14ae4d1c3fa42db95ae16fc16d8f3b09de05cc0b788da8a0b32a40bfc5c70f1d04160c080530ade041403784c90d463b4c3bb879513121f2427b817f14c2058c2828ade8f2b1eb454f46a380de295c277848714ed15f63198bf2820b222c0c0806f00a6041426482f306423b4c7de419b84f621d43f088c9033632a486c8ea924fa413c215809f0f29114e101939e820b0604029806f20e21ee483b81050d4609d4341864309de15f413584528d472e543d68ac08afb13bc1358b60820b2b444cb40538d4601bc3a581810afa041403785a700a62a140da900d0f6e1c8448e41678bb6059a48ec06f150a190c2b78aed05060c6c80b82c50b8e072444a8f6902fe) (q (ReplayFast.packedGroup 6 0x114c27784f31205182603786088c8f4a5c503460991d6201445345838b422402222c4451399127e5dc849f17c115e65db84f31215147e315863523dd144e79b80fb1d1113f601c8e4088d701bc52e85a114ad043e2ae928681d303a4087807d061a11aa259c3992641129e5e587f681d3043c0298a0500a6043c27e8439094e126423a84a524b619541cc837706fe485401480e91f95129e0298d1d0872043c13886090b8e014c27e932f202d11be2379016894743340fb446b84e216fc85b41c18612070216ec6c50b550b365218a56825f443c166410f85ba16ec0978053021e10f43408388867306f4832432d90e613ec5eb410f85ba043c09780530b7610e41be9029065a0f8c95087df20990cb6763854f087216ec81484c70fbe0ff216ec2dd11c2043c16e8053087a0cb4097846f16aa1e3a196c6810dbe416c13a84f7093234647f842dd80de04bc02984750c8e0c8423782dd087241c43e086ff0f721cb480b85c70c1209641968329094d0cb680b85c70c12096483887c10dfe1f2409780530b2e0ce42358163065a22ba235c21308d6128a19ccae106722cd2235c51d08d5128e10982591e9e0cb44a4446b9f3e3d7c0b5894885bb01bc16e846b0b2e28e475a8a2488d701bc23544758af2165c372446f80de3c7a087c12f0d8e043a235ca790b2e29da0c0c4172542473a087c053025e11bc23584990c8e01bc0c091450a26043c2cb88b088d7014c21c864700de11aa237c4391c420df489489a888d706043a39144825f014c697812e886716ec31e8582825f04bc0298433093211d4219812f00a611bc21c846a88df014c219806f0872347419082131676129424c86550732496c90a90b105e647d47dd8f971ee6147c870819f27a6269a219c053025e128c219806f025e191c190805308de405c2e384b9098e12ca280c505037606b4280456594f613bc52d446f80a604bc219864300de191c1908ed320e21edc809846f098e12cc2e386a509ee400c21c8213061618fc33092b50bfa159487883e306ee4984014875f25f115961cb858524c207dc2b2806525b912ce21c85bd0c12467c1cb84b307fa143c209840f25f601e497781eb0ac912ce21c860906160e5c08d84b302a64af449787a125ba1592259d2fb25f207ac31c856488df41c43db90130f721e643c180530c8601bc25c85c709661f7c969918f259510ce037812f0c8e190c32f87b720261ee43cc90770866171c80b86a512463b4c27b865b08de15142d983ed02361392237c24d033e41e44df8a26886701bc029812f0c8e11bc321865f0f821bfc21c85bd0c12096421987c9065213dc37c88d31722279c519914722811be695a86f90b1a470c0eb83e506ee0dfc01446f9a56a0e5c97c862b0c6a162c0eb802900f240ea219c06f00a604bc323846f04260c8421c85ef00de0bcc26392fb1fa63e647e6815d02a6095c036841f1e723d5c02b8523014210ca237c43900de41c43db901308de171c80b86a512463b4c3ef865b8c864b4c9658a33228e45e2237c2f30732118c190856f0c1243cc88a91c30c6a15041f2836b0cb63eec7b98e89006211ba32dd0710f721cb43c189231da6157c0cf865b09de47dc4c887b31345191e68e80528bbf057c24b45cf82be3fc22cfc30b0ada0ad40688ca1253915b631c929c8acb0c2c15a8d01072e4a040eb8213032d1416185881f056e034496e44b98caa0e6490a84b90b1a07841858b7d27364a0415a450186164a0496e82b089730c2c5be939b25020ac2259c30b0caa0e6490a84b306d60ddc1bf8c9925ba4a0491d44b3887216f420783e507da46d4946446b86161264252925b242e19541cc804506ee485496e9281249a0ac2097c12f00a601bc2de843909661e3c3ff8487047a171c24c864304b2197c3e086ff08d60cbc0b1904b0a1214044a1446b8972197c3dc872d202e11ac27981b68973225c2798a2e896701bc0c0812f228a1b2c02984390e8e126425286550732112494e418183021dda235c941152e1d5458b412f911604ba0cdc28b276104be0298d2f00a601bc68e819b025e264444289b509e2276c3c784870b8e1264654412f80de014c68e819b025e226c473886f118209ec18b8828825f01bc0298d1d033613c4259864904f604bc88c90790e2e1264390810f090e45145d7895b2472151455b8b6f0d1e11ac5c9412f89e212e40978499021e121c0cf895a825f19248db812f21b112e64a0819f162512ce68e892914ae28bc52d819f25ea286a0cdc0531a3a01bc27984ef096e066c43e88810a0a22220cdc06f096641e413d864909e615bc8db865f08ae1ee43db87c10f5e404c39086ff0ab6066a259c4f311422294435864324cd06be24c83ea821f121c480405380a606bc087838d037a12e40d784b300a620ca259c053035e043c1c681bd096612e62e08383a66a0e0c83244b38b4e06bc2cf80531222169c2cf87fa835f01bc0d7887700a61b1c41881af821e014c25981af0b3e169403780051502222c3f084990972121c2ef454382a21f5a259c06f061216fc98f81b504e24024121897d03ed1226323864914c906be2cf85a5021e014c2de81af0d9619849c49145091240bc1bd839f097613340bb86f91eca3d9c37d88aa8913260c5da41af80a61b1a087c05300de043c24484b30e961fd444c81b909e6) (ReplayFast.packedGroup 6 0x3a402980dd05860de40718b3e87c70a1c589437980a601bc2d080e90586192432f87b720263b4c430433989821d7a161c2f10a02448421b839706ee17a488f40dd82ce00342d0857902ce00342d080dc850f172c65440dd81ba172c80b831b1581037627985cb01b9099e0b3800d0b3616845da826709de3022133c4b7001a059c074859b0b42014c279848b086e0a1c1338bde850f395c02984c10272172c23742678c92197c3db876f0e42166c2d080e1088611c427b86df167a347c72d416780a634bc355805301d200342cd81670d9a38840cc90791185059e0298d2f00a61aac0d7837d140a40b42e08c75091a153c0b3814107f9059e35581af0c7a1704029837d18ea18bc41a8e2103321924006859b018a41e4126891f24e626f2071c31716bd02fe53e84ef14b900360b380e9017e003425e80e308d62ee45d88ef704ce278c6e1914701822584186939884cf1f7c25e900d0f6e1c842638b9b04ce0bc4143426780de1404797802501dd038e00680e900de0ce4074800d00de1a8c0b380bf001a0b0c07484bd201a1ee43cc826701c613bc60b884f16724fc457240e381d2014c1788501072a13bc39480e30aa647ba161c00d01d201bc19c800d00de03a435180e9001a131c0b384bd00de0b0c80687b70e4203a42778bdb1672347c57242c385e2140401280ef09de3cbc5ed400d817e059c07480530c8600342358bb90b2e2efc16184c1034a2c6418b837913c62adc4b087df086e171403e89430d910de632a8399242a2f0c25c859f0b8e06d42b5896104062b1a161c0e9001a2e6c05f846b0f5a2b1a143cb191a3e2b1a0d2c4c116a500360d280e900de190c05f84b7001a26742f08a84801b069402980e902ce003426080bf101e191c21b865507324a0c87884eb242a0ddc4fa814100510696074805302ce003426080bf034a196c32a8399086e0fa490a828707c506960298167001a130409c80bf086e069432a83992506280c90a828786ee167c0f78500834b03a425b900d0f721e6413385110b0606942cb8c2910ba4fc457941a59846307c2ea8ca882730bc4302400d801a03a425580bf034a0a1c09c900d101e1edc4f687211a3e26ba143c05301d2059c05f800d034a10dc25586430dbe13dc407865f13da34943db41a5895601bc4ce8a851402299a09cc6f713810036029843701d2059c05f84ab00de190c0d28a8f150a299c2a28443027228f480887b90f6e1f04275872d0eda1e643d790130dfe00340da8da3226e0dac937400d80de03a45478545024624c451483151b32461489282870406405c215825b04be00342dc41a580a610dc07484ab02ce40343dc876d0f3206940da8da30d924d641b5837f06ee0fb40ff8bd90182118430a84430b722fa20d2c0e900a6059c05f84ab086e40343db90130272190c3e086ff09d61ee43cc82670a2206944b48b23108a34ac18b927d20fe1d4433d41a581d240343dc879904ce1f0437f87b70ede1c848098053074e110c070847308e21eb4213805b154a0c5c93e867b21b20b0c2bb81a484cf218c50b885682730bc43ab815f0dbd02fe13380e9017e12f40b3813901d201bc19cc4ef14fa203c4ff426781d202fc25e805300de297435589e3241641e209cc0e900a601bc1bc838111ee0ce42e184ef0f2902fe0298d2f02ce014c05f84c1027219ac2468267028304746c0413980a6059c05f863d086e0df463a85c1159633ac3178e06817f18f40b38053086e0df463a902d0b8240c456586350c5e18dc2a78a9b25420f8c05f8529256a0ff205fc6751c0e04e40a0853d02ba02fa37bc6f716450e0631b828b051a0e049124379986642145e680d106f1059e0b381af0d57014c304c1bd1c41160e5a08597168d11165f0859717c9095617883030c7e06d4137856122da08ea0b3c16701d2014c22284370d0a09542228499095612dc29b88eb0a0e3b9212ac0e9088a059c34281af0b0611ac5e188eb09da40345d387b904aa1cb44b08755158d160e03780e9088a059c34281af09e613ac453891511fa403412a87b910f21cb43aa88ba82cf03a432180530c121aac32f87b90e5a160c07482190df213cc2358bc3107e20f40b346f981d201bc45389150fce1f940b346ab80de126425586ab096e23ac5dc816509da165c98a8ba7177e13dc8ac46ab896e2972304c0e9119a13cc58c458381d201bc2c184f308d62f0c58c89611bc22b1a2c1c8a7122a21e44668de111750de61bc92dc835f06bc30485830b36223427989de8c13014c69781af0b0616844a24583835e03a4355889089171be42cd9342835f160c029806f0c12122c2cd85a10eee2ed452c837d1c4228148bd8199222606bc83c477789e6228c48486491c4206646628aba8917160c074805300de190c3bb88eb177e165c46b837d140a45ec2459113035d1dde074864300a613cc37c8e21033225bc55d46098c121dd669780528c1303a403786090b4235043ba8dc3114213cc23547758c121684229858300a612640b4925b140619541cc8377008a4854014844d0a1644aa304c45301d2014c03786430c1213cc276848b174e1264255875f88921d1e283912a891713cc2458a5c895712ac3e94729981a165c60946f99222165c486458380a610dc229c0e900a6114c2228d2f0b05196e0378a850b2e2a2a229c4450b36)))) (q (q (ReplayFast.packedGroup 6 0x104225fc43f00a6195431f93a10e96220c66884be91074e843a5887905e20c0c1aa84be90f3222c43c8883210a0e32441c0530c5a18e43bb488185e21aaa43cc88b00a60bc41818879035a06ec44088450561220632a8ca10eed21e61788d23108b17a49cd483180420e7a355cd2303f20a2c0ee463185e207f21aac35525dd125e330904d0c4e18c42938403092e05540a343f19fe20fc42f4912e8ba712ec2e944c5908a0e1225fc4cd078f1fd41e683c1078e3a821bdc37b10f20ebc1df8fdc86f73f5c74a83b51fa90d6e25a84bf11d904e684088bf005102e665c884a80a702e4029813901a2019a09cc2f101720c0c65c82b68267057c9da40b98992014c09c82f101720dec0d940b980a604e41788605093a174c4408051098a0e14012835b01721aac1c640b985e212b405b88810272014c1788605093a12b4028838506b20d5c1ad84c50e1204cc273874b0a1e02e441885a70d192206029830305e20adc0678619060604e4178835500a63db430284c5070a1d2c1ab843f1b7504e65e6813890ff297c2778a7e8273014c09c84a9098a21fc3fa874b071a0bac0d5487f898a10fa3fac7f5077a0f1475544c590fe014c44f84c490ff1a0c17880530c0a12742e98afe90fb03846d048799d2e0ea474c4831906202e41db8fc6909f213c74041ab83b206aa43bd16b22b921ce8478e4c90df079c730486b870a0d6420948638c560da242ecf8901f63cb242bc1dd03f1215642a85730aea3f2242acf830ae23e32427cf83076a3e1a425d135056d1fd67fa83cb1d45150e02787ba80a71fd42a180528feb2aac02941f39a460a2c0f9405380a61fd2424c00d0fc51c1e3838bc48feb00343fa484586ae36ea41fc0250042035241ec7c3056d20ee2e0837b1075014e006805290730a2440241ab8512195c0d5483783ba07ea419c15f0a791f863f083cb077a3a2a418c8310b462f8c27f8bfa90632fb427f8c06900705ec99b93648d1b2f4440145778d1a2612029c4a910da0bc402986e109921a143af83030aee20c432b831f133520c62568f390b462f8c0708a868d331a64407cb9d01c2297a34cc69901c2203a34cc4f31151014e26482f1178e24640638f111af2014c4c68afb042a1a62414c20312c5209e41384f31189209e43f88ec901f13cc47a48079d722462401cbdb09fe200a402c2af0562013481b4801873219542b68493055e0ac4226937c8ebf3b443af47fb982e13bc5e147f5971a30bc18189f10b3a15dc61547e7809e3b043f2c02501a91f8e48b84f317891f8674683c51f8112e625c82b68e0f13cc27588fa819310f406444f591f220021f9c4f50e0e0fca3e9cad926b11f268b891f105e91f0618d90328f730dac76b47b7964e43523dad19b245a41623d9c9a309de269a3d6c66124451e561fd84e68eef133494e4775946a13bc517476f958a13bc571476d920e03523afc5e31fa51d46316856d072a4b721c1c5c307051d1e06380cb11051ca62dd902e8e2318fc54a46f982ba053c82546f78c9a44e22cfc6670b3d076e2aa81da8d9b10ec92b41a1805a0682355c63f19091a9614490728d47092c52946498c6a27ba323c01f1ab918562248956810f091c04345e1813e1c422cfc66d25bd16462609354818b031499441b3836614122c1d1ff278115e602391e08aef0bc42a681bd244a30cc25cc04f0f8512b68ff80ef051a2cb2245cb3709de2c5a244c1651a5511ce1b4862b0b1d090610b824088e3085c9ac446f82e20512235d0cb08c30794103445382a64062223d2cb062e4eb475b8a1a87c718fc668924f0f690de6144865705da0764172863f01d6486c93043558376013c15b42c9873615b2161c4990a7e1292143c261230909564698255231e080c13f4255974a080c0d7cabd09d22afa0d2ca6b234d05061bb83e681d34e3c1f240dd9f6e2692061d2c110c1014e2e28254801b014c006859b01ba030c03781a504ce06bc0748a591332032c25b84eb14de38842e08199091a16440a0848884cf014c30480dc834b00342cd80c300de21d4074c77501bb003403780c30b4203a406e899708d6190c403416794ee13bc52b40dd80de014c00685a10186166c54080dd01d2059c23584f311420b0c51b893516bd059e037800d0b42030c0748a7709de11aa06ec4b714ad030e0b3800d0b42030c3728167001a16841338bb701ba27740d780c30c92014c0b481a5162612b42e5825904c22f74983895c84cf12dc061c26701ba06bc0b38649001a166c2d0865f0f6e0b2441c89dd175620dc5db827b20f2370c916803901860a1c3ef8b94859313bc40789f884cf03740d781670c9200342cd85a100a6197c3db82671072277441b8bb704f641e46e1803901860a1c5ca81a507c50a1e39080e10ca60b240bd825306aa1bbc345854b088e1a3a133c00d035e059c2d08053101e093421b85cb19521a9498d89ba81bb059c00685a101ba1b9406e826702ce00342d0805308a60a1c5d5922d01c6140417891ab16250a1e2d0805309d613bc5f78c0b01c6140417882871665038e2a9839706ee113c99240dd84ce037424c81670c9200342d080e900a605a41cc865501c612dc5db92150586167c58981b5095a09844ae40e382d219541cc8499086e12dc92d90f111ce0ddc90a84ed00522e84226874681bb099c00681670b42) (q (ReplayFast.packedGroup 6 0x1c1c17086e90fa249c433d423981ba0c0c17886851f8608e406e8331066e057c06e80530d0a426a198c30305c71a140b991ec84730374181805305e218fc7b486330c5a18dc0d587bb00ca18c406e82f106061a1417187d7066e08e2171c2f106060374029863f1ed218dc316863303561eec032854305c60cdc0af80dd00a61a1494482ff87aa14f2171c2f106061f5c06e42e1a51a47142d941ab8d0a1d5c0ba883502ae057c93c814681c713043a840dd80a6347402982f10606038c1588379071e06ec96e86370c6618e40d6863f035612b417081f303ba17ac1a084c7094a0b8c0fd82ff07ae03740068e6285ff055c0a2918706620ddc17f434186060bc407182b100a60de40dd92dd03e606f400683691cc50b8617880e3071e06ac256837905c2131c17184f485c30bc4071838f035612b418182b106f218e417082e3010605340a989d685c707b405b42e1898e06ae18182f101c60ac41bc81bb25ba014c1ca81ab0c5a18e40a041ab85e2014c18183790376038c15892dd036618dc27a81ed230e0e541bb930908060f920a0c15b0bbd038e0298d1d01c6050426384a500de0bc40d5875e8283038c18f80e30cb211f40678379054a0c0c17882e103be078c1a0866306920c0c178837901c6196415282e103be0d04331847d03b20b8c0de81ad0c7e4b6c2ab877b028111f61bc80e306060bc415288050d4a02c405a8497063e129426382f103560de416f81df0106054c2f584e300de2f4c7689006869306b4029863f142231c45b240e380a634741bc81ad03664a0422780e282830d040a086631aad05064b6808302761052071c2f1028212b41bc80e3037a17ac23e83490f6a16542ee43498692492a23ec50f0d1a3bdc53e8dc517b603847a143498b2a2fc20a0c1b30c760de40d6928100a60e540a083490c920e541fd84fa869319840dd81ad19424a04152830305e218fc1fd8cf709c204dc0a6847d06921dec33584148c7700348c1450d89de3052282cbfb09d62eea27dc3772611038e1bc81b30f42014c07181b306f21e8440884a5098e0504287800d1cc62f4c7da85f30bd2401a27ac16f010513160fd858707cd0da61b48381922613cc5e043698b2a303c278890e82830de41c081ed05e20504256836902de1c22227c44f080f046c3ca43698282131a17fc40706d105061bc83810f4207b402983950fbe05041bc81bb037a06b41c081df0f42328402982f103da0a9431f8701072a09642f5816f001a398c76885d705fe0d741f2842d0bf21e948098cab0b2a427484a42ff8c764b6c23e885518020bfc60a438186f2125c1c0926105e206d418181bd0f0a07b426386cb2666054c3844497892e1312196c4f5065a16545e544f5865a16543fb44c586f20e044e39260897f32945e344978a1a1b2a1c0c37903761f921bcc88b05e20e040fa8d231eda0de414581dd05e218fc18182b71a4618cc3168637051631840f980528703014c1788d2306f218fc18182b70c6618b431b828b18c2125c1c084c7094a00343af438180a606cc1788d2306f218fc18182b70c6618b431b828b18c2125c1c087df001a398c8de8595182a13a46004497872e21ba1bcc2f1274a014c1788d231eda06cc28286ab03e70e5c42241b3801a1b82099c50b2285014e17880528103208c249405380a632e402983031095014e17880810266291c0f992e102663ff409980531eda0de41c6413381020bc40298303036605d43029121026618cc157850b03be1b7c24b8dc8826702040d982f10eae1a1431f8133106906ce0d981f3899a174a0d9c08105e207cc0d98303037a20ea0f9d2e101020c0c17881f305620344266874b087e12be26283c683e718b431c82f100a60c0c0f943939d623cda1aaca7715be302c690897485ff13ec6b641f38e9612ec2668777087e0d543fa408186060bc40f98633055e06d418182f103e618cc15781bd01010b960a78e2e81030c0c17884bf0d0a07cc31982af056221dc04081f305e20e4c330904d0c5e189c2f48589071907ce0f98ffd03e6014c32c82f105120bfc17283030c7e076425742ff860620e20f9c303097e4ebc0f981b5097e1a14178830305fe05cc1a442ff85fe014c1788303056207cc1469261037a077c380838c85ff12fc02982f103e620dc19b804d01aa02c46c08303054a201418881bd03be09640cc86850c7e1d2c41982390a4e17a427a84810a8200343838879110235b411182030e06443436d82fb05fe16e414184dd14e913d62c6838c83e712fc178805303e609bc27a41f39a4618b431c8303056e1a141a481f3029e220c71744f5897e20dc19b8ec5097e014c17881571b020c4469182790e960034285815b0e0e35b443c888104060bec39886e909ea168c4b884d1180d22064c085a3131921e66798aee906f0bc418184bf0faf1a140b98342897f0bc409084be8b9b080c45e4393860618cc15882af009a06d403f827507261f5a040c05f0b9a0e4c0ef8080897f20dc25f805305e20c0c31f87f9095f12bc3524837897e3db41bc8052897f4b8444084bf05e218c40d68836897f21e4178805306060e6c25f82b705620a3493048838c7e07f402682a5035a04e42bf81fa910321e41788303087e220415b82b122d60a341aa841106be4982440c879097e3114137908d110206f40dd87ed087e) (ReplayFast.packedGroup 6 0xab4333863f004a0eac344835c875736040aa8392804b41341fe8025117e0d721bcc0dd01c6017c00691fd06420c2c33686731b620de41d583c306163b041fdd0f7104d0eae1ac8385008a0d061ff83ab0d121324254834087570ffc8d18e3286f3017c006830b07560de41e1c2b30c724c3441343798756017c33980e301ba00348fe830906420c2c1bc911308290de6339830b12ca0de4023841486f30354057837887570eac06e80e307860acc316863700ce00841fe83fb0d1247ba1fdc00d23fa0c842908d80878744d41d5437b86f641348d186888757017c06e830905c50de623e85311d9d0da61e183ab1d2d0d7626484a9065a32e41784355875a3f7a196c4c909523f62158c917117a233c892887a83572bbc101898081c7017c006830b0dc1018625d8fbc80bf0374071863f00c2003434083210356017c5f991fd090e0d1c26481ed0f210abe77584e280bf038c03088e501ba038c31f8061001a47f419086810b7a2fcc21d934100be0d1c4be89428357038c31f80610afa0aba030c0610353178c06e800d06420de205bca3f129a21f4592406180c2140403080b70352158440f91df06d20374190863f001a47f4158838706c20e5c70b84a9099216040098e9103550ac606e8061001a47f405b881f0ac206a48ef836906420ac42f4858d03c611f2158c0dd016e1584030881f04ee06a407182b123be0da400691fd0642144419681e3214612b2196c1711d9d02e62f48894816f0184280828d035203bc1968845072e132405c80b6865b008414681a901de0a2c31b80e300c20374152884506ae0e5c91284a909924c4c6448171065a13d4384432d86424b441908fbd23fa3b4c29985a11e5e28f20d5c321001a47f45488ecb152506a603088110a01038e030850103520ddc07181a9001a16f421c83548353038c0d4856122ca4c7a0d4c0dd00c2038c002823709da00348fe8027064208540d4835706ba06ac92a832d1f4616642868542835700945be858d2736162440f92e303c603bc23e41a9804e085406e800d06421ca411b91fd24aa06ac0d48b7d065b0cb42cc850c835312742618fd903523e821aad2fd23050cb65e285d5178106ae7ed8fa303530db42a140e389da03740d4895f01c60ddc196855281c713b403081a901ba15641aa81ab12be0c841fd844f01c6143c7f743fb874e0034190839507f50d5606e832112be009c1b38c7706aa009c1b38c7701ba0c842ef887308e20db47ce85990b4615dc61445df81ba0c847df455981ba0cc22a9c3211f7e06ae23884ef1b8a422c0d543fb9da23f8423183fb1fca238c26791828a872f144148ac886ab1fcc1aa84ef15822edc62c895c88e3420c8484367836a11c20d4c4ed00c2150c1bb839706ce06a22a1d3a1098b037400682371cc6168c92a43bf9e3239a41df8f168353154c43185888347068c00381a886cf0d641b3858d1fda43cc2c4881f098e078c0ef84c4856f0adc7ea83bd1fb913b606e832100c2150c2ac805f0a020d5c27685bd19de17ec20744ed81ba00341b083210bc60e5c1cd91fd261a13b22acc35f0a01150e06e832100c2150c02f85e90b7a33bc2fd8413081e14041bb895f0ab208da2eecfdf07663f9a2acc97d099a36ea2a1c0610a0200341fdc3fb230511ce2a984728a67156418d91e71531144e74e8fdb077e3fa227dc5cb178d13d60f3889489db130c24e850f17a63faa223cf750aba3f620dbc1b709e6111a25ccaef184e2d0c95b8c20888f4b2c18a831714350d260068ed1169242d4546406180c206cc1a481b51a4e12e441e80471dad08262998208869306cc1a480dd064218fc00691fd1bf22fca1a4c447037a0374190834906620da400686991e6d12b67d38f7f1f76022c7dc4497900e49c443087e286d31e140774349888e06f40dd80dd064206cc03084c106922004794800d0bc60da223ec5131f79111e06e8061107a019417143af894a3ef21a4c8050f0a1d4407742e5836e47f4279844680c302e403042b787660eb47eb4133952603845f6406181ba0c8419b82e500c215840da8d27056e0cc47de813309510cc600691fc856f1f0c023883f097205548ff8d810b8a4782030c061056e0ac40dd92dd0c660b9419b863f17e602dc14680dd01de09dc164875a80c3037441f82e506420d240a7815300c20ebc254800d06610ebe31f9143207e125493f9081073d0e3e7ec83c51d350b961728d27036a12e42b08633066e298c3e180470cd614bc20b42e581ba0cdc1c7852b05ca0ac431c814d09c6053c1908393036e13cc96584ed21d90b961c7833709920ebc0de9023055e1f0c25c862d0042484c1cf82e4875f0cdc1c7814d09923604869853101ba0c8411b800d23fa1f9c208904d06f50e3e1a482b10c6e18b4319833701ba18fc2648d7d09062fcc13b91ef0eb50de68fe83699da23efa1a4c0dd06420cdc1a4800d23fa3b3a1a4c0dd100a05741528ee905c50d067f38e9b076a3f7a164c62d05910cde26680dd001a12ec1908331a3fa3ef2196d2f3060724942cc8ed285e33a6c1d78fde85c709dc0fe42e19ea617dc7af4239a3262eea0f9c5cb184906ae2e88c1081c70cb434640dd80a6347418182f101ba014c31f82391866349c1c782b7056206ec31980e325ba06ac03f81f306ee43dc21b841107da0b8c188800d1da2))) (q (ReplayFast.packedGroup 6 0xca4413873b086e404c9ab906d169603520f9cf8f1d363b8c7d090c30fde37520bcc00d03e605e46138981150e2d0c6b490b48413082408180f91ce5082673d80fb1e4106de1cc851f0bc90656170819505c217dc7324195991a3a62088c62d073215b2064cf8f1e363ebc74d8fa1005e4a3c6ea40b99fb63a747f78fe900764d8203fce691e323c7478b80332291018625592ae80970e34262804b12fa0184185913502e2052a030c025009607bc0f8897d00c201fc18481b71a5101fe012804b03de07a403080b900964f14012804b03de018406e84c503e207a400691fd064203244be863f00fe19cc006897d082a105c812820909920d54196407f801a47f419080c90e0219543338673082e47846c08f250f9605540ca853113e221e444082031b423c1c0788f4e80c344d4025405f83ca2c82025c2a300fe012c18584c501ba18fc00691fd064208dc1a3811100be0ad415983e280bf18fc262804b061601fc15180dd001a47f41908347022208dc02f84c900c220aa02fc2b70952017a15bc30b059201841c242b38caa06ec26484ae854701fc02580dd01a23b043f68811099212a40068321046e47f474d83bb1fbd044620584090a6a052a03fc04b061618fc03f81b502220ad431c86330c5a1f4a145c5e9254501fe025830b098a037431f800d022201fc190823723fa0d1c104828b071d01fe08880dd001a18fc190823723fa0adc1e382e3077e120c32a847713e201fc43c428b8a62384c206814a8223012c06e800d004a18fc14f80d1019e0c8411b91fd068e044410482e3071e11dc93441b7a2ca0ad20bccb43062e2a1a064cb8f11be2c2c5278b8d0b964eaa025c00d098a0374064804b10da0acc1ff81b7064205e414584c882f33a6c1dd88271fbe43dc3e592e4809703240bc8025054606d418485c50c8e0ad4251824103ca012c9778e60854705e406e8321001a21b40db83470c7e0a8c264865513e221e44408203104e112423f807f032a3c1a151c0dd10da06dc19082b300bd03260bc80dd0642003443681b7068e131431f811105c60e6c82182b3071e11dc24180c90a5e14c415683c513e221e4531807f1cd1032608882e3071e120c23b863f077e27c443c807f0b8a032203fc347032a2204101807e841312d45dd85a3178d03261a3811105c60f1c2418209055a03241e283bd1ae905e606e8321004a003443681b7068e131431f82a90fce05e415182b3071e171470942b386b612d452f8b1b15922f14327816509f649b2151c1790c7e0374012800d053e21b419081b70fce0b8c0888d79107e0d1c159857b0a2607cc1728c4905450b962d184be82f318fc06e8025098a0034154886d064206dc3f382e3107e0d1c17282f102f2384a178c86d064206dc17187cb104d0b96012800d01ba18fc155829f10da0c840db87e702220d1c159857f245d0b8e26484a9071d0ace1e3856309021322156cf171d2a03f47ae42a38b8a105c03d802883e707cc613428b8466209a0d4ca9101c22faa0bcc00d0802185441340e390f613cc4b140b981720ad203fcf3101e63a0a030c04b230d017e7f383cb1d350096012805f0cda19cc030807f08720e2203fc02501c605e403f805f06120c2c3398337087606a4889804510d506a601280e302f20cdc21d80dd00be0c240308237060601fc190866d0ce606a43c38341082506a669e8ee90a1613220bcc1bd1bfe18dc159407f80c2009402f8309061619b417884390f22495c889916b00fe007c42b411182223a541dd8fd482230f141d68e9681c7018401280dd00be0c84185866d0ce60ab4071804f035204446ff91b101aa00341d58857015e47f41e983b91b5a0eba088c05f0616038c027866d004a0ab40d4806101ba0c846bc80d50756215c0bc879107a60ee40f382e502ee149499581111ea9038e02f802506120c2c17180e28353017c1858d79055a018489a885681c7017c1858d79055a009499a806101ba0c24071885722264962071c83f064213341728237073e44d40d440c99eba0f1473d4061804a037402f83210cda0184071843d001a47f437c82a301920ee41c940c98546009403080e3087a017c1858673047a0324830828b22d64962145c2b305160da41ec886e8547009403080e300be0c2c3399061061219b4333863f05460ab4846837b0772013c0fc80d5016a003a1bdc43d24ad0da60fc8c8907c9018602f866d004a03741908309061619cc00691fd00c20bc41bd93c506d10dee0de81bb070a0d643ff436981ba36c411b83410ffd0bc606e805f06160c240128061001a47f41908729046e0bc488986cc85e319b421d837b12c90b8e84686cc80c300348fe8321099a0182012c0dd00be19b4185802506d2038c1dc830905c60ab417843b987be1bec9ad43ab87be215a1bcc04712cd0da6071802500be19cc184830b06d2017c01280dd06f2038c18582f086f3037402f8309004a19cc071830b055a0b8c1b4d11312cd0bc60db82f106420e4a178c66d02ba053c84d41a983520da4178420d9dde104a0d4cfd51d2a0ee47ec40258352017c33980dd004a083411b4025801a017c1858379037a06ec01283fb0709009602f830b06120de40dd86730d9e0de465c802486bb22f4454887b12321514101909e85430034413402580be037419080e3001a47f41bc82a10376) (q (ReplayFast.packedGroup 6 0x13c448b88a910f605ac395875480bf00342778ac880270374006914e801f037400781bd001a004c6178b4f1526193c57d805f1da242d493687cd0faa059439686ff12321d5418590fd1319017e57d8a930c9e153434b898d0eaa1cbc37a87250faa347c58e92c7091e2fb2009c00f037a388406e800f037a004c02f8383001a47f4042807f20661f5437f832904c216744aa405f81ba00348fe8013015a017c81987d50dfe167403240ad801a08d2042c00d169a28fc05c85cb0c9e3bca03fc00d151a0d244c383171ad1017e00683491aca017a032ca4f0912237a02fca8d0912244a009d3a1001f0374007800d1da247f40098c2f185a309c5a78a9315f615248d4864b197a15ac3e6872d0d7a4d3c22084d50c82301a009c00f01ba0034768832123fa178c00981b51eee0864149805f00fe16540068ed1151a2bd4032864f24da07fc0b29359122501fe00691fd1da212e46128c2121d62bbc54381a30f9a15248d4926d0dce1cb435e81651cde021426a80ad0225017e06e804a802700348fe8ed102f2012c009805f130e30ac101806480f722a42798a5e80cb2a34615864f05b5017e2ca8af480972d242ca8b42802740cc3ea86ff0b2a2bbc4c082871685003e025800f00be004c1b384370d92007c01181d70bd216344fd904d0c5631e2009c0dd00be003c00691fd0642004c31f8687098e129470f902080bf003c0da802500be459403284611cc1019603280dd00be18dc31686390096003c0d98321072e0f4476b807b1461019602f86370c5a47bc012805f053e012c00781b3072e06d421b935717b1017e00781b506120ad406e804b0336085c032807f004a06d402f820680ff0c2415a81b3001a47f419083871c2e0f541e88a6304023b5c294904d008e4ccc06a4065804a0034025800f036a0c240cd8217036610dc2e2820726ae09040f880d5115a0fac05a840509ce209a009c04b001e06d41cc802508d62c82007c0dd001a012c0128179001e0c848fe801300fe03741d3856f055607bc0f581e122d201949388347033200342638437016e171c33d87cd0f9e1f543c1872d0e4a1bfc05c80bd07ca0dac2af8c990c2e2a443298bea817b0a74153863f072e160493090c7017902e60068b4d147e25343aa8aa6816f0a9c0f081eb03de0aac006858d072e4984237817102aa04740ca84be80cb0194064407f804a003c0f0804b07322c82009c0dd004a003c14e81e103d607bc0dd81ad055606640bc804b002601fc00691fd0642131c24b8807086e1f3439688271dd602dc271810b056213cc5e289631592297c6f08b1a816f14ac0ae819480ff0374012804b02f2003c0cc81ad037607bc0f0829d002607ac155800d23fa0c84370843700ca3ebc7f385f7100d019685692ad00c2098405b8f0a8027037400691fd06420d1c31f8399096604e42c6844d0a82171c0db839921560f9c27b836b0cfe1e042af400f81ba00940bc800d00960c848fe800f002601940eb81e503d201fc05c84c706160ad414680ef086e21141e88171055a15740ca81331e5502e694084c7072e10dc670407f86160e6403f8845056901fe408928080cb03740098499001e0c2c00691fd02f2012c03282b504ee030406880cf1a0207dc259805d07be0f64938858d0b8e084c33d819700fe4a041f6847280ff1f343e787990da24a340d481068027003c18580dd004a00348fe83210096004c0eb81e503d2406c03f82b5051a044407782b3215a4ab40308b2904c202de0808e8680ff0d1c185863f019e4a0417080ef072e0acc1f383e9094a4e54104401381ba003c185800d23fa0c840bc804b00ca0ad406880cf096603bc13b81f7059242b452892ad00c209841948f6f1efa3cd437f855b05760b0440784550c35003e06e80250096031c0f981d703ca07a400691fd06420d1c0e481790ade18fc0d984c1100e125c93887cd0f9e1f543c187990e4a1bfc4138437016e08dc15a801307ca0dac1bf8eeb001e1f8c2a285cb193216cc78e8fb11fc213f474e40138cda10dc2888347074e433c1e8807f002625941b2853d0172058c2e5832b169908de31c8279261a0b141f6934d152102de00691fd06420d1c05b8807092e1f343cc8827086e0f9402787e3115a2ecc2e593d5251902de8ff901b001a47f42c3857f0f76201c24b80470faa02dc37f8329065609840b2887a83e7031c02582a307b22c820dbc4c10dc1031e06e8025001a47f4190804b036e0a7c8b2811100ca0794063406581ba39841cb827725ba01940fb41b781ba009400691fd064205e40258237055207cc0f2901b036e031e06390ad255a01841308f0b1f26116c2a141b78caa06dc2f4815d1e79031e78d92eb10f6031c4b141f38cda19cc2b781f3245e444c15b84a50772259a15bd113001a47f41908655073206dc2c78155029e428466a84f706ba245a0f9c66d001a47f419083a7088e07cc0f886fb07723ebc7f385f71cc507ce1098ce303e508de06e8025001a47f4190804b056a0adc0eb81e503d2406c17091ff046e0aca170c65507324a741f3804f194108de856823725590ade15a80dd004a012c15181f1056d0b262238f3f1f5e1bec9ec8132856f444c00691fd064235e47248215036e02dc15990ad046f0184130823685674bac94f8f3e854703749174237801a47f43708a51255a) (ReplayFast.packedGroup 6 0x9f495a872d0f3245c4967810b03fe138c27286230c5618d431c83ed15224a342db8a871266070c9ac81b10101099651f8a2b23fa4b1c33f927109ee354a0dec5cb152106b60cf827d0f110466007899e822f3c3c78440858dde02ac98040838106045c502806f05de0464042411780de0bbc0418117099212a430280d7118e3c4208bc4cb093a09941778ab10ebd021604286850efe0602042c2ef094a131c132875e81070bbc0418685037a0c7c17781ad01061a141918757135a021413a828105be05545568cc7022e083c5b5815d0bd63c4a08bc2b91e023c3477881171e0906b6041868505de06b40dec1bd01ad06b6177829d03ce06b214ec31f00de0bbc3ab81d9118e021413a81730bd6164c0ae8f12810b0bbc0d6408381061294263831f0109020e0418d1d00de0bbc25284c70ebd06ee31581ba850f1b341c64083863e0a1c34282ef09920a7404182750a7605744e8838c853b05cc1434291804600740e3428d9f06109c7c54287899612741438307063e0bbc042916107190a1e17784cb093a035c788828180de231a042c2ef03b23e2432b80850ade0c8c15c8fbd13a23f14993815504de083c3798f490e6e3e6213cc19b1b4506066978437205a17041be818084cb347413242678b9615246578d050f361ba408586d30fa2110484a88090d75046632b8119154509964db8a88837f16ec8d8931d12be00a2072c1bf03b21c0496b80e5155d097e2a6895f1e95096e32b91a4846f245c0668bc4846b2f0406689128413452c5e2420792c6033443d42018006287c1108f0283e71c7438b8327221a08a43858b9e83ab150c5e38cc1178906f6183831f0fb906ee31c91a4821b13045248399021a0a020dbca150b2a283a0dac68923ae1052026c04d038d06b60b99052810b0a3c04241ab870a3b049214165a0ee1cb40b241a982e2066e03e830d18a2066c0a341a3a31a430a0cec07d0b8a014c3428a6302ea3b0c4b3419b816246ea0cbc15f02ae06720cac0af2451063e0ba807d02b24ba20bcc07d0b8a05d4183930b2079059617a8f91173d04e687b8507212e1f2a099c19904c901fe037807e8223171c56d4101875a10a206ec0a12069036e147829081a310ac9ee40bd860e4d0205cc9fd0e3902de3409340814b1a149a0408195363bfa03dc5bb0479012e87a8bba801f01ec0258b01001d012e31f80a50616012c007828911664cc432c80d1035a02dc36389b9194202f426680670ba603b404040b7814a0c2c00787f904ce4d4c05b84ef1836303c2ca8c14816f037413380a50616003c998819914161fe49a981ad0512012c31f80b90201012e052830b04ce03740078a0b05da22cc3fc933101a206640d6804b016e14048c18eeb080d02de2de830b26620a241768711016e189c8d2404b9da2012c5a78afb131a309c6178fe3062a4f92025c04b1da2036c08881330b2a30ac7f183150ad504ce06d8111125a1654083c2031855036e5778c211302036c6124101a32a12fc2758c0115ba25cc60280db84c21722052c0a504ce1b1c37040b783be1f6a052c00f0512099c31f8107016e06b40de80a5104d02de06d800f020e196431f93310ce6199c41f80b70eda04040278578816f041c06d800f05da099c1448827089202dc61d80af0c31041e13380db020e06f40dd8827070204cc11c410781b6003c13393310ce605940838239071a1b841c08133009e0de2099c13902650596007826705da182425484c90ebd04e606a8bb326664c3427b83ed070213cc8cb891681b7003c1768267165e06f41c0813909e6036c48c4139977604ce2ca8bc682232bd4577859515f5041e133882682030a2431f8d790149037e0d58c2481b7244c2ca890e819f2eec2588c0e819300a465080af0921031e50f8efc817b16f421c8377072a103c91586631ab502e669c90f9046502de0ab815f09c5029687b85571a7102160ea91a480ff2a142cd8a8080f70bb4007406589de2b7a02fcae509de2b1a012ca9d09de2a5a009cef7248d003e0078013273a1b1c06e800f002606f400691fd1bfe153c9ce9335064218241cf84bb105a13347ef85dd07761bec74d401381ba0cc400980dd0642003c012800d00be16fc3d68065104d017e012801301ba0c84007805f0b7a01963408711068e10ec0f8860e80bf003403d805f001a003c009851100fe021448b87e90fd621ec032890e810b0594195873d0e5a13cc2a1933880ff22f40b2817f0ef9017e009800f01ba003402f87ad1ee1017e06e800d1686253451f8aa70506004c0078b4d0a8a080c0bf8c948027004c06e800d23fa003c02f8c1915ce29fc4288c0f10a6193c141806512f24c7c0ff933922ce15ac39787310dea1cb42ed85d90e4a1ba43ea873d0ca625c4836832b09a229b2032c2830c9e1d54101872f0e621bd48b3856b0e4a1ba43ea825f04b61764329897120da1344361405f8026037400691fd001e017c03281b5061209c42df931f048607fc03e800d02d60cac39e872d267213c4454406580be004c06e800d23fa01940b5832b0e7a1cec3968799202645dc03f8a91150e24cc5348545040644942dc810b09d20fb467b8a7480ff05ac195873b202645dc39f87250e7a1cb4091864f0506063c98a9339163a029485a82c7021613dc06f81130db2217c6ea85d520d2036c5f54065801a))))) (q (q (q (ReplayFast.packedGroup 6 0x1960d781b305da017c03d80650f6e04cc16f87550dea1f5483684f7020d01960d982ed00be06bc00682091bc21cbc82b89bf033238840024025817e0c7c176807b017e0094130805f04f601942e0811d052a06646d880e50659047602f807b017e00943b7871720264872032c05f05da01ec05f802500ca0c5c8e440bf85da086402f80bf04c20c4c8b3818f04a902fe02f828305da01ec09982df0101017e0df805f023a02fc0d28321062a063a08ec11d00be003c15181bf05da0c8497a8564823b017c00782a3032e04741768199033e48340b34197832e06fe02f807b0ee9065e02f800f0546069419082e70ac9047643a805f80f604740078197037e071402f844b03aa1dcc17387fa83ab003c22582ed00be01ec0e287fb25ea06640cf93910fe506fe03d81bf00de453a0dfc197031e0c540d7c00d1ccd063e1768261001e0ca439e87410e761e6434f9013206606bc0c7824d04062184309819c835f1dbc2e591d110c217e433f83ed0c9a13dc28a88b91599063e194873d0e5a0bb462e87ab0332067c101818f27220cda0cbc00f00f60bb410c87b7002647cc8e68255035e0c5413e819c826701ec245411d86120bb403d806f1cce453c007811d256649540cf92f50411047600785bd05da08640d9800505e206c40df84391c423b1c06d811d256a26a431483890cda4af405790d3032e0b4a072c651062e17448ec40818406067203dc00d060a399c0d9863b0cc202042198e6304120bb4101808104fa06cc18382190b960674188831b10fe0bbc072807b05c6192c10a901b18ee099c00f81328103020492a419d8b960bec64a86f50c221f54430418fa482302a040c0811cce0bb40cf8eaf0412399c176821927c6397c0ea408181020bb4733827d033e0bb4733818f062208242a28203220632520c7c683186e06cc1768e6704120c1c2e3818f033a21fc12c9048866f30442778bbc865b2b0c2778ae081030bb40cf8e670412020414cc2231a161c12040c2ed0b7a06cc10c8e6704120a64188825912da0bbc18d808085331514101827d033e1eac64a872f0e62415c38f832705323264111845f0be62f1a190ca1b09de2882176c32105da0c26037918285db06cc18482ed060e05bc08d887086430bb4184800d10fe193c1048e6706360c8408591530dea1f5433d88610b8e2b6c731432183660bb4184830702de21c2032c065158105260a481ff14390c2618482ec863f003c3d94309801a453c00781b3061a4acc05c8e66860b003c959430386260442178cd2f00090bb60068f9512c50b9e13e83150c9617542a48cbd192a1f3439687af22e2110432042df86360c5c01242db8a8a15ac3098c9484ff48c48598d2c835f09fc0d74235862a04420c7c64f06364f9209cc95f155e1862072c5c11a5e36c4072825e82674b5c173412980fa0c342e181b90aa20902052c0a515e9044608880c105ea1c5c83b910d0e7a4e5c3d5411180fa0c34628814902c61f62083d2b5037d029616f807b814a2d24149810704b201ec95d81ff05da30540888d2d130e09843ed8c2c80f7041c12c8293014a2d241768c15025204cc4c3929304c23084616807b000904ce417810682530a4c0884107852602945a483150652317439e872d0f5607fc0cc811126b2041c4c34111814a2d2418a8a0f122608d417a83f70e2e44340948b9e81730c5403e80b90e7a41dc39682f5215e2e7a05cd2ff230a058c12c88712462042c7fb40a595ea2f0405c81110b8618f418284eb180202942864111984230ac2a28bc102220fb40998c2d18560bc454682830172193c18d88610f9a13cc27584ef0f5e244c6008c150882063c270413385be30ac5e082db0f360bc45468283026602e413991628267308405c8b8906da2b6c2e38789026648da088cbc1184230ac05c8139185a0b6c3cd811125190b6e16f905705e248fc54641399782308428685ef18560bc42758c0106060b6c2d1844317122f9c2608138860730ac3cd8ed125190b6e2a28a8d0506497205cc38105be0c0c4c382db0e2e44341818987185602e457a42db85b63084178911d15190c0e1768c1485e32f042868bf907010bb62778bc085cb0bbc62642e385de45842f18f9a85c342cc7b642df801e283a16dc3070c7a17040528caa817309f4101830105f6042c1888ff10eae05d4183814503e203040a3807104b21a149f0898705b630840cf80b905350b6e19f8af506a6466417b83ee8593003446342c1801e0932100c34f19221acc03a41b7836e2822063c201018d0aee0068ed0856f17c421842b5801a2a4a103c2071241002e201800a856700345c742b1a1520bd2156c31b19290aa61018d4d05e9030e32780c305890a9e37f86f10dea1f22151c99509de264214fc2471bc90a760a5814701624aa2140c48301dd06f61d283e4830f061c00781c6833b080c1118813246d05e60ce81788103297c0408a930b7a1a0c80f84eb09de29d463c8a7e8103020449941b186fa0012040ca9110fe297c2e5821909e613ac4548a75001e267c0de8081036228fa08cc19f023109960cf87c6837b24cc0de87cd0cc228ac3cc872d04fa080c9679237147e2a1c18381c38d0a0cfa0dec4f70a0e49c433c41b18cc20c1c34281750dbe3ba421b8a93149e0cfc2d18a86810328ac0de832301021f341328a908103) (q (ReplayFast.packedGroup 6 0xd474090411f1203d495c8f2c803b0074740803580aa00647c3840b1f02005c7a6814d02a605440a78f471f163dfc796806b01e63c041188f7b0806026c1248f85069e108c67e8c90803b00647c380171e9a25f41f0800f1f12035c03240198032003c164801c8033006400b8f4d02763c0402080351f06016c00c80171e9a04ec78080731e5a03d47c4805f1f020d3409a8f4700d625f41d380a9007604fc09192bd02a23e2c7bf846d039e1d3c3a990bd0d361a2c0c58c8102261f1471e83710a8e0a143d484db03060afc30d40358032005c7a6803512fa0f640078f890e8a0196780802981ea00a201ac019002e3d340328f0121a6086474080351f0200cc04e805502a63e2c20e814d02a23d1c7bf806b00f63dec12484d680f708b4127881680cb005c7a6804180823a0201ac019002e3d3401a804f9e0201060798028806b0d5c09d90d3029e21741e88ec10382035a00cc0171e9a364c6ca80191f0201cc7968151006a3a0442e80f31e02013c020835707a2252c7609043073e11dc2a68a31016646ea020cedb002e3d340a68f4702a63e2c7c18035085a213c0398f2d08da4f347c280191f023a040798f01009e02ac0a88f7f0082019402b80971b26365403d8083024604f40b7875d0bfa09dc1158f788107035441f80b51c2900d600b8f4d02a63e2c0398f2d008200647c08edb0c3e01140f680671f12003c7b583a707a603d42338f831e02039c06b803502464be449e8e331f0901ee33b8f8c80833dec00c8f81001e01040fd861f1f124a2c0398f2d01ea3c0406b80191f02187c7c483d31f0611a420d85f71db6048c399804280eb12f498c4073802e053c7a64043812e45f403a4041874e4a2a00cc3bd1db600647408037002e3d3403282d707ea1aa435a84f11da9006676d8019008601047b58f010aba00dc03986eb0e9238f4041837480e7005c7a686b71daa04ac0394029829e3cb200cc0671db600dc04b802903da3dac2ae80191f1a17c403d876721fe1d2438c906306ea16bc7c184b707b23e2200cc0171e9a019c01480651db607b47b580930aba003c01b842d1b2636540a980bf0dd61d2471e80a706ea0d2c00c834d1f0a069c7c180cb07b2333478086950cb902fe04b86b70ece02fc76a4093802e05347a640838032032c0d34029801e3b6c00b8f4d1ef600a4039c14d1e8d00a62fb8097002e3d34014843100cb10740a98f8a80531d9435a8ed5024604ac00ec0d71e01005e00b8e81003a3cb407c80f11f123c0428d805f0082428c7c18f811f0e0d341d4800f01420fe47a380ab00523b6c093836f09d62fd2014c01d1e5a03c478080171d02010407c8f8900be3e048518f870a363e0c1d4800f07f23d1c20d80570052007479680f11e02005c74080f91f12017c7c090a31f0e146c7c1834d0752028420d81ed1ed638f43a487670a4610ba014c06b1ef607d42fb9067048a01947bc401d82aa005c74080291e0203fc7c4815d00e6007403383d91f06016c1f08f87083602841d3802300be3e047a38f01015204947c5851d01ca3b6c041815b1efd020e0358e270eba3dec0998f7880e7017c7c08f471e0202a4092806b02c636540ae8f8b00e60e9c1f083d91f0e3e0c14680a10a3a016c0728edb007e003c04980ef0106056c0dd8f7f1c4e1d747bd8f7903da08b49bc8f6b0ad209dc97c855d2096129a049c31d002501ce0ae8f8b1e02017c7c0803b1e8e04940b18cb912fa019c0078edb0286008404982011f0a3dac0ae8f810aba01cc07781bb1c2901ce01d846309063e0c146834d075a1ef43a3837280bf0f7c022931303da4a2a014c0171d020096057800f2551005e0b1805d01fa040c75d8f011f1202bc0128f8b0052005c241828102aa096c7a3879d25420e8c7c08f8507aa13743a18f86802f01740b181031f12009407e8f011d76017c00b800f01ad005e007815b024602bc04c81632376005c91384c709924d144b3401780ba21347c08f7f1e8e0a347c180551b2636542318479090a045476d8ad9002d017e02e816302aa3aea014c05d02c6040c7c480251f1603f47808ebb015e026431c862d00523b6c016805f05b20a3c1448f7f23763e040b380731f060a3408381551e8d041e04c812702163dfc7c58055023a085c7bc824f020d01ce0578d931b2a05547a3812704023e141af81891ed6085c0398f7882cf02bc8dd8f81005a01741d3884d09061a241ce81551f0a27647a381230401017e0148edb00ba058c0818f89004a03f47808ebb015e02640ad815523fe0a047a384631f060a34093805f023b3d1c7bf81151f02013c06c82a51ed601cc8b28f78822b0d346ce838a805318dc316805d02c6040c7c4802501fa3c0475d80af013201546c98d95008e056c0aa8f47022a47fc14087bb051a3e0c231806b1efe011c0918017032600a41a5811d071643fc88282491ef604ce1168210802f3e0c7bc875d2786005c87f838b023b213c205884c822b011c0578e34820f13fc17b806b022a432483540e5a4a63b5205fc4f1085d01ee20f82b680cb08bc8b4405f909a003c8dd402582ba3aea009c013001a0c12009c013035e017c03d82ed004a04cc77381910ea900960068209002606bc02f800d05da37843979057223a4952009c1af004a01ec17685c100ca004c0e287fb25ea0b9c0cc8db10ee5) (ReplayFast.packedGroup 6 0x18f41c681dd8b22004a0c7c1dd0ce219a4337863f03e207e40128267031d07e6009861d0c46142c70c8491063a0f6441841dd84ea077414280a5051206640fc8793051a311c30e862501da0ba4676815101ee34da146c27503ba0a140528289033207e43c980ed050a02942b9827504e219a4337828f051a31ca147c1dd0c4a187413a8285014a0a240cc81f90f260ba413885ef051e34541c8815f1a1234440a883cb0d72339435886d50e710a3e0ee86250c3a09d414280a5051206640fc879305d203dc14781511abd0a3e13a82710cd219bc146c39107110a26138861d0c4a0a243c981eb188603b467482e901ee0544699428988c618f433886690cde18fc0fc8c53002e0a442ba87611bfa073c9dc8188850b077413a82710c7a19c4334866f0c7e01bc09a81f905221d840c482c923d6095a140c5990165097e31e8b43009e2a1a0eec1e503ce19c4334866f0c7e314c12f81dd003e008c06c818905924edc133c6712781097e0f281e718a603b43128c3b19f203dc0a88d4284b730e496c8c3e84af0cc46fb42558c9a0c6c3d841a7862e4e12047c261011d046690e92c116dd02ce00680b2817325f489a814a816702cc55c827d27ae237c05c81a716160acc18a8111023225520d3c86d0026014c4ea8ab902ea1a1405c8b8d034e0954172895484ab09f41598083810602020d3cb8d00a6275455c817501720acc1838a4f022b193c18d816527bd02e664e80b3002602e44aa80d3022a067c55c886d034e2c2c97a8b8c834f1a042de81a6817321b400789d5157216fc186807d01722c2c13990b684a32bbc0cf89b0809301240268002849f055c974424585de1d5c0094231801a2c6a034c06920cd04060348100845f01a4301422d80d21b0a06ec06901b908ae03486a2844f01a465a422580d236fa111c06904a1006e034801a842b01a484941cf839e3822100c527002502fe05f88fe83eb07d4215841d1ff507d67fc841f200107560ea821f044236ca0eacd67043a35aa0e7c18d198d07163348671068a1e4a0e0d22901ad06fe1ea8483099106f63b582ab0f4501d603a8475019e165405241bb83763eb42fb8fce837717c42f98fa882d305a45f141b785f20e7a0d9c1770dbe05d41838685036603040a58403081a407c27084be83672f1c36f8175060e2bec5fc82f509d62a4c38b8c07221a2d9c0a3840309c906c63278ef4835f24642e58916807701a401d41a7a03e31e2013c0c1004d069606b807d261501b6313862f0bd200342c58ed10bad01a6006806880d741bc8c24069908606c40348703221a06bc412806b00da310440d4069834e1fc400981af104a01a40368a3b10d2001442d82270349069e40d81a70e621ba4094885b142e21920d7c1af0fd613cc42141b189e61faa0d7c865001e1ff40d7885b142e1e7c37a8e9f103506be09487f110ca004c034806d001e1ff40d787030e2e089412c912105de202c91f8842835f01ac88683011035069e74f81a5801e1ff20cbccd7198617d466f419381ae063e16481888317133425d8e088313331c6648674830701f406b4177801e0482070cf411d4a03dc7b1407f80fe16840bb865a80ff060c03f80e117bd060e2cb859b00fe05de070844482cf003c03280cb001a4d4a0a4c5a10149050e7918e7d01e63be209ec00d126504d600782f282570c6c90141279a1e0992092cd2f04bd04860068a14819f1b94067411d80624a3c14f411981022e3208ac74b00de2e0a04ac31b010100ee0cf854504fa080c4df90450f121c7438b803b064e1ba48868227044616d42dc87ab012a04ac12b8425222d041e085881c820b14c421f40ff862a2d3a073c0650196039a07ac09118fa388a077c9210196258a073c06f26a5039600680a481ab06640cf8e2117f5029e053893281a7001400940bf89e62ea2059c00f13a901ce8c88566800b10ec05f8681016600140d882f119d601cc71040b3816602fc21d85bb0d02034c4c992aa81a710ec2dd868122d6183a05fc6810b76114c298860f016645fc00781eb04ea25640f6812114261e2c18781b10d9902d632591d8816710ec3408aa1241a17b2055c93f062a2532053c119150d025e21d8012812710340a3408386223d6a03dc047016204dc069407984060b6a039c9f303da16ec6c6922b06c606f2013c30d00fa05249ac4021804e00840e34065a6de06da02fc5490baa010202dc64d23b1013e18b91d88083080c14182ac806b11ec2614029886e004a00ec27b020a417a00cc00d17a5005e00b8f4d00523a0400c814f10b9006600e8edb00523a0400c8f87002e3d340a9814f1f163cb401a83a707aa0f6c7c1828d1f0211b408a4035802e3d3400c8f870a6200d40bb80291d02053c79680f31e02014c06b40358246005c7a680191f0e14c400e8edb00523a0401680911b26365401a813d0c0201041d387588083006421f8f86806b005c7a68029009e3a02014c0191f0e005c7a6802907c214c42664029806a00647c380171e9a00a42968f8b1f121bec7c08041074e0f5c21e8f83069a11943a7869b001e035c780896f1f66168446340419f12005c7a6913500c900d600b8f4d02e200a600c8f8700523c0489a83d7001e4aa405780171e9a054c7c48495094900a600b8f4d00523e2200ec0191f0e005c7a6801d027604d409f8f0100f2))) (q (ReplayFast.packedGroup 6 0x374c6298e11049600cc0fd81850be624ac1e28d8b0d4e02cc10c874d009a418c0c48dfd07aa382422e802b801a2f1a00ec01903f600740158403009e179a015c185003a0dac00c863d0ce219a4337863f0162071c8b4804d0056374c6298c931b6e062404c821d026203d2058c0190ce219bc10b823e809f15bc00c8dd318a637f470080331c81007600c90cf03f5006600c801d029602c4059804f23ae05bc62d40b1809e04dc0f88e050032007402781f123ae03b4059404f82da013c0a580190c7a188430e858f071a17fc0998c5f1c6e07b405880fa8267013c00c863d071a17fc0a580b3076604cc633416d829605b2027c14b009e05b60f381e518a5013e0b68019003a0e8c0b6804f003202cc31e838d1b3e09c405285a512f505b6310861d0b1645d4337801d0032052c0f381df18e6310c0da800d0296007400c868918c618f4961860d18b6312c2ae85b11849052e0a58019003a19bc0da92c30d12103c038816c82a337ec2058c9282970064059801d079a0eec2648e3a813301740a9404f803202cc00e863d0c42187431f8219009e00840f6918b03be47541d08152809f0074027809902960544972816d18b60064059801d02df0f042648c6a82db00740a892e5003202cc00e84a909920f147164155806600c46bb41518296006405981510816054e0a98e0318bd054e1d683bb18b5054664f83bb1861052e0f381370c3a18842c780190c7a0e342ff8d9f01c904de0f38019003a188430e83a31042162a04cc137013204ce0f88e04813304dc0278099003202cc0998c67028f0eec71b4137809e026400c80b301624ecc099c019003a19bc09940b18032007433780b102671a24961840e816307c46fe8019076602ca04cc0190166007431e866f194e026464d81b50826327c1ac83b5070a0114618409980320ef4059404f809e01c410c80b1013104be1e2812d877a319a07dc0b30c7a19bc71b83bd0796389407d8c5e81330064059801d0c7a188430e812d013238941e283c118be38ec0f384c30b1e0a1a096c019003a19bc0da40b1803202cc1dd8071003202cc31e866f075a0ecc0588e2b18ce03ee7358647008a0832058c01901660edc1d6838700e2007431e86210c3a19c431f809918b635dc71681e7098644d4298858f1b36333c0a58d4b0aea04b488840998032191c107404f80e20064059801d0c7a188430e866f009e39ac0da80990776191c05881e7008a163c777838d001a104c05285ff1b3d02c6625821f1885013e038801901660074337804f036a0eb404ccd7b043e3702027cd77043e36f2025c12f009500661d3801d0cd218fc00c804f03ca07ac0f880b101ae0b2465d8cbf196e30d4018809901ee040c031828919b21a9c0ad84c7217e332c1298d3102ba0bfc66940b18032013c0f8801d0cde18fc07d8c3f0266055461c80f925b231ac058813702da131a099c04f03e2079407d8c47003230fc0f58c43003a18f4310861d0c4a19a431f8623265a435c0a88c3901f231ac26381330a7a051c2c783d102be316c1748c570aba31e415e82cc828f0e9462f857501c904ce623863d0c4218741ea843d02f6317a07dc019009e07ac0f283a7003a18f4310861d0ce218fc0a98d331a6e062c0a88ce501f63564263816f2452051c0118133013a35541ea843d1a9e05ee2c7857500fe0292099c03102f61bf435390bf002a351c199813505721e5c0998d3a82df0074263863f0cde05ba0c5c671196e0514079815519c9054e00c867101ee03f40a9814502aa32c20a9c019009e040c07b809903d607941d3801d0cde18fc0a88d0d19d2131c01886fd0a221ab435f815302df02c409b816da376259a0a9cced0132048c338863f2452051c011816d064604d415c8797026633c20a8c6710c7e05540ca404f803205446298d430ce219a4337863f009e03f40aa8189015e07020a8c01d0c4218740f3801702a237f42ba858f01c9054633483d707b20b0c704401982a200743118153029a383427180a702e200620a8c1e5067a04d430e8625029e0544174414195f6172c57c404f83f233e200ec01d031e18f4338804f0316064c0ef81e51ade314c01881dd02820e6c1cc843f016605cc1e280a7035637ea0a0c193003a079430e86710cd2188c053816f02820d0a0eecc530ade118c1338e0501660b2c1cc8dfc8327063c02786210515050e0a183c504b5050e0a18c5b01fa333a0c5c01d031e18840f381f1241244d4053818b12fa4c42076c3bd1bf5029e33886690cde18fc0c9404f84ea00760768793001a063c076825704e207746b785ef0ade096431e863f014e013c5048b430b520a343c68df70c9e42fc0ad815104be1b7467c8d4301e20072027c63f009e4a420eec18f04ae09c4310863d0c7e077c0f6802124124a8c8c580b30bfe1f82027c04f051e077413b428f92c6468452f4277816618f433886690cde18fc065836d031237a46fd404f8c7e267c327804f02fe004a12bc25704ed099e70283cb18a5095e07686710cd219bc31f825702a2055c0ad81351a8633e407893db04cd095e12b818f0c420794145425781da095a146c63d062e2d0a076c0ed031e188430e86250cd2188c0ec90fb269605440af92a309221334410853c851318fc1648cb0850b178c7688e1084cf035c0c441f998a603dc6a1418f831e) (q (ReplayFast.packedGroup 6 0xd5c9618ec1036a330c24180f319e900a6004801d0032319c6d28de71b064db40e593668013002400e80190c7a18fc0238de700ca003402580890052067c10d8c271b8e098480482ef168500a600c801d00524db4004863d008e0e341d3804b01121bf4357871303c2379c338866f0c7e0244121823b20120b3c0738e1b19ae081406b813b1aa9011e01480090092023410c901b043204dc04d863d0c7e059c65d90d3008e036469980af01ee33a204dc00d0c7e18f40328019033e309c2fb85f10bd637ca046c04b0092006400486710cde02341779009013502360258049003200a4004863d0ce219bc31f809d20120b3c16a84f9001a02440738243018e17dc0468b4f197635cc1928ebf027634ca063c019198633d475f813b01ee34fa046c6b90d621b5401883cb0bee362c04684ef086902760248019001219c4337809b8476024631e804f801a24b2025c049003207f2024c00903c2003414240298052078462940298012003431e8019189e007463385f7184e219c31f8065014619c43378c43029649dc0cf8243047610148048c63059e106462b8249042900260148019001207846e94029805200640048c4f003a379c1e5856f1ad61ae435786c5029100a600c8009189e00746f383cb016602742b786710cde17c46f985851bbe0f9401481e11ad61ae401886a912721ad46f18405191e090c80d813700ed00a600c8dd3001315bc00e8029001217cc2fb8e550b0a007471b83bb01660f9400c936d011200c437e89390d52390c35a840526c50026014856f003a012c1d380490496013c0f0814900324db42b7878d0dae1d3435880630dfa00240448d89041616146bd404f8092092c2b78029003a012c1d38e0502a638443c686d70b0a1d343588dfd0a32002410540498ade00a400e804b074e075c0ec863f024200649b6863d009e022404881fd02a61c6436b870f0d6209a428c90c3043200bc0244091874e00649b681490e321c3c1368323026902266c181e11c09013e0188e771b161abc0cf82dc809718f4059812f07760f2c71b8e2b0fda161496180511caa329c0258d828053007431e8c670bee00a4059812f0766316c62f92c30fda1614618805118e6310c025c24b18c900a600e8c670bee15bc014800d18d60e9c00e8c670bee006431e86710cde18fc2d68c270f1a1d3462981e11886052c93b83d10486317c2028ead18c500a600e86690932485c9ad849a803b006431e801d018e04cc02783e70052313c635814b03ee012c7d2839918e617cc24f8c268097007400c804f0052313c0a5863d001a309c2f985eb18e500a60638133009e0f9c00e80190c7a00a46f58d6b1bb615740fb8089001a309c0258395002600340528019110e17446f9404b803235ac2ae863d009502261f3863d0732012a014c01d003207dc0448133074e007402780290136018c35786c5018e0f9c31e80911f4a0e640a985f31b1238c42ae804b886e012a0a9c56f074e052600685ac8123022409983a7003a013c014863d0c7e019427c800d012217cc1258c271b16067c22c8d76826316540a4409189f202240638133009e0f9c22c90cf1c61022609983a7003a013c014809b00c61abc3628713018e0f9c6c28e2d0aba04c404480910be6433c72e40918c7a309c0e9806f2012372a044c3a70ade3e942d585f31cb9013e063804f07fe391c09983a7018e013c63580191bd600746c280311cee1a9c3a683cf1c760d4472080890ade17ac72e404f8122054c00e8133079e0e9c00c863d086e102c02781551bbe35ac01886931272118c24d85950095055602781551af6320c210802d044e3904125856f0bd636220aac0311cee1aa435a869d193e39042b785710bce32b2048c15302660e9c00e801907fe102c6bf8de30122328a0a9c15307fe318a0a9c133079e317c1a8801d1886006462783a7081630c434e86b721fe31a47568143839a31ca099c0c7003a006405981f702a6050c205813282a70f041e28c6a8287316c1e68e2c826719bc00c8671048618f4006901b02a9031e00e80190c7a18fc311813301660e3408281fd03ee07640a980c7099a1e4c0a1852701ae31e400685050b4606ca0aac1371101031e00e80190c7a04cc0fb838d03b207f408281c50266007433780190ce218f4205824307fe18fc26684c91bd208cc8f582c904260034063908682a700640ad81c482a31574699414b9886157462d41338bd204ca09bc01903aa323c641821b191504ce10083d50262007400c863d0c421874338866f0c7e16240fe8133048608ec80482cf01ce0b5466d80d700f604ec0b04133803a0f54098861d0c42162400c863d001a406c4968ed11be6362410d8dce8263007401e40fb899a13242938e18813313ec5e2409183461a72027c01901360244647403d803207da014c15518b600f4621401d80520144027801d03c21874310858f001a02942f18d9e805300a404c40f58aea0292076ccd30aea32fa04cc0b302a6026405983c5078231ac0df80b3003a18f4338863f099a14c40a180b1834a06f204ccc5b01660f3471681bf19fe041407b8d4a803b00746298dfb00a2013c6fe80990ade15c42f38e10813337ec028804f1bfa00646e9809b1bf60ffc0a88cdd1c01013e31e83cf0fd9013612393bf1ced007600e80190c7a19c4334866f0c7e) (ReplayFast.packedGroup 6 0xf5c1e98017005a0064334866f0c1e11740118bc71ad617dc6c1402d803219a4337860f001a376c71585f726e9008e31e845d0aba2eea00bc0190cd219bc307863d1bd6008c6c24003803e00340038001003218f4334866f000607a400b8deb1b0a00841eb83d30c1e008e7278e2d0bee157461340219b52188430e8e3b0b1e03d200bc0130006000400f83e107be19bc010863f004a035c00b813b082d005e33480170a790086000800703d2007c00686210c3a33641f083d907be03a407680a480070004338863f0042000c06b829d004600a60b884a480470004338863f01ae0a7424c8c02800719bc00c86710042090c00f800d000e000431e8621000642c485681e9047a48244964021801a007c0038001003218f4310866f03d200840148023197615745dd80cf094208f40b492090bc5008e000803f09321874334863f21ae1d1495480250046005c064853b094900a6000863f199e1d140128d4b01f233fa010c001000e07a424c801f001a006431e86210c3a19a4337863f0df60f4c307858f00ea029429f874501d9000e00c8cbb19860884001401f801a001c00080190ce219bc31f81ef226a019c4be801f008a090c01080ef042204da010c66f003219c4121863d1976330c66780030aba08844c0401d8002187c000816300ba006431e86210c3a19a433783e107b2183c07481670211005e003800100321874312815f247a0712003c00700250026000863d2591001e000863d0012381400380b3077a0ecc6fd92c91bf9001e00c8dd3001238140038511000218f42fb801d07b20f7c6fe8dfb0116005c0f18d6f0aba0034613401da6ba002621b800100121bec6fd4009800e18f41c680b300320eb46fe85852515001e21d80068003000404b8008802b129421e84a880130004003c01926e50006003801d0002011c00480150bee03f46aa4015801200dc003801d008e18f431f803d0bee335c06b82790379002601b80010092011c004801d0c7e00846d2801519ae035c01681230276360c0d08ca6802b005431e8166802b007400480211b4a00dc00080490166011c310856f241200a40168cd7002a131c2528e4e805b00649b6863d0c7e035c0de8123027608640218ca68043001c2fb8046802b18fc017804d057204d40ba82c8800f006400481fb002a18fc0908019003a00049b68049008e002431e86710cd20084123802d06460bbc1a2826d056a0c44387827b0d22217c37e8063000e00bc019936521a2194438b8721058e03dc6998cb71a96035c0cd81bc805b011c00e80090092000400a80210f260ae408e802d009600c40378b4e809718f4338863f1a6601bc9ba80b1196d00c612380550166037407b832500de19a45e3810302d6306c29f84c117da110c931402d9aaa03dc68482d100de386c1928b4e804300649b68da51a6e00b401080630d5e1c4c39a8d970f260b4407b8cec805b34dc00c86710cd20d1401080630d621b5439c815f1b55008631e863f005e00b40188cbf190e358c06b807b27b606f200ac019003a00049b68049008e002401b802106460bbc19a82b5002a365c124826d0e1e1a448618063005e012a00ac24704da1c3c348885f2186018c003802f002a332c15e814f1961005631f80d7029e04ec63d8015192d012e31f8c870e8a32fa010c019001207dc01b80090c7a008402582190f2606f40379375197d012e01b80090042007400c800126da012431f879300de4dd465f80d7024604ec6438043805a31f48614021806e006400e800126da01240238247004209a4387869110be010c0434021808e091c01b81990c7e0484024801d0c7a08640108291001a2f1c613804b0ed64dd414d8cd70e3a13bc371808b1836334c02885ad271a0742028c049016600742b7826506d60e9426083ea809700dc15c8134806f006400481fa80030074633800118e6107c04440018092007400080b3009600dc1f5404b809200740008c530166188430e80e90bd500de024801d18ce00246238059008e091c0008c5b00a2012c61a863f01ae00dc637812318a6006431e847b03ee131c0de85110a56086461f85e102be315a044cc53009630d402880470012311c123801d18ce028c024863d1dbe10c410c87670ed206f442f8713188609b414f832300870ae43c940378246107406e8c3f027630c401b804280ef162c0b3404b80960146023801d0bee319a000c01d18ce011c2fb8089009200746338047014600f46188051011a0024623824704d21c3435a87150daa01dc49b81430001023631e8219043a061c625408981120074633840518c610640238009188e091c02485f71dbd022601e863d0c7e0864148801d18ce011c31f8761186a17dc025c00d26e90126004801903ee0e9c31e80490096316c00e8c6723160d5c1d98c5e809700740968049803a0f2c024812f1c55012600e83cb074e051c31e801d0012369402383572586462c1cf8ca71b0615bc401403d801200f2023c01d0032379c627936d0012363c02386a90d6a1a9c02a80191ba6012466180fd01e634fc67a90991bae094c117815d1bdd012600c863f01ae048c0248c7f191d012631f80d70032489c09d80af1a7e03dc67a4047803218f431f80470dfa430c0318d6b191e00bc6618dd3030606f2023c01905ae376c31e866f074e0f241da8deb1bbe)))) (q (q (ReplayFast.packedGroup 6 0x6e28282390fbe2f8c577864d00862d0c0078a09062a006c33e803f0f99006e0078a0904fa010c5a183150c9a048c267885909ee00f483b872d052e0a5496782fd015200e40be810b0226138c36c844100361ebc2a58c24807b140c0218b43062a19340078a0910b21cf43e6832b065219ec04f824b04464324023803d1039011e0b184f7256a003c504804316860c54267810b214a0ac4914830d01bd010e92a804513020c1c191866100862a1c0078a0904f600c46138c25012a2bba022c1790025010e5a186451686010c01a80df05de4552021c66516860c1c0218031184d010e007898114123094577827d010501060359170807f2bbc83b82f5007b032c5dd40298b8a00a201dca9106362be201bc19f024d000600080b6806b000441a403380023742018c00117e500be0008dcc805b000496a4029800234d2013ce851ea203dc799402580760aa2005c0010d0a20d4183875702ea02f4127815f02ae001c8f5853d226a002a011c509023e0aba010c2830129007e2e5824c803b167405940198e5a41dc4df82f50332009a00ac42b0459001e00680068023193c18d912304aa454c33d80d1058d001e00a8c07000e034c5fd400795ba001c00e8a75003e2cc400c89730606004200cc01f1662007453a8015180e003c4fb819f17ba05fc00c401f95ba007453a8015180e001c3418c050a8a007c4b9875500821cbc2e3871f224e02cc02989f7033e3d645d4401f84e609fa00ec001002a301c2de8007003a0c1c3418675003e25cc03e82732171007e0008007003a00546038307180a1a0c2de867515ba211c101801f13ee0b841758db8803f1514341819f00760a6492482a8803b2b74598801d12e6003c4fb819f25ea301200ecadd062a001c0888010803327dc5988bf714ea470413d92390a2e1c6a00ac007002a2fec094801906fa30144b98add016617bc001800f13ee09f4558809514e900660008c05000e00545fd812912e6170400c862f0a9e15348f080a500e22b7465782030f3e1bb40098a3b106a2cc200cc01518ea2fea00bc5a3016500562d1800f016627dc00a897301aa2b746028eaf27c5005600789f7000e0c3403e85c5002a08fc9ac825904de06645988c5d15b900562d180b3026217bc00385e92196163482686c9079e2272008c00f13ed00261b680b2800f003405f40038b3a169c05240018c4618740008003000e1264004801107ae45d400a80090002004400183d722ea006433786690c0e001c03080c51b3e07a470885f31ba50046004800700061884334863f0022035c00b921100520b0a00bc003003219a4337860b000e18f403a800709324d72008c669000e0044231849926b61292008c001001200441d380070932000c00c818d039e337c667819703de07a465d810f197d0046000800900060f4c8ba8007093218743118011002b118c249818d004a337c669872700590046000800900060f4c8ba80190cde19a430383dd000e01840628d9f03d206ea004c0150012000c000863d0c4218741c681e90b150026059800700120edc6fe40098166001c00483c11bf5001e00180190cd219bc30380070006000431e86210c3a004400b80251c1233640f48076802f000400e81ef002d0076001800107b245d431e86710cd219bc0b380250311005e001800107b245d41ef83e1003218f40b381e9004a367c0cb8cbb0d82333a008c007000618f400884c9090645d41c640118006000431e86210c3a005a003c003000218f4310861d000e004400a8017871a162c0f48e08802b000c00c91508023000c0038e5d003237ac1d38d0d00ae000400a83d70456393a003c0070006000400c86690cde00443039175002e00741d383df00261444260852b004600bc2f9801f0042352a017c0190c7a33d46ef807f005b15c4052401f8046000400f8cf91a0634240f4808b19d9007e31e807f003e02942b88e248047000c00080191be639547088e3f0146106c0f493231b5d00860008d551a9e350c20d834d0ae207bc0a883b0803f015c2f9824b013e040471b841f00d100760019175003219bc33486070c7a0e3200bc5271019004600380010cde0f6401a8e7509be149c2074007800600043108007002e00441f080fb099207a495181b680230004003861d0c46124400a83d7002100560018e5d1c7645d400a40178006006433786690c0e001c00086711c1233e41f090a3020a06240788d42800f001c00b80030002188430e8669003a132470c801f0b16133429e81e902e2029a00fc0090cde3114207401d8006006400083a707b2377c71f8d031c6e07d42f9824b00ae01a200bc00700060064334866f0c1618743118e5d1bd6343424885371cb2393c71d824b0856015c2fa80a30d1a138434483a70449001e001838722ea001c72e80158ae20392003c3871c32131c00083871c3213241ef86690a7a001c1c3800322ea00040f48d9f014a190c32f87bf0d420072003c003003238447028dfb1ba6092c05181008007000400381ef003e000400a80190cd219bc1f0860f07be0f6400380030c7a188430e80e902cd005600680070002005c00a81e90041005600b80070002188430e938f0046000c0c684630c7a00540b340238006005c00380190c7a188430e86690cde183c011858f02cd008e0f48000802f000c00f800d0002) (q (ReplayFast.packedGroup 6 0x9f411880090026001400d800109d600ec0198077033e1e2400840098002002401a8077006e08c201ac009001e026c1b580a3006a1c743748013218a00141f6801b27a2004201ac035137d002600780010012018c04982350106018c10c80d30036067c05b92ba80130024037800f0052015c04b831500261e3c00885c700f100260008009006f004c017c03309d600ea004c4ef005e00dc069801b002600241b5843d0196442c38e832700720964114807124ad00e63408790806f01ec03580050d02317400d82590f220022017c00f09de0dac0cc9335003600240cf807b01561f6c3c7802f04b2171c02d8058806b06640cf9335003500c62758013007600c2017c06b098234f406392a4804f36c4072400b8002002c01386df060e05d4342802f019a10dc05c83f1067e005c00d402f93c2009e00585cf0001002e01b826f04ea00d43428173001633ac285853d0a7600e40f281f1067601b40e1802f0bd2013400d92a30b1a1554241821101c2009c00480b6807309d401c83430bd201340ad8e9321463c5201cc3070b3e09bc13a800f0bd2084c0268038801700040b9803704de09d412c800f006a14440918307002217a4109800b05de07940f892710b06163403681c300361514024839d23ae0d2c027802701c202fc0048041052e1c7438b86e920261a3c2d98679084613641f9404f803e01440cf8072809309bc10982750bd205cc3428437009a14f4013804709d602da005c30702e601240054037806e01740728685009e0074710837d12ce1dfc8b5405d8b8200da027c27504de01fc007812101ca00d4034801105761524154403784de09d412c800f0036039401a805d009e01940cf910b006e1c741b58437064e1ba41148071082202ec0084035806a003c164403581824c443428175011614f41838145006a100c753403581824c443428175011614f42068034811703040ba830702b20512039c011003e014414c80d080bb0394140801a8047007c0114053874e10ba003c11b000d011e2848006808b141c00340438892001a01dc661000d00a601481210086198401d404380860002014c029002500fe0ed81308053000401480b300fa06a476b40298052168c00d403b8076001a014c1290001008e04b80110242008404a80030136024c000801309d6001c33080230d0a0c1c19f8064804b006c0cc939101c9008e090800301362ac4177801b00f22b3c0004003811e0c54309808080030044001803f004a011c2e580130542198400080290046006c056831500a60114153879f0faa4a3433d83ed0c9a08cc053405380260a843308001005202b401182e701ca0c5400d854504fa009402384f30b4602cc19c80530886193402ac6d30f9e218201fc06309e60172012c01311e2000600780130542009402385bd000209ac187402580220314001801b004615142e5805509e600fc012806280ab000c00d8545018a008c054802500b9008e007808b00a9000e15085c10026001402380032362153403980230271022e2798092808f00ac279809c8007004c1508003086e011c71081b90301000e00180b280eb06446f0406f81a6006a020c27d04f6019a01dc4eb012500464248099011a00ec04880d500ea0104044806f002613bc008825904c21f6c0454011850600ec048831702460ca439e873f0e761cb439290130021010606a80750132001c01d8091002601bc18a866100760244020808b000a00c421d801b061609340cf8c5d04b22c3a020c03b01220984194873b202640cc072800f049a3174020819f0216006c6c0812481ab0b0401d8091046a01ba04cc4eb0119003600680988037003400d40d1801a0502067c00d04a1033600681b28193003407f40c7801a03ba062c00d01c502ae00680aa817f003497340bd801a49da05bc00d0a8502c60068cf2815300343f440a7801a2e72052c00d15a5028e0068aa6813f00345a7409d801a246204dc00d1385025e00689b0812b00344cf4093801a2792048c00d169902360068bc4811700346174089801a2a42043c00d147d02160068a5e810700344b1407f801a263203dc00d12f101de006894c80eb00344c5406f801a2be2035c00d127d01a60068afa80cf00345154063801a2b22030c00d1031017600688bc80b300344b54057801a248202ac00d1125014e00688f4808b0034476403f801a210201dc00d0fc6011400687e3001a00fc1888245007500fe006803f02ea082201fc013001a0c1c091800f049a262c01f801b033e2be413e851102ca26fc88d87230f9a1c5c0f9910d04b244841778a910022134c836403f801a2be4007824d1092004c0ba8005185e014c548803b0c9e0c1c13e81650e461dc43e682c5206641b409581c9014a13dc2e3854d0dbe43bc24c8f450b1a4bb49518387073a0d845f586f7007d014e0068013000a30bc4248175060e2be4007824d00aa0c440b287cd2066014a02ac0131eb62122029cab10149013613a804d00250146006898d0b96262a026c00d0132003c27584f3000e06bc1838c7902ea114408d9228803f007c0904039801a3e6c01c8f148097138c003402d824a00b409c40498eae057c21b86de808f141c6c084c1029a14e2021c033002500fe2708006807b02146ea4039840e150c97380cd0b9a08da005c75702be055c00580930dbd) (ReplayFast.packedGroup 4 0x360028177000a027c03480c900d2004413e8293022201fc97a929b0406066405e873100361ba42e09201004d00260048005002a00640158231010a193c00f830d0022003408a816324d9007e0418021002100661988005002a00240208019003e00bc15a807f00224bd402f8075004900be0028009008200541988019024600bc09e8081011100be0208331003e13ac0188261005e00440288119033a030c01e81b0805f1f0440a87cc803f027c03b8081002100661988005002a0024017809f010e193c00c87cd003d00be19880150222002200ac009000a018c03480a300ce018402084eb09de00bc035803104b20974131923103320a5491c8bdd20ee069c00a4031a2ae0042017d27500210026004800f012d00260078008803f21840084009800a048404d80950052007c02b864f011d00160098033001e00bc04980050106018c11a8000800b00bc0078093000a006c004803700c500be019800f005e00a402b8097000213ac0188047087616f4002801b1dd2058c09f92ff08261cf41f680110f324f42017c005003600cc00480350e3a1c5c83b86e320261cf401c8001005e01ac0cf8c99002100e618a92ff230a058c12c8ee9214e32ca01bc1ad002100d601a80cb05e900d6000802f00d6001400d80cb221500ce007809b0146))) (q (ReplayFast.packedGroup 3 0x16400d84430c9a151402a40158156003c02b80070086011406381070095001e007806300c2028c002800d0012025c003806b04c2034400a80190036033c53884ef0e7a1e9c3e680b10026383c19485f9086e0c64050801f021a029200fc64d0cf2140c117876300a500662a684eb007600b200ac0d10146098407285e30b2a02d400d83110b82039404b801d01b61234710837d243218a4169801301d602bc21b8779019607b40f78116800f04a400d807d012e018c0028007002600440588ed706d6032c8d740078252006c03180a3001a06649ac81ff000e1cf43cc8cc10021001e9188259065e058c9ed84eb000d) (q (ReplayFast.packedGroup 2 0x1400a80230032002400280030a8a2ac400d4003800e00342e580030462032c15440198022039465785950f36006c82b89bf0332388400e40158022003c003800d010601dc02b827d002a03942a4864b256e1f3483b87af08ae0bd200ac00d000e020c007805709d609f40558009003200540094019824a) (ReplayFast.packedGroup 1 0x4c0058001001e001c002800d001200440018029061a1714094807d04fa006c00985e9002a066401f8240802b1e243dc8016800700440078007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39845 : (runProg 6 (evenMask 217) (s39845,get4 s39845 0) p39845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4341,Z7831,(R u1 Z3 1)⟩,⟨Z1025,(R Z5401 u124 124),Z1025,Z1025⟩,⟨(R u102 Z1953 102),(R Z5830 u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2920,(R Z6546 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z302 7),Z4939,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1245 57),Z5494,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2223,Z6044,Z2223,Z2223⟩,⟨(R u126 Z3304 126),(R Z6808 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z561 12),Z5036,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5590,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),Z6204,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3524,(R Z7097 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),(R Z5301 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,Z5695,Z1754,Z1754⟩,⟨Z2656,Z6380,Z2656,Z2656⟩,⟨Z3775,(R Z7589 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4455 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5424 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5855 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6592,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4960,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1319,(R Z5516 u93 93),Z1319,Z1319⟩,⟨(R u12 Z2246 12),Z6076,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3337,Z6858,Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5206 u124 124),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5619,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u46 Z2467 46),Z6252,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3572,Z7193,Z3572,Z3572⟩⟩,⟨⟨(R Z885 u20 20),(R Z5328 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u67 67),(R Z5762 u106 106),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u52 Z2677 52),Z6424,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3823,Z7656,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4581 u106 106) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5444 u106 106),Z1127,Z1127⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z3018,Z6652,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4981 u106 106),Z440,Z440⟩,⟨Z1361,(R (R Z5545 u93 93) u106 106),Z1361,Z1361⟩,⟨Z2273,Z6124,Z2273,Z2273⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩,⟨⟨Z695,(R Z5237 u106 106),Z695,Z695⟩,⟨Z1654,Z5640,Z1654,Z1654⟩,⟨Z2507,Z6308,Z2507,Z2507⟩,⟨Z3617,Z7271,Z3617,Z3617⟩⟩,⟨⟨Z908,Z5349,Z908,Z908⟩,⟨(R u52 Z1832 52),(R (R Z5781 u106 106) u124 124),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6466,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3864,(R Z7743 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4703 u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1197,Z5473,Z1197,Z1197⟩,⟨(R Z2160 u58 58),Z6004,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6708,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5012 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1389,(R Z5567 u93 93),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6168,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,(R Z6997 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z754 79),(R Z5274 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1700 65),Z5672,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6348,Z2596,Z2596⟩,⟨Z3670,Z7457,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5378 u106 106) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1862,Z5804,Z1862,Z1862⟩,⟨Z2848,Z6508,Z2848,Z2848⟩,⟨Z4099,Z7781,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R Z5406 u124 124),Z1046,Z1046⟩,⟨(R u102 Z1962 102),Z5838,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2927 u116 116),(R Z6554 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4945,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),(R Z5499 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z6052,Z2234,Z2234⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5042,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 Z1544 126),Z5595,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2431 79),Z6214,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3534,(R Z7118 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z5307 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5700 u124 124),Z1773,Z1773⟩,⟨(R Z2660 u116 116),Z6398,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3783,(R Z7593 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4475 u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5428 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5863 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6608,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4964 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R (R Z5522 u93 93) u106 106),Z1326,Z1326⟩,⟨(R u12 Z2251 12),Z6084,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z656 46),(R Z5212 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2486,Z6268,Z2486,Z2486⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩,⟨⟨(R Z890 u20 20),(R Z5334 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1819,(R (R Z5766 u106 106) u124 124),Z1819,Z1819⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6434,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z3829,(R Z7692 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z5448,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z5980,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z6660,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z454 12),Z4985,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1365 u28 28),(R (R (R Z5549 u93 93) u106 106) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6132 u28 28),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3390,Z6897,Z3390,Z3390⟩⟩,⟨⟨(R Z703 u110 110),Z5242,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1658,(R Z5645 u124 124),Z1658,Z1658⟩,⟨(R u57 Z2518 57),Z6316,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7358 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z917,Z5355,Z917,Z917⟩,⟨Z1836,Z5789,Z1836,Z1836⟩,⟨Z2826,Z6476,Z2826,Z2826⟩,⟨Z3880,(R Z7753 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4723 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5479 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u126 Z3200 126),Z6739,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u79 Z532 79),(R Z5016 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1393,(R Z5572 u93 93),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6178,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,(R Z7043 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z775 12),Z5282,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1706,(R Z5678 u124 124),Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z6356,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3694,Z7479,Z3694,Z3694⟩⟩,⟨⟨(R u84 Z1004 84),Z5383,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1869 u116 116),(R Z5811 u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6516,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4113 u124 124),Z7790,(R Z4113 u124 124),(R Z4113 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4399 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5412 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5843 u117 117),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2939 57),(R Z6566 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4949,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z5504 u117 117) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨Z3322,(R Z6845 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z620 u15 15),Z5048,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1553,(R Z5610 u106 106),Z1553,Z1553⟩,⟨Z2454,Z6222,Z2454,Z2454⟩,⟨Z3548,(R Z7133 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z853 65),(R Z5317 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5753 u106 106),Z1790,Z1790⟩,⟨(R Z2664 u116 116),Z6408,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3795,Z7627,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4507 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5434,Z1114,Z1114⟩,⟨(R Z2053 u38 38),Z5954,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2959 121),Z6626,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4971 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,(R Z5526 u93 93),Z1337,Z1337⟩,⟨(R u12 Z2255 12),Z6102,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩,⟨⟨(R u46 Z670 46),Z5219,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1635,(R Z5630 u124 124),Z1635,Z1635⟩,⟨Z2498,Z6292,Z2498,Z2498⟩,⟨Z3594,Z7229,Z3594,Z3594⟩⟩,⟨⟨Z897,(R (R Z5338 u93 93) u124 124),Z897,Z897⟩,⟨Z1823,(R Z5771 u106 106),Z1823,Z1823⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,⟨Z3837,Z7704,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4665 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5464 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z6676,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z483,(R Z4992 u106 106),Z483,Z483⟩,⟨Z1373,(R Z5556 u93 93),Z1373,Z1373⟩,⟨(R u46 Z2297 46),Z6140,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3434,Z6905,Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5253,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1672 1),(R Z5663 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6324,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7433,Z3645,Z3645⟩⟩,⟨⟨(R Z942 u20 20),(R Z5359 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,Z5793,Z1846,Z1846⟩,⟨(R u63 Z2830 63),Z6492,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3884,(R Z7763 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z247,Z4928,Z247,Z247⟩,⟨(R u84 Z1221 84),(R Z5484 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2212,Z6020,Z2212,Z2212⟩,⟨(R u126 Z3206 126),(R Z6754 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z547 12),Z5023,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u84 Z1431 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6186,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3501,(R Z7058 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z788 79),(R Z5288 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1735 u38 38),Z5684,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2619 52),(R Z6364 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3718,Z7518,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z1013 84),Z5390,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,Z5818,Z1888,Z1888⟩,⟨(R u52 Z2884 52),Z6524,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4247 u124 124),Z7798,(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4413 u93 93) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R Z5419 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5848 u117 117) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4954,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5512 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨Z3328,Z6851,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z626 79),(R Z5054 u124 124),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u63 Z1562 63),(R Z5614 u106 106),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2459,Z6236,Z2459,Z2459⟩,⟨Z3564,Z7140,Z3564,Z3564⟩⟩,⟨⟨Z864,Z5322,Z864,Z864⟩,⟨Z1799,(R (R Z5757 u106 106) u117 117),Z1799,Z1799⟩,⟨(R u52 Z2669 52),Z6416,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3803,(R Z7648 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4567 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1123,Z5438,Z1123,Z1123⟩,⟨(R u102 Z2068 102),Z5962,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2963 121),Z6636,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4975 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5530 u93 93) u124 124),Z1341,Z1341⟩,⟨Z2259,Z6112,Z2259,Z2259⟩,⟨Z3376,Z6889,Z3376,Z3376⟩⟩,⟨⟨Z686,(R Z5227 u93 93),Z686,Z686⟩,⟨Z1642,Z5635,Z1642,Z1642⟩,⟨(R Z2502 u110 110),Z6300,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3613,(R Z7253 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z903 84),Z5345,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z5776 u106 106),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6456 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3859,(R Z7734 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4685 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z5468 u106 106),Z1182,Z1182⟩,⟨(R u46 Z2147 46),Z5996,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3060 121),Z6690,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4997,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1379,(R Z5561 u93 93),Z1379,Z1379⟩,⟨Z2306,Z6154,Z2306,Z2306⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5269 u106 106),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1692 65),(R Z5667 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6334,Z2560,Z2560⟩,⟨Z3661,(R Z7450 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u84 Z952 84),(R Z5374 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1853,(R Z5798 u117 117),Z1853,Z1853⟩,⟨(R u63 Z2839 63),Z6500,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4059,Z7772,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4934,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,Z5489,Z1235,Z1235⟩,⟨Z2219,Z6032,Z2219,Z2219⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6783 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),Z5030,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1464,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1464,Z1464⟩,⟨Z2402,(R Z6194 u28 28),Z2402,Z2402⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z5296 u124 124),Z811,Z811⟩,⟨Z1741,Z5690,Z1741,Z1741⟩,⟨Z2639,Z6372,Z2639,Z2639⟩,⟨Z3753,(R Z7568 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5397,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1897,Z5825,Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6536 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4301,Z7824,Z4301,Z4301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4343,Z7837,(R u1 Z4 1)⟩,⟨Z1032,Z5403,Z1032,Z1032⟩,⟨(R u102 Z1954 102),(R Z5832 u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2924,(R Z6548 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z303 7),Z4940,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R Z5495 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨(R u126 Z3305 126),Z6820,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u12 Z564 12),Z5037,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1539 126),Z5591,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2418 63),Z6206,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3527,Z7107,Z3527,Z3527⟩⟩,⟨⟨Z833,(R Z5303 u117 117),Z833,Z833⟩,⟨(R u102 Z1757 102),(R Z5696 u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2657,Z6382,Z2657,Z2657⟩,⟨Z3776,(R Z7590 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4457,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5425 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5857 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6600,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4961,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1320,(R (R Z5517 u93 93) u117 117),Z1320,Z1320⟩,⟨Z2248,Z6078,Z2248,Z2248⟩,⟨Z3339,Z6859,Z3339,Z3339⟩⟩,⟨⟨Z652,(R Z5208 u93 93),Z652,Z652⟩,⟨Z1606,Z5622,Z1606,Z1606⟩,⟨(R u46 Z2469 46),(R Z6256 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3574,Z7194,Z3574,Z3574⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5330 u93 93) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5763 u106 106),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u52 Z2678 52),Z6428,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3824,Z7659,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4583 u106 106) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z5445,Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z5974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6654,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u12 Z443 12),Z4982,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1362 u28 28),(R (R Z5546 u93 93) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6126,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨(R Z700 u110 110),Z5239,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1655,(R Z5641 u124 124),Z1655,Z1655⟩,⟨(R u57 Z2509 57),(R Z6310 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7291,Z3619,Z3619⟩⟩,⟨⟨Z909,(R Z5350 u124 124),Z909,Z909⟩,⟨Z1833,(R (R Z5783 u106 106) u117 117),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6468,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,(R Z7744 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4711 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1202,Z5474,Z1202,Z1202⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u126 Z3195 126),Z6713,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z509,(R Z5013 u106 106),Z509,Z509⟩,⟨Z1390,(R (R Z5568 u93 93) u117 117),Z1390,Z1390⟩,⟨(R Z2344 u110 110),Z6172,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3472,Z7005,Z3472,Z3472⟩⟩,⟨⟨Z758,(R (R Z5275 u106 106) u124 124),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5673,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6350,Z2605,Z2605⟩,⟨Z3689,Z7467,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z999 84),(R Z5379 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1865 u116 116),(R Z5805 u124 124),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6510,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4103,Z7783,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4363 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1047,(R Z5408 u117 117),Z1047,Z1047⟩,⟨(R u102 Z1963 102),(R Z5839 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2928,(R Z6556 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z313 7),Z4946,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u121 Z1270 121),Z5500,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6054,Z2235,Z2235⟩,⟨Z3319,(R Z6840 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z5043 u117 117),Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5596 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u79 Z2434 79),Z6216,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3545,Z7119,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5308 u117 117) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z5702 u117 117),Z1787,Z1787⟩,⟨(R Z2661 u116 116),Z6400,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3789,(R Z7594 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4489,Z35,Z35⟩,⟨Z1103,(R (R Z5429 u93 93) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5864 u117 117) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6610,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4966 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R Z5523 u93 93),Z1328,Z1328⟩,⟨(R u12 Z2252 12),Z6092,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3353,Z6874,Z3353,Z3353⟩⟩,⟨⟨Z657,Z5214,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6272,Z2487,Z2487⟩,⟨Z3589,Z7206,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z891 84),(R Z5335 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,(R Z5768 u106 106),Z1820,Z1820⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6438,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3830,(R Z7693 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5449,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6664,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z456 12),Z4986,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1366 u28 28),(R Z5551 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6134,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩,⟨⟨(R Z704 u110 110),(R Z5243 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1659,(R Z5647 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2524 57),Z6318,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3641,Z7392,Z3641,Z3641⟩⟩,⟨⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1837 52),Z5790,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u63 Z2827 63),Z6478,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3881,(R Z7755 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4922,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,Z5481,Z1206,Z1206⟩,⟨Z2202,Z6014,Z2202,Z2202⟩,⟨(R u126 Z3201 126),Z6743,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z535,(R Z5018 u106 106),Z535,Z535⟩,⟨Z1421,(R (R Z5573 u93 93) u117 117),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6180,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3491,Z7044,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z777 12),(R Z5283 u124 124),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨Z2611,Z6358,Z2611,Z2611⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1007 84),Z5384,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1870 u116 116),(R (R Z5812 u117 117) u124 124),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6518,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R Z4115 u124 124),Z7791,(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4403 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5413 u117 117) u124 124),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5844,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2941 57),(R Z6568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4950 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R Z5506 u124 124),Z1288,Z1288⟩,⟨Z2239,(R Z6062 u28 28),Z2239,Z2239⟩,⟨Z3324,(R Z6847 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z621 u15 15),(R Z5049 u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1554,(R Z5611 u106 106),Z1554,Z1554⟩,⟨(R u46 Z2455 46),Z6224,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3550,(R Z7134 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z5319,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5754 u106 106),Z1791,Z1791⟩,⟨Z2665,(R Z6410 u28 28),Z2665,Z2665⟩,⟨Z3799,Z7634,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4561 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5435,Z1116,Z1116⟩,⟨(R Z2054 u38 38),Z5956,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2960 121),Z6628,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4972 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,(R Z5527 u93 93),Z1338,Z1338⟩,⟨Z2256,Z6104,Z2256,Z2256⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩,⟨⟨Z679,(R Z5220 u124 124),Z679,Z679⟩,⟨Z1637,Z5632,Z1637,Z1637⟩,⟨Z2499,Z6294,Z2499,Z2499⟩,⟨Z3596,Z7237,Z3596,Z3596⟩⟩,⟨⟨Z899,Z5340,Z899,Z899⟩,⟨(R u52 Z1824 52),(R (R Z5772 u106 106) u124 124),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6450,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3841,Z7723,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z87,(R Z4667 u124 124),Z87,Z87⟩,⟨(R u7 Z1146 7),(R Z5465 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u106 106),(R Z5990 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3034 57),Z6680,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4994,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1374,(R (R Z5557 u93 93) u124 124),Z1374,Z1374⟩,⟨(R u46 Z2299 46),Z6142,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,Z6906,Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5255,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1677 1),(R Z5664 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),Z6328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7435,Z3647,Z3647⟩⟩,⟨⟨Z943,Z5360,Z943,Z943⟩,⟨Z1848,(R Z5794 u124 124),Z1848,Z1848⟩,⟨(R u63 Z2833 63),(R Z6494 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3885,(R Z7765 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z268,Z4929,Z268,Z268⟩,⟨Z1223,Z5485,Z1223,Z1223⟩,⟨Z2213,Z6026,Z2213,Z2213⟩,⟨(R u126 Z3208 126),Z6755,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z548 12),Z5026,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5578 u93 93),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6188,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3503,Z7059,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z794 79),(R Z5290 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1736,(R Z5685 u124 124),Z1736,Z1736⟩,⟨(R u52 Z2620 52),Z6366,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3722,(R Z7522 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5393 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u38 38),(R Z5819 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u52 Z2885 52),Z6530,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨Z4289,Z7799,Z4289,Z4289⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4415 u93 93) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5421 u93 93) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5850 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6582,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4956 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5513 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2243,Z6070,Z2243,Z2243⟩,⟨Z3331,Z6852,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z629 79),Z5196,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u63 Z1566 63),(R (R Z5615 u106 106) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,Z6240,Z2461,Z2461⟩,⟨Z3566,Z7141,Z3566,Z3566⟩⟩,⟨⟨Z869,(R Z5323 u117 117),Z869,Z869⟩,⟨Z1805,(R Z5758 u106 106),Z1805,Z1805⟩,⟨(R u52 Z2671 52),Z6418,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3805,(R Z7651 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4571 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R Z5439 u117 117),Z1124,Z1124⟩,⟨(R u102 Z2070 102),Z5964,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2964 121),Z6638,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4976 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R (R Z5542 u93 93) u106 106),Z1355,Z1355⟩,⟨(R u12 Z2260 12),Z6114,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3378,Z6890,Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z5229 u93 93),Z689,Z689⟩,⟨Z1643,(R Z5636 u124 124),Z1643,Z1643⟩,⟨(R Z2503 u110 110),Z6302,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3614,(R Z7254 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u84 Z904 84),Z5346,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1828 52),(R (R Z5777 u106 106) u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2809 126),Z6460,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3860,(R Z7736 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4687 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R (R Z5469 u106 106) u117 117),Z1184,Z1184⟩,⟨(R u46 Z2149 46),Z5998,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6692,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4998 u117 117),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1384,(R (R Z5562 u93 93) u117 117),Z1384,Z1384⟩,⟨Z2308,Z6158,Z2308,Z2308⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5270 u106 106),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1694 65),(R (R Z5668 u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2564 52),Z6336,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3663,(R Z7452 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z958,(R Z5375 u106 106),Z958,Z958⟩,⟨Z1855,Z5799,Z1855,Z1855⟩,⟨(R u63 Z2840 63),Z6502,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4081 u106 106),Z7775,(R Z4081 u106 106),(R Z4081 u106 106)⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4935 u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 Z1239 57),(R Z5490 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z6034,Z2220,Z2220⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6784,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5032 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5584 u93 93) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),(R Z6196 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,Z7078,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z5298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),(R Z5691 u124 124),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2651,Z6374,Z2651,Z2651⟩,⟨Z3754,(R Z7578 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5398,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1902 102),(R Z5826 u124 124),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2912,(R Z6538 u28 28),Z2912,Z2912⟩,⟨Z4303,Z7826,Z4303,Z4303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4345,Z7845,(R u1 Z5 1)⟩,⟨Z1038,(R Z5404 u117 117),Z1038,Z1038⟩,⟨(R u102 Z1957 102),(R (R Z5833 u117 117) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2925 u116 116),(R Z6550 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4942 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1253 57),Z5496,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨(R u126 Z3306 126),Z6828,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5039,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 Z1541 126),Z5592,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u15 15),Z6208,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3530,(R Z7108 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),Z5304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),(R Z5698 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6386,Z2658,Z2658⟩,⟨Z3778,(R Z7591 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4463 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5426 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5858 u117 117) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6602,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4962 u117 117),Z387,Z387⟩,⟨Z1322,(R Z5518 u93 93),Z1322,Z1322⟩,⟨(R u12 Z2249 12),Z6080,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3341,Z6862,Z3341,Z3341⟩⟩,⟨⟨Z653,Z5209,Z653,Z653⟩,⟨Z1614,(R Z5623 u124 124),Z1614,Z1614⟩,⟨Z2472,Z6260,Z2472,Z2472⟩,⟨Z3575,Z7198,Z3575,Z3575⟩⟩,⟨⟨(R Z887 u20 20),(R Z5332 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5764 u106 106) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u52 Z2680 52),Z6430,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3826,Z7682,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5446,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4983,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1363 u28 28),(R (R (R Z5547 u93 93) u106 106) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6128,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3386,Z6895,Z3386,Z3386⟩⟩,⟨⟨(R Z701 u110 110),Z5240,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1656,(R Z5643 u117 117),Z1656,Z1656⟩,⟨(R u57 Z2512 57),(R Z6312 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7298,Z3620,Z3620⟩⟩,⟨⟨Z910,(R Z5353 u106 106),Z910,Z910⟩,⟨(R u52 Z1834 52),(R (R (R Z5784 u106 106) u117 117) u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6472,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3868,(R Z7750 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4715 u117 117) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1203 u20 20),Z5476,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,Z6008,Z2194,Z2194⟩,⟨(R u126 Z3197 126),Z6737,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5014 u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1391,(R Z5569 u93 93),Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z6174,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3486,Z7031,Z3486,Z3486⟩⟩,⟨⟨(R u12 Z770 12),Z5277,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1703 65),Z5674,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z6352,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3690,Z7469,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z5380 u106 106) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),Z5808,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6512,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4109,Z7786,Z4109,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4371 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1049,Z5409,Z1049,Z1049⟩,⟨(R u102 Z1966 102),Z5840,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2929 u116 116),(R Z6558 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4947,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5501 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z6056,Z2236,Z2236⟩,⟨Z3320,(R Z6843 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z605,Z5044,Z605,Z605⟩,⟨(R u126 Z1546 126),(R Z5608 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u79 Z2440 79),Z6218,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3546,(R Z7128 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R Z5310 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5703 u117 117) u124 124),Z1788,Z1788⟩,⟨(R Z2662 u116 116),Z6404,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3793,(R Z7596 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5431,Z1105,Z1105⟩,⟨Z2030,(R Z5866 u124 124),Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6614,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4967 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1331,(R Z5524 u93 93),Z1331,Z1331⟩,⟨Z2253,Z6098,Z2253,Z2253⟩,⟨Z3355,Z6878,Z3355,Z3355⟩⟩,⟨⟨Z663,Z5215,Z663,Z663⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5628 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2489,Z6276,Z2489,Z2489⟩,⟨Z3591,(R Z7217 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5336 u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1821 52),(R Z5769 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6440,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3833,(R Z7696 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4655,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z5451,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6672,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z459,Z4988,Z459,Z459⟩,⟨Z1370,(R Z5552 u93 93),Z1370,Z1370⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6136,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5245 u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1663 1),(R (R Z5648 u117 117) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6320,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7413 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z940 u20 20),Z5357,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1838 52),Z5791,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2828,Z6484,Z2828,Z2828⟩,⟨Z3882,(R Z7759 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4925,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),Z5482,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z6016,Z2207,Z2207⟩,⟨(R u126 Z3203 126),Z6744,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z5019 u106 106) u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1422 84),(R Z5574 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6182,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,Z7048,Z3498,Z3498⟩⟩,⟨⟨(R Z782 u15 15),Z5285,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1726,Z5681,Z1726,Z1726⟩,⟨(R Z2612 u116 116),Z6360,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3708,Z7508,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z1008 84),Z5387,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R Z5814 u124 124),Z1871,Z1871⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6520,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4197 u93 93),Z7793,(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4405 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5415 u124 124),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5845 u124 124),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2945 57),Z6572,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4952 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5509 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2240,(R Z6064 u28 28),Z2240,Z2240⟩,⟨Z3325,Z6848,Z3325,Z3325⟩⟩,⟨⟨(R Z623 u15 15),(R Z5051 u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u63 Z1557 63),(R Z5612 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u46 Z2456 46),Z6230,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3551,(R Z7136 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,(R Z5755 u106 106),Z1793,Z1793⟩,⟨(R u52 Z2667 52),(R Z6412 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3800,Z7639,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4563 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z5436,Z1119,Z1119⟩,⟨Z2055,Z5958,Z2055,Z2055⟩,⟨(R u121 Z2961 121),Z6632,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4973 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5528 u93 93) u117 117),Z1339,Z1339⟩,⟨(R u12 Z2257 12),Z6108,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z5222 u93 93),Z680,Z680⟩,⟨Z1638,Z5633,Z1638,Z1638⟩,⟨Z2500,Z6296,Z2500,Z2500⟩,⟨Z3609,Z7239,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z901 84),(R Z5342 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R Z5774 u106 106),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z6452,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3854,Z7727,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4681,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5466 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2137 46),(R Z5992 u28 28),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z3058 121),Z6686,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4995,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1375,(R Z5559 u93 93),Z1375,Z1375⟩,⟨(R u46 Z2300 46),Z6144,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5256 u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1678 1),(R Z5665 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6330,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7444 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z945 84),(R Z5361 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1849,Z5796,Z1849,Z1849⟩,⟨(R u63 Z2836 63),(R Z6496 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3886,Z7769,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4931,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1226 84),(R Z5486 u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2214,Z6028,Z2214,Z2214⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6759,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5027 u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1458,(R (R Z5579 u93 93) u124 124),Z1458,Z1458⟩,⟨(R u46 (R Z2370 u38 38) 46),Z6190,(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨Z3505,(R Z7072 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z800,Z5292,Z800,Z800⟩,⟨(R Z1738 u38 38),Z5687,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u52 Z2623 52),Z6368,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3742,Z7535,Z3742,Z3742⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5394,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1894 u38 38),Z5820,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2888,Z6532,Z2888,Z2888⟩,⟨Z4291,Z7808,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5422 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5853 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6584,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4958,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1316,(R Z5514 u93 93),Z1316,Z1316⟩,⟨Z2244,Z6072,Z2244,Z2244⟩,⟨Z3333,Z6855,Z3333,Z3333⟩⟩,⟨⟨Z632,Z5202,Z632,Z632⟩,⟨(R Z1574 u15 15),Z5617,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2463,Z6244,Z2463,Z2463⟩,⟨Z3568,Z7144,Z3568,Z3568⟩⟩,⟨⟨Z873,Z5324,Z873,Z873⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5759 u106 106) u124 124),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u52 Z2672 52),Z6420,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3806,Z7652,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4577 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z5440,Z1125,Z1125⟩,⟨Z2073,Z5968,Z2073,Z2073⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6644,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4977 u93 93) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5543 u93 93) u106 106),Z1358,Z1358⟩,⟨(R u12 Z2261 12),Z6116,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3380,(R Z6891 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z690,(R (R Z5231 u93 93) u117 117),Z690,Z690⟩,⟨Z1649,Z5638,Z1649,Z1649⟩,⟨(R Z2504 u110 110),Z6304,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3615,(R Z7256 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z905 84),Z5347,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 Z1830 52),(R (R Z5779 u106 106) u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6462,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3861,(R Z7737 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4697,Z141,Z141⟩,⟨Z1191,(R Z5470 u106 106),Z1191,Z1191⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨(R u52 Z3079 52),Z6698,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z493,Z4999,Z493,Z493⟩,⟨Z1385,(R (R Z5564 u93 93) u124 124),Z1385,Z1385⟩,⟨Z2310,Z6160,Z2310,Z2310⟩,⟨Z3447,Z6978,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5271 u106 106),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5669 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2576 52),Z6340,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3666,Z7453,Z3666,Z3666⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5376 u106 106),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1857,(R Z5800 u124 124),Z1857,Z1857⟩,⟨(R u63 Z2842 63),Z6504,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4083 u106 106),Z7777,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4937,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u57 Z1242 57),Z5491,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,Z6036,Z2221,Z2221⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6785,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z5033,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5588 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),Z6200,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3521,Z7083,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z5299 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1750 102),Z5693,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2652,Z6376,Z2652,Z2652⟩,⟨Z3756,Z7579,Z3756,Z3756⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5399 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5828 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2913,(R Z6542 u28 28),Z2913,Z2913⟩,⟨(R Z4307 u124 124),Z7827,(R Z4307 u124 124),(R Z4307 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4347,Z7850,(R u1 Z6 1)⟩,⟨Z1044,Z5405,Z1044,Z1044⟩,⟨(R u102 Z1960 102),(R Z5835 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2926 u116 116),(R Z6552 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4944,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1254 57),(R Z5497 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z6050,Z2233,Z2233⟩,⟨(R (R Z3315 u124 124) u127 127),Z6830,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5040 u124 124),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u126 Z1542 126),Z5593,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2428,Z6212,Z2428,Z2428⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z5305 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5699,Z1765,Z1765⟩,⟨Z2659,Z6392,Z2659,Z2659⟩,⟨Z3780,(R Z7592 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4473 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5427 u93 93) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5860 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z6604,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4963,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R (R Z5519 u93 93) u124 124),Z1325,Z1325⟩,⟨Z2250,Z6082,Z2250,Z2250⟩,⟨Z3351,Z6864,Z3351,Z3351⟩⟩,⟨⟨Z654,Z5210,Z654,Z654⟩,⟨(R (R Z1627 u28 28) u30 30),Z5625,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2485,Z6264,Z2485,Z2485⟩,⟨Z3577,Z7203,Z3577,Z3577⟩⟩,⟨⟨(R Z888 u20 20),(R Z5333 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1818,(R Z5765 u106 106),Z1818,Z1818⟩,⟨(R u52 Z2683 52),Z6432,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3827,(R Z7688 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4641 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5447,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z5978,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z6658,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4984,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1364 u28 28),(R (R Z5548 u93 93) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6130 u28 28),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3388,Z6896,Z3388,Z3388⟩⟩,⟨⟨(R Z702 u110 110),Z5241,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1657,Z5644,Z1657,Z1657⟩,⟨(R u57 Z2516 57),Z6314,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,(R Z7322 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z915,Z5354,Z915,Z915⟩,⟨(R u52 Z1835 52),(R (R Z5786 u106 106) u124 124),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2825,Z6474,Z2825,Z2825⟩,⟨Z3875,(R Z7751 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4721 u124 124),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1204 u20 20),Z5478,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2196,Z6010,Z2196,Z2196⟩,⟨(R u126 Z3199 126),(R Z6738 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5015 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1392,(R (R Z5570 u93 93) u124 124),Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z6176,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3488,Z7042,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z771 12),Z5278,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1704 65),Z5675,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),Z6354,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3691,Z7470,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1002 84),Z5382,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),(R Z5809 u124 124),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6514,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z4111,Z7787,Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4397 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5410 u124 124),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5841 u124 124),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2930 u116 116),(R Z6560 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4948 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1276 121),(R Z5503 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z6058,Z2237,Z2237⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z5045 u124 124),Z609,Z609⟩,⟨(R Z1547 u93 93),(R Z5609 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6220,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3547,(R Z7132 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),Z5315,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5705 u124 124),Z1789,Z1789⟩,⟨(R Z2663 u116 116),Z6406,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3794,Z7601,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4505 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z5433 u106 106),Z1108,Z1108⟩,⟨(R Z2052 u38 38),(R (R Z5869 u117 117) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4969 u93 93) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R Z5525 u93 93),Z1336,Z1336⟩,⟨Z2254,Z6100,Z2254,Z2254⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z665 46),(R Z5218 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5629,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6284,Z2497,Z2497⟩,⟨Z3593,Z7227,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z894 84),(R Z5337 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R (R Z5770 u106 106) u117 117),Z1822,Z1822⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6446,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3835,Z7701,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5452 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6674,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z472,(R Z4989 u124 124),Z472,Z472⟩,⟨Z1372,(R Z5553 u93 93),Z1372,Z1372⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3428,Z6903,Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5248 u106 106),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1666 1),(R Z5650 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6322,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z7425,Z3644,Z3644⟩⟩,⟨⟨(R Z941 u20 20),Z5358,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,(R Z5792 u117 117),Z1845,Z1845⟩,⟨Z2829,Z6490,Z2829,Z2829⟩,⟨Z3883,(R Z7762 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4927 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1219 84),Z5483,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z6753,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5022,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u84 Z1425 84),(R (R Z5575 u93 93) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6184,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z787 79),Z5286,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1734 u38 38),(R Z5683 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,(R Z6362 u28 28),Z2613,Z2613⟩,⟨Z3716,Z7513,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5388 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1885,Z5817,Z1885,Z1885⟩,⟨Z2878,Z6522,Z2878,Z2878⟩,⟨Z4221,Z7795,Z4221,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4407 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5418 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5847 u117 117),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2946 57),Z6576,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4953,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5511 u93 93) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,Z6066,Z2241,Z2241⟩,⟨Z3326,Z6849,Z3326,Z3326⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5052 u117 117) u124 124),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u63 Z1560 63),(R (R Z5613 u106 106) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u46 Z2458 46),Z6232,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3563,Z7137,Z3563,Z3563⟩⟩,⟨⟨Z859,Z5321,Z859,Z859⟩,⟨Z1794,(R Z5756 u106 106),Z1794,Z1794⟩,⟨(R u52 Z2668 52),Z6414,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3801,(R Z7643 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4565 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,Z5437,Z1121,Z1121⟩,⟨(R u102 Z2067 102),Z5960,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2962 121),Z6634,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4974 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R Z5529 u93 93),Z1340,Z1340⟩,⟨(R u12 Z2258 12),Z6110,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z5223 u93 93),Z683,Z683⟩,⟨Z1640,(R Z5634 u117 117),Z1640,Z1640⟩,⟨(R Z2501 u110 110),Z6298,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3610,(R Z7248 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z902 84),Z5343,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1826 52),(R (R Z5775 u106 106) u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6454 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3858,Z7729,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4683,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5467 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2143 46),Z5994,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3059 121),Z6688,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4996,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1377,(R Z5560 u93 93),Z1377,Z1377⟩,⟨(R u46 Z2304 46),Z6150,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,Z6937,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5268 u106 106),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5666 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6332,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,(R Z7449 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z947 84),(R Z5373 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1851,Z5797,Z1851,Z1851⟩,⟨Z2837,Z6498,Z2837,Z2837⟩,⟨Z4057,Z7771,Z4057,Z4057⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4932,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5488,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨(R u63 Z3231 63),Z6760,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z551 12),Z5029,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,(R (R Z5581 u93 93) u117 117),Z1461,Z1461⟩,⟨Z2401,Z6192,Z2401,Z2401⟩,⟨Z3506,Z7073,Z3506,Z3506⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5295,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u102 Z1739 102),Z5688,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2632,Z6370,Z2632,Z2632⟩,⟨Z3752,Z7538,Z3752,Z3752⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5395 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1895 u38 38),(R Z5821 u124 124),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u52 Z2897 52),(R Z6534 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z4295,Z7823,Z4295,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4453 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5423 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5854,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6588,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4959,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1317,(R Z5515 u93 93),Z1317,Z1317⟩,⟨Z2245,Z6074,Z2245,Z2245⟩,⟨Z3335,Z6856,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z638 79),Z5203,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1585 79),Z5618,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u46 Z2465 46),Z6248,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3570,(R Z7192 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z5325 u124 124),Z882,Z882⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5761 u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u52 Z2674 52),Z6422,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3809,Z7655,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4579 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,(R Z5441 u124 124),Z1126,Z1126⟩,⟨(R (R Z2081 u72 72) u103 103),Z5970,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6650,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,Z4979,Z436,Z436⟩,⟨Z1360,(R (R Z5544 u93 93) u106 106),Z1360,Z1360⟩,⟨(R u12 Z2262 12),Z6118,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩,⟨⟨Z692,(R (R Z5233 u93 93) u124 124),Z692,Z692⟩,⟨Z1653,(R Z5639 u117 117),Z1653,Z1653⟩,⟨(R Z2506 u110 110),Z6306,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3616,Z7261,Z3616,Z3616⟩⟩,⟨⟨(R u84 Z906 84),(R Z5348 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R Z5780 u106 106),Z1831,Z1831⟩,⟨(R u126 Z2813 126),Z6464,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3863,(R Z7740 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4699,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1196,(R (R Z5471 u106 106) u124 124),Z1196,Z1196⟩,⟨(R u46 Z2154 46),Z6002,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6700,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R Z5000 u124 124),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1388,(R Z5566 u93 93),Z1388,Z1388⟩,⟨Z2332,Z6166,Z2332,Z2332⟩,⟨Z3449,Z6988,Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5272 u106 106),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1698 65),(R (R Z5670 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6346,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3668,Z7456,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z997 84),(R Z5377 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1859,Z5802,Z1859,Z1859⟩,⟨(R u63 Z2843 63),Z6506,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4097,Z7778,Z4097,Z4097⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4938 u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1244 57),(R Z5492 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2222,Z6040,Z2222,Z2222⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6789,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5034 u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5589,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),Z6202,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3522,Z7084,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),Z5300,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1751 102),(R Z5694 u117 117),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2655,Z6378,Z2655,Z2655⟩,⟨Z3763,(R Z7588 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z1023,Z5400,Z1023,Z1023⟩,⟨(R u102 Z1951 102),Z5829,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2914,(R Z6544 u28 28),Z2914,Z2914⟩,⟨Z4319,Z7829,Z4319,Z4319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39845 ok39845)
