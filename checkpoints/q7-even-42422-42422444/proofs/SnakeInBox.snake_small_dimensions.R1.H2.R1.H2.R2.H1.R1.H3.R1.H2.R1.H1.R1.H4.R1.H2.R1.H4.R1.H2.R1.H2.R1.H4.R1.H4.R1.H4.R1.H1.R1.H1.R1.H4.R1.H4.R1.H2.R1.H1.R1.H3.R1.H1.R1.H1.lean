import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 9150666008041444212760) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 1035930177333149754) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792259289136) (lf 1103490771363348516) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 106507) (lf 126452897726516) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 8412697176895033917484) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1035944470984310868) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1103490773108179006) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 136347495612427) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 1117009263874179124) (lf 2039993) (lf 2039993)) (node (lf 15101305045) (lf 1035953265735155812) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467))) (node (node (lf 10404224882845061103626) (lf 83571339853848) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11953940561512599404548) (lf 8855419040162426601526) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 134702523645972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8781587010278994346006) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597573) (lf 954846689523597323) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 7527091331768779194412) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 1117004865827684428) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1103490771497566246) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 100064618528822) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421747) (lf 1035922479409578028) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1117015860944044118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105585) (lf 134703462809670) (lf 2105585) (lf 2105585))) (node (node (lf 1237015) (lf 125351439925259) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 119855223881780) (lf 483373) (lf 483373)) (node (lf 193520556769312) (lf 131949851967594) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260715) (lf 882782497342226444) (lf 3260715) (lf 3260715))) (node (node (lf 14765211788) (lf 918817892639277080) (lf 14765211788) (lf 14765211788)) (node (lf 125907840311429) (lf 1035927978309894198) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 1130496975025029142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440993) (lf 1071957877390688292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 918828891043889196) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 837764095804915756) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1035940072937799756) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1130512369530224682) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 102261695397899) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 100062672109620) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 8412724223781565628506) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 134704670769240) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 8456585227) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248542905) (lf 131948912394292) (lf 17248542905) (lf 17248542905)) (node (lf 6913024035) (lf 134702523547656) (lf 6913024035) (lf 6913024035)) (node (lf 3359031) (lf 936830091722489876) (lf 3359031) (lf 3359031))) (node (node (lf 53328528793625) (lf 981868287690981400) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564335815) (lf 8043735281518988918842) (lf 14564335815) (lf 14564335815)) (node (lf 16175177933) (lf 1130494776270176282) (lf 16175177933) (lf 16175177933)) (node (lf 3391851) (lf 972878685991010346) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 94566456066059) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 8265096202707324796972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132505178579089) (lf 9150566961834990714964) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781943) (lf 134703730999344) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 981901273039798283) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 112155958018100) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 9150666044325327929434) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 675614714117668872) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 774702705905336344) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 918834386655871030) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 1103473177566429196) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293511) (lf 1071938082557460500) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 1008889886529028120) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 8855419042361449857082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 134703730999328) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424627) (lf 114361558171728) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548869) (lf 774702707851493400) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 837764092583641132) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 9150666026733141884986) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541484) (lf 1103500666968145956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155085) (lf 7113965579) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 1103490773510832196) (lf 2007277) (lf 2007277))) (node (node (lf 46732801122323) (lf 119853881704459) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228341803) (lf 125351037157428) (lf 4228341803) (lf 4228341803)) (node (lf 1810645) (lf 1080989262411546724) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 14698143899) (lf 9150404799263056248856) (lf 14698143899) (lf 14698143899)) (node (lf 14295802051) (lf 8486511180285328752694) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 1103496267847827476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 84669375053850) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 1008889885857349643) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 8412535047308448284716) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1130517866820010022) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 1035927978913873974) (lf 647185) (lf 647185)) (node (lf 3691405347) (lf 1080958476085968940) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834291348) (lf 1080989262411497558) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 1103496271471706186) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 125353386295396) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 1080987063388209204) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 1130480481410842632) (lf 15101272273) (lf 15101272273)) (node (lf 3522861) (lf 76972793659404) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 918817893981454360) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 9150666024534118629430) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621357445551800420) (lf 1103489670912180246) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391845) (lf 882806693175001126) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 94563771711499) (lf 11074084997) (lf 11074084997)) (node (lf 102266259734699) (lf 7822338316140471222316) (lf 102266259734699) (lf 102266259734699)) (node (lf 12396644407632502292496) (lf 9150666036628746534988) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 1103500667370799146) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 954875276826345483) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 918836583665713204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272277) (lf 9150593986731289870426) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 5460866824533992112136) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 131949851967495) (lf 48929945346069) (lf 48929945346069)) (node (lf 2097342) (lf 131949851967540) (lf 2097342) (lf 2097342)) (node (lf 15369789635) (lf 1103492968507588616) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 828752501322055700) (lf 3309887) (lf 3309887))) (node (node (lf 1297089471455674384) (lf 83569997955096) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14027366537) (lf 8855392020763685584954) (lf 14027366537) (lf 14027366537)) (node (lf 15906480301) (lf 1103486372645683226) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 108863999754288) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 112159246352436) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 8855392013067104190508) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353681) (lf 1008922871877861460) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161192) (lf 134704670638128) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 114358941221000) (lf 116555346771979) (lf 114358941221000) (lf 114358941221000)) (node (lf 7010591510958326464662) (lf 1035940071326974004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1026943867457142880) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 7969669054559328321544) (lf 3277077) (lf 3277077))) (node (node (lf 119307280507017) (lf 819738698689445912) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161633475) (lf 8265096208204882935862) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 134699570036748) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342667) (lf 101165136347158) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 8486529178191163850776) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532354) (lf 1008908578226700346) (lf 113263389532354) (lf 113263389532354)) (node (lf 131957436235950) (lf 16442523680) (lf 131957436235950) (lf 131957436235950)) (node (lf 3408249) (lf 130854232637544) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 83566373568523) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 1008900880973856812) (lf 12282290339) (lf 12282290339)) (node (lf 130305886822541) (lf 8412670172889455689804) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663525072) (lf 1103512761596231716) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 9887797121270329483274) (lf 136348502523956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040583343) (lf 1008900881645305900) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1026940568519524438) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 210015244697710) (lf 134703328591940) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10268876947) (lf 1026943867054456843) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276715) (lf 136347495612468) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159933730974) (lf 1080989263351119972) (lf 123159933730974) (lf 123159933730974)) (node (lf 3211559) (lf 7231790286609372577804) (lf 3211559) (lf 3211559))) (node (node (lf 102815008776339) (lf 8264979098121896673304) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295867589) (lf 8486529194683838267446) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 1103512760522489876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 12348882976) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 83571944275992) (lf 1089541) (lf 1089541)) (node (lf 12349374600) (lf 819749698637578284) (lf 12349374600) (lf 12349374600)) (node (lf 1712335) (lf 1008918475173527628) (lf 1712335) (lf 1712335)) (node (lf 2023603) (lf 137999850209318) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1116992771199516683) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 1080958477025542188) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713690646) (lf 1117019159478976598) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3285391) (lf 138002266128458) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279848181766) (lf 1080990361923141643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325111) (lf 125351439925300) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430691536) (lf 134699301470216) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260721) (lf 675621310113693716) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 954846689658306584) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 8043699252721969889338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 1103496267982045206) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 972878685722574886) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 1035944469373567060) (lf 14027448525) (lf 14027448525)) (node (lf 8523800679) (lf 1103512761998884906) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 112157300195339) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 1008908577555300404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368537) (lf 8855464095949909688410) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 666607514862911496) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 6862963498122637312024) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 8264979114614571089974) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 1103500665089097736) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 765693303735009300) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 8265123213309972791320) (lf 2617548835) (lf 2617548835)) (node (lf 114362498449544) (lf 1026922976333447226) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826572574827) (lf 134701180551200) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342703) (lf 130854232637488) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188959098322862084) (lf 9060401204) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 1008900880974135340) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 138004682096688) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812127763) (lf 116556688949255) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 112158642372660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569931) (lf 1035951066711900256) (lf 14698569931) (lf 14698569931)) (node (lf 3277079) (lf 101164196823048) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 83568655499288) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412128323) (lf 9150539923744552026166) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820014244) (lf 1103496267310956556) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490125) (lf 828753600967917590) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 1026904286380720152) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 8486529196882861523002) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 1103473179177041956) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506553) (lf 1071967769371410506) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753102634795032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1080958476085526572) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 954875279644983372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 137999849750566) (lf 811091) (lf 811091))) (node (node (lf 11610988677) (lf 8456142859) (lf 11610988677) (lf 11610988677)) (node (lf 11216124826914795126800) (lf 1026915280154820652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530437) (lf 119855223881814) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018097) (lf 1130514570432561222) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295441557) (lf 1117015860944044043) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998078618) (lf 1035947767908483124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14631420062) (lf 9150666050922397696102) (lf 14631420062) (lf 14631420062)) (node (lf 3326247) (lf 7969660049559096819724) (lf 3326247) (lf 3326247))) (node (node (lf 10403094669) (lf 8855274908481676066840) (lf 10403094669) (lf 10403094669)) (node (lf 14295801989) (lf 1026920779055136822) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 137998775877654) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 765702103586127908) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 1116976279532273688) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 138000118186026) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 981886979388424203) (lf 1302673) (lf 1302673)) (node (lf 3557187621) (lf 981884780365135924) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 8456585302) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 134704133898320) (lf 3482023) (lf 3482023))) (node (node (lf 6715326495144419672198) (lf 131948912394251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 126450951569460) (lf 12819292319) (lf 12819292319)) (node (lf 6778806339) (lf 1103475376321282056) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 7674521155976508391444) (lf 3391797) (lf 3391797))) (node (node (lf 1302683) (lf 954846691000483864) (lf 1302683) (lf 1302683)) (node (lf 1035941177349128326) (lf 8855355991966666555450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 137998776467478) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3228009) (lf 909818391173873702) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7231862348606289805445) (lf 94565113888779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 116556688965716) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 134703328297008) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 112158642372615) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 1080966172666970164) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 8855473103149164445786) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 675614713043927048) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421454868) (lf 8043555118842196099096) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 6644359235) (lf 9150422830154240180278) (lf 6644359235) (lf 6644359235)) (node (lf 57731139018789) (lf 1103463281961631756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 101165002719252) (lf 3162439) (lf 3162439))) (node (node (lf 6644097059) (lf 9150566928849641881624) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 102263037804602) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 16844718112) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457393) (lf 107764488405060) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122437) (lf 123154362794036) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 1080958476085805100) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 1026937271729553492) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 16443179112) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 126450683002891) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1026937269984591924) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1117015860944126048) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 828753600028393480) (lf 3522841) (lf 3522841))) (node (node (lf 972878684850667656) (lf 1035911484024455192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 46734412128261) (lf 1080963973643943990) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273252903) (lf 134700106776596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 936849887629803542) (lf 3260753) (lf 3260753))) (node (node (lf 11611185315) (lf 1035911485635477528) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 1026922978078392378) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 137999715532836) (lf 62129856716849) (lf 62129856716849)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 1080947481909264408) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 1080966172667363386) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107217) (lf 1103492970386636836) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 221195) (lf 126450682724363) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 8486484153190006341676) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1080980466318524500) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 1103496270666399806) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 116556688949300) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 8855473108646722584676) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 666609712812425228) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 6863008534118911098904) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953940565910645915652) (lf 9150566945342316298294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798918) (lf 138001058529300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 1071939182069088278) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 83568655269895) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 7822239236948668891180) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 112158642454604) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1130512369261789222) (lf 2056437) (lf 2056437))) (node (node (lf 139275) (lf 981884780365135883) (lf 139275) (lf 139275)) (node (lf 3959857203) (lf 8855473077860397006892) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 123153758814294) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105569) (lf 138001997692998) (lf 2105569) (lf 2105569))) (node (node (lf 30238247673875) (lf 1080989263955099748) (lf 30238247673875) (lf 30238247673875)) (node (lf 434221) (lf 1026943867054456884) (lf 434221) (lf 434221)) (node (lf 1585320401054597152) (lf 136347898544234) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 738667311682322444) (lf 3375405) (lf 3375405))) (node (node (lf 120956615032972) (lf 8265060162915189489688) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377182341) (lf 1080963973644107830) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 134700241125398) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 828755801064947750) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 8855274919476792344620) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 1080976068272013388) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1130514568553513002) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 1080966172666970123) (lf 1695879) (lf 1695879)) (node (lf 34638307680279) (lf 1080963973643681844) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332377) (lf 8486511200076538052698) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 138003205652568) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 1117024657037197319) (lf 1253401) (lf 1253401)) (node (lf 1556664) (lf 136347495776308) (lf 1556664) (lf 1556664)) (node (lf 7181459523) (lf 1103486371437723656) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 972858889278324756) (lf 3424567) (lf 3424567))) (node (node (lf 53328528744465) (lf 1008889885857857560) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027382921) (lf 8265096210403906191418) (lf 14027382921) (lf 14027382921)) (node (lf 16175177901) (lf 1103475377529241626) (lf 16175177901) (lf 16175177901)) (node (lf 3441003) (lf 101166479114282) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 100064618266676) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 981901275455766612) (lf 16175079633) (lf 16175079633)) (node (lf 136356019617974) (lf 138002265882672) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 9731940489) (lf 1008922871206674443) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 981896874993221684) (lf 105015642742935) (lf 105015642742935)) (node (lf 190221619183690) (lf 1080983765792981082) (lf 190221619183690) (lf 190221619183690)) (node (lf 3178773) (lf 828744803935240200) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 8855211858086892765208) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624729795) (lf 8855355989767643299894) (lf 13624729795) (lf 13624729795)) (node (lf 130307497681061) (lf 1130494775330652172) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 6125012669280108625942) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 8855446045267516456984) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 9150566947541339553850) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058063) (lf 138002265882656) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506547) (lf 1071971072872398928) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155655) (lf 774702701744422923) (lf 155655) (lf 155655)) (node (lf 10846928735012479320070) (lf 918828887084269612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 1080966173606936634) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507124990160) (lf 1130522264732368932) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9887652990688889487364) (lf 131948911951879) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 981879285223211052) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 1080980467258097748) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007261) (lf 1130514570298343492) (lf 2007261) (lf 2007261))) (node (node (lf 46732801155093) (lf 1080983764853276683) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341787) (lf 126450683002932) (lf 4228341787) (lf 4228341787)) (node (lf 1810637) (lf 1117018059967381604) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 666609713886167052) (lf 3195173) (lf 3195173))) (node (node (lf 12550627475) (lf 7527109335172172431384) (lf 12550627475) (lf 12550627475)) (node (lf 15369543875) (lf 1008906379203444790) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 1103500665894404116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 101166210138144) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 1026904284635267083) (lf 1597587) (lf 1597587)) (node (lf 12349391012) (lf 819749697295401004) (lf 12349391012) (lf 12349391012)) (node (lf 7449731143) (lf 981896877409255500) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1103500667102363686) (lf 2056439) (lf 2056439))) (node (node (lf 253963) (lf 1035927976698888203) (lf 253963) (lf 253963)) (node (lf 3691405331) (lf 1116987273641803820) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1117018059967332438) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 1130517869235929162) (lf 3227907) (lf 3227907))) (node (node (lf 47832446984211) (lf 125352782102539) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823216672815) (lf 1117015860944044084) (lf 69823216672815) (lf 69823216672815)) (node (lf 17248821465) (lf 1103463281693196296) (lf 17248821465) (lf 17248821465)) (node (lf 3178801) (lf 972878683977744396) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 8855355973274968883224) (lf 2214846487) (lf 2214846487)) (node (lf 12027664488512300269574) (lf 1080963974583681078) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 1103490770423824406) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424613) (lf 891813892429758502) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 981879282806915083) (lf 13221568645) (lf 13221568645)) (node (lf 102266125508770) (lf 918828887755554860) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716465226540220432) (lf 1117004866230616140) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147495) (lf 1130522265135022122) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837191354318982) (lf 112155958018059) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11437512784544503578662) (lf 954865381221548084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1008926171754922074) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 7231754255613330292744) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 136347898544139) (lf 18143619768329) (lf 18143619768329)) (node (lf 2097336) (lf 136347898544180) (lf 2097336) (lf 2097336)) (node (lf 15369789603) (lf 1130514566271811592) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 738671709728833556) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 1080947480969527320) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564237449) (lf 9150539925943575281722) (lf 14564237449) (lf 14564237449)) (node (lf 1080994217999302828) (lf 1130512368456482842) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3244399) (lf 114361557975088) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 112155286732811) (lf 1122313) (lf 1122313)) (node (lf 129753983303844) (lf 9150539918246993887276) (lf 129753983303844) (lf 129753983303844)) (node (lf 8855446076609906966672) (lf 8855446078252865290324) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 206716307161176) (lf 16442523696) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 1080980466318344203) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 112157300195380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 8855464099248444571744) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 675614717875765256) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007063) (lf 837753097467363352) (lf 119309428007063) (lf 119309428007063)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 137998104920076) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375437) (lf 936831191234117654) (lf 3375437) (lf 3375437))) (node (node (lf 8338730055520019054755) (lf 1026904285038542872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860593524939) (lf 8855446063959214129210) (lf 119860593524939) (lf 119860593524939)) (node (lf 1080995317645164718) (lf 16845176864) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3424633) (lf 8781587032269226901566) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 819738704125280280) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1026915279751774252) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 954875278302806092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 1130534359360454692) (lf 974947) (lf 974947))) (node (node (lf 11611021453) (lf 136347495333899) (lf 11611021453) (lf 11611021453)) (node (lf 1369121227842879504) (lf 8855446056262632734764) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522515988) (lf 119853881704534) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640382) (lf 138001863475268) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108257235091) (lf 1035951066443415563) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 8456421428) (lf 105015911276699) (lf 105015911276699)) (node (lf 15034171550) (lf 1117018060370149476) (lf 15034171550) (lf 15034171550)) (node (lf 3227943) (lf 7305577262904345001996) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 8412553050711841521688) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369609413) (lf 1026920777712959542) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 1130534358286712852) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 108858631045152) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 83569997447179) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 8486529206778466173004) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1103512761730449446) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 100064014286859) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 1116987274044571692) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 126452293746774) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 1103512764146368586) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325103) (lf 1080989262411497524) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 137997836353544) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 675621311187435540) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 8265096191712208519192) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 8265060181606887161914) (lf 13893165251) (lf 13893165251)) (node (lf 58830516477995) (lf 1103500666028621846) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 101166210678822) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 1035922479140667403) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 8486421102795223040044) (lf 3288703019) (lf 3288703019)) (node (lf 123709085573325) (lf 116555346788436) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800663) (lf 1130534359763107882) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1080976068271767559) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 1026922976333217844) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026649) (lf 9150612001129799385178) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260685) (lf 828743704423596040) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233365) (lf 7527046284777389129752) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570601027) (lf 8412553067204515938358) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 134699302060040) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 828755799856988180) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 8412697165899917639704) (lf 2885984291) (lf 2885984291)) (node (lf 118760544960648) (lf 102261695627322) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856929871) (lf 137999849668640) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375473) (lf 111057654333488) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188963496369373188) (lf 5771788299) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288719403) (lf 1026915279752052780) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 1026937270387376212) (lf 5704933395) (lf 5704933395)) (node (lf 9445854497302812229816) (lf 134703463465030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659219) (lf 116556688949259) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 116554004594740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569883) (lf 8855473106447699329120) (lf 14698569883) (lf 14698569883)) (node (lf 3293463) (lf 936823494652723208) (lf 3293463) (lf 3293463))) (node (node (lf 972861642219094152) (lf 981868287690702872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55530505150531) (lf 954863185017077814) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1103500665357533196) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 7969741119849947774998) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275589) (lf 1035911484293300248) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 1026922976736215098) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 1103475378200330276) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 8781623070961850581072) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 837753097467133963) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 1116987273641361452) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1008918473160179788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 134702523793446) (lf 811059) (lf 811059))) (node (node (lf 13758472325) (lf 918834388602028086) (lf 13758472325) (lf 13758472325)) (node (lf 1369155862660497424) (lf 8855464070661142249516) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311307530389) (lf 1026943867054456918) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018081) (lf 1103496271203270726) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 123153758814219) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 119853881704500) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 1080990362862747750) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 666609717644263436) (lf 3162411) (lf 3162411))) (node (node (lf 14832328845) (lf 9150422813661565763608) (lf 14832328845) (lf 14832328845)) (node (lf 15369543813) (lf 1035927976967716918) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 1103472078725873686) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 90166933192740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 83571944439832) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8264979109117012951084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 1026932873683042380) (lf 1695943) (lf 1695943)) (node (lf 1859763) (lf 138001058709546) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 1008908577555300363) (lf 1433745) (lf 1433745)) (node (lf 3557187605) (lf 1008906378532012084) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 1117024657037197398) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 138002668781648) (lf 3514795) (lf 3514795))) (node (node (lf 711652314142883974) (lf 136347495776263) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911309487) (lf 1080990361923141684) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806307) (lf 1130496974085505032) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 7969669061156398088212) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 8855392002071987912728) (lf 12819095703) (lf 12819095703)) (node (lf 14027382981) (lf 9150503897146556252218) (lf 14027382981) (lf 14027382981)) (node (lf 1630361895557480490) (lf 1103512760656707606) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309929) (lf 8781559997477323096102) (lf 3309929) (lf 3309929)))) (node (node (node (lf 73735) (lf 1080958476085461003) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 918828890439909420) (lf 3288703013) (lf 3288703013)) (node (lf 16174948557) (lf 8265123246295321624660) (lf 16174948557) (lf 16174948557)) (node (lf 7986667575) (lf 138001863180336) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 112158642372619) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1116994970222805044) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 9150621008329054142554) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 6051207670890045292552) (lf 3244303) (lf 3244303))) (node (node (lf 10330573011789929414664) (lf 8264916047727113371672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13356277955) (lf 837769594705231926) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 1130484879725854732) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211591) (lf 882786897804951572) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 981868290106933272) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8265123232001670463546) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 16443179040) (lf 69826572574767) (lf 69826572574767)) (node (lf 3482023) (lf 108864000032838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10268844169) (lf 123151745187851) (lf 10268844169) (lf 10268844169)) (node (lf 3154468903) (lf 1116987273641639980) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 1035944469642133588) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 16845832296) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 7114244107) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 1035944469373550644) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 123153758896224) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 972878683709308936) (lf 3195163) (lf 3195163))) (node (node (lf 972878684850651272) (lf 83569997676568) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 55530505150469) (lf 1116992771199778870) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808365639) (lf 1103472078591655956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293521) (lf 972878684648833046) (lf 3293521) (lf 3293521))) (node (node (lf 15369281699) (lf 1080947480969691160) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104460) (lf 1035930175990972474) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 134702523777060) (lf 62129454063665) (lf 62129454063665)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1116976278928293912) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 1116994970223198266) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 1130514568150859812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 352267) (lf 7113965575) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 981879283881033772) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1117009263874359380) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 1103500668712976446) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 119852807929908) (lf 16711622809) (lf 16711622809)) (node (lf 1843421) (lf 9150621013826612281444) (lf 1843421) (lf 1843421)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 8412535036313332006936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940565911115702276) (lf 981884782781349942) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 108203214782563847118798886) (lf 1103489670777962516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 747682203089240090) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 83568655269899) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 8043600165833586163756) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 981896876067078220) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 139271) (lf 1008906378532012043) (lf 139271) (lf 139271)) (node (lf 3557187619) (lf 9150620983040286703660) (lf 3557187619) (lf 3557187619)) (node (lf 9002984002601856041108) (lf 1035953265466703958) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 1103512763877933126) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 1080989262411497483) (lf 30238650343447) (lf 30238650343447)) (node (lf 173726729928748) (lf 1035951066443415604) (lf 173726729928748) (lf 173726729928748)) (node (lf 15101305049) (lf 1117024657439916144) (lf 15101305049) (lf 15101305049)) (node (lf 3391789) (lf 828753600296828940) (lf 3391789) (lf 3391789))) (node (node (lf 14765162636) (lf 8412634115505134338072) (lf 14765162636) (lf 14765162636)) (node (lf 8412670172895966150788) (lf 1116992771199942710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 137998776008726) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 101166210220070) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 954857688062918700) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654370) (lf 9150422824656682041388) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750395921) (lf 1117004865827848268) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007253) (lf 1103496269324222506) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 1116994970222805003) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 1116992771199516724) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 1008926170412744794) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 1103512765085892696) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 1117024658043895920) (lf 18143619768341) (lf 18143619768341)) (node (lf 17181425848) (lf 8456585268) (lf 17181425848) (lf 17181425848)) (node (lf 7181459491) (lf 1103489669972656136) (lf 7181459491) (lf 7181459491)) (node (lf 3522871) (lf 6272631656766815633428) (lf 3522871) (lf 3522871))) (node (node (lf 1297054836638023696) (lf 1026904284635775000) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14564253833) (lf 8412670162993851039802) (lf 14564253833) (lf 14564253833)) (node (lf 15906676941) (lf 1130496975293464602) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 1071957877793341482) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 102263641554996) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 8486457131592242069548) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 8412724220483030745172) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 134704133701680) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 1026937269984591883) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 1008918473160097844) (lf 135802505322663) (lf 135802505322663)) (node (lf 190221619183642) (lf 1117012562812010586) (lf 190221619183642) (lf 190221619183642)) (node (lf 3195157) (lf 7305586267904576503816) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 9150359763266782461976) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 1103475376589717516) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 747680004065984534) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 9150593950447406153752) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 981886981804605498) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192058031) (lf 134704133701664) (lf 132507192058031) (lf 132507192058031)) (node (lf 3252619) (lf 118759604682840) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 83566373568519) (lf 286727) (lf 286727)) (node (lf 10847144907794593103878) (lf 954857684640104492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1116994970625966138) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153054011731837136) (lf 134701181108260) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887797105876965343236) (lf 131948911951883) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1117009264277127252) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 1103500669115629636) (lf 1941725) (lf 1941725))) (node (node (lf 10182836929063844724740) (lf 1117012562409111563) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576050203) (lf 7114244148) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101288655) (lf 125352782151780) (lf 15101288655) (lf 15101288655)) (node (lf 3309861) (lf 828743704692031500) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 7822257240352062128152) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 8855446061760190873654) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 134700107366420) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 91266444738592) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 1035911486239457304) (lf 1597603) (lf 1597603)) (node (lf 11141415048) (lf 8855256905078282829868) (lf 11141415048) (lf 11141415048)) (node (lf 14027448523) (lf 1008918473831350348) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130522264866586662) (lf 2023651) (lf 2023651))) (node (node (lf 647179) (lf 1080963975187660854) (lf 647179) (lf 647179)) (node (lf 12550856883) (lf 94566456573996) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419557713788998) (lf 125352782102614) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3252619) (lf 1103500669518282826) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 126450951569419) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672799) (lf 123153758814260) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890961617) (lf 1103464381204840456) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 101164465848332) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 9150503878454858579992) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106338197510) (lf 1116992771602710582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098150) (lf 1130512368188047382) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457381) (lf 909828290939273254) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 1008900883591462956) (lf 10000375941) (lf 10000375941)) (node (lf 102266259726498) (lf 8043699245025388494892) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396716473473078771728) (lf 1008922871206690900) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147479) (lf 134701583761450) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1026932871938015243) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 102260353220660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493337) (lf 8486529214475047567450) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 5534689829625983565832) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233367) (lf 774702702281457688) (lf 48930482233367) (lf 48930482233367)) (node (lf 1597507) (lf 7527109351664846848054) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1103496267042521096) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 1297089471455625232) (lf 1116976278525362200) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564335753) (lf 954865384040333370) (lf 14564335753) (lf 14564335753)) (node (lf 1957999) (lf 1103492969715548186) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 118759604551728) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 116557292929076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129753983303820) (lf 954857687458938924) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 206716307046488) (lf 16845176880) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1080976068271767604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853195) (lf 9150612004428334268512) (lf 14832853195) (lf 14832853195)) (node (lf 3211543) (lf 8781325793804024987656) (lf 3211543) (lf 3211543))) (node (node (lf 119307280490633) (lf 918817891967991832) (lf 119307280490633) (lf 119307280490633)) (node (lf 8338874188302428700867) (lf 8486457137089800208438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1103490769752735756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 972859988789952534) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 8855464059666025971736) (lf 1351717) (lf 1351717)) (node (lf 119860593516738) (lf 9150593969139103825978) (lf 119860593516738) (lf 119860593516738)) (node (lf 131957436039342) (lf 134706147213344) (lf 131957436039342) (lf 131957436039342)) (node (lf 3449251) (lf 909835983359918150) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 819738698689216523) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 1035922479140732972) (lf 12282355879) (lf 12282355879)) (node (lf 8117504253868195217548) (lf 8855392030659290234956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 1130496976098770982) (lf 974931) (lf 974931))) (node (node (lf 13758505101) (lf 8456142855) (lf 13758505101) (lf 13758505101)) (node (lf 1369155862660497452) (lf 9150593961442522431532) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1531270608053633044) (lf 1080983764853276758) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 210015244697662) (lf 1103512763743715396) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14295408787) (lf 123152416636939) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 1008926169741606964) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159933730974) (lf 1080990361923174502) (lf 123159933730974) (lf 123159933730974)) (node (lf 3260711) (lf 7453151215494289850380) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 8486340027006813945880) (lf 120409073868947) (lf 120409073868947)) (node (lf 13758931077) (lf 8855464076158700388406) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846534) (lf 1130488178931875862) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440987) (lf 130849266532384) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 1080947482513244184) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 7822257251347178405932) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1026932872340865100) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 954865384644313146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 837769590141796404) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 131948912394326) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 1130534361910591562) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 1117019159478976523) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325087) (lf 1117018059967332404) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 1103472077786349576) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 828744804740546580) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 8412670144302153367576) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 8412634134196832010298) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098570) (lf 1130522263792844822) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424615) (lf 1071957877524906022) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 94565113888775) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 918828889097732140) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 1080980466318360660) (lf 15101206735) (lf 15101206735)) (node (lf 8523800631) (lf 16443179056) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1080976068271767563) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 1035930175722176564) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 1026940570264436826) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 7674512142180183867400) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 7822194189957278826520) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644342851) (lf 837769593363054646) (lf 6644342851) (lf 6644342851)) (node (lf 57731139264549) (lf 1103512759717183496) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260741) (lf 101165002260500) (lf 3260741) (lf 3260741))) (node (node (lf 2886000675) (lf 981868288764755992) (lf 2886000675) (lf 2886000675)) (node (lf 118761216065672) (lf 1080966172667199546) (lf 118761216065672) (lf 118761216065672)) (node (lf 62129856929839) (lf 138000118136864) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408241) (lf 972891874627551280) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188963496839159814) (lf 119855827861556) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3288719399) (lf 1035922479141011500) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 134704134553680) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 119852807929867) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 981901273039798324) (lf 1515703) (lf 1515703)) (node (lf 14698504347) (lf 9150621011627589025888) (lf 14698504347) (lf 14698504347)) (node (lf 3326231) (lf 972852292208558088) (lf 3326231) (lf 3326231))) (node (node (lf 972878684850667668) (lf 1008889885857579032) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 55531042021443) (lf 1008906378532274230) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 134699570495500) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 972859988790083606) (lf 3211601) (lf 3211601))) (node (node (lf 10773132750418740527108) (lf 8855473066865280729112) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 8855464078357723643962) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 1130496975964553252) (lf 62129856913489) (lf 62129856913489)) (node (lf 3187075) (lf 1071975465952804952) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 918817891967762443) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 94566456131628) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 112157300277324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 138001058676774) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 954863185621057590) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155862660481040) (lf 9150611975841031946284) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 117112149942421) (lf 123152416637014) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105593) (lf 1130517868967493702) (lf 2105593) (lf 2105593))) (node (node (lf 14295408773) (lf 1035953267681312868) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 1080983764853276724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287299617) (lf 1117019159881777254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 14832279693) (lf 837753102030815256) (lf 14832279693) (lf 14832279693)) (node (lf 125908377247941) (lf 8855473083357955145782) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 1103473178237517846) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 972878685588357156) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 94561490010123) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 8412553061706957799468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 8855473095452583051340) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 1026922976333217803) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 1026920777309929524) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 131949851967574) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 1103512764549021776) (lf 3547567) (lf 3547567))) (node (node (lf 819738705199775878) (lf 136348502524010) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911309471) (lf 1117019159478976564) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 134699301601288) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 81367081943060) (lf 3506485) (lf 3506485))) (node (node (lf 1302679) (lf 9150539907251877609496) (lf 1302679) (lf 1302679)) (node (lf 14564253893) (lf 918836587021303866) (lf 14564253893) (lf 14564253893)) (node (lf 13355938164155175485482) (lf 1130534358420930582) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342697) (lf 8781587019075087368230) (lf 3342697) (lf 3342697)))) (node (node (node (lf 188423) (lf 1116987274648551468) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 954857684774584364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 8412697198885266473044) (lf 14027432081) (lf 14027432081)) (node (lf 16712130791) (lf 134703462531120) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 116557292945492) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 102263037575220) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867454554264) (lf 1117012562409242714) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 6124994647185017716744) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421454856) (lf 8412490000317058220056) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 1103466580496564236) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 8412724187497681911832) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8412697184591615311930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 134703328296992) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 1071965575314260038) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1187977) (lf 125353386082356) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 94566456410156) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 8855473099850629562452) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 134706147819630) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 131948912230411) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 116555346772020) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 9150666047623862812768) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 101164197412872) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 1080947480969248792) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 100064014549046) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365607) (lf 1103473178103300116) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 101165136936982) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 1116976278525526040) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 8855473085556978401338) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138960) (lf 1103486373316771876) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 126452897726475) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 102263037968442) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731837136) (lf 1103496268921569316) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 614411) (lf 9060565044) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 8855419034664868462636) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 116556689129556) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105565) (lf 134702925938750) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 1035947767908483083) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 123151745466420) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1035953267077333092) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 12550660251) (lf 8855256894083166552088) (lf 12550660251) (lf 12550660251)) (node (lf 13758931139) (lf 8412724203990356328502) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526599) (lf 1103490770289606676) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 828753601236353050) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 981868287690473483) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 8264961094718503436332) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 8855419052257054507084) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1103496269055787046) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 1026920779659116598) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 1035922480751755308) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 125351439925334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 1130534361642156102) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 1117018060974129252) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 123152416636980) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1103458883646619656) (lf 15101305041) (lf 15101305041)) (node (lf 3506477) (lf 765688909446594572) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 8486421091800106762264) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 100064014712886) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 134702523662358) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375461) (lf 855785095410728998) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 954857684640038923) (lf 10000343173) (lf 10000343173)) (node (lf 95669055742114) (lf 837764097147093036) (lf 95669055742114) (lf 95669055742114)) (node (lf 62128917192721) (lf 112158642618444) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 1130517867088445482) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 102263037575179) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 100064014286900) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 8855446081551400173658) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 134706147213416) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 1117024657037197323) (lf 13745439023113) (lf 13745439023113)) (node (lf 17181425848) (lf 1117024657037197364) (lf 17181425848) (lf 17181425848)) (node (lf 15504023779) (lf 1103490769484300296) (lf 15504023779) (lf 15504023779)) (node (lf 3309885) (lf 738671705970737172) (lf 3309885) (lf 3309885))) (node (node (lf 10625756950164884619280) (lf 1035911484024733720) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335813) (lf 954865382698156090) (lf 14564335813) (lf 14564335813)) (node (lf 15906676909) (lf 137999044444186) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 107764488110128) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 102258474123275) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 954857686116761644) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 8486511196778003169364) (lf 16174948497) (lf 16174948497)) (node (lf 1693419988264484952) (lf 138002668585008) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14026940553) (lf 1035944469373550603) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 1026932871938015284) (lf 135802505322647) (lf 135802505322647)) (node (lf 190221619118106) (lf 8486529217773582450784) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227925) (lf 7674521149379438624776) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462601) (lf 774702707247513624) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235342531) (lf 918834387998048310) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1130496974353940492) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 82466593570838) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 1008889887871205400) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 8412724206189379584058) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131957436235982) (lf 134704670638112) (lf 131957436235982) (lf 131957436235982)) (node (lf 3375481) (lf 1071975470918910040) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 83571943833624) (lf 286731) (lf 286731)) (node (lf 10847144912193109417990) (lf 981879282806980652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323533) (lf 8265096220299510841420) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753663541456) (lf 137999715991588) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 81000834017446539126980612) (lf 136347495333895) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1008926169741606998) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058959936815324) (lf 1130522266879852612) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10182981044251920580612) (lf 119855223881739) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 131948912230452) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034171598) (lf 9150666049822886068324) (lf 15034171598) (lf 15034171598)) (node (lf 3162407) (lf 7010429357724455305228) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 837753099346460696) (lf 14698373275) (lf 14698373275)) (node (lf 125908377182403) (lf 1008906380545622070) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 137998642249748) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 118759604551712) (lf 3490135) (lf 3490135)))) (node (node (node (lf 873787397950718084) (lf 1035911484024225803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12349390984) (lf 9150404810258172526636) (lf 12349390984) (lf 12349390984)) (node (lf 14027448519) (lf 8855446073854818779212) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 134701315325990) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 1116992772206690358) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788950) (lf 1080990361923141718) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260675) (lf 134703731245130) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 1080990363466727526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 1035953265466703924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345441489) (lf 1103466580228128776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244337) (lf 1071957875780075532) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 918817895323631640) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 7822338323837052616762) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076801099) (lf 1130514567211335702) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 936849888703545382) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078755344) (lf 1026937269984608340) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121147447) (lf 138000118644778) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1035940071326973963) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 981886979388424244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 1026940568922259546) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 666607513789169672) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 6715389545532692463640) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 7822257256844736544822) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1130517864806744072) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 747678908983590932) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 83571340132376) (lf 1335331) (lf 1335331)) (node (lf 118761216065732) (lf 1008908577555529786) (lf 118761216065732) (lf 118761216065732)) (node (lf 62129856929895) (lf 1130534358689366042) (lf 62129856929895) (lf 62129856929895)) (node (lf 3309935) (lf 12348882992) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 116553870114827) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129753983254668) (lf 981879282807259180) (lf 129753983254668) (lf 129753983254668)) (node (lf 5839167571) (lf 1008922873220038740) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315284696) (lf 134706147213360) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812111379) (lf 1117009263874179083) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1117004865827602484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853147) (lf 1026943868799320160) (lf 14832853147) (lf 14832853147)) (node (lf 3227927) (lf 74770012176392) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007061) (lf 954846689523826712) (lf 119309428007061) (lf 119309428007061)) (node (lf 1613893) (lf 8855392018564662329398) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1103492968776024076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 82470351667222) (lf 3457357) (lf 3457357))) (node (node (lf 55528894275619) (lf 9150611964845915668504) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1008908579568877626) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 138004682096672) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3473785) (lf 8781560015069509140550) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 837753097467133959) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 94565113954348) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 9150539935839179931724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 134701314867238) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 9060728884) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 1008900882987483180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 1117012562409111638) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 210015244632126) (lf 1103492972668338246) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10268876933) (lf 1080987063388209163) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 1026940568519524404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15034073246) (lf 1117019159479009382) (lf 15034073246) (lf 15034073246)) (node (lf 3309863) (lf 7674512144379207122956) (lf 3309863) (lf 3309863))) (node (node (lf 981886983952621714) (lf 837753100688637976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15369674949) (lf 9150611981338590085174) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 134700240994326) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 1080947480969019403) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 837764094462738476) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 8855464088253328293964) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 134701583302698) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 954865381221548043) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 918834384642424884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882133) (lf 136347495776342) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 1103500669920936016) (lf 3449251) (lf 3449251))) (node (node (lf 100615985504407) (lf 126452293746699) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 125352782102580) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 7231799298206673846292) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 8486457120597125791768) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 918836585679126586) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098538) (lf 134700241584150) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3178857) (lf 7453376409769309945894) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 94567060553772) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 8855355984270085161004) (lf 3020251173) (lf 3020251173)) (node (lf 16174948559) (lf 1117009263874195540) (lf 16174948559) (lf 16174948559)) (node (lf 7986798679) (lf 16845832240) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 1117004865827602443) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 102261695397940) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 1035947768177016922) (lf 15101272217) (lf 15101272217)) (node (lf 3162383) (lf 7969660047360073564168) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 774702704563159064) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033746499) (lf 8855274924974350483510) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 1130534357481406472) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342661) (lf 972878684514615316) (lf 3342661) (lf 3342661))) (node (node (lf 3422871587) (lf 8855419023669752184856) (lf 3422871587) (lf 3422871587)) (node (lf 118761216049288) (lf 1116994970223034426) (lf 118761216049288) (lf 118761216049288)) (node (lf 69826572574823) (lf 16442064928) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441009) (lf 1071975465952673840) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10268778629) (lf 119852807651339) (lf 10268778629) (lf 10268778629)) (node (lf 4228259887) (lf 94565114232876) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 9150611997831264501844) (lf 5839151171) (lf 5839151171)) (node (lf 1153058410180837560) (lf 134704671424600) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013707411) (lf 123151745466379) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 1008922871206674484) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 1080987063388291168) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 74773770272776) (lf 3490073) (lf 3490073))) (node (node (lf 7969822186296669536392) (lf 1026904284635496472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 55531042086981) (lf 1026920777310191670) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 1103512759985618956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 82470351798294) (lf 3244369) (lf 3244369))) (node (node (lf 10773348923200854310916) (lf 9150620972045170425880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 9150611983537613340730) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 134701180649508) (lf 62129856913457) (lf 62129856913457)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 954846692946640920) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 6863008545114027376684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1080976068271849548) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 1103489671985922086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13758734477) (lf 954863182198259723) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 1026915281496997932) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1080987063388209238) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952545) (lf 1103500669249847366) (lf 17248952545) (lf 17248952545))) (node (node (lf 954846693886673028) (lf 1035953265466703883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483381) (lf 1117012562409111604) (lf 483381) (lf 483381)) (node (lf 193520556769360) (lf 1117024657037197418) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244331) (lf 8781343810401557757964) (lf 3244331) (lf 3244331))) (node (node (lf 14765211796) (lf 7822338305145354944536) (lf 14765211796) (lf 14765211796)) (node (lf 117111747289221) (lf 9150620988537844842550) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 101166076461092) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 819749699241558060) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 8486340038001930223660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 9150621000632472748108) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 1103490771766001706) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1035930175722176523) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 1035927976698888244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882073) (lf 136347898544214) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 1130534362313244752) (lf 3383707) (lf 3383707))) (node (node (lf 819742003801809030) (lf 136347495776267) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 860289795624386718) (lf 126452293746740) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913024067) (lf 137997836484616) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 101165002129428) (lf 3522869) (lf 3522869))) (node (node (lf 1564831) (lf 954846692342661144) (lf 1564831) (lf 1564831)) (node (lf 13356277897) (lf 954865381355978810) (lf 13356277897) (lf 13356277897)) (node (lf 16175177957) (lf 137999044313114) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 93465468076074) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 1116987273641295883) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 8043735273822407524396) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353741) (lf 8855419056655101018196) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130743) (lf 138001997414448) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 116554004594699) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841255) (lf 954875276826345524) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 119855224012890) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 6272568599774962565128) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421438472) (lf 8486276976612030644248) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 8412634131997808754742) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1103472078054785036) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7674755343157132083220) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 981886980462428218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 134703462531104) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 972891881070067792) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1253513) (lf 125351036878859) (lf 1253513) (lf 1253513)) (node (lf 7449468971) (lf 8265123224305089069100) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 138004682702958) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 136348502523990) (lf 14161207443) (lf 14161207443)) (node (lf 1515673) (lf 1080980466318344244) (lf 1515673) (lf 1515673)) (node (lf 1810651) (lf 1117015861346893920) (lf 1810651) (lf 1810651)) (node (lf 3277083) (lf 5534689831825006821388) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1116976278525083672) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918561476612) (lf 8412697182392592056374) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 65428391780391) (lf 134700106907668) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375445) (lf 7969885235038023893014) (lf 3375445) (lf 3375445))) (node (node (lf 11611185285) (lf 83571340296216) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920055308) (lf 9150620990736868098106) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138928) (lf 1103489671851704356) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p34297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec319862b0c46089c30485971cda37e42b5826b0aee028410687130d5a1f2c72d8e670bea2a8c2f08e63846a2ff272dc40d0806396c73185590b6234026e3c0971cbe38d470c828300be19ec85880c5034e06dc6e38083016a1b6c35687131cda15dc10681cf03aa093471c50b1a162032487050e38cf60a241248263067e0bd41154da5851209326b5c0971cbe38d470c828300be3a9c6b590b9010238e487190e721ca02d46ec81a90356371c85d8da4a1cf0754141805f0db61ab4389820d0aee39b2871d0e31ad5439604081a7016a438e0688dd89cbf19e4214842b1cc640fc72f50e18cf2146275dc5f90bee3aea86fcaa31552177455850dd80da00140964eb59d6a02d286dc08b05261b3c86cc7f70e59427e84f80b48ddf1f9437750c98dde42a63f286daa13f1b7481b812c9d6b1b7c14c87338d661cca6d6c0090759003613c8679052642b4395800d00ba01843538da11b5a1c6c81f823b0b6236ba738c083010a37126a7c0e101b2353a71ac28d0cfa19ec0df833f05ae0d2a709c7f50dd537be03686ff816a42a436046f18f9a1bfa358c67d0695025e33f867b0d621bc404b828d04d6078c12640978de2384c71a81d100be1ac4127867f0cf6025c05380af034e39c41358289067e0b0486c4dcfa0720a4a04bce710de238d4358824f0cfe19ec1358289049a00a48508dcf0106025c73f80dd1bdd025e33d8289049a009404b841f037e032a73fc27500be42b2378c1bf0de1394e12782929b2743243874d578e560a4a378cdef0de239fc6ab46f1a1620a3471a80c11ce2364c75a86b11ce2098c72981d504e60b04378909e9cff089c73f50d9852640e410550d78fea1c3a858c67d0cf60cfc75fc2f506951bee3fb86fa9d6b1ac4753c67f0cf609b413782891d4d025e358867f0cf602ec04b826d04de3a9e0ee824c812f1ac473887d9017a093c33e8679012e039407183eb1d7e37bc1a58d571d6a42c416b805b010e38d413a8ea6a1ab1fd43ac50d3830602d4868c6fb219f1fdc36c46b18d6239fa6dec703038d1ac635880630182355c6f78dbd1ce11ac673890b91ca61ac41288e13219e37bc1138d571b7b06fc33d833f05b20b5c6de8e3502964342850c1b72141433e35890b91ca603141468e351ce2094470990cf1bde364c1138d569b2743440a181510296364c6de80f30271434606e90b100be071438386ad0d8a01d2867d0b91ca61ac473882511c260a3471a81d504e20b0416c8dbd044e355c6f786f180be082c38786a70d82036485886f10296001403646f180be052c096820b0de21f3438a50cd825a01b4865c6eb21931fd436050c78fee1b92862c7fd0fb942d620183ea8d6306fc85a90c5019209c43588e70a18b06fc33d833f05ea39fa861c6b30e2d43063ff87c18ff21f0285fc0df038942f638b80b50d661b7a85dc67b0cf242ba85cc67b216f0a2412450b59bde42c60d3867b0cf206a40d590b0a1670754105509fa13e36f2858cdbd1b9e42be07d81968d631ac46f750ad852602d4855c72b21531fd436b4ea78cf20384149872b0d4e1b5c05a842108463a9a358c67901ba0a4c39886b10e12145428d81c8a14f19ec84b4ea79d4e40fc75a47d98cf602e405d833e8d731ae43ec50a58c921a4c802d0050ccd428e2208412a14319ec33c8196a0131924804509f85b239fa84ec649213712cc33550998192145284bc1bf067d1d1632283910a0e128235ec6bd0e89079e0f281e70c7d425632084cf0cdd424e24990918f0e19ac35dc6bb0fe1423e83d86bf8d7e1fea846c6490d29422e3f487398ff21ce2844c46701951afe35f87e70cd5421e2e88ff2a10b197c320869d05f219ca841c6410d3219ba840c6490cd541fe819802ea0fb1e0c249507b8caa1a523a0c7fd0e8141e628f87810ff21e7a83bc119033d41d623a84e4a0e701fc1ea507182520b323f0c7e10c3d1e0e3f68782a0df040c080863e8def1aec37b506d8efe1e463fe8790a0d71e443fe87e6a0d3190433746b78d6e1d0c16650678c3e1e543f687e0a0cb1dfc3c4c7fd0f11418e33d831906360acc1235061805200ac2a8505d8a16417282fc1e90516091a82ec0950341416e32d84bd20b304a425750578c66189480d505585120912829c287048d41461bf80190e9e1fd4352504f8d2217f43fd87fd0fa54136333904b8a3e41263f587ed0f41411e32185690d1a1282822c46f0921077e0ef81dd0639410e18c831d03ba41061448246a0430d8c810503f886a0d8c1f64c33986640f681e85a10b4e30fa81ecc490b4630f2619cc39186e169461946778d3619da000c007000209d4106903b852e40e638787f50e550c7633d831ca06f1f343785035818600ba819c1df03c218fa818c43707d940be21f80caa05b1a7433b502b8cba19d2814c5030839409e26a8676a04b190433b4c078cf6301a811c7f50ee5408621a83e6a03f19f434085308a270d7480f450f8a26031c287501f880210b41f3501d8c9e131c335501b8a161a3a80cc28b0491405e0f18244a02b0f6c2dc50138cd21574808c7e90f531fe43d4500f8a061a3a806c3db09d1402e22a84650195402633490078d2640163f390038ffa1fea800c64d097e19aa7ffcfff18d612dc64f4fff8976130462a4ffd8c9e19aa7fdc47f090200ba7fcc1e3050e087a7fbc47509c5) (ReplayFast.packedGroup 6 0x19e4144824d005a2e6a353c2f5067d0a560e8805f04f20a547588c3d041a17dc38786a70e560a5c06e8de29a1b19e481f8eb10bee15dc6818559077e3a2a66fc14b1bc530f612782512172390a356c0d901a6353c3598d288c6f15fc052867b0cf21ab431b8daf19be368231bc6ad0afe02943e58e35012e19ec33c86330c5630f481f859f0c6e385466fc289049a00b43588b9b87da0bd4063833e8c6f18dc3158b9b05de38ec8534b9b8cf240fc02e827905fe0bd485380c905120fb47208dd500560d34215858101ba06ac8508b9b13e604a41d8875d1ce238b261ec67b1c860a2435882f5212d1ab6042857f014a1f2c71a80970cfe19f433c86330c5618242cb86ad1a1a337c6cc81ab1d62037461e903f08563a8a356c6791c4a38c481f85f71c4615d468a457f8f9638d404b857f0d5a16c46ca80dd1b31365604b86ad0b6236542bf8429010e1f2c71a8c3d035636626abc23b0e361a9c6ab4d998cfe19f4319862b0c12165c66f8dea987b094c73f46ad9b2a1ac42bf805f012e10a404387cb04f230f485c8d991baa06ac05a86db0d5a1c4c6dc8d3b044e393c6fa857703a208326dcc05f035602d436d86ad0e261b5c35386c1029601b40038e4f0aee08326ccd0b901ba375261ecd950d6215fc02f80970852021c3e582790cfe093c61e826b044e393c69d85f701b23ad40d58dd4987b3a9c1278d950afe025c21480870f9638d433f867d0cf619e4319862b0512093401490a11b3239fc06e86090b2e37ac2fb857719b234541ed809f187936660d581af1b7d36562bf80970852021c05287cb1c6a19ec6dc8da105120924126824f0052366485080dd1b2a06a473f4db98b6234326b1c71d21b20a5a686c67f0cfa18cc31586090b2e36e466fc5f70aee34522bfce351ba6025c71a87cb014a367c02e8429010e09e406e81ab016a1b5c353872b1c6213862fb829a814b38d470580a4852b38942c08e98814b029471a82950afe138471246cf8fee1b3a270ce35012e19e481f84e0980f03840698e290d66358a2bfc0a51c96025c2bec5810aee3a8a14ac1bb2176029471a8097052a37042c08df91b950a5604b81bb014a38d414a8df909c3388c2ba8e30852b025c73181bb217639c405287cb04a60a52187d0030f4d0a562bb857d0afe07542d882790cfe19e411d871b0d4e1cac14a85d7155a337c603826b0402138418781ed1a1a39b62ae8e678c3e43143d34e638376029404b8e351c2a16046fc8e40814b06ec6fc80a49c1706ec33d82890492093419f81f91c15397e3fb871c9c9706ec6fc4e39a1521c4a6e3c05f1b8d37e621d90e09bb319ec7318d149b8b174486f4d3f80a20282699c67b180217445fd4cd7808a011c0d140a5837642ec34080a503411d66550817f954e174455140a59c6a18ac319859f037642ec3e58097014a3764738875902fe353c6fc417f82fe1ace2168d3e82ff09e4359817f01ba036469946b3885210ac74c417f9c7219ec33c86b31c46372c74c8dc70b621c4c5fd8cd70d5a05fc70c46b39b8a371c38b866f0d66352c3b08d6a9b8b19ec33c8dc11c4a16c41ab8bfb19ae0eb40bf86b58ec602d435a86e08cdf1c3c38b86a70d661b043b0866e8eb338d46ec8e390c5618cc2cf81bb2176025c3e582791c2a390469d842b01b237140728e4b019234fc7218357075a1d643b086a70d661b0438b8071000e0832725c1bb00ca391e21880ca9c5b1ab470cc6db0169371633f867d0c1a37126ecc1bb0cf60a24124833f04c60b641144dc59a9e09e433d86791ce237147208e471a7610ac2fc8cd917fa05fc6d6c0b50dae1b6c35386ad0d821d74337cdad00e1029671a8e390c5618cc2cf81bb2176025c3e582790cfe19f433d867901c601fc0528e2d0cde18346ec89311a2a33645fe8d1b0bbe392c1e58e19051237147208e3d02fe0d3c05a83ad0db6395e3f2875c9c770a2471d4e19837642ec33d833f05820a6c39586a70dae1c3c05a820f1c31392e33d8e4b045638ec14482630491392e0dd867b0cf20b6419f901f2131376671c82790bf23a742158dd88cdf01fc0dd87cb1c6a025c33f867d0cf60f241e686090cde17dc727828904920cfc1318e0b85b208aa337c62b0cfa188c33786810c6a128433f86330ad219ec4fa8d0318fa34642628e4b1d863a3c14482490ab2098c7054e2d9c7218ac319859f04f21a0433f867d0c6a188c6fc83c9079a1824250866f1cbe17dc4fa8e5718fa346439584c50d4e38b43878dc69cbf38e47518e931c6210ac1a78dc7075a396e38b879b0ec137e671c862b0c66167c33f867d0c1a37e272bc67b1a2a2ff411a82969c73017c0308e229bf3021413c867b0cf237e421285f91a2a33645fe8235052e1cac35386d70e1e02d46e38e1982fe37026fcc6791c523a746e3842b1c7102960718e350c5618cc2cf81bb012e1f2c13c8679014a02a406e80e11bf238647148e9d1b8e38e638b86b30ec20eb41ab8eab086e146270cc67f0cfa10c43048d3f1bd6378c2fb85b11a2937e60dd80651bb210c406582891ba937660dd80650cf6391c7148e9d05120cfc06582c1086e083c755871706ae1acc3b083ac9b8f07541064d6b86ae0eb269fc67921691f2e6e387cb1a7e035c6ec47cb9c6a025c6b581bf21c6371c0668e57008a386471c81d51cbe0a0c02f867f0cfa)) (q (ReplayFast.packedGroup 6 0x38d614a8dea9aaf052c0364361810a09440e98d5686bf0d841af863e9c630364139803704a2074c11d8dbd0e3d38a634c90249c1f1e8c28f4dd584ea373e069803d04ba1ff2178c31f02190ba6174863105e1370672d83ac9b7b0a54038407580b601d26b3c05f1b9d15f602d857c9aaf09cc6ab47fd8102436a3fcc05f1c1d1fde02f8dbc8feb0384731466f80c219ba3f6c27705350f8604383e08fcb021c6e047e38102359a3f0c67b20851f760d58eaa8fb706ac6ea47d1884638c23e7c0811c691f36320902680e3016c038407380b601ca037c05b00dd060604181808417017c105408f8102023a11dc0850475060e0418182830b020c0c243af80c20eba1d6c0610759022e040808a87bf021c1ef43ab80c20eaa1d8c0610761083e02f820e825f0174097413180ba04c2096c05d02590f7604383dc811b02040464091810202423e2c44307f108fe042823e847b021411e47b98fda1f823dac7ed0f691e363f6878c8e871fb43a147ab8fda1eaa3b6c7f90ed91c963fc87248d571f9435547a58fca1ee2373c7e50dcd1d963fa8e288d4b1fd4352474d8fea1d9239fc74d0e7d1ca63a687288df31d3437c47a38f4a1e8a3ccc7a50f311e3e3d2878e8f0f1e943c347718f4a1dc23dfc7db0f891dbe3ed876e8f5b1f6c3d646af8ffa1aba3dec7fd0f7d1ece3fe87b28e971d2c3e8479b8e961ef23bec74b0ef91d5e3a58756864b1e6c19247bb8f361f3a3a8c79b0f751c363cd870c8e131f3438446a98fee1aa23a3c7f70ea11c2e3fb870a8c3f1f8c30f46af8fba187a192c7470649006635780188d571aac00c46a98d520062352c6a5003101b606b805b00d9425e18681b104fa0cba3b3c05f0ecd3a4e0d48e92a12b197484a46778c8219da815c641205540b6320902c8ad7190c2b5421f80ce087a18cc67b0631128e32284a289ef19e427b413980ca04e209fc065027d05060328140827b019409e413b80ca04ea2b4c6430ad115c632185708adb190c2b6456f8c8615ba254c6450951129632284a48943191425044a78c8a129a338c6410ce119d632086748ce71904339431b8cf60c6a18bc67b062d36860b18da09ff3019c7fc50938e0e0712811c157038d01b66ca806c9d27020c749457d8a3a15f280fc5c904d51d2613b80dd05251c7686c871c80eb036403a43b980d20ee238bc79b0e911c0638087169d871a1c1a247698e961da275dc45b0825373e85982351b9d3ac604080d304ba00f40454eab81da05140964ea780560e92751c02d07493a7614585f09c4717ec22640b5816a17e47114e998ab2340a106c05f04191b7636e80b49d2703bc0c04e8f89ae14c2745c42f019539fe21e80ca9ce30434374c7cd0dd1398e2fc844a9c9f118c3084e4ba1aa1b02721c2fb05d5390681f859e9c7b17e414d4dc186ae0f826decdc101691d9e13d90b28ebb1fdc3b346d780b602d436b87f50d8201c40038e0e8dd71bac3fa8dbc8db702d436b86db0fea1f94360875d00de00241d542e385c60cfa2bec0750afa072a71dc4310a311bce16386f29c7311740654e358066023a6b5c42100b635aa718c05b07591dce05a86d70fea1dcc2254e2d85160932370c6e10169385602d8e1487c316c41f04dad80b636b26a5c14b1a9538a636b80b48d8b1b143f28e258e5e0a6a711d0ab0535385605a86d70fea1b040384e0fa17a0832705d03905351f7e3fc87df0c3d376602d8dd89c0b0a543974df9829637d606b8deb80b601d26f1c4590a61376601b806c9bab052c06b82750de5374e02d8dee9b97016c01c806e8de7016c379879b0e2e082c009800721991bce02d86c90de643726e0ce39041d36fe00c80b5219e1aa26dcc065037a04ea3a9c7e50ea536be0ee826c9b4303cc31147638e961d8a380c79b0e011b6636c80b49b3f0c3405a90d10301366605a844d20461b5a6cac57d0389359e02d80cf011601bc6a7c2950da108e604282389a97016c06b81ab038a04b437787069a771df43a586d49a67078c143824c9a5311c426290928d771aec3c34d15a0921482686c6490cd1337e3ff87938ff21e4a3f5c7ed0fd51b7e36f80b4987b1e3c3d288048f031fe43c04c0785ea0bb231bc637173719f41a447fb8ca61a523e5c1b7067d1d662d190128e37103405046e58ffa1fec84646b18dca1fdc36146378c6e1ac2389c43f0bd91c3e21980ca8d6710fc28a46ad81ea428231bc00d052206fc33d86a68c4701940dd82d90271177e3fa871a8aff1f94389457d8e0e0a563f286c48267052c0e240a580ba02d48648132801b0a5471a857f1c4a025c3e580a50d621c3c70a80850cf240fc711842b0c5618cc2cf8c071b3e18dc33f867d0cf6374c0d5800d0c1238c411a85f70aea2ff214ac6b10c6e15fc05280970f9638d433f867d0c6618ac17f8295044e18242cb857d1b5e352c75885f70aee337c4fa457d844e19ec33c903f0afa177c3ac8ea70d663aec5fe831f1675177e33c903f0afa1c3c35682790bbe17dc69982351c9d177e68d89311bb2177c69d8da11b72375214ac6370afe1f2c71a80970cfe19f4319862b0c12165c14a8e051c1e1c3c2fb857704d637d46ec8758852b18cc311867f0ad608b468682950e1e09ac5cd85f70b9e393c12887589737437c128825d1c82359c727858101c6011468180a10ab2101471e470f8cf6) (ReplayFast.packedGroup 6 0x23e441784750ff6416c19388ab05f20d1a26cc4b3010e020c27387930f3e14843ca878d08e2463447c84b304ca24d449b8653095e05148ae44cb84ca24d4496890709661364265882f11ce46340858882a2bb136c417492d84ca24d4320867909fe24b48d5514f88fa1d12496d15d126224dc342914f123e461c3df892d1006174449b8265126a0c041a28671064e191c349514fa2ba24c427f8937010e02148a785c9125a233c2dc87c70ee2099449a80870102454c1fe891306de0ddc47384d5235b11f4250515d89fe19e48ae51ab8d3a1a3a8aec265126a190434c915d0d1d46a62ad91738f561f0a8b5c5bf0c21426e07280a09b9341a4316856a917f1e5c3b783fc894b13ec23e84a284cb24b46e4891f010e02048a887c70ee222fc467916b1b92247c45f88cf22a21f1c3cc877123521fa413289370c9245cc84d8087010212941b783fc917f46a43f489371a1a372448f91a90ffe24dc32485a71262170422d88bf0c1546a66e4891f0f8246168a8892ca3071e043d4855b0c3212428b5c8e706ee0ff28b3c46f22cb1e042484dc9926e021c0428dc90fd21f048c1891322ca1a7c8af516584ca37243f487932306244c8b59185119e45943e091870c861a3a8b2c083010e19e48b38907073a45928cac47d094d46166e487e90f8246148c3c937010e02142df915ea30b37243f487932306244c8b5876d0c860994043808107fa0dbc89d91678106021c31a8679094e459a8c1cdc90fd21f048c3836f230615a42999184a30f021c6e487e90f2609948ca88e709821f043c08085230e12428d3c18f03454656041808722e6139c48384fb072e129a8c5c6a10c11460e49b8087010a17142df88cf126224b48a9909da33e16e26e4cdc9122624dc32491950cd537261328dc9213a469447391832316131441751a5872e12a28c5c2652315427684e8936a3431a7c347518b85fe01fc0bd51898d3e118c2984dc98d1a1a1c8b587970f321efc4028937010e02146e4915fa34224c26e4c64908c6181c45fc5cd0d21214e3df85ba900f0e742b7426590a6201c48382651226041c04180870a0a220c18f88bf0cf61a8c34786450c86239c48f913908e246343ca84b30f0614c424a845906ee233a429c807120e457449889370106021c042892d0b721f1c3cc84e6900f201c8d2915e900f099448984f90cf244ec8c588bf100e020c04088830646214c8c4818f1b92357419a83330a1a024c06551a5926e19240438085125a17442dc91a38f7e200c34851a1925a16e62e885b8a3130c9c27c8679031e0c64314913a84cb09948c488e6a33f1ef43b5519d8f3e147a132c265126e192408c882f2337131c8ccd04b0cd5465e824866a84cb09948cac4bb11f1464e1cb904684cb46244738107126e19244038083010e464c33387e90fce1ce43c987c1200645cc2738695120e0c9c27d8115023a220c18f88bf031e068427b831b06320a7c31d82b3057e00bc19181ed06ba214c496826522a215bc48f5193888224dc324866b0fd21f9c3e090030d2217342fa8931227e46463508606a2e7020c043846d08fa45ca8c7c07f07ad46360418087227241f6238907d0f29462e18f8882a313130449b8649231219aa8c2c087010a46128c4c107010e02143f487810f82124c8c3c619230b16ec4965183a10224da8c0c6a1069545fe3f4866aa2fb1a84347517b823a129a8bcc54b0a9200ba8bbc4410a3d45d604380850b7145ce2748906a2e30464251516f87f617d42dc516d8106021c273516b8106021c27c850122cd45a617f834aa2cf241c8b2d13911cd458e0b7819ea2c31dbc3cb515f926245762e1914ea2b7133c841515983ba091a8abc5c522ab24b48a8891ea2a7021c040914aa2a3021c042913ca29f214c1918882a29b1fac3e1514b88860fea8a4d075228f450c3ca514589fe1a3a8a1c7eb0cd545062188469019544fe04380850b7e247c496913d8a6e16ea89dc6a30d1d44e623884e88f970a2418a87caa26f017c3b08e5721863864007820ca26b13f427b51338d9e1d6a898c357225f0eb4896ce4b00e144ae01c912981b201c2893c6df0e2e0cba892c5050349448e01c83ad2243392c037511f8b92106a88ec0bd017617b288dc1ad00d9446617d8140a22f06cc163812c9ac709440e98d62a22b00ac07b80f90772444e2c3858d0c7d0d9e284868e86cb0d9c1b2863e9b3f021413e8d9ea223140c209510f9b260832886c7b922171e54271510988e2138a883c43b0771441601983f7220701bc880cd4f011943fe365877d089943f6067803300dd43ee13f8e18a1f30cd406550f7837e40ba87ac51d089143ce1a783aaa1e303cc0a050ef841a005c1d650ed887e4372875c2e705c218fa874c2750aee17dc2f0502f852240ba873c03900d943961fb808ca1c714740e350e1a06e006286fc2670d1d1b163628070a07709d42bb85f72076083286ec2910bdd436e342834aa1b300a410350d1891e043a867c5fb05354336399829aa1931ba400c50c586b60ee285ec24f014142ee2b983b8a1730c1c0c050b386821a3a858c0711b261d9a855c03700e142a686186c91bd5429e2bc90a1869e0eb282bc42f0771410e0dd80f3027139fe1488e7ea04f116c3084d6384e6358c11d4eab8afe1dda731c3930b8a415c2b44e5b852a01ba38dc0e50e35))) (q (q (ReplayFast.packedGroup 6 0x21444487270e4622243e087d50bfe174444c472391121a140438081010a4b4c43f85c70b8a20f4435872304c207b48b78265243216943e388930ee20c048a987cd10f545be2e2886b010e020404285470ada0dbc1fe876b0f7a1c9e2dc88988e47021c04080850e461c9c3de877122dd4b4e2d085a704ca224c968c65d244920be23e882ea243184c2dd46db8db6000c0089120a59f453433552cd8c76166a941c14b25054b2e06c866ea593054401a911aa1e304fc878817aa58f09443a452c5887242f614585ea8cdf44bc33742998eee17e413c844b07de42f414c52c3887e06fc28a52c18b4e16945f84d018b4e169468052bf86ee473a95ec50109454aee32b864d0ca634723f1c0330fc549160819244a05f018c071902ea573147422652b78c7e0d7c95ac54f005d4ace59a92b1863e2fda802c649200a1a421eec35107e20f72957c31d067d414e0f19052a55b10dc27a85148bd303ec31141db83b6087a2f3c5e7019217a26ccc5fb1b314aae25c84bd097e31b291bc64b0a6a48dc33452518b024942954c69b0d1d4a9e2388490a2cb11c48b2452f8d7e1a42296c52f0a5a1a3a72dce5b0e0d4a9604281d50d514a8e068808ca543043c37386fca53f0fd4046529d8ad24a6e31c84a6a5330b1c3ed52978d8201ba94ac25d011d4a4e16087f6a5231934335528fa39234326e3c1d50ff109ee13d8dc6a51b1b94686528b8e660a4a944c1ab03954a1e011801b0c8a047a92bc18f24ad4a162a3856aa5070a04379459d8d4248d22ccc59d0c5a16627c2c1ab1f094a0691b866ca4ff1924348527d8b92027c20e527b83a2497293cc2f11d2549de27d868ea4eb17041f4512f802e001c8974dbf8b7e15a2092c5350ab5048e09281231b7d44ce899808ca423197c17c9210a4e7171c34752718216125a891c34f224549be7028296a4db0c9c179526b828a3b8a79fcf3f0296054479a4f3f9e7e051c7b44ed59dce051476a5269818602fc28b52678d2a497e70788049e7313fc0c7819e916b497c82d48658296054479c4819916a21940858818a4cb171c2b8526380d2019c930c5470b35497e3c4879ca0cb11bc92f906520b5497e085892ca4bb09d43fc466f8cde083292dc6390c7a07aa92cc24d24af0ab418c5255836a05a409d525383a24946141820ca49f047c28484a09b7b36f43bb42e3851a0b8a926c0bd017617c2925c40524930d741f3524784f2034c70c524589e6065a921c36b0c7d490627a9020a47f01541d2849f07a9182e30586850c1d48f607f8140a47710e41b583e8a4731efc3cb52378fd21ea42ad52358cf61a3a919c5a71a19415e1e9905707ad48c626787448c37186c15f508b8a6e156a39dc5a70e761eb42ae86130c3619a484582be8e771cec3f782bf0c2e19a2917c685069148b691586190c2a468e8d185b4812f43b404b522ba2aa138a914c6490ccd489e30c848d0abd48961809210a4471a34910c1a1033e0134050521f8a8e15a290ec7710f5d486e2e891a98a6e46a42da52198b9e14f42da52178b92027c136521587160e6c0174ea7803a3a9a909cfa31f5a16c47da47d78f561f5a908c69d0ce1443e8878070a41f041c249467389b619ca870d0e10fb948368018692a4170ddc904c61f240f1e1c24852058f0e187a901c3db1fed48062858418a3ff132425051fd8c9e404a8fdc5370ab947e61ed84e2a3ef130c8fac471092541c632d9070a3e711bc25c8492a3e30f6c2dd51ef88fa13da8f6c68d034147ae09082cca263109c89851e98c9e47a235bc6b7100147968f282cca3d30b348f3c66b23cb1af43f951e38f0e1fc47fe51e1806601bc6a787cea3bf1ee440051dd8c26186425651db8f261e7c29051d98ca21a4a122c1dd0489475e796803b1eb11b9637287e6a3ab11c427251d38b4e15848e8d0110cd1473e29b855ea39b45342db51cb8bfe472635c87eea24344841d551c79e32053c77f42d199be1392164c2c90c2e0b428e2c2510471470e01983f301194706029811ea37f164410f46d38de21b4c04650d1808243428dec28901951ac624786b100dd46ee2e380a0a37303b40788f008d631ac4087440f881e02842e1846aa1ff43fc03751b78d521b0a8dac03500dd46ce02b802ea36315348d7c6610c7d1c7613982930e3a08e28c3c42b0aea0eb28c2c1b501f605028afc31520a945762db9157864e08cc18b51558f3220143cb87bf0ba216d489fc6130d21423e19882ad062d40b6194908e9cdb142c04f81a4926f0fc428f493595ba0c8c52349318a6a1572496c46f096a124a483c46f120d247e29a8e6c92271e8c4024907896a1fec24988f98f062002473c69d0695233e180902c9107140489d482f8a02128226cc5d10d25132e1c9856884cb0994417891e84cb1364489850504ca24d434d84cb125a241c3208083010e41a447c862b08ea13ac3cb87bf230e1a3a26cc4cb125a241c1328935126e020c043808509ce1e543cb87830ede1efc26c88e708e2220c417891f119e1a648af48cf84ca24d483488f90c5a12d4455c56906de1242441d13f22ae24c48a988ce905f021c041892d120e139c3cb87bf230913660438083125a241c27387970f7e132c2849155230e0e5c269c4a10c7215a2265c92d120e099449a89370106021c34e84cb1226139c3ca87990f1a201426c88e709a6) (ReplayFast.packedGroup 6 0x4d161bb9026a68733b425a8caaa6830ddc822533f86c610d41f4533d8c7a0c6299dc20104d54ce625b8c9ca66f04540175335a5da4292999c3ed085a1072824c5212092199a998c5d120090e7e283839f22f54cbe3249142a65b0bd4174532b863e2fa28cec79323394ca60158021023d2f9618f8be4a64f0a8415f53258c9234a298fc027263d4c8e0f6826ea55319049544d29821634a297fd2ff168d1ef63de87d290a7214c59a5321830e068298fc0c307d94c761b583eca637116c46553198f0e1eba98bc1e903ba15aa979caf525e62bf298ac64b259e4862989c6490982451c88453118b4a4bd494ad29510014c3e1c9921ea61b175c2d290a4a617187424953099fee41b449653078b4e17fa982c4390bd94c0e1938692a6031fa433452f3a5e62c0a97fcb1f12822d2a429c85322114bf63f4866ca5f70c9c0be8318a0fb41f488452f98f824bde3ea85fca5eb19442eb8690a5e7250457f52f18cba1652977c5d10bba31f2976c5d10bba2cea975c471227241b424852e9a3061fa2973c0e10ee54b963c8879c90a714dc4298796892f424424b52e3a1e205e28d5c64123554b86372866a8b7b14f42ee85bca5bf17442d39004a5bb48a4333864d16254b6e3c387f124514b662e890a4872b0e5420e52d78d7e1fea96ac45d01d14b4e2dc85d1254b1efc4018692a54708142b752958fd6343293ec7b90f8549562eb91d8a48f08042b85173a2e61572922c649202548de3f48666a4630804137522d8516182a8a6d14d0b7148961e08598a3ff12ec4d851bf877e08b28bec327069145be14585eca2db19243278ac6a2a7130425a8b10a22b48a47fe8ac6a20b1304261897ea1cb02fc8be502d8caa40b26cfc1b11b3d15f606d857c8ffb034c3fe50278b4648da811c081248d38f60708e3ca02f035c8114fd3887a44527c4c4250fe900f601e92949c9f017c95249418ba248b2207c0e5081d244606a90e492171a7c72748fd8b82409a47dc0d5220923ce06e87ec87c310a41f047e5884e1f9233bc6770a1d23ae28091fe87bb10841ee48e983724ab2471c03b2545232e285927c85c706ec17148c981f6495243dc5a11261216e14791be8fbb01743ee47cf819e1f3a05fc0bf0cf2030c28c485183724912423c287202d1ca639488470141212e027820690930fac1f4847d06ba129a423c01f0042091c06483e8906716043374729817602f4123802d07d1183e394860f09d5202e21f828b0195183e19188330c1e1a340418087010221ec42d85bf10a245443e187c70fd61dc43cc83fd09ce0dbc1bb884b108e11f425381190942202c26788492002217a43dc60f0d1a020c04380810b8e170c49291510f861f1c3f587710f320ff4273836f06ee242c475847d094e04642508837099e23f48008946906724e42e188588e5313ac39488330ed6400c4a088fb0ca61a54439c327245d219e221851e90671ca4043860f0d1a1a14040915307f6245422085310e52132441988e8909f021c47d8ff71211210e18f88c09067135426b893f106623ec417c7230d7640023e4c8590b8e2482394c60f064620bc2e38729010e02148a885b912551ca63078323105e171c04380810f8e1efc3b8880322a60ff41fd84410e5217443e4891a8e531ca448d869124fe191c91289188e531a3434287c90d2249fc32989010e5214c23e4c68d0d0a1f241bb88f3099214c2417c68d0d0a021c040808510c217442dc87c70f7e1dc4401915307f6213c220853109aa49fc42f47c990c2171c495472989aa24441bb84cf11c5183e30785c70b8a1f22307c60f119a172419188508c1f183c394882f0b8220f6191885a905f1ca43e4c32310851ca62e185c911a9183e191860f0b9223448a887c30fd61e0c39488d70b4e343446d47299196233c26784db11921c8c40e460f8d0a210c42c91510f861f1c3f587830f32183c42f85a71a1a2182393c2ad05d5183e307884710921c8c40584db060b0c148124723821647ca307c083010e48c4236847d09d2212a275c729111a183c393887f09d621ac2e4883d1112454429b87c325a6219a275c72710fe021c04084eb07f61dac3de87c889d71c9c43f84eb0e522234043808110e621ac221887b105e1dbc1fe836f06ee1c8c43748738c1e1ca444685fb0b9220f444491510a6e1f0c433c25b0f561572417c8030c1e1ca4417888c8e4f1ca4446860f010e02042e2888910d61c9c3e387bf0ee2200c1fd882f8bf2226443987cd8ca61a42393c729111a021c042872689d720bc43d88770f9a21bc26486850d1a13ac43580870102219c3cb876f07f611042984867a2da21da275c82f10f621dc3e6886f0992020c04385c50e8a21fc444846d22a21f1c3cc84ea8f9b020c04391390f2e1efc3e68083010e44e43cb87bf0ede1ca4446860f010202141fd85f9202a2222417c8770106021c417879709cd20be394888d0ede1efc8a987cd90d6171443f87c9a2a22222394c0870b7e222443f91510f8e1e6439488771fee21ca394c68d111216fc43f91510f8e1dc404380810b8221ac1fe837710de0dbc3e187eb08fa128425984cf11264a444394723899220ba307c6850106021c04080850e4622342e185c10b7e20f4444886b10fe45443e487c70e521dc4130832107f60ff443384410ab2183c7e98f890872063c1f54723810e)) (q (ReplayFast.packedGroup 6 0x11c426089371682110c28f93f70f3e1e7459c87812006151c4558873211924de26085bf0d4229949cd817d23aa1e543c987830f3e24dc9534879a8222bdc2388b2715ca0f6c596922b164e21e42df8a6502fa062ca1587970f7e4d5c59293bf250a07ec90a4a83821647da532c5bf12b34ccc9b582b3056a485238fd36b0ad205f4299906720191aae19883488577008415d938d28220c8c5358a5915662aac1ed9409221216fc35093ab0f2e2a943b7921f06de0fe422086108577504453293890646297c54282bb144a0a8432784c10cd61f9c80187e915162a0c4ac423983a61aac38f8238950711bc53749598f021f7c248853d06de2a0c90f93bf150e1744981922e857750441918a5f09822a1433d82ad211e2a2c11990530c920aec2368619235e2a0c2ee92cf0b6d0aee32484c10cd60c8c19887e90fce1e04249810b0576256435782f70a7a1c9c3308a8294cb0084532910b23f11d3e352874f0701442e19184c108e24484a2e916507b64c4c518864f2286442a8b2c32309822e9c55691430cd61e843f4946122c9448619184c108e24d44847817d046651545568a5b07b640343ca879722861efc89054638a8e15b2a30c4c1126e4c4a9b9c23326e547e623893990646293c54b864923f21e54a11d143096e29c29e7c5bf25094d562df857094cb5184a08935507b64ed4324894127560c8c5348a65108a16fc9df928507360e2ca11941d285e077c9e78316a8c350441918a48a8bf1dbc3c2545d88e213041918a2114b62954150864f03034c4c8a1866b10021fa434885af0fbd00660c086f1003151562609454a8b711c480654598886515e2e885fca8ab19248a35453809608b2999d4490fc215aa8d7c6430a8e46ba8e6c3db2625451e8a391d48a2b080c2b844cba39a19a2010c5c500420e86a2484ca804317140c780210a2a132a010c50b0b8a008404d83a1266551461918a60a89f31bc26389bea89b1744804544b8542193c16545158316061c0c7854b0a9240d428a54498c76152c9e354478ff641ec5bd54458b024972a21c4370a2d50be98b942ea80f00a42439406a883507418b4175833e46140ba542fa85e508aa1fc323283d2e86324864f0c962e82a1ec18b0fc150ee43c9422a8732c7c25d8b04a86f2c344bd8ac1286b11d482d54338a7a173c2db52e58a3e4b9427354318b36165410b85eca4572c545838ae5164e2cb459483db245550be0608246a85b50b44ba84bf160d50b626384bb12e150ae58a8ae5201a2c9a97fcb43163e2bbc1ed92fea853507418c542792ca12f453d542593b212f464b5423a83a00bca10c18b278d507e544907514f5507615982b5005d506e2e28568a6674ccc20d54198372418aa0bc2030ad95056119831aa8270db4017506ba0d6138a82fc31720be18faa08c5090a1e11f4a07c18f09ee10dc8318516a7f7174422193faa81b0d741f4540b8ba249faa04c3db12820c8c55754078c8619ec159854b0c7d50161ed8940a8070c8c54a519da33a3fdaa00d25f0d21457629e85dd22ba47629ffc4cf119d4dee30a83270b6e1394119937aa7fb12ec9fdd25f24fd4fe6284811909a212a29fbc6490bae169482753f5823206929f9c6610432151c2cb53f186462a1a9f7c331055a0bcc39382f702754fb60be900ca6d715a49b58570a7d711b425053e9a3963432831c0c5037e418a987c5c5261d4f9e32185c520354f0e11993c2a45711d491553e5844616629f1c107033d4f863ca878d20b54f7e1918aa8a7bb0c8c54253db8f1a1e529ecc17d26a12e9e324864f174d4f5e0fd8ffaa7ab173430453d38b8648d29e8c32314dd4f3e0be83270d2a337c27353cd8cc2153c31f53cba0a60c5a9ced39d278d4f260cc84a6a78f0c748208318a78b19142e085070b394f0e193831a9a2b345433553c18a9607ec2b553bf8b7e487a9dec36f239d4eee26884a2a773198495b52fba5f642329dbc5dd26ae43048ec53b5864629b29d9cb0327562bea9d8c6a10c214ebe1918a6aa75b0c8c511504ba09648a28e8d1d121154eae9ab90c1271d4ea68459207a40e1eba9d3c46f192d4e961918a70a7470ddc97553a1864625723ddc7bb0ec14e7e1508b5c9ccf14dc5278a2706ee0a843578e670efe12529cec6310b294e6e324910909821e643c988050f3e1a44306851ea7330c8c5485397950a0c8c58d5395968a0c8c556539386462aaa80dc67b20354e46402938f8bba1944348538d86462a229c5c2a122ff1f7c8bf5389864629fa9c3c37723052a061918a80a69f08649a753858d4223f29c1c32315654e061918a96a6ff0c8c545537d946229f40948966a6f705f418d5379a2122a229bbc4b307a94dd631086250b294dce14f831ca6e31104305536f846644f2913c7510ec1399e1bb8537057a489c95f848b1ccd4db626d88ce8f671ecc3f347598a6a192c3ac536b8c761f829b4c66105dd4d9e2a3934d8cc24d329b2caab26c70c8c5a142fd8d320bf29b0c45b0c0d0bf632f82fca6bf2cb42ee8b2485fb0bf4338535d87fa48742af53478c964d1a9adca6706462bf2306c4410b9a1832921c36924854d6625b84c119354d5e29e85dd0b694d561918a66a6a70c8c5315351855a0cc418c534f8cc21c9a9a6c2190b354d2e90a8568a44f19ac3f487a90f02489c2485349885a0fa29a3c5a30cd1) (q (ReplayFast.packedGroup 6 0x28bc19882f70cc21c9aa07c2a10caa1ee29b1d351063228bc19382a10caa477c83d53038606063c27f8319064e4f8c9814853a90a214c1568629053e18f4181949b06460c0c5a18ac50a6e1954a018b1f08e21ee43ca87c31002138c9bd83db168e525c577488f85fe4602429d485060652749b183032936008429b888f06464d440be908f04662c7c42991d507b61e5c57787bf0b6e17342e8949f168d223e181949b06460c0c0108ac5163e503c0be888ea81f14dc18c831d064e08cc4299499281e0f6c5a385cd15de527e35085c126c15276a4d8323031e0c6419384ff033e041c4838b10a9370c8c5a554998ba2419c860d0c10b6d525e350947ca92b0c8c584549394c60c8c57c549186060084a47ca9d06462cd2a46c0e10e39522e238938a8fab169c3ea51fd86462c7a8b9c53723f91f568b987d50f521f048fd8257280d522654a83231655521e1918af6a717193c9c5539b864629ea864d0c90a6e4e4a864c323283e521c517488f96222c7c449888f16862b148a9846f20ea14dc32d947927364efc3ca837506fa04ac3c187b9219224b2a43d45d0f295216181948394d60c8c58050118cce40448fd5481898a12dc4e1547f898e47faa3ec5c1203551ee82d87890fcd51e632d8129277d51de32d82a10c3d51d611985baa8e74c6495f5471a632473aa37d16107f151b690392bea41b2a341918b228fa748343e9546b95220c8c5935469864e5192902d20509294f2e1918b288e4f0ab49e58726a8cf29c41918b06a7134e2458a54658ca611d41688694a84300a4a10546189b6420a9fbc4ff031e0f949fb941ca8bb0a8432d87b895030c041a243038606143a339ca81162d0c0e34e94030c5e11f4242945d060619caa2ec18f09fe4c4aa2aca9f06462cda86cc05321b1512618791faa85f12d49a053f1a7e22c72a15c3231641508e9f18906a81f501c86086968f7b49f43de9394a4fb2d241918ab08f7b14dc3de8323154e28c432c85cf054249f4a0347bd943a2cfc2d085cf22e61ef4a03513fa27e16da9efd3df16814dee29b85d10d2e4dec348540982fa13928b9c5370bfe094c12d9173280d4a9695294078a6e16daa01c4ff281d4fee1f2941ca7ef045c04d81a2a7d310240d053e18252196c9edc475277f41d49ed84aea48710e492183ec9c73114471c53b3a47216d2243c02d090d4e6e8a191d4a3df14240c791eea7230f6c1fc536f87b60ddc95392eb0f0a05f43df936f06394dae23a93e120e94cce1b283b8a6630ddc9d45147803e00a48a35313833e0684979c04d023d418e84d80a101c60f4282fc02d280d0aee33d905e8043143c0c782bb0a1e008427f867b2356063c83192f2a6072acc4838a7aa00f401c33552ff89fe063c19a8341246a4bce91192cf817a145a915c64d229147e607f813c916b22d428f51f7a7b63fda851c3d92145478e21b83eaa3b317449f4516587b20dbc2095147823e067a8a1c7950f064a9a885c3012301299602881a292b308842cd49378f324e42434c39b0ad90e8631784f6857717141d040218576063ca08802110d224dc5328b4716562bbc2218b01168622445a59351158a419c40287a30a3e44144ac82ff21b5299688594110576063c0108869126e4d448a184c114ca451c35f8af1158e110c32791988d7f192435f940aa28f4d445758ba715d129960c7944909fe2d2432486bf168242349c7927f064e299459d514395be2bf45818aff0ba2110c9fe8af2a217504449b8af72216448625b8b06a2170aec0c7910b10021fac49b93511ffa2aea885c021057621a449b8b29164e502c59649378042504415d8869031e4d4449b9403064629ac5558a5915662abc517844320ce20143d1851f096a29ea833c5d10caa1a42532c31b06321734829863d0c62167c99f84f6926f504415d818f26a200844348937064629942608e0f20ce442c327866b0fce1fc480187a32816147c2218a5aa21728849fd8a30a0cf383ca248a2d1562193c33587e7200641ec93f938f064e1734551831b0632414c31885969c1f2e9c5548a5515d3110c8cc4a6594ce29b45248a690ba2110c9fe8a5c926f504415d802110d20c8c54b8a9114c22a4c324940b28462002434c18f09fe21a2455c43707d121a6a2485bf1b7e4ccc1cd838b0c7a0acc15a903507d213da1b8c2330b6d0aee010941105760dc45718af5162a21a458f48978fe2110c707486996362c844348b1d0ba2110c9fe8b0490f30a3c3894869898221d458d85bf0d421aac55c886916324efc1cd838b285e507418b83271ffa1f9c80187fb160921a635085dd22fa192435f91d886e30aec1b88b4300422bbc1ed8b2b28222c044488b4b25fe29949d5817d167a4efc1b7915325d51c7e0be914686e3008415d941110f224dc83384c106e21c7c1ed91cd1692110c8ce8b128e3f13042388af115da1744998927f0b4a1ffc57487810f26151c24988ab23aa041c346837982fa067a1b8c4c108e216fc35086ab10d20f6c9cd8897112a22645638a650c9e05f48ea92eb0f2a0dbc1bc83710fd61e0c38f901d09260aac864c2a921920432434c4c110d22adc5788a6502fa478c8ea92a70f320dbc40293bf271e2ba2833d41115be21b458183db27664bcc9df85bf14ca0e6c1c5817d283a50bc27383170f320c9c402908c926f2bf44438aeb168a) (ReplayFast.packedGroup 6 0xab4560864f0a122c34970811914fa067a00cc5d50e4e0064260935a8033048c15687270baa2e9c18390c123fa0c8c5428aad10b221545338a2b08e24e2c33585390a761fa43f387810f26400c953849323aa42341be8109003147f609185d50e4e430431e818f09fe13dc1568ba7056a0c8c55688570cd61f9c801908d064e0c6c98981a127ee1ca2860c123055a1c9c2ea8ba7053e0c1c4448885168a2bf45378b1b08e2430499791150fd21f9c3c087930fbe460c801849323aa14e429d837d211a03bc00cc1b1003143062ea8a6f16364b843934a6f824618f4a014a25a52a419a511ca25144634a44a7469395ea45f434948fd8cd61fa43f387c1200644f49e1908c8f730e2401745d58baa048c31e94030f720c8c4b98a6f151612ec8fe4849a4fa29b23dcc1230c7a500c15685d5060625cc8b6943916424b7c96e8b1c8c4f11c48bf45d58e4e142429b8123055a0a7c31e83032806189c5178a7b1512196c23a87df0f721e2c3ca905b283e17544b246278606048c14f82ad0a6e1c9c31e9403064614245628b110cb62c7c23a87df0f721e2c3ca905b20ea25fc2eac17d20ed05d628484a7034610144244123824623f49cc85d50a6e048c313844711fa50840ba908f26a208cc829818727de191c33092b5152e2a3c2ee90c10d214ad619188fc82eb14dc284832314e229fc5138475271612cc25f895b02320bfc0ba4ebb8a9a4ad23f0c5c107223aea313c8fd02464e64313872711fa048c9c09437111e3ffc3f084b70faa29c23f0c5a70a6e29840f8855d061e502a313c6270e4e23f409187e128a21924335933127111f8647e81232701189ea01862708da1c9c091818f26a20c7418c83270fc214dc47e938b171e1b9491485a725fe2e3247ed41111f949b63c4900308ea12bc34a812124d923f60918b27277e4f440918af7142223f4a3dc4c512ea1f544478b28a88f063c18c48fd82464efc50893d10c9219ac3f487810faa2ca435088fd15ca0ddc9b78491162a11b4a01543f94c213144ad5437a902313425f89b2a7d70dbc9f553d9897e279a9e8c12316594efe0918303165530f661e84aea73b169c9cdd29528154e0e4478a68a6f719249b8d2fb0cd5048e4b981228fab17443ea533188e24bee3f487e70f26400c97d84e4a65f169c4478b40a5c32c34326866b161a1fa43f387930f1241d49ec9436a5bb2c64335514988ea51ea852c2330f82501a844c0df0ee52c6635087e7200645f48464a7d82fa45224b9c4df0a1d1c7e4e083270e3e0c6243ac3270d261a24341887525b242949f885cd231521d619a833310ea168c2d38b19163a462c2f190890c211a4e507869324524b643f493f12306525c1bb8ae28d2719242d38b1d292e2b8c1bb866b0fd21f9c3d4876d20064afc349825f0b9a4dc41ff41238baa0c0c091844712e629f48fe84bb27a148ae17a8aaaa3fb4e5c324832314de4b7c543866b0d421f9c801917d0ff529f618185d50246111c9bf8973a84250e458d8b2112e629f455c497396422c6c58289730ff6502c1938853163925ce40087eb25ba40742d38973111e2c72091c1230a1d297e52f8a2514de11bc9c54aab8d420d1253ed08f26a2414c0c393ef0cc22c642ee85a32009048e2ea8123031e1f8418c831d14fa2aac19189369557500c313832708da0c8c5558a7721931fec997880095570c9c0c793510a6e1b949c592290b4e4bfc5164a7d860629f425d915315e529f619389c18c924b8249bc4bb0982297244ac5dd280d18061ed84e68bab175426f830328422254847935120a605f40c393ef0cc2180449b89c10f3250fa4e0c80506462aac9c78aa4926f2d0c5888b3d126e41d244ac5d50e4e0c0c53e90c902fa2704588946520ea0c9c3cb83170f7e08cc44a50c986320c741938233288e1ffc40087c1112a0c8c5558a2f14f614dc23a940e912b2d0c56285370b7652641ed8895168d29f6181860093834e6c26f8475219122569e28aee8c034e0c5a545d58e4e0c0c22385d3a3fa2a22223c47d28050b2625d922a855712ec26389c083d30dbc9fc415d8cc208642a683b50b35048e393937b03d2048c9a8818702fa423c8298331098250841558a8b08e24cb49f7815d14f90aae0919351030e05f4847905306621304a108323164211c499693ef162605760908647277d048e9ca84c10a6e49f43de83231642225444c8ac7222a11c49b7864f0fd21fbc3f387f127522bc435790110f021e4c3e086b90e821bdc1b7837506fa142c15482ab04b6095c24993790d521a94a038b490d861c4437185d30baa173c300844700e2083408681230db205740d682c88f7b14dc93e85a706461ef293eca8b08e24e723decb2116924dbc35088fd15e107a69bd818f06320c743f093c7004a07a49ca94030c5e189c236905304660cd40c793510e4e130429b927d26624e741918af1292e41743de91bd076e166a9ceca1d271628c293ec7270b4e49f497fd053292e4bfc115537ba76a2c0a9bcc5c108b6104c1ec84e2a6c70a441468598a607525c99f939c90a71a841a44727a9220c0ca448303290a214c5598a1b155614dc393863d0c520ab45179403151211c4a0787950f8620049bc937b07b62abca4b8a588e4f0c0c5558ab326062a24238936302fa47543ca87970f321e0c3df8805150645744b28aa5281e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c58c8af08d2750ac191869296370ad428286a30be641649c18a23a6260c4e18983488f7319ec00c85050d461c7c314868f055a0a7c31e85370b66172c53987b91446212470786490c4d288e3518b71064611c41f785371446297e324917e94473a3c56347bd88e211bc64a471f8a6e006435185b30b5e288c733871f0f7a212243ac53714be283a3dec64916351c7e2d7801920b221d43de86490e3d1ef600c85af20b221d4238936f0a0a1ef4191911527522bc43f4836f0f264de243ad42b0d460c8c43a8348a0b3416482ec6490d462c6a82cc3231605288e2d7853700321a8c2d985051cce1ee482c927d1c1e19249b7847120ba4e2c510853b1445417696f8a18a0b316bc73387b900321a8c5b8905920ba1f54846c323158541761918ac6a0b34dbc32783230e3e3a3e351850515e214ec4c0885716252dc61918b1d16e22c823dcc5370f7229a496f88489ccf006453ec6a30d551ee619187b915fd16be0c785af14f9383e5438a8b16e3169c8be92d8963719ac1a487e7064e400c34a4b198c9e482a54cc4630c1521368ab94068f731f54581461f88de4162303c47520b116ce00c85050cf6181c14f8629056a0ab42d9861f0d3e51f434794830f1e21349c9938d08e214dc54c87b9241207c442a8ab2953314141bb8b191527135c8c4484d95de2d0c5628b1f16960ddc29b84710caa48223c7c69f0a0a063c9119313230211a4549461f8c0e16cc31480190a0a19ec30f85cb2275187e1568629053e18f400c85050cf61a8c347878f275e29cc9c980190a0a14dc4268855271a111c357861f0efe1e642498107151f50240cf4a73831e4fa427b478f8d4614145808b4316222b1429b846f0cb6187c3c7853b20b225fa2d9c0190c6216ca537caaf03e22d1a49ec7a925ed1ee6a3892a68c0f181c49e8a8f14e61ee465b8c4519ba11bc1bb84910efe1e44272817d14f91ee600c86a30a0a14dc54c8a7d02fa29bc9b783771512325c3dc8b1e94df30a46108aef088e194c2728a6f0f2a2d943c183310e460d1c17b89ac963330a461089ad10ae2d9254ccce526de312a549d1630a6129ce00c86070d4614140c78a72951f181c49e8c57190a305c29b8a7d02fa063c630844707b640343ca87970f7e44f4119908f16e251745804a7d80321a8c2828a73a78e067c0d0801f21360d2c298816f228d24f600c85050cf64aa488585ca906313548c447b988de07c4a3646078f7216bc41894190a3210fc00c845f0d4617043034831a6ca16bc426893d106229ec1918b1094df517415087950c3e13943c3817d27c6124a418c653106217445578323168d24f62d785d291fb194c61e8690909b00643518505197e3234672846f08b214c426b8a0510ae2eb49a88b4b02fa2134391485788de196c0949479095e05f43c5819f0f02483a42ac6530caa2dea3dcc0190a0a1ee2229c51908a614c2426d06d09c916ce34d85b290630b44348817d0ffe429418e42d18ca611d416886908f731a6c26a8de28e4f02f428c45af831e0c6419983350b5d16ce26a90688b5f00640c793c720ba009428680ca8a771164747444788e211d462b43038a12128a084c9dd097e326a010d2392019006600c8021241a008400c810915320c8c5984181a67e50c2084c021088e0a7c31e81090032500c0c08509060612cc25d84c7094604644e243038ce6515439386490cd611d43f487e70f261f043ef90030a763fda0c0c0190042111c31e9403021251541818673053e524c393846f0c92060229dc5b30b5e44fa223c0210a76111c08480190f7212ec39347b98ce61c9c326847526e25152393d49514e514e625d85388bab0c8c539453b8a1e008400c81090606063c27f8319064e5154324853b06464b5c539453b95f2508c5844539898e2712181d359024712ec627410980420064181948e80330064a35801902460ad4159863d0a72142408484b30946128408e853b064621343dc453b8a72048c31e8509021212cc251811d0942006415983892875042608485d50a6e006409182ad0a760c8c5138a7f271611d4538453b821214ec2ea41098a1e006409181090bab0c0c00c94888a731754393801902460ab4314829f0a7214dc1918a61144e29fc54b864f08e2399c3ef94970fd248cc54945398baa0c8c27f81230c7a063c27b83d90c6214e493487270a6e0064156863b144e2a5ca1f864f23464eac9fb85cd151e4cfc2ca45d58a721c9c00c8a1115ee51ec59645398e4e006409182ad0a72175429b832314c2289ca458a7e8bab14e4393853b8032048c156863d031e13fc27b83d90646289c54b864f11f914e639385370032048c1568629053e284455d8af7165a193c29c8b1508e21f5490493cb06ee525c57245398e4e00640918109855a2aec3278b2d0a6e0acc31d86290c7a063c27f84f707b24b7c8d18b290b9a4c0c9af401982460ad4159863d0606175400c8509021212cc25184a10232047429c84c7071220c4a0e4539927a1ee2084c1230baa006408485390a760ab45d38323150a2ab442c8855145619ac3f387f120061e243d1927f211a148428f832b065a037c21286dd0e120714a1a8a768a770ab431e818f0a1213dc21b8175023a0ad41598ba70cd64e541918b1910ae383c1f2802e8a7304242ea83032725042600c85d502460c0c5a18a6f1636) (ReplayFast.packedGroup 6 0x210496e86610c8a409452c867908fa13ec9dc94b18c7e52c41b584c901ea12929ebc36f1496409452c93d7149152e602b8ea3040d4f5ea088a5a949f292c8128a59096e292425d8a4f0a0212fc4a984b31082462452b85a70b4a29445298547072e46942b6904702364f5a9d8c5bf276152de210844aa96b0c7c51954b380ae081a812c3010d3a4094a5984cf149152ce34e90252966135452754b38d3a19c45258a0b0cbe2884812906509b6254a864c4bb21914b6e23784b725b6124a8cbd1970a3d52c61b581b90a8e29442d38a570a2e178c218860a86d718e427b836b1155477e8ef8694a95f10dc1f34955a95e256c2608954952b29ac54a84c312c952be26384c514c116ce52e85b2a95b174449e91fa8faf17f43eb855aa9572f9c1948b86a95317448e887b907e217f2a53c507083952967fd84a0a9471744a0f54a18d424f3c30886090ae210cc2f8828f079208b292ad255061e21eaa4fc59107a5527696883012422526e7fc822aa9330bdc1a1541f8a6e1eb43df941f0ab952562e88f9d9f3a0d2297cd2f90b69524e02b9370a923170c2ce548b896a1f14a2f9044a82312dca089080a59709d496554898f521e042b082bd09291ade32a86b720f55216070829708961df439a53c3806a03bc06b8183278601baa41c423095643caa3ec0e700c606fc723547b884e0d5c1d5510387ea440a358c0350d613cce0a8814b1e6551e61cb94718b8e487aa36c06900ce1662a35c6530d6e1fea99ec18f2679458e27f818f22c551460768479095d50fe21581d11b8145c62849170907f0c8c41f53bb8a1204649dd543b872e36faa1cc0bf0d1d34562608d14a86f0bfc0bc543185ea08baa04c4d1281150ae31d862d05dd509e15186aea84715e425851b7a36e01c2a10c2a123ce0b3aa0fd40703da5066119826aa82f170c8c55411a2ce1fa294dc5c7253615baa04c397213d500e2df93fb872e487a9d4c1bf0b3a0cfa71ec2791c79482e04f920a94bf13fc52f47e18a0e1f82403c5c5100d40be0df902e807b034c01e51ad8b8e4ea284fc4fb23590a6639782989acf017484f44178d460d2a11bc2371acd105620b868d082937062c08dc124a14e569ca801896ab2d5418f8ac0a7ef15a49e09214a7df0e241cc941ca4c70ac4157866124c6151c0ae9215282e4b72914cf571df6051c7bd46e58dca48a29f4c09304dd4f8e06280c70bd94f7e2f2860aa7a318bc3188104a797038c05053c78a920e3c2b44ee182a2051477042ed8c7618b417653c38df61b0a2c7c58f0c7d4efe2388494a75f19842cd53a98a9607f42b55317a62e09329d3c1a5034203d48e0539980aa047a9cbd331005d4aee3198568a28700bc0c5942899674aec6595109a2864422935c2dd0c7d3cfea138a949de33cfc778926b1da54e5633d91a0a72716fc2b54117822e01629c6c1bf06314e2621885169f3b0c9c8044f2b9f3a3cac12e8fcca70706d409d4911807e2442125c1dd04954e060da80fb0271189e64b8627196d4de60d081a50d5a2e6a9b8c35d005d465e32491969edb0c8c18f8a3a9e870c8418f8a1c9e770c7c5f14ed79eda3d0c76b814b1e753db677a8ee902a23db277ac145028e3bd211dc5b104754dbe17782eb037604ea393c0b90e4d4daea2184f6a6bf0a442f8535b87ca104a998c4ff090a0634997c8ab09ed111e22393a718c1479632491e521014c0e33092dd0c7d4bfe17792f781fe18fa970d2dd05d54b7e7e68f9d04a23f0296ec2af25b91c6e028871aa5bb0ac401750078c92401a297c6490a5d15f60ab857ca5b3063427b52d78a123fec01781150945468628291a0a56b2f3418f8b02a553027c9004b4f89822d3a36dc0610db54a5627f927d831213da936c743100148e607b80f90c7d48ce0be936a90ab192442a520f85620baa905c50b223d47f607a81a0a2ff024c0d051478cd234343268cb38c9632ca89fd29524fd43e619990f8a22b141489d50c18036009c0318069074a0f4a6f1c0190a0a102c25986a31bc5213642684d8a14b10ec1ea4e0f9c1e12dc26289c8a0b312fc4dd4e8f9912280425c8cba94bb297425b84c512ad297652e84bf12a9383e62984bf13712a3e8a78a8e8b6729ac53d84b912c916be00c84c91c1d102e33d80190a0a16bc32286a30d1e102c2e585b31c1f0064229c5052311102e00c84c90cf6006428286450d461a3c298840b2832128423e8452909318f41cf818f10912e9e324864d19792dc6324864f17552c6e8c2819e9633168c2d38b3a951f14141c884590e8a11fc53986852062104a539c5050a6116ce2d985ae90eb08cc43a4a5f831e13da511c62f0941114e282868508a521d61ec85ba909318f49fd84f68f7314dc2da478f8ca649b238fc46307a9189e1ed8c208b67132400c45af9cce1c7c2d7862700321a8c2d9850526b61e3c15a888f14451e3e5d3939708e24dc49ca45af80321a8c282867b0b5e18a415a868f28fa1e3a38fce670c4e006435185b30a0a19ec9ad8ba727be169c33387e90f021e4c3dc863d0c521a3c2e58a73272e11c424981070e3d1ee69ef935b0b5e4e5c2388ba70b4e199c97d93948e3f14145474693a2fa4a32313c53700321a8c2d985050cf61c7c14f8629056a0ab434787b928fa1e3c58d86931092192431388748d2751f4349832308e214dc52f84710a6e)) (q (ReplayFast.packedGroup 6 0x3c1cab1956584423c32ab1cf0b04f217e40708f05006e1b12ab0c42308563c5c78e90f72476118488e555f9e0606a478082ff270155760b38f0c83931d240d681c8aab7024c0d252238b82488aaacc4c5098e3192aabcffd17313cc65598a97098229b254ac14f02aa055c798413381ae04ca4aac9551529555623a93b29ebf55547af83f51e2d55561fb83f11e2936f606d8dbd2231554e4c9831f12ed55461a79186826306ac2558130a573108c95c554f9d8e3a842c08e2eaa9b015c1d251e1819e4782a5bc0510c861914a5b551b87e244642d887750eba0f7aa5bc35d2a3544661f894b69d47190c322801f1d4543fe06d90fe9c4338842bb85791d49388671985751c4134ee69d844a95271414549417382f644640b9554b843208ba291c4430a45552623784b70925551e2649188a463171c918554589924af2aa1c0e127ad4ece1ed93b309c53d1e12c82551e8d5506318863b0b294b3631892ccaa7f3c142ac8f10aa7b145c27c84f6a43711d41ed945d0f8616d220cc41d08320dbc1ec921aaa7704647365539aa72090ca205539805e0654a1452a38b8e0e8c951531d873a232c905842d2a724c741008806aa73027ca9bc18f034154d61bb908aaa67279422189acaa0b541458054f98c8219145a394f9191154c62d189f4aa4f190c58ccb19165e1694599550586ee2bbaa3fc0db01b2399290ec3ff243a15824d8c18f26a1139618584e4891726c4a3f9505091e122ca93810b2a62190ca9989c50c925224980553393625414a93810b139d54c632089ccaa5f392ca3d552d813e26b2a95c3232a53038414955278c822c44a92c4c512e126c63228af32a0a19144d8947f02aa39e4a3f8d53044e0af47065523850609d4737552183a2547e13a820caa3b392c039551b880a0e92a8cc3bb1d2144ce06a947b07e644caa8bc0db1b95545632186410c8a31faa89c1bf069154462d289ecaa1f319c26389b6aa1b25fc0f889eeaa17130426289deaa13130426289e298ff31dc64485a118fd541e17f822eaa0b01fc08384b32a070bfc0bd54aba95633baa80c6430c8a54042d285a718e15406321864529ff31d42d18c7ca8ff12cc08386410c8a51fc5888c57021653fc4e6547f820e51fc26284b30d16190ca80950300fe05ec0b982fb1635540e4e285a713955406a3f84c10966041c3459189290253fe03f94cb02f605cc17d9184a8ff190c3228c4f0b4e3154a7f8c4d111e51faa7fc689121553f626289c4a9f7119c30854f982162802a7bc6830d121842a7ac5e50c1102d607080b4a9e719841795449a8921362265c53d0b9e169426543678c8a0d9a1b4c36909e20fb2a78c64529df0bac17781bb25fe04eaa76c31f12e953ae8c19236a9d3090c18e54e7863e264299bc04d266d53961918974a9c70804a70c5c70ad5537e283839d09414e360dc938ca9bb016c02e80611dc9536e0d781a91db149de13b8dce9c0b00b4012801f288137667028dd8987b191433c92768d2b194c61e8694a94b1424a5253cb808a4f2aa6cc04f2135535e2e885b6a9ab4f5ca0354d3887e5302a68c5c50ae1533e201804d2135533628484a6a22316842eb8651209d117e22f9110a9971a2c0cf49f7996227dc25c8c7ea9930a0410754c787ca0db2a62c275298715e452a4ff1885620ca7f7c0cf00e13fb60d680df0dc13eee17a821904553ee628384a89f6f3edc7dc8fed0b023fc27dbcfef1f6e15d47dd4fef8af215dc7f74dc1885607441a78dc0a9830a442f641c983921c2439854bf8066022aa5ec0f1025d492607881829cb710dc27a9248839b396c0e64d578356355aa5dc25504e60a4a0fac31f03e938167028292a9630d5c21383aca81b10b4a064f3394323b8618f8a42827f06f409f4ed19e663b8476853ef8e6623ca2b2c565296502d613c80b4a7af074c128871c86c33c2c78283611e114ee60d586eb02594e0e042827304a242b295bc3c9079614c23abc7570da9438e06f90e2a4a703ec9c151dd808e047a812c43506c60ee252cc57724a61c643cd85a894ab44dc1d68a538022005c3fc4a4f86d613dc2b68a4d86ba22aa3ddc7bb0bc1292e212851e949316fc8c54a2180ba017c16749538d0a09aa420c5c304d51e3e2ec86908d7b03cc09e46bb837604fa2d7c4f7086e0d7487c94288093409452c804914ae169c52885a514a616bc90f8a550d0a293c525864d25221f9c8018349064e136452d45afa04a29640248a570b4e1aea15dc0d924de01c2024ca0b0b5e2104350804914a2190c2df8dbf2316184431c863b0c5a115c233831f146643e415d40499416409452c888f12a621042d18a530d7a288417a82190cc20574117822b00924b7418f82eb066228ca35eca4b0252282c15086a1149e409452c8a4b0c9a1af48be82cc8d7b1af43f9929083b70a3c0ed45afa04a29642d78a530b461aee528839714920dbc5278a4b208a1aec94845af949e292c8128a5914164f5c3c78a21054229343178a5b2776254c09491e90b5e0ca45194a4d94164f5c4208a4d27de52d2526c78f14424f5c1cc8645204a296442091dd149a19e423e84fb29624ada8eeca0b204a29645278a4b08ea296c840938b0fce14bc29987890b9a16541d391dc8f1f4f5c1c483991082198410c92dd2772293452d8a4f1496409452c878f0fce4a429dcc3890732) (q (ReplayFast.packedGroup 6 0x3c4c94981b1836201ec075802b061a371c398c185084e137c1f68f1488d300ac11f926b01f63c042c98f0700be03f40118131019611a419380eb005248ec6cf8f0888d304c4ac48f1308463c5c2f784690a2d1c5607e823f01f63c040d8808300f6164c783805f24d61b7420f87310e2a0c9c0148f0b053617cc2f7857304f64a4e91d8f08a4d7008c09880cd214e032c2198f16847f008c098823f0dd70334853926b019508fe78e823f0e4200ac8838f131e1a164c783858100be03ec780808300f606c470c82951cae4a4c09f814302ce1bac76452938b263c1c2c080fb1e02020c03d81b125251c8621584291e26409478a423f8ae63c7407d8f0103620c9c2c98f0700be03f403d802924763c240ea830d0e4208fc2d88f151b8e397e01580230262107c21283e91c723c5a390c08300f603ac3908e5f0de21b640c2842b0852137c789903f1e2948ee18c824c8b2755bc07f80fd0052356c6ac821f24763c4c2c5c58b0b2618fa91dcd591ab603fc07e8029043e162478e923b2afe3b2421895631e2d4ee6853926b88623c5a91dcd591ab603fc07e8029043e162478e80230262032c91d8ec92b02039c78b523b804604c406580cd1ab2356c07f80fd0052087c2c48f1d085615cc07d8f01010601ecab58dac825f04c409784ab0a2e3c6429480e89d1704b4ac78f028be33c5c0738f031d92052c6f5458f8046039c745407b80f63c7413c8f0a80f710fc138802900f60934ac3407b84e2008c03d802b003a356c6ac941d247617c42c4c5890b1d48ee09884850a3101ee03d8f0680db10fc78e4005829606ac002806c83971d8c788851d214e04c46ad8d5925063c4c030842325720d3ca4190f50be617e41d68eff07de3c742b9923b258a43b47848f0f010a06b470587030396050c09d813f1e1a0ac407f926aa50714748538f1b0bf6559c22751b9a14e110478a8f5f084211223a5c5791e351c6606b815700dd0ebe38c90d70ec61b041d6800900e508ee13f823a82630ebc78b90a702624a0c764413182623c4c73f874b1e0e0ebc78b81bf1e1e06f477f82c71e0606e48dc90a70a3a05349dc558d829a3c62853c0df1e051bae0378009075904c6ac983af1e2e108c3a58f0700be069c0988f191e06037c0df81b91e1e3c048dc8281058e020c70c8d671cae052c76483cb1e36429c78841319e060ebc78b81a701be14740a686eb029a1d2c7838131037e56321d7cf0b1e36565c7648f030e963c1c0d3827501ba0f341e183c91e323c4c7888579069e2954aca87190ec606f41d784ab1dfd565e94180d71e054a0e3a58f07034e06f40df8eff25063c3aacac0b30e963c1c2bc820f037a06fc77f958d858e3c3a941d2831e051d2e781958d0e96052cac9c1bd1dfd562e06e8f028e973c34112874a89c309e4270474b837e562c781472b8eca1cac3a5559187823c5aac7c14b2b1b55fc764558b818a3c2c6eccec91e1e09dc06b95651e0a376412782511e12078c123474b89c23c2a053c069019646f41468f091e0e3c2c04281d50e960364053925cab1310f41dc55879e1209cc785558583760502ac1c28f087a17aaa3ecf11069e51f2ac0d5751e1555fe1128f0caa7f0f14789511981c217ec88c4a599e0a54fc52c5227a44e16b273fc3c51e311d2e2bc85771e2639fc78e45e1850e3c240428f0b051e3c7402e82710192031407084250bf21b8436c874b0df617842d88f150a32137c27a8f0123720c340c2555d810a075492e52e78bf24b9aa9ed53d03954bde07e92f6aa7b050c0a581391dfd53262128f16a5c354f428c50a9aae23c12705c1ad04ee1d9213ec08504fa38620b9c06502e6364e0b58f0c80cb05a403241359b26083a03dc2751e1501de21985290a2d01960328f17026a3c3c1e18f130856382c1488f1c80cb059c0328423084210947898f151e3a0d8c812807b0cc2164403b92e082e705ec16d8f071d92050c16080a9083e356c6ac817b05ba0b5416c8f0f026a3c5c2118f131bd64ccc3608573299104d609a81372152039c0b950a9826e01940a182c10152107c6ad8d592aba3b240bd82db05ba0b5478390a91e264ccc2b983bb1e22372c36094c9a1ae5322854c0a90166107c2158f1d01960a2c78481d52152082a03dc4251e3a01ec87b557d9e1a0b6c78351b386be46caabdcf1902d236e2abcc0372aef036c038540da81a0eb2711c0e11c4555d63fa8f1aaae7094414b556f85b63c32a3ec5752a7e461ca06d2270b51371e0428dc68007083c3fb90d700064a5a874c01724a10a0e1418ff0a0831004a064e0b884651f478b46c589ea40fa053c0a70aee09ec38c874b0d8a16c4ab78f148d8b17dc13a90e9084a3c5c705800703aa3c24144947d0d8a3b22705c5f70aee09d4705820c849317dc2bb9041010a020c0078f091e0240ec18a8289049e0922820c27500be1fe475a81cf03aa093c8208f08aae3089c786556fa07e13d4ab6cf012ad706a4781523d9e2e15cc13a956900d6356c6ac86d7084610947898f1d00d23c0c07490f71e1e4a6477f81bd247955a6001800f221d48f61da85870ae601a491e82c12992435c3608deb00e2050c018813b01fe4c0aab3c3ef267d48f60a0923d01fa444a379ceff238e1bca3face3d08461cbc39a8e570efa461c3fa834d06ae0fbc4558f14aac73c2c13c80e11fe2) (ReplayFast.packedGroup 6 0x17403d802302623c5c2188f03019606ac0738ec9029609242558f190a52144427a8f15010e1d9436085f0849304b4789807b0db508fe0978f01005600a404280871e1208fc78a41858b02061211fc439049a06541f64185a26e294c1d8412f861a3c3c0118469025e06c40be93d1025a3c4c0c284271e2a55842cd4185861a3c3c785823f004604c4ac58249019606c477f81af0106017403d80eb0db21bec2c382c1067e0c1c0c284df0e4d161e041812f1e0e06c477f81af1e16562c234857300f61fda186cf0b025e3c1c0d88eff058e0c32124c24900d911a61248f1d087e08fc1248f1d0262008c92680ca861b08fcac5812f1e0e00a4186858f0dae3c24183824c861b04b478981b11dfe008c098841f0846032c78b80e71d924a64781423f84923c740978f0703623bfc0d7807b01d604c4064829105163c3c784830d047e061426f8518849304bc78381b11dfe06bc0968f1300f6160421584691e16562c2c382c704923c3a234c369025a3c4c215812f1e0e16040d88eff035e020c02e807b0dbe1b8486187630b0e3c2c23492511d92005c00383b1025237ba2c3c12d1e2610ac0d88eff035e01ec041812f1e0e16043fb4369804604c4375412f8e0205f4097836903623bfc0d78083025a3c4c03d85871e3a3c341128f1b1d9215d46d64715886214a42884587810606c477f81af00f601740be812f06d21b7481b80eb00520a3c10f82c11d150da60968f130362008c0148131083e10ac78e828f043e032c1588105090a1c9a097c17d036204b41b487151e2e161c146870103623bfc0d7812d1e2603ac01181310866032c78185f101ce1b047648e13029604ba38acf0b0e0206c477f81af010604b4789805d00f6108c36f8733219e3c6a380d58b1e151b5e0d88eff010606bc03d805d224d163e0d88eff010606bc03d805d0dbe1c5c84b458782fa04b478981b11dfe008c0988369051e161c20f842301963c5c0738f031e163b240a58dd88b0f06c4096817d06d20a3c935857303623bfc0d78083025a3c4c03d8f0d044a36b47644369a7a255042ca8639020904b60d88eff00ba01ec6ad8d590e020da40968f070b223c7478d85871e02020c0d7872b0e0204b47838217004604c406690a7019610bc78b45878202040c2c5412d83623bfc1f48f0b025a3b241b487010ae601ecac595690dad09261448f0b1e12562c6e3412d825a06c477f87310e4204c4380836903623bfc78181ab0e2a163c78b90a70ae6356c6ac8f0d044e3c2c7828f1b24f609240418f1d1e0216342c3906e8e2b15cc10b82891e163c1c784958b2ab90da61b48ec9025a06c477f87150e633c3c1638721aafe3c1a38ac3691d92107c011813100fa032c1488f1d078653221b4c1b11dfe11841b480a91bd50da6035841f0d82435c3908f1708423c541b48f0701d21c52390c41f02623c6c785872108ca145a390c6c90e661b0486b80a9083e1c0438a8f070b22138478e47158e0215cc09681b11dfe008c09882c704f63c3c8de8f088e0300ac88341cb8d8e37aa096c1b1025a40dc36381cb1d923c2c37a91c7077a1bf68958f108deb562c6f54369836200a42128f1d10b60ac436283690209072e09686f50efa0f0c1df83c51e063c5c7888f190a3a46e40e58f0a8b2744a4003820a825b06c477f812d07d306ac78140a7814e3c72096c1b11dfe03ac09683e91d9211860a58f0287d30f14ac68f02847f1bf42bf81d5058e082a0d8c02b08c23c740d8823f2b123c4a11fc23f08c23c741478f0707d20a2c78481d500f61d2c10643e9847e118478e828f1e0e017c07d8f0105223c3c1458f09061a3c2cac583e90192020c03d80eb00561c442bf86fb0e6238620d8c23f08c23c741478f0705163c240ea8f0b2b160a4478780c901f63c0407f80fd00f6356c6ac857322263c4c0d887010419118678584611e0e164c764805b01f63c0411f958b07d2020c03d82170e421b7c399958b09c23c6a2c9c0fb1e0208fc2308f07051a3c3c1438f09061a562c9eb82231e0911a6ac5858124f642a2230d58b00f600740148461084a10ac3908f171e2615cc1dd83c31e223b2478d85f72256296436487330ea20a5c2d4824f0aa6081a230c05f2b160fa407d8f01010601ec36f873308c23c3c78188f30bee3c6a230d58b04923c6a1f4c0fb2ad9029e0538f1a847f3c0c2308f1507d23c7472f80fb1e0206a438a8f1308c23c5411f8573204908fe2c98f0700be03ec780808300f6008c09884690196033436e86f108c23c5411f8f0f01d600ac3fb82c1067e0c1c0c284df07d91c561f48f1d004604c423480cb019a164c78380fb1e0201ec2c0842b0e2911861ec813108d203ec07f92e087d3008c09884690196033411f8f0f0b263c1c07f80fd00f600ac6ad8d5926be17b42b991130be63c4c8748f1507da0fa493a84ed07de11849d48f170582108c2258eab041d43a6011813108d2032c06685931e0e03ec780807b084e1c56ab58a5488d34ee411f8f0f08d23c3416c955e88d3107c2c98f0700be03ec780808300f61b7c70c90c31cae10fc78e8469086a3c4c2c090e9083e0eb2234c0fb1e02020c03d841f0b263c1c02f843f1e3a386472b8f1508763c4c2c08357075908fe11f843f0e2a1bc411f926b01f63c0419385931e0e03fc07e80291ab6356423485732226)))) (q (q (ReplayFast.packedGroup 6 0x3c76480031dfe11840018eff001e3b240c286c70e123c0c036c1ab0265000e03d8131028255f40018f130e963c2c13a800f1d92000c789807b0262050409d817300da0334337400380f604c409d8d9300f604c40a0813b02e6050c160806d019a02f40078ec91ab63564781817b1e160b6c16c82dd05aa3c1c787933304ea06b42b9800280db0294789843b014a3c4c0078ec9025a01b477f81b31e1e02a40988069014d01b60938f170152029478980691e1601b47838275001e3b2403d8131028204ec1608143030a1b0486b87670416083c78480070ae6409486280cb1e2a3c4414581671e3906160078ec90dea3c2a053d0f7014d04b60c28f090152029478980691e1601b47838275001e3b24ac5805b026204b470c80871e2a10d4065828b1e3a08742b99568843b01b478382650aee3c6a0c2c0a91e1601b47838275001e3b24ac5805b010a3864096c00f1d923c2c0368f07024e3c5c14a812f1e22029478983bd025904be01c9576824f02a40528f1300d23c2c0368f0704ea003c764958b00b604c4217812701960a2c7848085030a386414a812e830b049c0528f1300d210bc09880cb05223c3c0d68f02824f3c740528f131e1601b4783800f1d92562c1e0812d1e361cbc27040a9814a3c4c0348f0b00da3c1c13a800f1d92562c098841f030a087405491c71e1e46f478481271e2e0a2478e83bb1e2200e403786c11e36435c2bb827a85133c2c0368f0704ea562c0078ec9030a08740548f0f014a3c4c03490f6843b02947899591024f003c76480b1014a3c4c785806d1e0e108478a81272049061603d8131030904be89583bb1e21029603d8131025e02c40528185827605cc0a0412f80da3c1c3a58f0b04ea003c764958b0cdd02960978f171e1601b47838275001e3b24ac58eff030a15cc10e8f1d014a19ba10ec00f1d923c2c0368f0704ea562c7f841859dfe3c2c0368f0704ea003c764958b00b6087478e85810856061413287f90fee1d940038129252d087677f812f1e2e3c2c0368f07001e3b2478d8579014a4b2a097cf0b00da3c1c13a800f1d92562c211874b0cdd01b6036828f1e3a3c2c1448f17051a3c3c0078ec900f604c4aba8f13025e15cc10e81411dfe06cc2f0428980da0a1c784828f1e3a3c2cac5800f1d923c6c2fb95651e0a358c11f85b10e5e3c5414a90410df901b60368f1700ce04c4723406d80ce3c2c0988f1b019610ec78987f500d908fe139957282cf11047af8dbd06a255dc2e786c10e9a0f7a09cc1d1006e55dc0fb870d0d91019613c8e18801f3c2cab881391e3a018c0078f1701ce04c4032842f01963c143908f1b0bee09c4ac58f030aee0744106903b0afe09443978f0911e60a24787413980c6003c78b80e70262019421780cb2b1601ec147828b05223c1c7848f0f2ae23c14115836127ae08dc16082c71dfe059c09c4065801e3c5c0738f0300c604c47898065047e3c7421980cb051e0a2c1488f071e123c3c13d857f0e5e4b1c854423f9e26003c78b8f1b0bee55c41e4947c80cb039c78d8063026215e42ba8f071e3a0a3c387400f8e423c6c2fd807b0262003c77f823f061a1cd43be8e230282019409d430d9e0601ec4798f0f1e1a059c311424984ea108c2bc8e230eee395c2bf90ee801f09d4ac58f1b1e0606ac0078f130846530a007c2491cfe003c78181ab1e3617ecac5806300fa0c3421284211e3a3c5487b92831e1e4fbc3bd430d84ea017c6cc400f84ea3c6c04380ad001e3c541b184351c461ddc2bf90bb04190926098851b0492021c0418f15255a3c02124cf03035655c4781851d1e32562c78d8f0503a254fc211857924b908fe781807b0a3a55ea0d8c423214104be21d8f0b07720d6c788803906c63c546de85fb1e3504b613a958b00f604c414a857f1bd6164c0a191c7058204e2093c4412b1648f2054ceff03661bca052cf031d920294785814b015202c403d813100ce3c1c3ed82c11bd61b1c384953d0a36049a052cf0b1e063b24052812d0262049a096c1312015049e20f8516814b0a3c1488f0725323c3a03dc02b025a3c4c0978f0100f6107c21384231e2a3c5c27a83e708b223a203dc70103623bfc1f480a51e0e04b478981271e1e01ec14482911e163c2478e808503aa511203dc249014a3c1c0938f0f025a3c4c3a580a51e0e04bc78081b11dfe017403d80291b8e3c248af824f215a3c2a093c12d1e2606c477f80a51e0e0b1c093830d1e3a08fc3a5807b014a1fdc783430d824e0294783812d1e2601ec2c087f7049304bc78080230262021c78a843709ea1c9c0654127825e3c0409880c9024e021c78a84f50a31049e0528f0703623bfc02e807b1c3215fc0938f1d05161d9c7844127825a3c4c03d8581041d029605282871e120a3c78e808500f63c2cac581b11dfe01741468f0f03661b843b48127019204c428c4127825e3c040968f1309be13d43f28f14814b04bc7808103020206c477f807b01d600a46ad8d5906d2049c1248f1d0b1208fc10f82c107d20292124c30d0491049e124812d1e26049cac08f1c824f06c477f83b1024e04a41b4805d00f603ac11f86dd206e3a2a1d8c24906d204bc7808103020206c477f807b01d600a46ad8d591e0606ac1868f1d0b1208fc10f82c11acd0c3609695811e2509261b4812f1e0204b478981b11dfe) (ReplayFast.packedGroup 6 0x28ee28c89b3831e0cfa4cfc85b003603d4148843f023e551c2f648bb887e4d7a434cebb223a011c30180e890b713fc28292c28ff3054c87147f782a643423fac15127851f961c994d08fb7108c52a47d7a0ce0c3c84547698d4648d23a5c5d1280d1cc617b83468d6303bc358472b834201340cf472180a6013c0d1470fa25a51ea386c5c318791c0603f82308dfb169c80446b5aaa210ac35a46d3807e03443698182860b1a6418246f58b86488a379d1790ad91bae22185fc8c371ea439c861b0ab91b6e198935101f6301a28ad3f7278245e490a85148db31a842e186108daf0ddc2ad466f8a8e21a2311c687083917c619883de82b319b40ac86f70fe117862e1890a892718542494511a556144426284c71899164e21690b48b1f542ca87400f801e3ca479182511e4d161e34283448a234aac2888ca08aaf11648144511a556130c62b446997d60c7c594446197aa0c7c587443598160c7c5a443e987d227944de84b51399107e0dc819687db48a41f68f3502aa3b8a1f6c14f02923b4a1f4c3e9290226ca1f4c4c123fd0f9e4cf89a3098226b21efc6a3068d0ee634e834487630f6c8aa84e686c3168429a87d686b30f6ca379202861b2ce42d28b4085870ab4098418587223ee20a0c5c70add04b63178631025a06140a082c3061a0d64098832316290d661ac84b3097e45c4a72430d858618bc318814102620614096836114fe0c3425984bf22e2256a1b0c2c30c5e18c40a08131030a04b41b0908105d604b43178631030a050409882c306c242043f390030fd21f042848621198a0ec4a488cc6876318bc318813124d2191c31684d90ba20c9c18b82330486501c66085c725464f1c8a143618a1249a425984bf22e212841c4839913a24b5c121831d062e05f4a34435988ea4dea186d0810c620bae23a92fa85872c1c3178631028204c46478185025a191c31082eb0fd21f9c3e082c3064e0c5c9d282330a12524464e8c9f0ba2501c80a8c9b263a306a175c5090cd619a425984a106460e5c5388c9b2922169c64f42c382820614284812d2006191c310832314e2524464e84d9193d05060a08361179d05060c28141025a191c317857305860bac4c88129097e40043f487f10e721bdc1ac830d17d10d66a66810702b2056c56880d70542508415f91e50502074401b910e861b0b0c1758991097e050432390010fce1e243038bdb0fd21ea40c2850924d218bc1b7839717ce473c0f6839107120e641ac84a307960c349cb4359858606141758141132204a425f90010fe21bdc9348107022a056c017806b061b084c11642eb830a18bc9dd42c3830a0504096862f06520874a769171096627020c2c6310c5e143c09882eb0c5e18c40968141030a0c342878131076213fc323862d096e11bc84087e90fce400c3c4907b0a5e12b42578329065a0cac21582c30fbe0d6445d8061096e42043f487810ae64c3c1d68e571c325044aa480cd06de041c2b68569034a013c8dd43b197ce0c7c591430d830a326c0529466830b191c0c287e90cd619a42d38fff061a31344479480861b191c33584b72002223c4d94185828204b4186818506520ec425b89c0876306141b0c31f160d06160968141030a0c343c087a90c8e0d841d88a71191e11c41dc8e6d18360ddc24a8c9d257e0af458343b98f021ce40838495160e0a843ef8557057d0ec61b0812d0c6212dc2379081076229fc97d8a3a876312dc3c081890f26050409683b1096e42043f3878908de191c31889c1095e0b0c3ef853725f633121d8c46f17b62ecc1b6d2a709c60da61b783d924150d860a086310c5e0d8425b846f02622fa429b938b15a10d860988bce861b31341868c5b06c20c9c6348853273a31aa1b0c47520f6200457b940f0a6e31a2186c6310c5e04c4175cbc305ab0c7c57b421d86520a9c09484bf23c90616191824f0642006456841418cc205040c24189896e4d020a0c66103122e1c096821d1a1a1fa43c087ef16ea191c0a08b69096e4d045ae85c91716528c8e88b8d06de4c6a0a0c66103122e1c096821d1a1a1fa43e092690c5a18c431782d506de533408e811515760c7c5a88b8b05d608cc121913d005e0f640a042eb862e0b76193928c85ab19840c48b87043a191c8e88b8a84170dbca084189825a087468687e90f0219845ba862d261e2d74105818916d10876330862d043a0b545c38189872e062216ac66105aa061216cc50909460f1ca6642d58cc2169c5c6821d0c560a262e186a106cd08763308b75025a18b45b484b721021fa43c0820b16ba4c3c5c385a7171a4e145ae420f86de07b48e7420b88de12dc248836f06ee2e1c0c4c5690b8e061600c8a2706422d420b9c32115a1059e58d817082830ed41b6412d965a18bc318812d063e2fbc098c13114bd04ce21881890a2d04c69c69442825b04b46778131165a0c8ca388a96825b2cb46518661171e332c23a8647025a1f9c15081330d5d04c66658ca308ea191c09687e70cc22e3c59682a10d5e18bc09887e90f020dbc9538c6f02660e5c67741338a6e33ea098c4b7097e31bc9dd89e6825b328c3308b8f0c5e04b47fe84b3096e45c4637412da002279a093c1bf0a2d02a62e492a8814f18ec31682ea814b171c100928480f7018c1e592d680cb0374032400f801e3efc12c8f9a801f097412a8f988007)) (q (ReplayFast.packedGroup 6 0x109405a4fd58d060d2a7dfc31f14690a6621282989f371bb43a383809dc719347714f998992140425445119ff6129a1f4c51107d13e566898d0f1a1625046694f938cf218fc7c6c485090600ba2abc5c90aad3e160d590e29ecb10942fc844c9ec73e547c985811f19124e3c084929ebf19a43f487c1106209442db44cb8c96132a7a3cfff19fa32ec25a8c88835f3d1c0d481af1ec93d1e7c28f629e6b12dc82c4f298106434a557c0d924de44aa2dac3f10b691f161bb87c4953b2a745578ab324aa2a92793c42525cd3c8e7a380029e3b3fcc2fb8fd49e37347469285a11a253c6664684c319fd3c5e5528aaf0b422a7278ac03501ae05440374b6996ea2da2787c5c71e1e46b490a4f138c6218ec2cb4f11a9be18e44034ecd829a3b32787c56922f208142b84f0da35a4d2a785c1f903fe00ba2f7c59108c617ba784ccfd0986322207ec0fd2b093c1e23a84ac9e0b0ca43fd4f0396123c0618f8bd09dff2f8c77ac31f163d3b8e327864916f9046e42a865b1759044e089811b005d071e0d481c68db70ac436d47f583521fd203bc1bf00ed3b4e06f92b89d93034ca5d4eab8b7e52826f1c5531bc5102e2a9840a951f13245474d598b923562386c6a10e193a2e21190f29cff1644ac1445f8b82117a2b2c1e10ac939c6a8095149c8f00cc7f74439887245ba5a1c6651685388e2e1826e9673170459c41b5836a42ba68ac62b0c66179c2cd843d29822e6a14cc0dd0531215e25c885699670ac497f46078ca6181a424c50710910aae1559424989b0364898414982923bd25a2c4fd26b52d0e3248cb28a77140c29d4b41855e4f3259cc69926c1014e029907e838f03440e34b31835e52f2593c255297d2c3627a903085170a2c8ac4afd823a045475d4aeb86ee1304a754ad78a12046426891a495834ba4336497b8b9a4fca455c5c306cd222600c88878b92406a442c50920ed04c65868b450ca604c22a0c5350a821d3a0acc12902b11d8e35085bf29f50c360ee8e2c860b11bc32684c10cd634543f487e70fe21e043c487a32a92411425794510a3e01040d58145021a037c3739092854f0f5c86283d482630c141868b0d0a1e2d145938887110a04c45a08e7116861d8c57e847d09f6129484f914f00aa0e5c1c48aeb166222ac22184f7222206e407a8b390a2e3aec21f843b25e104c6586830d0a1e0c14442897b168a22245a190830c5e18c432f8ac102520a9c0988ad6854f0ca4153946a91130c3459384bd111122161868b2712f612f444284cf168631344448b40989b0c3459384bd20021fc43d1830d164e147c220844315d60e444658c4c91130c345a2852f0b9a391a442c30d164e25ec25e8b4515fa13743b18e2316811d8e237830d164e25ec25e87630a3e1e843c6905b24222b023b1c30d164e110c5758763061a2c9c2218aeb09fa19e48d54763861a17246264305861a2c342878b27168a2214444830516824db45a184bb21924a4429787e70fe217642eb85db0f121e8c73884d115fa11bca088d150ec6147a738c30d164e12ec94887f10f46147c1868b2709764a443f387890a5e176c2eb85d921922214444844315d6453c57e846f282234543b1c4ad1fda1d8c0d8430582860c34586850f164e2d144428889060a51845a184bb21924a4429787e90fce1fc414287810f121e8c72f8afd08de504468a95490a3e292c25781ad01da010406f8e710db9397e23e93ba860b2c345a2862d1cbe2bf473f8b4309b60c1273fc30d164e12d42f9888511124324a0892910a5e34541b787e90fe20a140d68dbf0f021e8c59881890a3e292c8444e5f861a143c27d862f09a2427c3a28389115613dc0dc851708ae10ec8394e47a82e3132711cc4d282e1b642e68441280121e62a3926110f216526f7c21b03d537662e4809f04dd0c361868b431b8f13544674dbd854e41c26d6c389094136662669170861b0c345a24a178b920d9a418d1cb0cd10c364188d67061a285c44386a306422b5c6ad8327037e0ccc4e0900b096629ca6c9c10706f1359e9468d63864e356e351834898b70bd41ef430d96820c342d38c5a9ab30e4c9234cc184324cb2650d3a704dd323e321927298b702945984c5786ee4d0498c855a9063118c34f86110d1a315c4188b4298af2c345a285c115d616fc5988c5709922bf41bb941098af1a348c44c4d942e0c8400c8ad6987b171c99d4c07948a3fe418b4bdb9f8a3cbc12a8fd096eb2dd468c85dd1a3d2dd62e885d71a2d2da668e8d250b9e348a372c1ad0dc92d762e18201279e3a7499d4b1b98b213144e7493d8ba224f484547d38fa617f253fc129059d298e7c58f7102963be2522c28d043d00861ed80210b6921a618f8a4490b7108c2254757807e0dfc3ab808c8d6b131c84046ad8216298a353c0610d69180e053859685a70a440df885b0342069407a860321ee0b4c322868329a6460435391410a6203a40b791dc8d4f0a4442d81bf0342534c8c086b3031e1a9a169c291037e216c0d0843f1476180c87b885b0342069407a86ad087e0cc442881270d4622ec347866110d218fc169834a94b32d1c529c31f1811267e08e849f2825180e42d81a1034a01a4031802710b606fc148843f133e1acc2f686a114a64a1c87286030b7e170491f83d0933f06fc21f86a3133e1464529c1bf0522063c19f82f70695) (q (ReplayFast.packedGroup 6 0x17348be9006a1771a84a7a80ca8bcb178c2f250b581724b3a857c339066e429a854c6450a5a21c2853c45708ce032a850d1670ffd048e0918c64867b090c135433b86760cf406550978a1218e444e84a2a127014c253508980ae514a2f2c5e501950ac683b82b0a107420c4b784bf15e5420e25b952496372c6c25b84bf137d41de17a9180a0e741cc65184c7139d41ce25d93d8a07706fc065503199b226c45fe446987b2297a21ac61f0a610ac659782b10b46169c21a8caf19e6346c17a90c9064e0d0a21ac2b1086a169c23446038a1218f4416839922f511a617a82191e1a11843018468886b0ac42d38f0d0869409e8138c9f097e278a813c4c70976272a805c31f13313fee32690030f1249fc2ba8f06826f0bd426b807f02f204dc7fd861f231e41cc88383b321893fee19b80689e2717347894fed897e12dc4da4f0f966e0c7c5fc42b1965e0ac271cc2f7082d2cbe17a841685630ac467585a519ce2c8c786831f17cd0ac61588b33056232a45978e389e0301fc08c84d12a052cbe15682ef0632344419390c885df05f40c782c919a10ac678785a5165e3c047878f0302ba14e410c866105ea19347f68ad3166e0c845098fbb11520ac490782ef064e03cc93384431cda2b9a301c6612192180c75d4fed8432198417a831f17f214bc4e086038b9a0c9c3014f019e1e169478084bb1fda3292780c5a51e022cba7f6c2f700fe552a780cf011f1a2cda780cf010432198418f8bf921923aec19385cd1e26390a7c9cad30642284a7c6c6491f193c3e19885a51e1a3c3a7c6c52f0bea4662787c2ad24ae0c64666817d05923292786c33105ea4d3a785c4b3200d3aee25d852e965f2cbc18f92c09c730c7c5fa4d998d1a128257ec72701412bae17f8416933f1d04a254945813e142c0d04933825251aa494c8ab0031249e11a9406924714b4251491d84e63e8a47fc14b0356439a476c21324b523760db819e90a314246cc811910a2067a00dc01b1fd9144600d85109017006c40548af80363e4a456c01b1f19014e00d80529153006c78541138036044a453c01b1e1d228600d8f0c913b006c57e489b8036267a379c01b0de5224600d8eba9103006c8d9487d8036524a43dc01b2a7121c600d930290db006c8bc486380364cda42ec01b2949212600d94408b5f006c2d7451580361452422c01b228520fe00d93709077006c87c483980364b5a416c01b25b9207e00d88489033006c71c481380365072407c01b2851202600d92148eb3006c8de473d8036450238fc01b21ed032e00d80ca8c3f006c805402f803600ba296c01b1ff5149e30c86d6890f17248d541a38fd20ae43ef415986ee2bac3098615240e156a09dd387246d030626280c0818700a424340c1a70e4bf205fd33d14bd02de31e8a5e80d30bfc1a1406781e604ea031d2f70275006e00d9031119d009e25988ce804b0d3c1bf4023897e056200dc01b00ce018ca83401b80ce018c11782f5003622bc934806900c6019c11681ed00460f4c01288ed072e249c06180c10e3e251443d85ed28d90096448848924d241dc42e40239072224481d88ed02164c9c39e87870e4623fa00dc2f500c6019c11681a3004a12cc81d92690d46228433587e70e82006c43688dd103e2274150917d20e1006e0d184590036008c81d811f017e02dc89280a104ce14b431084b3114219ac3f487390f52068c22c84630d4607b405f806900ce0d2429683270c4a190c2cd80270a4e21f444095271261149e993810b1059009e44d88a7268a22a2012d26900d2018c1e98067045a0bd4013801b08b200941d286430ace149c3519438804b1c7c351806900c60f4c1b78067045a07b405f80250c8a0e5c28094b31012437c0348067245e0b4c2cc8ba1123a1d644948922834724cc0d1883b05ea218c32790270fce1e2441f82ff101e193c259903b10da187c43841a39266068c0338063286220640338063107e40ec44e822f00ce018c17f8813021608b436c81ed040222b439d88a6907f01a403183d4903320ec17a883e834701a403181a307a9202605f913b24d1068e499864f204e1fa439c806900ce018c01380230036009481d880907a208b411783a503da081c17f91c1013e02a4285831f264e068c40c818f263d202681d89330c9e409c3f4873900ce018c116822f03da080417f9327064621140858808a04f01a403193770cd524ce8138933124d409e448806700c608b4100885d86462172499c06900ce018c013801b004a154c1ea83d1045a40eca5983a5013e02a42858b0d034121ee499865911220a8441c902710f6247c3d8846d0e7e4c9c083810b11da40ec181483b80ce018c11748358d0e0d2a416c839106a20ec986882ca0ff13ec8ca48318b4a20c2497c4df030524a698889288e3f01a4031871e9063192c2e78830923b24bc8e9891ca04f169c2d089329247409c491507780d2019c03183d5045a116410090c0a0df432c59850598b0215e489f503b899249a2818c4d524d140a62e785fc8a8314fc2a0501b8a6a16842ad50158a02551a532c05514c92286326864f114140062e2839d0a0e4a727f9c3932835040e081819e89a70e5c26790690d0a1a1c2694ff18a1212a22dac5b50bf93fbe316862f099e464a7f6c645247212740294937926e29c425b8a609faf17d42fd8fd6816b) (ReplayFast.packedGroup 6 0x12423380490db2012422b94170bc64d7c4294a939076214a2f1c0490b8642a42f14a49898212ec629484987864f92233c4670db1203e524819309ed0646015801d1092203c12081910195292631e938c82474d6409148bb8b7e1424a1d8397224e18e488e886c8bcb0c8c190813115922b2c56791cd15a101262f280490d4229249d8845726be0d222f2c8bb202a006402485e51f2522ee0248a930d3e118c1a488bb0c152a4e0248a9300322a9c54f832117f12a9e2d18aa695272a4c231869f14e612cc82e4a938092223c2c780191525163e2c785a3140d2a4e5498b6d0652316c2d18a3d15a52db68038c5b0b46177451e81309527018c37a4a3799ce131c4f44a1f971213045b64a07aab2434a2f2c5a318b5012602490150092281c2598ee10032018c81885e5285a0c8c18f8f6d097628da503c0631dc6006450389359e8624d2503c0630dea43043058441140e0c84194831f24ce2842503ca0723322b42503d1991ed91bd650f8321063e281a2f2c50927f2046469f81a484bf0c8c098404980921a7c231916b0092097c259845284bf0124231806327be2a4c6ad8327037e270419f840b036f2cdc6568c79105e27c20c4cb8f09822dca024d3850032018c81880490bc61a342f2888f0c16418485383c3042e08b4a6c93a6809319940318019206242349c2888f21263b8c33587e90f021db43d484dd0d420d2419381b703761bd430890470882515402481890ab240041ff825f1baa4df47ba4189a56a4afc0c48cb8a1531a84a89404980920c845de500180c640043278c51143a0c8456e5001a0022b1a849c06320621a842df95130bc5423644783e8a0c316643058217214d178e85d85e32315411e35090e906913e4e51e8f92a06302ec05c833f10a526465e784bf13211c0617f8700a017156424b5001946207c45cc4ee188b60e443f0914f2285390ea2f83fc9903062c0cf439d873a2b5262dca3f22f928b68468a2c98a3479ca254bfd95f60c8c7704b0b95860c7c5ab4afba2e2286255aca2d06422d5a551d3e3067d29e6539871b2249125e15e8496943f2ad41918a1e94eb042c262866b225a1fa42ac878124e128f618f83231479257e5a9831f15791b6e0798db888ff163c2d29166856308c416b822c826f0e3c85440638562444c0318137072e31f436d847f0b4a29d2391c39712bd11fe1588063072e444c09b8c7d0e4504de0319113056204dc2d2839718fa1b6c284820b099228fa105cd9908fe128209bc2b100c6444c105839718fa04dc25f832314f104de88982b100c60e5c63e8137174e19ac3f487e70f82400c191831f15622aa48ca8a42826f444c09b806305620c8c18f8aa317fa171c10093510316418256ac5090b8a4004a6881152125082e09b806322260ac41cb820b140627ec4fa89cb0bba3aec4f1895f899223ac6cc847f88fe12048af420b872e01fc26890570a9211fc823406380c6444c158895f0b4a082c36d8afa8417257c2d28063056204dc5858b3f041629d68be8a1506420bd42f88ad492bf018c8898aff0562444c0318b49161e082c391ca190642399c56c420b841631f209bd1130db60ac2031c95f028604dc2d282b100c62d0c4db866b0fce400c3918c7b190231442e884d91d760c9c62d8c668e47050c4db8b430cd61fa43c0832324e21c8c1b78a7518fb171c923406380c6257e09b831f0646169488982b10db6257c63e8e39147d31f6100910e8db74fcc330821924c210f4a608d1524c6390c87b4571821613148964137a2262e9c15881370ae21b6c2628323063e34a48c990308db7444c2b881371916320c9778c55097e14ba2b8c13700c7050c88982b10c8619842a3821927e6498468a93e3087a018ca608cc0826f402c191831f0ae2444c1588643026e258c8bd89988ae3444c1588c7d0b8e08042b8831f0736443c36d8998a017444c15886430cc2151c10c93f324c2345421e94c1234a44dc156900aa34b198410c92631c8545ee2e385050ed1257e4af820122f54656156915ca327192c33587e720061fa43e08781021649c4896836f03da15c42b685c70c762ac4554915d1485463e2e3913aa2fb2854190801915a945ee2e3857107361b6c4ca4a3f86460c7c00c8a3ea2f331f450c801922e30c8456c5167aa1231ac26389ba99b32bb409883db163931f6191831f0032290a59dcb3b18fa346c66c932513e9457e10181fb005d450e81f83cea25b19ac3f487810e724c2c15f50f78a8e198432192610b2e0edc89b4879a8c621e41e392850d1a1a14a31912d0a6121e6942868d0d0a518c29883bb10f136662b685710c723662450c5c711411b6e2e391ad29c243dc31686daa28302ec064846aa26f19849f194c100c653ca896c3bd10f142a62a383a32151449e00e83a320c2424e9e386430ad218e4319862d2125447608a94cca227441c158510f80fe0bec1184c1b898212dc60d510785ea42be9d890af155543e69168246a1ef20244368568a1e72efc25d8bc2a1df0efc1119260a1d31a8419393d5200d41862b8856b074621b27f6d0612471313e7f694fd189d26de8748c51097e26da874c4c5096e271a872c46d27751a562378695120e041c0908170a1a7277426089b4a19f0e2441c50cb89f21a3a862c3312455300688383d0954f2a9c1908c00a187042c59b50c18d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d498793310032151c3218371020604b47c6893482071a3433f863f2472040a0e8c175014a006483085470716125c017915f042607440f591bf2599125e0ba838b261e4cc41b780a5041600641d380630dea193c1b8853906460c7c24b857112a114e600c83a700c61bd43279091254e411458243a7874e28341908aca874f0c8c7df4371803219944aa83210646179456e420b82ea418405285470c86012403183970e4614249fd820b28c645e400c867f096607b40fd86f50a5a14443278107022a19ac15b87e90fce18fc39c9003025a4c9c49a81310ba2136475d832915990c96a1e915e83a340648df859882eb05d4575804903a20c940ba8caf173a018c5b890a9218212fc94894ff0fce132485d87410f1221ca192c17515d601240ba81d1064a3cd46ad8327138241745a441d182ea14142d285a703a20dc468086a31ab60c9c19983351a0e187c2e88f0b0a610dc60ba8aeb009205d419285a700c6313c6ad83271dc619ac3f3874113822e646568b3713e20a848384325864a356a0e8c04906e20744960437180c6169c4af81751ab62bac0248711064b1a8c28284c9212e178c5394181842642320bac04900c605d41928b9d171a2e8c8bc8ac3063e2d5c0c0807f06e20bfc5b5903106862eac193869516f106060318ac3063e2d5c5ca8987098e06045b5810b16e2402c89641818a122dc433587e90f820e9c0c08b80874f2dc433587e90f262de47fb920323320f645b1844101510c960ba804900c6169c2d28b8717262e4455e86a9063e2d4c192807f06e20bfc5b5834309822e64193869516ed0c9603185a71eea1afc5cc417582ea0c94327804900fe0bfc780822f068608241938b6d18a22ca457f8b490d2a2c3a1b8d3f927760e641c48481115223b2192c5a702ea193c031807f05fe3c041a1834b045e0c9c3438209064a048c0b38c51020e2c2457c8907166d0c963278ce9164633bca2582efa4da13620ecc52d277505d6327804902ea076467990a9098e40743f3874105de168c58c82a1064a32ba177c04902ea07648548cf3203a1f9c3c48741098e193c6818b19054232a40949423059d083613987fc83b305d42d385a5146e3ff43f390031a02419c68341d1863e2c620bac64f00920e9c0ec85390cd61fa43e0892503a2102c106817513f6272c29b938b08de11d44dd89d70a1206060c791ef22fe10dc1ec883b282a44f20bac049074e193c29c866b0fce1d040ec87e90f8224940e8820d054229d40ba8c5512e6444c62f41758542102c024850905de25cc1b8847d031e47bc8bf8437107605d4a23889d0c62207c0c043718c9e19ac3f387410ae63254192c12920e20b3c140866b0fe21e8c3f387892332148425880df03821f6a177c2a10c9e19ac3f387410fd21f040248cf7025a327c29b812920e24e2c167832708ea0824663837123de511c40f933e841b102c12783070092193c33587e70f121fa43e08131165225f41928b0f0ec250d458e820d060a2bfa106c12923de0f6482d84b10f7211dc8c341d18092193c33587e70e821fa439c87a90ae60834150831f144226646018bd514ea14dc5e4938b08f211d45f09001264e07cc0e8420d809225f456c8b0f043a2d220ecc049074e15cc3278d0919d627b42d48b33203a1edc150831f0fd21f9c86b8bf50f821d04654812905de41c4167832704120a04106827b0632076478985b6874f169c1d38a0718ba36d44ee4c5d8b4e0e9c3278a070cd61f9c3a0871121d20a8480187e90f0243dc7708c5d21a6444e0c784ff20e20c9ca238c91856a4c4a62ecc5d105e324287bcc65105e326a874cb2315f20c1458447118e220c7c5e28993105e2f42388c71112ed3b862d38a831f1a31e21d3c5a70c9e012429c866b0fce400c1d389eb20ce27c26dac5a71f1a27c21d3c64f0cd61f9c3c4874120061fa43c985a71b6a3b8415090d3025241c4167832704120e9c8f79447103e4cfc96643a7825212c41d392cd0b320c642e6817d0f9a41d466a50d3994e419c6564371a59a16642cd83170b9a14cc1b84ee18a12169c354813116462c247708ae70722027c905953707b23fdc58b4db58c9e19ac3f387890e82400c38882a1063e2f4409482cf041236d42cc85cd0f9a2fe26dacbd1074e12c2388cad31612087459b46a980323e4a29cd0270b4e042629c81088a8717443e6416785fe059a0e8c741025241c416781d10502083438886a90a8611dc357454d8a9a0ed41c38483298d05c60b8918522d21a1c0cf4d1b9a22168c68d45e3837e534c30f828d0bc521ce35181291b6a12bc1b3861d10e641c2860cb19105e32ba492c93922a2249285dc13d0d7a120495e4caf9952168c65750a9aa6227b20ddd2e3037650da849ccbd08ea338a846c24303d523b6476852ca0c3080c337453b8d4614ea79acf3518aa13144e5505d991632f44178a029dc32cdc2218ee1161140c65c684c116dd33ce67585a319e5400608382bd277a41fa5cec063172a168c5ce4fff898244820c8c83b03213dd65bb84bf13093d0e58784bf12f93b862e893fc9bab1ef42484dad98ea12dc6544b899652130457f48ed848623b25b5c06316de169c5b545ed886617b25b6cfff0b4e048a553c39726a9288e1c8841c8bc7166491285970776288a089c4d1094613446d6811288cf47d4aa48c988093) (ReplayFast.packedGroup 6 0x2641374a87915a16ba51cc31f147129a6a5a88671ed9295e5548a5714d21f645434f6780321414015818f262647b4395909b082e458c2f64f65863e29027a2cad728593cfe1cb94629e7b13fc015818f06d605041cd838b101221ec4098243037e0ccc9574f3594160c845644d9395fe525458147d9a8b6364c8fa4633963a525459042e18c864454319856f17360b843ec8d3e9d3b505c36c84331d393c262df8643234218cc9c9417382e6284255fd16d158e199c8e4945895732aec5618ab7157e04c47848ab89e4f0c9c8f54883837e14623edc0a50b8e190c44185e70fb536661cb84c91b313c760dc80ca972713045c94bbf8cca1a8c64a8e0f292a2c6a0cbc6a3177d013e0cf81a5009e065a78dccab19a6342c9018c38883b206420e43d590320f524abc9571e7d242e2df890a9e3327641ed89ac9e2730e466983db1a150f8e20a83e301953c2e3cf88669e1314f47844bc997d62ee45fa815917913c262e783db08864be24c8cf091321212600e8849178d31de9a18c769e13131c25d898e9963429c3054b7b99622dec32b8b9e9963196432d8cb09e0f4ce46344a71996e33e425a8c8492af29c426384bb12ad29c64ad84bf14e1301e1e783d3085a301a777cc9d097e2782770c4cf21093b5628588ad07ca44d493e819927124802153d0a5054d3b461cb8d9896db2db4624486590ca3b52747cc77098633b2705c39920fd37567688f3d1dde051c7b34db59e463d122bbc577063107ae26e81ea9a3740a485193149a0f14d42c24d03888229d25a7cb4f16a12e465ca85a517212f3e87984b709822f3a680c64f027533ce525852e998f170422d8391294d17feaa185fe995b26bc4df815913cd325679a8e8e98bf4e040cf4c5d93fa28042e88a0486cb0d9481a9332832f069405080b9032d31562d0941e98a319e48a24c0781ce11aa601cc890ba23232600d4ff19112dae5b58f1a97b716845004bd5825232ea5dfc67921952e66829822e96d7346c2d285a71a0d2a765b58a9c812f2da404b4b93898a279a1dbc3b7079d2de678c8a0496ef3c245004b6d86ee32225b5cb6917b52d5e1bb89bc96774f2c0cc83e522692c9e33d8d5b15472a8c0064add80322b72582c9fd1402421c5024afd97ea34444f68b95043a32a2579d351066215de92982e8868f0d1c2bb85791fb90d1e7d585751f6906ee0dd834695bb266c190896495470a445514acd806a00cc00147d38ba21f4a064c1bf024e032419f481f96d2207a55ac67909fe323a3d9c7b30cd12a0665684bf13e129d63d487c1211645943dc4a7388fa257c1ae84f6912346c44488870946f19343248b1294430e4483f49f7863e04c24e0c4ff031e0daa293c527291126ee1028510864b14dc8e8832523f5267e4cf87e6847345443dc913d04fe08e24dbc121020926ce7ff8af309762bda357c5370ab64fac357495f88fa4cba494c96f098225d2483c02b11db063c989489b823a04544364895919620fc0544875814a08042e3949b04d521ce11a889490932fcc09d8bb6903f179c7f347fd8b9e1baa3edc00d17351ef618f93d6864b07b41b783248c23429c3084711a30a1af40cf4539819e14e235fc67b12511ac633d914482b313040ac469f81c23d9208dc64d02351a563298f068d1b033c593437181be0dc22f6c6a314e5179627f91a68bc71a74540402b80564cc2170c68126f103f617080fc8773126c44d42f985f20ee22b8c4212a3515b602d91b680f7012c03d456384f23c9a0e6c0d7039914e601f9102892f00dc88d447f82aa1ac2230c0dd1c15072606e81c8883f26dc4fb4371884643d2192d01f10ea482a189c69f27a5095e12b8fc28417082c25b84c5131d082e4c684bf177d07ae1f48fe483cf01541d241d19a1a528c3f74175896614c41f4412d95fe0c7c5e4410186420c8c56c4049840208c200ec01d05fe05d403f806302e2044486d8514803b05d40f385050d460c4c080866502ea079c03187230cc6141400e8515262604b4105817503ce1c8c024810100c61a8c3328663003a1414989812d03a23cd47318b3b064a15b4299863b0a9607ac55a83a7126a1ef4840846127161f9c7fd8b1c864b14141018afd274d079e0e8810102ea01240319179235a538c6ac8c7d0a920dbc1cb880908fe4cc45b8866b0fd21f9c3c087891baa317c5b789bb18d650d462a41d182ea074428286a303ce0c4ea718633191d079e080866502ea074403187230cc6141400e8515262604b40f3820b831e0c4c0fd82b704150c4e2b686f30a9201e482b85291801082e32181fb0406158c45741e782ea0744391810100c61a8c3328663003a1414989812d1cc6079c82f831303d7145433f8c0703d61bcc03c822c83d7190c1018325274e0d9483141e782ea07442828723003a107c989412d8a2a19fc3518e630c860e6c4048567273244949e580a1045a1c9c27981e6803b1a8c731801d025907462d2810102ea01240318c5b040231f461e83971ff211fc11683cb0792179c7eb8f1c820305d40248063014a082c0e8810122f1074683080a5261e1414351812d023e4c4c89280a1017602e41a489b30e4d04b6015933115fa14148fe91248203082c0ba9061014a4c3c024866503a2518c90f81fb020200bc1da84dd07a60f3c42491410bd90406346812d020203dc0cf412d8056)) (q (ReplayFast.packedGroup 6 0x4024565c32710a515ae656856b0c9e2d4430ac615188d2a662f082908c172ef40608bcc8ad72d9c0608b7285230a442b582910032223c332860b12bf255419183211595182e14886a112be182c2e68f9c92bf00640b9844120950a464478a991ab6257c14881bf08160cfa2b5c56b15452b465c784bb16f92b2e56884c115950ade07b82b696a319a4a0f87ee969f02741374b4d9a1a1fa43d48323026214dc8fd8afb0c9217447af4b0b971e45cc67d4acf87b208e224ac37709292b1e0318b908b6b1fa43f787c10d7216d2560c4c7129a25f455fc7d502612ae62dd83f120952ade2e1860c954f30c460c4aa3965a2c0c0ac8af094f3110436c46fd9982483c6dc41bb85fe1a8c03f84d703750c2629b916d14e619a480985d123b21fa43f786fd0f821ae4a6b85fd0612074ca464a7393022c0c0608af094bb0c8c2a4495f94ba0c8c84145ef851e17ba0b9cf6d02e5220e27d8a728a9f13ec4af41818a9e06023fec54f0ff9134e7f784d28d0319f434086790a1e14c45cd8455110505c617f8170877304541dc4a2d8a0a067a2f7c43d0bdd15c61a8857083030acc0c04a118d4629e2369c1a90da501ee1c4807a941b28b45764a0b8a6e4eca30bca1114160564506461599f6056464345618a0a15846438c8b0a6e47ec39d90130f4e041c30a87911e72067c9f68c628ac30ddc2938ac10ac21fa425987b10cd217b439f861708820afc90e81070112449254bc4bb10cd2a2e27f8906950b0c7c5d94a6d9a1a1fa4293831f1785149e3d4852694d31f2c8f64a37910a28dc0be8b130cd20b2425d87f116421e8c3868a5b90ce2d2252bceef0976131c4e44a3fa71a145a306d27f0c1a465a516cb2902b22bfa515c5d10b6915ae191856a9137131c43cc443232d1cc635086be8b0f056409d864f171d15ae54b8a5b02b229b2293c3770a4d15264b38a3114b629b42628d0087470ddc2b041378c8619e423e909f168204da08bc099022d0b8616d8230820b10c42984103820a0b842a394630cde4a1433094e1074600642a490b70ffa0e2c321882d020620222a4c685071619842a386430e6220b408188091b72086c17943a38cc24f3c43c42e185c20e5c7c682e1154e00746cc8ed109660e8a28ac4c908690bb631c889b29990b8608282f505da171c63e8c3d235a152417080a685db04141768eab066242dc17a8a2b003a199411884172796003c4aa83a285db041417a83df00323b0c2c3856b0a2a0bb401580f3036a067a515d10f0209287e284811d034921b628493f48fb31f6409848458a0a48822bbc2ad0662423c82985768ffb0abc6f740a79a6653848d68da5014d1f6e526909e8a930cdc1989316871f1fbc35c8019071d0e8e00c866d0fde1ae41c7c7fd22f1066e1988da482cf4f2c0b34105803a04141c78aa7074615240cd8b5516161f6c18f8b4d16a22d6c94794588fb73d14436419b8b8e066a2a4caa70fb50e3e08285490746171c1c7801d108a28ac50f8b4f250a0c7c55c4a1f820a00741c78549108a2d5450f8b0a94570e8c2e3802b0a29287e33687f10f4621b418f8b4d10ce2d42436cab7157e2aea422c1050a920e8c2e3838f1e7a21144368189250a4c4450f49b78466132a436c105071e15241d18f3d108a007433687e70fe2400c3d1886d28162e3c4338b6690db2d844338b8a908b2dbc5d18b63171a2eac8e68b808a932a141d1c105071e006437a438f8c86141478486a3071e171c89d923514ad0e3e78486a3020a0074516838f064604c4a4a8ac6871f28aca4a8a3085c30e6c1c58844820b04145348a3f0b8e0b8461e9317067b031484c4105947e171c082819b9f1a0e3c1d1833d1515041608282e1147e29a40528c3d1ff231f42e3826f011230f411980a5003a193c33487e70e821fa43b6836f0336132c2a483fd07fe0f6c2218cc28a931f9c801940b1881066e2e3826f013230f4121867b0c9e190c09882a10a2a0e2ca70822b056a062c422863921660c9c0ce89b7059904161708a3f14d219ec2e38643014a30f413782431ff202640829235033605042a48845216621d2088c111033d066e1c5822b06822112082c5c7150a09bc04c8c3d014a007432786690fce1d04343819d03360d241a5832706220bfc8b38aa3028218e4436810502420b341508131266a2d22551d1670c9e19a43f4878106de4a346714a8b8a1220e4017849f19012a169e78e9d108129a651f802b1eea538251fc2e10c9e007400c8a69154e28fa534c2e10032193c00e86690fde1fc435c87a31d562a148bc831f06463db451a84c114d12a167558019003a2bec5428934947f45e433487ef0d723cfc3feca8b063e0c8c7b68a3f14821ff45194a8b826205cc79a87fd22f92a16098817328b23cd2533cd5b064e4a3449a42e185c23c242598aeb003a3b445df42e19e12141432182e10b8e44ec3b48a5795462e6a3ecc3231ec918ce1908ace85c336643518f09003a193c33387e90f261e0428282e114ae18cc19186a30a0a299ca4a8a8b14b61f645364a67950a299c6948aeb12c118ce0988d930c6652543ec8af094af295c1918b1d15da2bfc3ec813085c30b84351801d0c9e199c3f390031e123d9c5fe8fbf063e0c8c49a8fd7a81629027dfc131292a24d27c6c5090282226c94d4c31898230c2671cce3254e322a7bac5c710da) (q (ReplayFast.packedGroup 6 0x6641a193511b49119e108841183f208aa1f3c2431c090e5610c86610df9016604c81ff00f20e6408e8058855f00a4157821126dd0df6867885c8657027c2858e6d0656068204dc50b01360e521bdc50b1cda068407a93990aad0dd60dc851886a7077410343099a9e391a148ca491e0d059e5c9944e8047007401140c1aa76142c04f81a10b9203040b341118ba213643e98d030ffd01a60c581108047008c0348a8f004601a41c8802306120a443f4920b07b239b408387c1242e376411981ed227a186c098430980d2008c54780231bc60d4c429829106a61f6449a80230a162d3479985d106110d4e0118de30191025603e8094865b142c20893c8865703d49cc42919a1a19b4334864f15a101a60118069013e142c0d080c1004601a404f850b0b92059e137834305fe4e9a060c7cb242d01a6060801902ce1f648bc8069064e513449a406981820cac0348290865703040b3917900321f64011850b0cda0c242e8893486131fa43d4908b06de1fbc35c87c10f7217f41ec8441245e104a04ac09525a90a463328955064607ce49484c5098e2bda0c4c633141d059e9c280228183008c28580c1013e17245758ca08183008c060813b896611642f640c18816299a011c46702ce04ec01181f30312030455341899e0241ca060c4b30312193c33487e90ac232b426380c118dd07ce5788aa3165a28dc2638980804704ec1848489004623645788b6711b6193c623853723a240449c5835303de07cc82884791845008e184829108ce19b43f887a30276059c195832d10ce142433687e70e82093c5c7864f054233ec585853723a24e2c1b7846d1e02129c65182bd13ce1af4094802320e207247bb432d8cda1fa43e0824f16e22eac4a4831f1816348429b91d120224e2c1b9837b197a424c23c8acf23dd0cae33687f10f46296c59643098522119c33687e90f8204ec0b3824f15460c2446c8c1916ce460c327837506fa0c7c5de86150a6e40449c5846d08e211cc615846904710c2633687f10f46161c645886718dd04ee148846702760c2419584c709763c0419689a086d70c7c4c5432d9e0234343f786b9204e516452b432b9a1a1fa4184813b0fe21e8c3f387890e821ea4324832b10ce0cb49cd8b6105423c044d48c1d1d7604a482d82cf0962186423b943f0ab90cb6686832b05bb1f9c80182dc86570a4409d84890c920cac5768b6311aa234c621853723a240449c5804303de0d4c8288479183d0cae14881671a1a1fa4184813b0fe21e8c3e0864919e63c041f3832b23a20dac946432b9a1a1f9c3c487410c922e8c4fd82a1196a4324094832d06560b3c258904b2092416406f8a5487cf0a4468687e90612059c3e0864902622c3c8e890c906d70c9c30f43098276142468687e90f521f9c324829108ce0c24259836b07ce149c3578549273d149e7808a5687cf3c04a16436b8a122e3459482a10d5e33da184c467052204ec68687e720060c241f386930522119c09d830907ce15242938b8b05424a342a48d0d0fce2e2c28487890e8219241938f0113c232743038129198a0b3c0c780bf288e082418d836b267e10e4318859f262233c2293c54926550f9e68687f10dee19246178b8d19ee14dc1f3938b21ca278a1f3cb8d122e14dc8e890112716010c1b981ef193e0af4094802308f2056c06b856c8613119c1488d0d0fce400c59482dda81604c209dcd0d0fce1d043f786b90fd21924332829108ce0c2409d84b305ba131c26085270ac20f9ca2c89b88ac301fca8181070e0207b430d45278966459c81882ff00fe0a841a18f27286d0b7668687e905ba149c60d8c0e8a4f34343f4852718d2152668687ef0d721fa43e0864929510b76617852718d504ee30b830902ce119c2b5829102761a042a4939b05ba15846098d0d0fd21e0442448798fce400ca05484993522a0c612468185ba0a4468687e90f021a0460a89ab1506158461346819a1a1fa43e08649270e320c8e8861f8c9240440f6922f0a6e09ac1198ab8827734343f4861f1a1a1f9c80186490d0204ec349d40b18591a06a058c688c3f30bc9c38c6a8c2f0c2414884670ad6187c30b84c709820c7c4c6461f9a1a1f9c80186490aa60c7c5e4940b1091185e5368a848613059c127829108ce0c242b5c2ff05ba0d0a184ca0d061204c22a4c8971a19059e233860b05ba1524284856b0232059c436456b88ce15ac305c019126915ae1488467003215ac0b984c70c162b040b9460b86460c7c4a8456b82e615ac191831f146621e4521456b82e63cd437a856b205a28222b5c8790201152623380190a9115860c784ff0ac1152603484670a92119c2b5866512bd15ae14884670ad515262a48323154515ae2b581730c160c8418f86168c17154c5e4844314660c8c564456ba32e05ca2b0cc910631119e2b58d5b08ce13242f681bf08aa187c14685190056427c1c483c9115208b2233cd5b064e2bac28282910c160b747718a730cd2241c3f487e70f521d0423382bd23f6158462344678f022c6c30d8467057226fc5b9907118b1182e5758d5b064e4a34539831f0c1626722f4cda10bd2067a2b5c6a30522154c2e5856b06ce1324340456b9ab60c9c575928d14ba29ca148c2910d4215ac31b88aa8ad70a442b587310d421a4c49a456ba02a0a4614885c3111e2a64a0b85cd0ad6) (ReplayFast.packedGroup 6 0x4a943ff82330f821f7c3dc846d0fa6485c61f47d387b2207c5ff83db14be336a2ffc4d910061ae495294490bfe1f4a40fc31f16791f96552832316791dce59e8767063e2ffa3b3c2f506624d441ef818f0a1d187e25e861e8ec3497c3e646fd89ea52ba379c43120751af624f93988b0316048b5469396521684591463f92ee25e42d0897c8c2b12e425a89748b031a649aa85bf078e37222b0c56116690ebe30a8db4802f10ac2c083af24a2005c003951d0759188e04290fa8c07035c6ca8df48b0f17d48c38575281a1d8401187510b59156e81782d28aa317d422545119752008c5ca41838e0a1bec078897303050ba619182e8895b007480444a79a1a1fa43e0879307b64a3427184e7064e18640be94750635128e32e867085971954165926d20f51286100884a893b007492242ef8caa0bbc1654499803a47620fec20503fa00ba23bcacd00dd059e0b38b7888d30c7c4cd446780c2021c2138e1888a7097414943e38d0a188a196c1a5034203d48ee415d8772013e011866100460f8c027832d299a04740ae864508cd0cb601185530c6a40549fc8004809f008c10c832d07c64ebc1ad846908fa120424c849d07320efc41c84530a1208b40fc8019009d11a6011821907c64ebc322908906b6119e31b887087c718e4284889d094e0dbc84b84b30a664a02196c023065a18e41c8889d29990cb63228219065a18d431e847d07c61f82196c6370c8a0cb431f43e3a48639021dcc0630045092e0ee824b08c643e21d9c14d029e3bda125c01904950c3e18792f4804314dc80680210f2a1e5c3d5876f0ab617d49c8439586ee4afc0f686d9282e210471184410b9a08cc0449407233e0ffa1c7c5cf18a90e0e2378651096a1f342a488fd0ffe200440287810f1a1e8c49684ad0a4201043ee83a91f350ce6351864304890cde22c8a22846b259411a899a85d325fc59584c316010b9600e866885c7038475a8773049e0fbc9e541499dae2a54171814902a63b62171ca951d9a3b3a122c5c5201d081e7a08ef3028e3daa024c2f5042a190c0248207082e0912157c7e50205091617a8245215e0bd490881eb00c613741f486fd103d091617a8af305820e5c3498c7d220e179c12282e500c63ecc7f48fc30ece15fc397822f1f9e142471e84a1079a3f82122c24b0455012610a82f50422012411180790fca040c12284170432484417a83e909ba460440f42458fca1c8c1cb852d0a121444379850f01ea293a024c21524220bd4122804905d20b8c17a860305ea484446c84dd220e0aba174c2f5009208442a98489072e2e6417280631dfa3f0c7ec80391f9e036403886c30d921d1c39983831d920d344318f2c85cb484417a86bc855f0bd410c9211103d091610c821524220bd40248245055e0b8e031841703d50abe17a860324220bd41f484dd215e207a122c215072e41fc391850e842b0bd420b8004812b13fc9b54005812a001403c821505ea48441f484dd0a1e39dc330815d04320e54157882d067222bc27f82e8842b0bd404a918124220fa417a84dd042a018c7f2421585ea0fa426e881e812b001403c82f5012a0574416838f08ed025617a800500fa0d0c19b83390196154417a800500fa14241f18115042a08ac1a1833900ce50ac19b80cb00f2025423388a906fa0ecc21b83b8812b085417a80052422142411581ed07c60d0c19c8067066e0c9c57982450a1e12c404a94d303320b9454e421585ea001403e850907c601e41088215044614b4489833906620b8c0658115005e34cc2a884a321b611a22a8c43f1961128e908850905ea179c28780951676128c5b482e580c60b92251cfd11f8a3cbc7d082731b9d0f8e3228079073e084410383e2873f14b428883cb0945001617a954b00090e3e1cf850e86cb54344b2400585ea001411742e596860b7e1c78668840f18bc2c3400592260cc490882f505820b8c10383e909ba3bec7bd80051f1d081e48982e505be084419c8645040e047408a837d06ca127c9c483d0840f244c32282e505be0844284820700b214b4288863f07121542103c21105ea081c118491385ea0d0a1cac2f50729241e7898f9491b3105c1f448ab8a9622ac47548d3aa662802002c0051a95152e2e3854b03fa15ba455c639254614b2434d07923e9121e33c84fd090d21764548268909737640814849846650ca28ac5010a291bf632186fc8c07484430147d98cce1fbc35c8d1a8dfb198493182190a8e4fcc68a94ee8d7b15dc2ab46938cc2498c9fd82190a8e19fca7846818bba04c2319c51f12264bd2103c2071096287a318d3891689187e8ed90748c2f232c054836f07b24422293c3911196482c220852686d324f41b492f88c2b000c791825d1ea1180e2f8855685f30cc417c43e389460f2c253419b84da09bc0ee819a865b057430142e98c7250ac929936a812b0e4423e832d04220ba419b833910324dac0cc809507c5167e08e8e0a8b0f18e431e94ee873f494c0de84b0865b41fc23e84fb073e045401783e51daa13dc94a832d271210522b6d473092915ae23a910c8ac32d1c2d08b3c8aaf155c50d832115b5155e19188688a9342843e6452787b24672187c30f2035146659591531601131e6258377191912c627d847d26d511e615682ea88ef08649b44473a5da04c2234c26b04de0264296807b299a)))) (q (q (ReplayFast.packedGroup 6 0x72c384806c8143030c8738ef8804b04647d980251f620d7c7d780c301420eac1cb845d077e13bc153838513ba27942d3815d204d13be81582a688bb3ecc0128fb106be3ebc0618fab08ba26844e18443139638a400e89cc88bb12ac36d8f70879f26944d685a3134d0eae7d88faf01863ea484f83cf20423eb41f889a3070b14747c540a187560096244835f1f5e126c24f8fa901420fbc0128ef9078a3ecc7d584d1070a06c406184cf073a460407443859cae1ddc7d280e10bf6216a074c0532a2227ba029c5a317b500960618e1b1c3a036c01c95170d861b2c3a3877d004a0dfc1c28fab069a0d447d68fb3204a03a42ac8fb51f2e3f4c2c6805281430d7c7d780a10186133c26889ad003a3eca050c49f1f5211747d5842300c20fdc792804d1f1606647c38083035213bc0508ef889df06a406190e688bb133c268849f1f523ecc22e83f1267e3eb222ec0c3003a26b21afc45d09de0d7a279cfab07863be2277c3cd045d11761e4822e889f0074163442996623e1a20cd52f21f90eae1c8835fa13e143a145c43308d508a607986bc83bb459c5bb40f181aa34ec04640e387ee1b443bb87cf007a3e2412782551f2e0a2c7da40c39f16050c0618ef901c63dc40a681451f623d341e283cb008e0f347d58fa91f5e0d3c06f8fb301fa3e1c07881dd1e4a0fdc48880e70da61b5483e81e19f4a1df488c41dd81c63dc40a181451e9a030c77c8047029a3ec41e58fa9079a3ebc1e28fab069e037c07e8f8701e2020c21181ab00ba0774050c01b07de02847d98fa5045617ec1718263123907760418fb31f4a08ac2fd82e3089609dc13987751f4e3e8c37d81dd04c642e482a40fd81ea047c0cc84891e4a039e1fb875681c7050c92980c31df2050c7c380e31e9a03bc0a98fb107963ea41e683c51f5e3ecc7d580df069e3eac0308423003606f409f806301ce1c7c4058fa71b3e3e8a073cfab1f6a0d1c8c385f5244d038e0a186da818701ac06140bb878a3eaa033c7092511006e0f0801b01763e940338ef901c64784127825d04aa3e5c8ac8fa281c7019c07e401b80363ebc1f783f307ee3eb45268fa8819b0fbc1f9845c80cf038c792801b1f5e019c7d483f701ce3ec47c5851d1f4a033448886d50efa08a4227406780ce02e61df8faa80cf038c79280e71f62006c7d7835f1f52019c1f783f3149a3eb2033c01b1f5e108c7c580e31e4a039c7d880b906e21ddc3ba8e570d9e238c7a6841900120eac2558f7102c2019a20cc0e308523c921afcf8b01c63c9400d8faf019a0fdc01f83710eea1b3c04640e780363ebc06680e71f5610647928fa506be3ea41fb803f1f6617ec42d87750d9e10a21afc3cb06bd11867c3845d9cb63eb2214c0cd01191066071835f9df23e2c0618df500363ebc0738fab1f163e9421180cd017a1b2436587330efa0d7c226851b11e6049c7d3435f9f4a006c7d782298bf63eca061cf8b01863be2073c0e703c33c94071822e81d310942a840e7803602241e280e8803703940738f251df2078487e801b1f6a03947c58229035a0b4c7d3428b85163e8a173c1ad00ee3e9a114c6c70e1207847c580cd0389078607380fd9df23e2c05c814314c6054420c401b81ce3be40728f2500663e2c066801b00de030e0a18a6302a21b6c7a6401b81863eac2158fa504f2039c77c805b01ca3c940408f8b019a1b0400d876503523e1a061c0c307823ec2061c0cd01ce03947928f8b1df200cc38c80c30d861b3c7d280bb0d1a022c7d1824f22b1006e36186cf0d82006c7d48fa504f2039c77c805b01ca3c9401980811f16033407e84610eca3e9c0d58f71011a0fd47d684f5036a1a3418a8fa281fb10ac2148fab1f5a117492040c38d921ccc7d282790185006e7d2827901ce3be402d80e51e4a00cc0408f8b019a386c70e83bb1f5610ac1148fb10e321b0436484610eca1ccc7d381a903563e1c7b8801b0187114c7cb401b81ce006c0bd9252803703ec07380b921e203f4173888106be0784819801b09e6030a114c3bb1f5610ac7d2827901ce3be402d80e51e4a00cc0408f8b019a02e41149023052a374c78a814314c610660338f4c84533e2c07380b91c3638740d681a903563e9c7c38f710e2a461492984ef09e643ac0b2955b0aca08a21bdcd8f1b1a1a3a19bc09f0b92140c29d833706f50da629b809f083211041b44773915a4b64017443d8402040a1d8c06325190cf62cb859b087a45ba186cdd9061a485a163c7e5103e2ffc16386a1067a0cd419985c30c210cf642982c78fa61f941638d5b103e2ffc120831b031e0cf2163c7d31a32207c5ff87e50bce0ec405c80c7030e356c67a8945187e11ac22182c687631f4c68b8d5b076218f468e8d1910c60f6442543b18fa6207c5ff87e5062e0c64121818b01360ec461f409b8b92206404d889487631f4c40f8bff288e336c18c817d1a3a0ec468c42c7903e2ffc3e9818706361dcc7fc8b9f16d23ef47f582c7037a3e02431cd1d0fa6346440f8bff1282336ca23818f0c7a02523e9cd19103e2ffc3f28773173e0c9c19983351a3a19543e98d051a2e13643ff87c110c608cc96994d70a660f6468b8839187e0f6c66d802b1141218e61e87e49097207c5ff87e514be336ca028c3f1073206405447d39a3234743b98b9f0caa0c9c59e82a10fca345c5ba853709b2) (ReplayFast.packedGroup 6 0x30c00d8fa9007610c41e68ef91f66035c8918dcb068e1b04173876504e2032c0de88ff1ee100ee05c8fa9002a3eb47d783f101be3eac7d9803b1f0e06e405d885b0eee1dd472b875d03620f741a384df0d6500ee00a8fad1f5e030c01d81a90ef2033638490be817300547d680c3077a3ea41e08faf078a3be47d9951703c21b2a01dd1191f49005601d80b91e4a00541e080b91e4a3e2c00a816d007502e605c8fab1f1600ec0128f4d0d8a0f147c38ef90fea137c81f40b99f1603342018faf01be00947a680b91f5201040618061084603547c3808301de06a407887650dba1b8c378927881e310dc00d8271019606fc7d380e784ee3e9206ac0cd0812101c01d8e1b1c3a1a3c29588e8819b10dc01d802501aa1494066819e81ab0094474819f09fe0faa05cc1af1e4a00541e3803a807f0efc7d4403b807e3c9401d809f004a3d347d8803f1e4a00ec2028fa9091e3ee406a83a6807729347d48f8b004a3d347d880b91f0e03bc06190d10dce00ea06ac0b9007e3c947d880251e9a006c07384f109da03c406a848f1f5201442d740f181ce13b427880b9004a3d3400d8031008216bc7d440d5860e00947a680b91f0e030c06a40e7860e10dc05c8f87007e3c947d880251e9a030c9258fa90082123c06acf8b01de4a8474940b9807e3c947c584f5086e492c7d480b91f5e3ec406683ef161a00947a6848f00820d341b1837f1f561d4c3bb8370819b13d48f140b9807e3c9427a8592807f0094044803f1f0e4494474403f9f1600947a680151f6203bc0d4803b0dce1fdc01f8fa90e0a144c37d892e80771c1c0ce401581aa3be400a80251e9a02e40778f871f5e00ec06180cd02c903560128f4d017203b47b880ef1f0e01fc92940b9804a3d3401d80c301723be407390fc817300541df8015017203541f78a4c81ab3ebc7d58423004a3d3401d80f11f6602ee2fd8fa4817302ec7d780d5004a3d3401d80c31f5a0fcc04686d10dce043c00a80c3004a3d3401d8faf1f623eb41f981651df2035404686d50efa108422484b5226602e205dc0bb1df23ebc06a80251e9a00ec04480c308ee039e0bc87e281770f2c00acfaf1f52244436886e7018623ec77c80251e9a00ec0e58fb1002a1234073810d0176244436887531cae1b341fb808100c2071c1a78e8b03620e04352865703de1684152891e81cf00947a680ed01de3dc44648f86802b244436886e701aa00ec0738015021d072e48886d10dce035424790d1002a039a0e3c42307ee03c20d7c405149905e636190c7064604320b6c16d079a3be20b6cfab02da1b0436390d50e12030c1e38fa91f6655447da82e702f105b60128f151e9900fe0128f4d01de030c7d8816d21a200fc77c419d8352060e061817982323e920b6c0251e9a06a43fc8faf01ae11fc7d4851309be1fd208cc0dd038903461e18faa80db00e438c406787923be2032c68d1f4900fe1e48fa8804b105c061802500ca019c7d4806d02320fbc2018f25007e059477c83cd0786038c7d88fab1ee212ac068808d0da21bbc59888e91f0d0346032811900da100c79280d11f15059687e80cf220104667c5806500da10b400d846b02323c9406181651f620f3477c87e3049e3e9412e82551f2e092c7d1416580ce0094032806d085a006c235811902ca3eac06184b307a6038c7b884ab035623a47c38b310dda1bec92484df23c5059681084ff248206820b0c9b30a3104662f9806500da10b40338fa91c363874026819d299e0664207824f1f161a3c7c381a91f6618147d280831f6a037413c8aaf0d4e13ca036c0671f52009403680e31df200e47d680c302323c9487e80cf07ea440208cc06d02323ec40798165004a4bca08cc06d037a0194012806d01c6019c25983d3085e145a036cf71023201b47d8411980ca0f3477c80671f5223fc7c5406d9ee2019403684ab1f560f0c77c84b31f5a019c7d48025018614e4792819d033205e41f48677074219d2036cf711f5a019c7d48065018601b41e18fab28f61d6c3af86cf206e2cc47c381991f163c9401f80d1253d01b67b88fad1df2019c7d48039018614e479281991f163e1c837871880cf019406183c707920eec7d88ef91f56019c7b884ab20823eb420c947b1e4a1d7c81b81990851019e0328431037a145a032cfaf00ce01941c28fb080cf00947c5806701c601b47b840679df23ebc7c580671f52058408c8f2482c3037c061803321fa1b0c36386cf0e1202348e181c707de118208ccef900ca3ec47d781991f0e06a42be40679f160dbc032802500ce3dc41eb80e381e6011c0b0811e80cf019c77c806d80fe06ac0328fb11f5e009406191dd01ea438c0c18f8680cf3ebc0328fb10a3a037c061951700ce1b1a032cfaf0186006c036816d1f163be40328fab077a3ea47d995170d920a543998fa50bf6038c4798f251f4e013414c80a18e3e3ed2032c06d1f1605947b881ab02da3be402d8faf01be108c0508f87010603f470c8fa50036019413b8fb50e3e3e9a07ecef9018638d2050cef9018623a40dc8fad1c6a006c2338271019610fc7da82791f4901b67d7802501863e2c06f806d1f52028477c83c5008e3eac1a791dd01fa03cc7c381af1ee2060c0e240a1818601b47d4806b1f1623ec79281991f0e06a4050406d9f1601b41148f7080db0f2c77c80df0186)) (q (ReplayFast.packedGroup 6 0x4ae4ee89a510ce27b207ec12b02f225f409b897f02da25dc07e8164826f4ffc095c12b096604dc467801d12fd04de4c0817912fa04ac259813712f219442eb817b096625bc4ba88cf220905ee2f68441209d04de0bc897d13024b444bf810d227d04ae09b8dc70256260209bc97f003a26044bf817912fa04dc802417982f226040bd8dc7025505ee0bc898112fe05b44bb890b025505e64c0817912fe05b44bb890b280650b44bc801d02f505e626984cf02f225da095c183025505ee3409004825725f40c9896f12e218544ba812b02da05ec4bf412b87de11bc3298811101a25dc9878ff312f214cc2eb92f5026215241c188fd0ffe4eac09587810fbe0d4449682a900821d3a0c9c96f12e218544ba896d088604343b0418392de25c430a89750d42060c4bf819d08821b644a6832103250676908896912de25c430a865312ea1d8493385cd0652505c0c9c01912d5060e0b68977003a412c220916a82f7154c4b7897d12e2194c30a846f25a248444bc863f12d214d42eb92f511fa1ffc40087df0f6a0b14683417982da233c4bf416d8cca008c0b68979026214dc4c0849d03da3eea0b6c98112fe4d1c3f487c1026214dc00e864b202607b40b685dd0b6e08cc420931112f905b64bf894d0046018c68687e90f521f0409891fb03da0bd42bb8fbb12d621cc4bc4165803a1c8c4b8864d12da25d4a16813d8886413209bc981021b174409841018d46525409840fd81fa4c3c4bc864b0202199c3f786b907261714098850b1a350406a168723210503f62d285a712f24c3c4bb40fb9e3227f2078c33506910276454826f12a60274121802e81df0fa47ab40b7816e0c7204dc2410135039e2e8850b0b920da206ac65308de4812058c5d10bfd004e13681a10486004a050c1bf147501be9e5832c80db01b457d84a1014101b603780d500da0282037c06701aa2e2400e866d0fd21e4c57f80b1163a11c403740d5803a02c405086430cf61a8c1228cd9169219240338aff163a11c483586688177190c8c740b18142190c0588b29017604040cb85c7143102ee00e806715fe2c3c5a492db020e3ce2058c0b10142040c28d820122f102c605080bb0161034612083330635030e32184fd0b8a1da49a883310326030c43d838d0c61030e2e28205169d02ee2e286790c86356488a8018816302846ac8afa81432c3c0338aff01620c14594406780ce2ccc05084a122f1019e0338aed01422ca4445888d0aa6008c1608063161e12ec32692910fe21e8c5a48ebb219214848cc8a4b050a1b9422287650dbe1c0c38b90bf065e050c18582c9163a19e400240b9826200748e840a1814202e456b8f428173028459980231c723d0a050c0a1163a02e405d80631692030c239913e818719e409b84cd009102ee5a480a1163a019c05c810308fa140432280bb0ed2159c47540bb81422c7405c8b0f15862b6410e940912f902e6599802301422c744d880a1163a19e4428821481632ccc597802281432d2484087e90f26019c576813124062c3a037ccd909c5019e5a4801d1a1a1fa43e087a90c9204c40378067166501be547806d9ab245e2033c3251432378c8b8406588e20db2030c64b0f661612029c3a90a7e160a01fcb190ac100ee1488a70803700ec96883010d3a521c530910b0ce2006c31694e318c900ee63680250076008c632403b98da521c530843d290e3564530402598da009416a90c517850096634806318d64e6c637401b98ce31bc635801b262231b200dcc670b42175c32885e315ee0c9c18f85ff18d10056325801d05bd002e0058f8a80270c546d2400b8076002c7d880251e9a004c77c80350e321b1c38480b10305004e00a8fad0016109c7d5842100a5002e0098fa7035a00ec7d880151f5a021c0128f4d00163be401a80d701ce0192005c0131f4e006c00580e700cd002e01d8fb1002a3eb40128f4d001601847d5806d1f5e0efc7d4848f07e200fa036c06101a1019e0098fa7035a00547d680870eca1c0c0c1406580b61bfc38c405387863eba01fc0151f5a0d440128f4d0082030c1bf87550dd2043a00dc0dd1f49004e01d8fb1002a3eb4012801b037e00fc21887591f46004c7d4835100a63be40bd805b01ae01b436082950e9a1c7c7da862307c206a40d584df1f0e3dc40da80fb067604f2029c01b0142004c0df801b007e10c43ac8fa51f4609fc00a8fad0b623ea47d985f701a255442ba87ba802700fc03380251e9a00d40df801b007e10c43ac8fa300763ec438c86c30d9e004c0328f2480271b0c86386c10bbe00947a68035037e006c21887591f4600547d680c30e361c7c379824f1f6a484c138823b047a004c178403f80763ec40128f4d0186006c7d7851d0e3e3ed401f8ef9006a43fc2fc8fa4807f00ec7d88faf00361c7c7da80df007e3eac00a8fad06ae3ecc2fa91871cae1ddc769403f80361c7c7da81bf002a3eb421d87591f463e942fc8571007d00ee037803b004a3d340378fa9008200547d680b91f560d5c21380c30a3614a426a84d71f5e037c1f884490eee395c3a98fb303620e042b9855300a6117c1e7406f802a3eb405c8fab06ae109c03080251e9a030c00d83c707963ebc77c8fb301be00d403780fd0d8243541d683470e3e3e9c0d6827d1f46202c0de8d571ee100ee00a8fad01723eac2138061010e) (q (ReplayFast.packedGroup 6 0x1044cc8b3904fd014e4ca899d00a617744cb405384fe265402089990d3206c4259899d00a611048ad898f131a15241bb916b1325014e0bd80c9133a06c42598761131d01064ce85d70ca206c4259817b0192044440d881725ea1ffc4008803100a1e043c687b50d721e8c375804f131a263c496852108de41140299451008223f42a087df0b0a075c16290e08363233c13f417b9b8e09fa088c27f022205ec269899282f709fc142827f0222013c1808e28822303f44cb81b1133226344c78299132609fc08880c90d3605ec1b782a5096641a43158270854b41143bf90030a8626720bdc27f0d360a644c982710cfe4aea088c2991326146c13f811102f506c614c899304fe242c0d8817a853309fc14c8285933216841424299932e14dc4c6827f05fa03f44c1898f08de51dc3c388cf270a12cc9a0898a85234b4413f4285a5a2265213fc99b003a0a143f3900304fe26644ce8291133509fe13f85e10b861a8414c82850fce400c4ce899b019226443064299803a266a13fc27f01f90a46a058996850b2674686899a84ff0c8c4a84271864609c44a8417985320a443d4801d054a008c68691fb0fde07b413f85c3283e03f48628fbb0bba05e213fc2850a3609fa152c2850a360a9413fc01904fd0a96152843d01fa0a9414c801d0a36269418f8993094e1cc454589d2854b0a6400e80fd063e35642e1851b132634343f390030e621a84503860c8533007468687e72006502c14c80fd13da008c18f876713310a6600e8d0d0fce400ca0582850942258a148c649003a4c02142c321049e146c0bd427f826e254213ecf11020509c62828c8e80a7195c0294119835a0462125c397115509162d385fc847b2e845bd418183f2060211dc06d168d08d6351843484535564747421d80c634320d8c2010361074636c941708662d720e5c31f0191009e0e38b2b004e2ca40f784a1164641dc01141c7804e442c5944027826207bc0e58b230a6e071c5958229165a174401387ad0f7e1ae4a0f908b0b9228ac5724027804e071c59590850966072c591878503a22b94770801b26822c1a0e8c1ef038e2cac59681cb164608a407341c783962c8c01381ef0cca00740e385c903a22cb20e5c1ef014a2c9401381ef187a484411984cb1655009e0f780271646072c59580a5187a26dc59241cb83de009c5918111987a0804a4e40279576008c5958b07004e2cb4320869d0cb608a40888ae50a6e1744aaa8b15212a072c1878b24822307bc2e48507246a2cb406483290221009e1148b07004e087457242298aa617cc34992d116490876583801b08de196c0f78487162a4db407e8615025208743c584ae843b006c03281ee804f006c29b802718ad08168aa920280cb1e043c9806483df00640b941e19a1a1fa43c984e4838f2cac57281e1165a19240e3813083c3154c595806305ea223c73d8214838f2ca403181c70ba22cb20e5c36f099e427a0e3c5370cd216d405c40c981922f9c0e3817310ea12841808bec8193071c0e58bed0192178a0e5c023038f41dc0dcc1b924222fb20dec327293106e65f5806317d24e6c5f741b58d32116c8b541b18d3216020d7c9651436042c53541a980c631fa0cec5d10ec105968fb9434809f134402784cf01fa11a426487310966132426884cf009e28040b289ad13ca27344fe88670f3a400c2a18a0482cb013c26884cf0722059456a89ee82cb134426784c9072203f402789e5139a12cc0b289d90a4e060e191896482cb27f429b8a01140a3174329854323461ffc1ec87c123de482c11a874a819b060c4b2404f82ca13440ce80cd035e261c15684b31396193402781a913da00743338397099206c424d82c313ae0bac50141b18a1241fc4eb8379059106be26880cd033a12cc4e5864d035227b400e86670fd21ce41cb80fd0542142417681af03da0c8c15f8963020e152c4dd41af900e040a0d4c4b309a203340ce89cb0c9a0ee433387e90f260594011935102fa41d44d889d682cb13440ce80cd02c9067600e88bb09a2067426487312aa5067601184d103270bd473d804883070c8c07e404f89a2132406689e3009e22ec4ee404f89a2132400e80cd13c6060c02789de8307132426889e1003a270c32684b30cce1fa43e080cd13c6060c1ec87e113460f6c4e880fd23de539a0c1d35713cd033626484d1019a279c26484d1019a278425989c310f24a420bcc31f132904f610c8022819b134409e80cd139d04f606684b30c9a04f40bc84d10966007433387ef0d7203f4264831f0bfa11040bd89af0722232a0bdc0fd064600644a8417989a203340bc817a827b0074326813c82f727fc2e789f882f312cc00e864d0cce1fc43d18867019a13440bc89f1004603f418f8f0d133905e626484d1261e51e407e801906d5033626884b30c9205e400e86670fce400c066817b0a864bd44d4930f13e505ee1cb84d1096626844e485070b8a4c3c3ec89c6819b1924259801d0cce1f9c801878f0fe21e8c268817b104a208c80285212096176c06f80cc82f705ec2598649003a199c3f3900302f213442a187fb25ea0c9c0c189a913e628842a6810701fa0c8c18f873b12c2265c0f6887b0b922d3a0c1c4c90a1d05ee2598649003a199c3f3900309a227142a189ea82f319242598ae8819b1b9406686dc82cb266409bc31f01f9) (ReplayFast.packedGroup 6 0x72a0f2c7e90f5205ea0aec023043a1f9c801832303ca093c00c832124fe04c43ea85dd15b2057462d41e583ca008c127801900c60c8c0f783a702b23cd20f2c66503960c8c9c28abf0475072e1278019049e24d20d8cd891afe17e46c841af8396009a0c2c865040d059e149903904f5046e6d7826e818f00bc40994e880f70ecc0d8404b87ce0062022c22b0462000e0018225008a085c025834300fa40ec0638819076d012e02580030426085c022807b044a0d0c41a8387005e067c46e818b067d03e621b80ca808b000c03d82250446084c02290db0236105c9e5928501f2008c5038f571e5625743568a1281f3105c46793cb01f20ba479540959b02360c3474045906a105c86d826b04de01142878417115a0d0c46e87cb0129046e284811a800708941118ff90006436c135400382ce08940018023082e042400e8fe48007059c7fc807b044a088c4678003270a06140d78f591eaa3d4c7a482511e2d06be06f81af04ae3e7a001c1671ff201ec1128223119e4f2c001820d03ca037a106c00f1e5a3f3c7e191d704190796112918080070ebc7aa8f531e92000c50d80d30f79059e0b3822521b64f020b3cff900f6089411188cf148a087c1a28ec315560a3c08d86a312a60794157816683cb233c0b38023140e3d5c06f8fe482cf0b1c0b380f9835e03e20b3d2df03ba059c2eb8fa11f8a09447e8411b8952012c49140f992aa3d5a03dc225230208947ea90db106a01ec0238223069619f4351811b04de09ac04f81e31ff221d41be932923ba0e9407c858b180e1dcc287411b83ca088c157822504460d2c351820906860c9c08d81e500460a3412591dd140e00a412392de8497088c023837d03c6042496f41e5844a0d2c35188cf036b00642ab411b919e046c5178a1b15660a84165411b919e0abc01186a3036a2a7c546895d1426267c35a40f790aa046c65f407b808e18f40f280f7249e011c07b807b023d082e351851483c320ec18c41b19dd6055c7b741a98dae186424a41a381fa05b618f8040827709bc5348268824b11d40d84055824a2bac02a4125824a19940b0813b024605b40818323040224da0b6cd59064624da09dc023024a19940b0831f0ece2f3a092cf0100ab049402a81a3024a1c8c00e812500aa04ec54086a3202a52540b641a389661994084942d04fa0c8c100895682db27b425f8ca88277049452b8055052204ec25f824b04be29da09dc24b04be258202ac13b00aa06a452b8023003a05b425f864d08ea27fc334928d03c211e44cb416d8262008c18f8a7d17a504ee105813b0a6e008c02a801d273a05b4589831f14fa2f620b6c4bf0c9a05b44ed8669202611d40d1420b82764e74839413b8a6e0494259801d0276409c284815d20e62d0c686849d0fd21f9c3d486af057250b209dc5370cca0494259801d0a0204ec5d3866920261fa43f387a90d5e0ae411d413ba02a04960928c4f0046420c18f820b0cf60122092c665055e420c10083230b65015602a866507d22c6c09284f9096600749cd918919290156259909f072e015409d8883031e3c0c25f955280ab12cc84f8389094a04ec44180f506de015423e8645024a19e400e8023211620b444887ad0fde451a092c13b0966383c84f8397052204944ff84bf19710a4665384bf13d50496252909f110603d41c4836f00aa11f43228679003a008c686882d11221fa43d4818f02620c7c0928bfa827712cc8a7866502760fa2140c31f161106a664984bf13a9037e0838285007e042c0d480df003a0a042848cbb033e05f41488cfd0c3e338479c8a52852314240cf925305210a060d48509058e0a142d0819f02fa494c1408ced05233e6426485ed07920522140c2c70b4232ac142861f19a619e483f8215172e12f416385a1007e0dbc1c88c330a46110c3cf87a10eda0c7c3c683f917ee50d41ec91ef19a5084633c850e83b708442d381db173908461088ac702523292108c5a30b4a2b1c0edc129195d037e142803f021606a40838153028a054410881db00c6142406f84a505320a0206fc06305222e8401f828501be41fc15285a30b4a2b1c6758caf19a2452433542a5a0fe1424140c28507722b1c6738ca5199a48cc0cf40df877a0f1c1e58ee51dce108c06f83b9158e19ac15087e723d21d040d682cf0af20a0452a42918a12317a0edc211058e1424148829918be0b1c142850f08fa41fc16c83bd07963b9ca6e8ee501be108c2ba85791dda3b747fc81db1baa3b7c76d85fb2706070467e429986063fc48fc829885230b1c108828505220a947f882999dd23dec1128298854b0a941e5907f0a1d0a9617a8ef085231424929819e842355147cc839909921204296829100c608441638db905333ba47b983bf0af23dfa148c4c90a0242ec77486a3256d06a60d48c0118fe008c2d28c70850b03a44fa89e904e3169c16341d7821615b20daca29004628ba0d8c4bd116902de0c780b682f704c400e91fa822309cc0e991c480a716fc3219394808309fc4ce80410cba26544cb85dd0a7a09fc020865f130606c44ce898f01fa0a8432387cd0ffe1f7c237804f13190106148899500a6262c0eb8041133217044ce8651036212cc0bd80c90222142c34887ff100a1e8c28f8441036a264c53a8996836b2654029898b008226640da827e83af1734029898b132a))))) (q (q (q (ReplayFast.packedGroup 6 0x2043e38771010648c44f780850f8a26b2042c50b274e3762041c01313ca02248a5952c810327f489e9433010627ba020c0cd137a004c4f2804103da2104500808113de407c4d6837729162732040cc3d019901060668c3d019a26f44fe80fd13de14dc18f827f242e01044d685c306ee09b4044935c808327bc847898913fa14dc5028c5d0caa468a009c6a30026010455a80cc8083004c4858a01010a0202009c0850082004c1b7901511d6280423e8080802703f40098087031e05b2043c013008211f4042888311d5004e2828085135a276407d8013034202241fe876b0f223fdc4e64013810a03ec4ec808713de26b400989fd02fa066405187950f2e1eac3b787bf239e422c9c887b906ca17d47118a008147021407d84e713b10106043810713de141404289ad13fa26f41bb80a3011206840be804113b24efc836945a808314140518089034227bc04289ad137a0ddc043810713fa14dc07e818f140a010415180d51399028e04380852652079c4f789ad137a0ddc083851b014600ac97991dd023e3c8476580310399028e4d689d901f6390c9df408793fa27bc29b8085135a449404480ad0146021c4de83770082281404289ad137a03f415185050d46273423786532412509c0ba876b08820ffa043c505033e05f48928089010a021c4e680bf08fa551205fc9fd135a276407d847507fa458480640a38a0a067c0be9125011202144d689fd0cf63ce44ec80fb017e26f414480a2817f0ddc45f945a815b449404489fd13de14dc04289ad01fa0d9418f827f1e72102c07d84b326ba28447f88b56810b03f40098dd90305004e0668013020e021404f9124810b03f40b6867b010a1e9c3c889ad0026041c06686a313fa1414892819f1e72099c0be89d906ce516c4de401383da1a8c07e813704fe004c04287b10e7e1aac9938988802704dc13f867b019a140c3518012810b02144f789fd03da473c1b780cd135a4afc4de804f0bc2427c051c0811401021e1b78f98810b03340d1864322f5020e05282c680cb019430b879f22ed02064e689fd140a26b44ec80fb0409004e50b809f274d0046008801305ca004432488990022192432788b3063e004432582651e1a004432488c680271fa43e080bf032e24940098081018600444d880228103020c0438081010a028c9c284ff031e183c2ce8d5d0c5237346e18437288e1ca441d826327d1004e3f487930022020c04380ad01f243140118013120902b63f487930f8200440b280ad004505960418085120a028c49093c5119a403430c91f0815b1f048a890c5015903e63c98083010e03e40e2831f02c907163c988b7063e03e20cbc1970fd21f043b68011038a128402941c5911a20f42e38087010202146ac88d512720ff42dd836f0a7a07ba0cbc6430fd21e4c0418087032e230c35085bf09ce314445c4197863e190c008866504761fa418f86a109d61e4c041808709ce314443b4165a27222e207cc083010e03e205fc0bf0fd205940cb80110046248400884a102c9065e00880230f821db40438081010a16e42dd86191256065c351891b2296356446d419791320c7c46385c70c861e4c041808709d21ac448741658022008c3f487c1010e02140b285b912561f04042943304ca4c3c008810303da1f0404280870b7221843e091750eda1c940438081010a09842fc832307f621aa0b2c25f10b103e6437913910ed02fe3f487c1017e45443c980f91362213a07cc7e9017e030e3e09151015902fe3f480bf01f204c43f480bf0c861e4c42183230f9221640618915032e213a061c7930eda020c04380812296139c46880c3121103e63e08011010a132c8ba897b04c902fe490892b0022021c042914d043902b64fb88c0815713fc0d040a3917a0c7c43f4013a2722392008c0111b8e24fc449820d01460c9c0088505010e021418f88c5066a0cc4199894b1162195496989470b86004c39e80930e3e4642051cd5b002302fc07c81651296240407c80bf02ca021c041890d039623bc89c87930f3e1e543c68471038e028c00880ad015612d416886532612148434a93db112607143838e570dde0eb43ee857b281d072e05f80f902ca252c05f80f902ca224c4868083010e139c18f88c50f2e1efc04281ca838f03e405f8165121a020c04380851126071c477894b09ce1e5c3df831f118a072e39889470b7224fa0e3c10b098646320b2c8cf26da071c0e58165099e20820b2c1cb040e0c7c4678087099e22dc46f82f902ca227a103c8cf099e21ba0e5c60f119e12cc0418087010a44e4975879706de1efc0e5813122a2226443f85bd03df487c13241cb810e020c89c87970ede1e543c188cf09664bac1b7879908e21a74320808115060c7c40d82f91112205440e93a3229620ac41b8dbf104a14cca3b41c791ea21dc0e3887726da209c0e588e10d3a19ec307836683970c7c45c82f920ca228a0e3c31f117103e605f89191206071c18f80c905f2229447b88cf0966020c9f084db105102fe05f869d0c82072a05fc89303de24fc27f89191296020c0438019031e26c4068917f1162195405f8947292218a46e6938d01f102fe0c7894b0106021c04080850be6174410392d311ae0c9c04f80bf063610e478f420d91260c8c42f4207810e0204042909d229507be18f88c48397183c628415d82ba) (ReplayFast.packedGroup 6 0x191417a82170442037c01f821d058e088c8e0804501ea093c8bf81548447361c2bc8d7c843b39c43218641007e037c5d0912c82ab18a432082c71c4210cc0f081531cba15e470b41538c86190406c912b0d921ccc14e85a1256104d603186250c4218a432082210b360bcc1638e2108664372039c075002e3f543218645078235447348e8d01b244ac364873300e6362c11080451c56093c13a829280e739a489586c3218e00e402d86430c82037c2b981351b66051c076804101fa043c03183b9091a01cc4c241359cd21a2c11087111c560b0409a4075802e3f540b5807502aa34ac0a98d3082ab19148e080f31a5a0534698407582d6190c322814f02aa08848e0804501e6093c6d18d9d04ea01d20aac16b02ae05546bc416b8c86190432280410772313a03ac16b0e5e0a5403a912b029e36a20b5c0d90525005e7ea868b0c861a0c3228689002e54646a98e6b007203640b5837b044238bc13a91290d921ccc17f8e53008905ae0b5821b85fe3f520b5c01707823b046a981550c82015402040179faa1a2c34186891aa60f4c7358e911d4200e41a7821b06f6005c6db816b044208743619128843b39ac06c8ea10d16189431086450b3638bc1418ec7043a39348588e4f058203ac9c09312843b10cc85e421b9cd603643218645044205bc0228e2f2382093c89480eb0d86393c3678e4d0116098c6ba40179d42085c00b82211c5d005e0a38e6b01b246d43608e1301da005c88b8ec721da3a1a10bc6250c422562107c6430c8a0d7420083a4841b10cc103c28f0bd504d613a8135225108163208b6883df00e401b8dfe8247048c63b41eb8286354c3f18d7483bb303460485d1180907566a991e11ae907362f38b691cf9072e2618064838f13fc2e4809f07ca0e1c20d41c581c208da0d1c5d10f8620044264197814a30f442482c681a7034c2294191819236f464d418996a62b4c5ee8bc51326193c694418380463e4a09bc137063e2af46de8b08826f2fd45f8921917e501ce9c58355007201cc36081370a8a27aa08cc30111cd03ee07d832e81ff06b413b81190e1203fa0bbc54328b22b82061c2f501850406485810100d905b603180550cd903ee38b80fa80230044171416780221a9a0b2c0110ac5057e0088e14826f0044352412780221b8207fc0110db903ee00886de81f3004475a40ef887e049a061c5470c86198406180ef0ad219fc10c8cb324c20ed48af40ef8a8e4d3433080c321de18dc1c580f9073620b48d780630a8e190c1de902b01de457a061c0f900c6151c32186612726030ca3192850cde0e2c33f887126ce0ef41df80ef1012086c19e87fc81f3151c9a68e7b0cc2151c32193f30b2232cc1da80f9077e552a07cd15f28c503be07f923907da05dc02040cd89fe063c8bf8d591382171c61e92310402090c04c8a870add030e2518685250902fe0438188814f2c5c18f8bdc8147042c8964087864628e2042c08719ca233c5908085170a021c67284d509b6133c64c8ccb13b641946314085810a2c82043cb2126fe021c66a8d59010e10f466a4087804602163b38be480f301e412c825d1c6d01e66f982551bed01ae3418348808f35b471f82551cb9011686c91c0800701e41a1834b0cfa028c0018215008e029c296868300d60114259849f009e0f341e2807d010a3f3c7e58fc71f920d3c21185870e3e3f42042c3432086041c4739181010a021c7c88f6902be17ec37c80b50fe63b8c33540859fc23de400e80b50e3e021205acbd50a21021e19388e72302093c04385fb0476144415080b523d21adc69240b5802201740d58129016a32f48038cba810f004406e8f7d1fb601740d58423016a42b47f4827504e6002c7e18a450b120c4415b404580f20d2c00180a7008e0df2001c07906961a1435186870cfa239c8c0824f23ba03d44a28ca122fe012426e83e903d601140018fcd1f1e021c131800b01ba08ec7e081d5063e1c72056c28503ba163c11485a1058d021e2fd85f71fbe0a2c7f3407986961a8c473808700f2137407740798696029c3438078814f07e411581e312a5021e051834b06861a8c343867d11ce460404382150d76029c06f80790426104203cc079073d029e7c88f7d028a0104027802302123f92051c875187a08043b380a6810f0d0c1a586a30d0e19f44739181049e067c04380df0ae6012426e83e90f96000c7e68f8f1f82002c06e827302cd021e1a586a311ce07aa042c0851fa217ec7f140858bea17dc7e5408388623c72040c4430339010607e80410102020c23e831f04fe297c02787da810727f404089ad010628044ec94051409020e020801301fa0c7c398827e8103010407e8081278a05b2040c9fd010227bc29b8a01140a010407e804f0e8a273423686350a860124400945d131102060098d5915b9010606680410102356407d84ff005604dc476827e8103020404f850b00820f64195911e8103004c040804107b2234c07d84ff026e09fc0c7880f01a24e2438984dd07d22c12040c9ef01021ebc3c389bd0026279404189ad285e2732041c5c30a16027c650408180820f644de89fd072a26b4285809f1bb2083c88f4041819a02045008041046626f44fe808313de44f43e187ab072a4e144d640838b861a843b188a700521b643048457032238b2040c0410466033400989bd13ca)) (q (ReplayFast.packedGroup 6 0x38443e885911c0101de02882790ae600f400b82191cea01dc73e87b70f36164486a86cb1ce655dc00487d080a315cc01e80170432014203bc57300e50146a3f805100e716b401185a880a31e9471240479c0e088473a403d8432190400b8d4d0bf608ec07085730412190c01e804716e2008c2d48b950f4a19ac39787e70e821fb4a2540479aa2005c6a685fb0c86190434485ad1a1e1edc86a8d41044234d40698a6f077a09bc6a394b72962352201ec0170d161a0c3208645096614c47a340178c861904322801700e6011c01e80511a7a3544069822d00ee527c6aa85f71b5a343a03bc01700e600f40288d3d01a608b43218641003a343c2fb820d1aa901460238073007a0f4c00b80f50c86190432280511cd237dc72c855902aa1b243a88231045a01dc00e8d0f00f60bfc056407b8c820074163864316d617bc2eb8e6e80ef15cc03d4051802e08b400b803d01ea036403980710d921d4402380510ae6527c03b85f71c223a542ac807b803a16aa03bc5730b5a04f42d44051802e00f407a80d900e601c4364873309c2005c028820d1c21016e2d0827080a301cc3208643007e0c7c03980170462014401e80f501b201c436085df0222016c7fc910f05b605ac0a781571b2d016e1068e5080a3005c01e80f501b201cc03886c90ea21ccc02383d31c123a342ac807b00a2016c2fb8e7f1d89016e32186411a1e08fc0318ff91c9101462b9949f0b5217dc762403d808e01cc00b83bb007a38246a88e691d3e00dc89486c121aa01447568357189a461c2b98ec521da0482028d4b70802069201ec3bb039e014401e8ea300b604d406b8dd680b7005c0678073077603943218645007a3a9c7518051039e01ec03b80d900b600dc07480ff0862020c516846a81ff039432293990286377c24b86f31d01016e06c80e500b60eec03b86451c02109c07480351af64e640a18dd101fe1bcc6fe40cf807a3a8c02881cf002e01cc1dd807b00ee033c09a815f1c02357c01980e882bf033c7518077006e44a436186cf01d23ac46b640e98c861904626870f0ae639c410f84b9221e03a209ac01700e601ec03b8e5d1bee00dc3879131095615cc6d182e1043d00f602881cf002e01cc1dd807b00ee011c32186410c8a0fbc22c8451081a0f5406781a7007a39746fb803722623d1c2d08122807b033c01e8e011abe109c019815f189a09e413b85731c2243b46fe403d806e44a436186cf007a35b462685730aea17ac6bb4051839e005c02883ef080210347018e61026a35ba028c1cf002e01cc1dd807b00ee190c32281d501ca52dc0288e971c0639841d2803722520d3436086c721aa1c248c38eb3086611ac065851b034e405c6f041d5839e005c06781a51c0639846b790ab1a9e3ac20d2c68b0c8619141ae81a4839f005c03983bb00f601dc34586430c8a073c6a4835d296e10040d2c1e7034901de3128621051e165403b41cf839e34f421881d501ca1c6c23580cb049e146c69881c9037e350a0eac1cf1d460eec6a380171a6a34f403d86410c8a1a241378d2704ba3ac43688e57296215cc10f910f0b65073e1dd8d4706ae10c400b8d351a7a01ec03983ef081a349c01e86d11cae461ca588d550ae6081a0d6c5591ba1034e69a85591a8901e603c8d691abe09446b240778c82190c344828704d6007478b82051cde38441288e50808f0f0403d8073002e1a2429480770462011c143826b0359011e31086250b2a190c320868901a60b5c3798ff901ca09ac00e82c71e2e01e402385751aed034e31086250b2a034c0d6c641003a06d2069c68904de09ac07281e31ff2020c92c407b802e08b203bc06b0e3e0394169407380f6354c00b8e6b1c1a03641e08ea100e61904322852900ee137476382831c5e0a3437980e503d609746ba407b9d82354c039801700f639ac70680d9006e01c436086c321ae1b3ca908e2f051a383473586f301ca3ac46ba407b802e01ec1dd80f51aa639ac06c80710d861c2c36085df0ae601cc7068e6b056208b47fc8a451c9a073c12880d280f7005c2b9807307a638347358689056208b47fc8a4504d639340148ea30e360944ac283ef00f607520aac7191bad054e6018c84826b0c2401e40cf81b2033c6b440d383ea0442039ce6b1aa6005c70680d900e603d46f480710d921ccc1168e6b1d0e09dc31492c70e92034c726824f1aea0a1c42380e501060c62090ce091aa23a1474f8de701b209dc0d6807102be1b2421584270e663b1475692c7258a392207ac1ef1a8a010c69a40738776005c7068e871d42354c01b8e6b04ee37a40d68073084e3abca5b92771ae901ce6a98e6b01b2057a00bc01707763f5411086410c4218942cd8073058e179c03ace212a9d01ce7ea80170442188431280570776166c107801d0bce3a847578d531cd638bc7639523084e0364419401784363f54312862100e625647ea801700e6085c3208645044201d403182c704464704079813480eb3f5432080170c86088401f812100e6085c03a81ed0d1618a4322821d058e388411184332382011407980f5049e45fc6968da31b5207840a941219faa005c039807503da18943108641024205546a382210b3608a469b42178c86190410b80de82ab04840aa8e8903da189431086410442166c70f8229826a08742bc82c682ab07b434586430c82) (q (ReplayFast.packedGroup 6 0x3a3475b842502ca0fdc0088d72801f3b040038ec50c823a7c9ba8575089d002600380010c861a0c3208689001218249ba83cd0796086c019851b006a0a1401880370bee003c00b8ddc806f190c3208da31cba076c2ba82c6801f00c4000800f1b4e36ac6d8822504923672007c6410c860a140ed800f058e15d47444035800e3b1c6db8e6b1d723a846f4805d035609e434f80e108461df409340338436190432284dc8063001c0008e6f1d7a36ec73e8ded1d4a038421181ab044a53147194017800237946ef8ddb08460d3c2ba8227035a5032007c05d0bee09e4000868b0c8a03740d581671d361094008832c80130f1400040078002156c035400180d6000400384630d061a240778608800f53dc000c047000e005c000947f001e0024018803500e21b2439980330bf637a4717815104ea54ac07e40338d16190c34186410c8a379475c81510bee0104031802302ea4b2480389f08063001c00b8001001e0024322803d006237946c491c101e636c40d5814b0c0500c634586430d06191434485fb0bf237a41bd8e2f1d8e470402293a701e6024c6db92990e3e3a1a003cfd50c8208ec00b800128fe003c00486430d061914018827505ea0bfc1a4829b0a220c9c39782a1052a15fc8558071000e00d401c951f264e196439b8741059a37e46e88d791bba4ca4022832b2a9900c6a3f8e270d060bfc1a4803100e21b2436587330efa0a6c71e80b31c66113438f851b216900c63218645006200d401c8033006e35f470f8d611be2047c0cc8045128a3a9a000cd4105fe013469580011a8a003c0048d3704ea017c00b8d4d01c21914994803f1aaa109402883ef07e20fdc6a48d27295e1bf497984df1a5e03ac07994db1e5100fe01f86450c82015c64a8d5080af0024007804d1a56191434586430c821a2411684dd008a146c1278ca1012634c40e4871f1a85014601f800f001234dc13a80171a9a038422590cd0ef5013632080470c86013406f8d52809b00fc02394f9009a12cc00486430c4a18842cb8d530b9a14bc1dc8d10809b00fc0008d450c8219146a8848f00aa3222023c0092a0d00fe0078017007e3532000c0171a9a003c000803f8bf6354a000c00f007a015c01f8d27008e002469b8275002e353407086430c8a0a5c39686cf009a07e400083ef07e63a9c43e8d4880031a2401f80171a9a003c070803d1a4e015c02380091a6e09d414b872d0d9e1cd43be804d04da52140478f89084200046aa8d490ae64b12026c6430c8a52e41f78090808f190c127825506a634e201fcd53007e005c6a694b71a92108401e800f001234dc13a80e10c8619142fd9485052e0fbc397954d1cae0d6c6a38579296100fe01e8057001e190c127835304a634e201ec0090459003e00b8e651a7a51fc00786c70e12002401e803f020e3954023822d0c8a190402080fd0c8607b473583b900c626d47718c4f2259011e0b781631cd2368c7c28dd6807f005c7328d3d28fe00fc17f8e54807f00f432080411afe00d400786c70e121b0c863803f1b4603b408780471cd2191432084dd0a364a246eb4047896e122a01fd253299500f600786c30d9e050c72a803d1afe051c6d182f5027d00f60a186430c8a4ca401e8d69006624440468e5907de079a01ec1430c8a4bcc079807a801f190c322812f1cb242ac72380711bd637dc6b48035028635fc0229329013e079a004c009002e00f4732803f008e003c128804d1c89003e00b800f28fe002401e8eb9007e011c85586c90e660884732868900ee09ac7fc82b11d061d246f2403f802e39d401ec00f001200f40288073007e013617a8ff8807f01e4041803f05fe190c3208645050a037c6bd804d023e3744079814b1b3500fe00e86430c8200fc0f88d0f0bf6022c17d82db00f60a12045c01d0c82190c01f81f11a1e17ec2fa8e6f051e087c01482ff0c86190432280df25e635fa041ce6b1c1a0944726407380a200f400b800f28fe002434482f51ff209ac03b8e6b1c1a01cc726407b9b46052c6eb40778c86190400e8f1680e742ac13986c90e6654a2028c03d0012003c00b947f1caa37ec12d90ab0d921ccc72a829d1caa17e42f38e7c807b00241108e79003a19040e6400f801e08846a0400f8012354c00e86410c8634f400b8d4d0bf6343c4a1803f01c21a241188d3501a629bc0f8826f04d652dc7fc8d4905620b6c2108d431a5a09dc0d980f8801300246a98017001e00f400485730d123ae403b8ec70b223a841e88e7904420142007c03d0012005c039800f0b223ae4763807780ee38341108e7880ef00dc2fc827904b60aea007c01700e651fc109803d001215cc3218eb91d424dd41e884230b9a0dbca59912f1c1a00dc89486c10d86435438594b11d5e52dc8298e4d001e38c48d481f680e700246a9405184de3834a5b803722523abc7258d6a807b39ac004c03d0012088472a403d807a002469e80171cca15cc6fb95790d9208643a88072807b002469e80171cca036c2b986890bea39bc2c88e5d07a200f41108df72af200dc36191310d9e3984a5b8d6904de414c03c808a807b3954004c573002e00f400485f70bf63af42c880171d360f44a3f8047006e42ac89886c31d521b3ca5b8eb11ae1002601e8573002e0864028827900ee0884039947f0ae61edc3cd90d50d9601c48558009008e) (ReplayFast.packedGroup 6 0x459380451ab604ec04983370bd2000c015883b08aa111c0ba805b0066041c08581851baa2d2c11d8131158a54142fd87d680b7321460b8153141500ce00191f520fa1dfc313900310ae14445d68543174900ae0df833f001b0a341164001882e089411385e115d614146ad85e906021a8c75f833729a606fc00686a30a0a01f495b8327000217b40828235078620ec9b18033265247749a4802b0006016c00e928d00463c3a02dc01300ae0b1c5b48fb700b63d8c7c1814d1fe9016e02d903d07b6347a000c3c50b32198c000803380f6004c02b82c716d200cc02d80df016a2db479b403380663d8c0a28f8280f700749468023006631e486189f0800300048ee405780ae4aca02fca7900bd015ea4780571a1632ac001807b1a26142c04f804d2642343c2e8894105a20f640be80d1107101ee6558d13120e3c6c3cc880515961fea03cc5c10d4200f202bd48f00ae4acc0c7894480af01dc02b8ced166a01ec18f8bf7031e2214091807880f7010459a807b15164ac203bc6a100ed01ee02b8ced0e1a32ac25e807880af2cbc5cb86a30a0a342c59a82a12566015c6878d130caa356c19384d910021d0c166916913de04a465540799a1e30e42218d131a16067465540778b86017203ac31f166d01ce901800280e3142c04f93210cf6011c18b804b013501ae6ac8d1300d6041c736406b8cf6011c6468cff00d61ebc3c3892d197d01ae03581ed0e0101ae29b85530aba4e145b58f0d0181011e2e48503008d011602293a680c31f043d485371456422a02fc4c3021621a2000c0011fd901760008c5080af000418940518002221a027c0010ed101360009496809300045a04047800244ea022c00121bd00f6000868e805f4ffc01740398cb629fa017ca8f0a1e00bc8a784c9003200f49878039008900f68a784c900720e7401e809f003201160c181b4807b0e7401c914f009e08f41c884c90966331c0178019007a0f8c20a83d906920c9c0da866b00461fa43f387c10e8204da01ed14f099204cc01e403fa32e24d201ec47d0156100c89a402f813e17241c8907f038e167c08a811b005d00e61c893f9151e00de1088048806314f40b687ef0d720b0426585cf205220c40e9806101c200c201acaa115524c4455640339eb63d3c7ae8f4b1b823d82018c2370e39005e0858493225900468409556801f269444b89dc80131a8455b40038006371c28740078ff623e4a1740038012003c0538003010a008c17a800707be0c9c1d840078006003c0048011010e001a008c003004605b43f887a305ea018c0088027002e07b46ec8ae302b22bd48c08f010556219c58e40178006008c0f2816c8023000c011816d0fd21ea4031800f002207b418f91fb17bd0046001802302da1fc43d182f500c6003c6ec831f01922ec40ac8bc123023c04155886717c1003e33d8003001e008c19894990091003e0018085003a34343f39003001e0024666938f199d003e0048003001e000c78680230012333c00e8b7f010a00445128cd100aa411a008c003010a34343f390030012170c8338cd0801f3c3401186728013000c2508009017e014c9f8400980061284001801d010a02fc00c86a3020252549ee40038ba62c7c00181ed001233842e1826b063e2f8c350824101e21842004c003001e334c58f81ed0ba600442ac855500b63eec5c182a1063e2f8c0c08cdd057a325c04285d3001230a406a8c6100b20df425984c901023322008cb1f1e7602140078cd3001230a4008837718c2325c3298f01060e337405883271ab6332422182ab03390046042800f19a63bd45f1876719ba1f5c5c1400380063324351801122d20102008ccdd163e003c669800918520044630844703ad00460018cc9163e13240088f3a8007174c042800918522c7c00b8b83063e2f8c66e803119c2110c2e882a10066000c1a182ff192e0aac3b04003864e0d041778209045e01fc0014033963e0a848b4834900820c9c4998c9680632c7c5c1867b0ba6003c669800918520a2463092bf0f621cfc993810b111e010200bccdd001230a400b8ce108862c7c0078cd3010a0c7c5f194ad1e1a016a00bcb1f063e43145f140118d4617b40788e3a801f00042e985c7001230a477f867b03a2337467091151992110c1009231032e02243e3877107fe0dbc932400980222f8c0048ce1001e0c34a0b401180020024a4b8ce0801f0c8454440098012334c6ac85d28013174c04f85c904da172404f800900b602142858233001e2f8c1208cdd0a6e535c3e187ab00224c8420e40118b92027c1b793230abd003e183830d1a66166481f80a90776482a004ceff1bc602140738cdc800f283c0ae8b1680030004007800707864dd434486830c1201fc00486410c8a325420f8075044a39f472a85f71cf1003e000807f00121a2c34186410c8a05d2004c0070d061a243048009000e000432186250c421904322800f1d8201fc0718e771b1608942cb80de801f00040088227001d00460038001078a4dd40b4868b0c861a0c32086450d1239e406f80e30129003e00083c50796001c008800f1d8d00460038001078a4dd41e583cd02d2190c320864501be08940718075036235ec74c8d84801f00047508e911c1a08946e08e2e801300246f3800700123b147348ec10bee36cc02e8279000206ac00783bf0786)))) (q (q (ReplayFast.packedGroup 6 0x2445d80c30012316c0178014802f005c00440118012004400bc00f0e460182008c01100120abc10181fb0a5a003c00b8ee30012007402a86670fce400c3f786b90fd21ce415781ed072e00bc30594cd02e61bd48bc8107264e05dc0984017801222ec008c061001f0024005800f094200bc7718011000200940848afd0cd61f9c3f890030e821e8c095801700b6006c03a8f0510ce2d7a00dc00b0501005e00594ab03222e1a008cf010011003e0078aeb0942002c0d78017063e2c240088b36802f003c250800b17a22fe4008c1bd2191003e0318192801300ac2508031005600240058033140e18dc007850b1bb201e40f6801d0cda1fa43f390030022005c63c8c75281631ca008c0310066002c4f889dd02f227aa007c00b006200cc503803f002205b400d800f13d9006e008816d0fce400c019803f0fd2010c3e0800b0062281c004801b055a3c340298c7300464574638401b82da1fc43d1800b008a06e2008c03f001600c40198a0700221fa4026801b13da014c63a401b809a002c0188033140e00443f887a30fd200fc00d80530255006e00580310066281c00887f10f46006c4338c1080a71e040188009021647d45458002809b00cc01f800b0062281c00880430fe21e8c0d78045976a219c5fa4043863e002201fc00b006200ac00485c30d4201748c086d905ea53ec22b8a93063e0622019c001005500c601582ff003a050c127807f1dfa3f3c7c88df50c06036436480af251500ae0158053007d00ae00483230056007401884c100a61994798895515220bfc512918122f100c6019802b055e07b4004864f00a60c8c18f80a3003a182c0228a25006245e2015c01d005605b4004831f00a60114191804d0fce400c0198043281645e2026c0530c1500ae00493ad00660abc0f6805300120c8c5188a270056343426087e9002e44b44a781070099014e0298009126a01b41918e67146101b6019801d00da002432782af0cd207b43f4873906464c9c0858aeb12cd01b600493b500a700746b340338012002c9a980090066014c0dd800b2742002c41785d480c3002c7c94053801200cc0058a7d1479013603f8170806700240058019147900260298505009a128400489350cf60ce402781030ace2bac54593a700de5364019405380120134250860a801301342508053001200fe00c83a68013002401f4053801200fc004805300d90136004806d00162be459b804d00a7009c26082dd21010136004800b166e00fe03681310ba2358c256400980120004005800912162cdc00e8d0d0fce1e2457c8f93111e431402680fd15162af42628b090c0e000a004c027111e07cc00484a100a64ec4220803e8013460417a802700162cdc00887e720060024354405b80162ed454b8bd080b330ec4338d10808b04c419180191481010e35081d10b7e006402e8e63000606bc18f8a41146a291c8e68a3280670f44393843b06ea2112011c00b063e1d9c5fc400b8c6e008c00585531e020852012c6370511002e011800b02da1fa43c087a900c600940d483770dae0e8c30982bd017100960129077006605b43f390030ece2edc5dc940b17790096019800b004a05b43f487a900c627dca9a831f15e100964fb907702da1f9c801831f281601b2005c00b006641dc60a8025175e0c7c56f4025983219240b687eb055a068c609400ba0ee05b43f487c1004a002c64185371362000c8f88233211d002e012800b1362000a005c025055a0c1c0b687e90f821e4c3d480630016093c022805911e2321c29b908b07b647c40218373046608e418e847b27d901660b687ef0d721fa4031931100c23c3463d4045804a0ab40b687e90f52018c8fd8c8705d6314a012d07702da1fbc35c8063001619940968001004a01145819459026101160b687ef0d72018c83b812d0cca002c0008025063e2f34a2c8bc68067002c736800b0066008c0b687e9013e018c2e481072646186a01ac1870316027c2e492170236026a019c02302da1fa43d4800b1bb207b40bd400b804641dc0054031911e05e44ad400b8066008c00580311e1a3cca018c00b004605b43f4803100662ac43e08dc5280e08cc8478f32806300cc554800b8066008c005803500b63c34520400b8066008c031816d0fde1ae401880590bfa002c2e8817f1e1a0112018c033004605b43f487a900c615cc498803100690166005831f00b1016e18f800a80b3008c17a803302da1fa43e087a900c601642f88a47148247ec3a5954309310166019802302da1f9c8018c5b0c163c347eb4045863e291a005c02305ea00cc50e9311142a0864786800b141204c4011816d0fde1ae43f487c100c60b04a2b874b038a1262019c023064600cc02281310ba2173c59f8f0d12690116191806c80670c8c332823b004605b43f786b9260e091407087e906461f043d4813102f6249ca6a402b8c92193c5184029910641fa009cba9174a50145b240018002356428280bb03a2171c6e38013250a040c04b8b9a80270804000c6a30a0a0cdc6ad8001099201640df85ed020a0df42328e3b0eb200a401684a50a9e066442e400d9a46519465b40019ab60c9c3518ebf15d6000400e928d004606da000c6a31d7e141457585e100022c9c0228d5b0276024c0df80130a1a00340654013882e0c0402b8aeb00261a8c75f85050bc2) (ReplayFast.packedGroup 6 0xa6010817d0c020032010c07502fa0084017804d00fa337c83a4021855a01d40c5817d003a010c02b8021066201c2010c2ad00a647543cb87990f7e2014006804b01021d2c8ab8696803b01d4014804f0042012400e802b00ce019439580c68057013c0688003267e4c1421b9541147d00a601080490072010c02b800d0a6e0f6c9a8802b00160a8401880690ad5008603d817d009200e401f803b0086015c006802d004200c40f48358804300e40148061004100b61ed803f008200b401884bd25c9012601a8944808b01ec4a2401d803a01ec02289450071011600e804f00f6018c021805707de01d401d803f001a0174022836107b201fc030401d801a018c016804300ae012401c85c9003a00ec1c7800b0f0a00bc014806b15060102024c04307b601d4022c05700c614d401d803f00ba2dac97c4043808601ec0279351008a10dc001863d00ce019418c81fd018e026409d4045809e01ec068917f0196078441d93210c7a18ec15a82b306361cac1318003107e0502021c00112e500fe01d844300590076350805080370124089401195d6004200bc073001900460008dc7082e0bd402080831ab60c9c0df833300220074022907b0ffe1e0400b820b008647cc02a40119ab60c9c6e3841705ea0104191803f00360a8435b81290021020e6e3805e802f1a8c5978349020e1a8c8b48505033e371c02093810002449400b93cb029214a49e58107033e017c19980a1017a10ec69f83d0802f371c3518001002e017a040c04b0ba200e203fc009000500862388020800713dc001407b831e000a033c483000501962428002809f13fc001404789f6000a01ec6790005009e329856a802701e4033400b80fe007400580030002009c032800c8017022402784fd0b9219e4005809f008e09bc0e39217023607fc454824d115a0634062936a8017003404186790112013c27e85c9007a020402b8047001601ec0ca867909fa172401e854d002501ee27e880f003a44d49a884b1271211b4034804302c2104c1b780848017002c0408057003a0f643dc87bf100601ec9a89067008901ee1f2807a8107022402785c9003a020402b8063001a0e3c041400b8be6002a044c5f3001600040138443003a02240218055096a1d82044ce5f00aa0104043c4bd0ec1021629b849124121e0c14f81a2810301d411d80a5003a018c00680810107200c97a40818402171c3df9419286501960408043280a013c28d816100c90206a02802f009d01fe03a823a80fb012c01c8543001901ee0ca801280470094011921b00b101e603a805e80ef0c7c01940758d42170ca0b94fb0e3e0d22039c537046647c2009c5c901390016002801280af001402b406b800a01aa037c00503b901b600281b4808300140204069800a03da033c00514b1018e00282c680c30014263405f800a155a02ec00516d1016e0028cba80b300145eb4055800a2c42029c005182d013e0028aee809b0014610404b800a3122022c0051589010e0028b00807f0014559403b800a349201cc005189500ce0028c0c8063001465f402d800a33fa015c005175900a60028c8c804b00145dd4023800a2d6200fc005179500760028b4a803700145174015800a2ea2008c00514f500360028011000a0074622801b000600540008cf900460034020801f1a3e110c0928cb6803f001400680410036000c00a800119f204c435086bf00be3212006d169000a0074622801b002a000400186870d4201a4006801f02fa0094642886d01320762012c00519f2347c221848923aa1e4c3cf803b0a3d007e0028015000233e400e8c450d42347c22186870036000c0cf8885020e321401d8868801b001400d8003002a000400f802d0096031c193817d0019007600280150cf6008c16080c1003a0102011c005174a008c020935102fa0cc418380150002214c67c80050036000c68f8d23127632dc006861f05a2070c0e085d90bb603ea011c33100360bdc1ef850e803b001400d8003002a011c0178cf90396321200dc0050036005400084ff031e26c467c8ba50046007404c8cd714ca04c42f28117023a01046429065196d007600d8015003a02dc52f82431159007600280150036063c06880770e2613fc8bf8d1f000233e400e80571a4610dc0f08945188a4cfc22191112a820b1a011c4ff031e45fc39081df115a297c21b883b0342098c18d401d8036033400a401b800a004200bc0051bc64f9c02b4015800a4d92008c9f71809003e0028ba5175217445d6400b800a2d2c086823a801311f400140058012003c00284a10e460062002c00f0012001435090150d7d0016007867b00220004005833129320012005c00900220004005802f1dc63c04084866b0fe21e8c00a805919dd005600480110002002c0178f0102123b8c33587f10f4604ac37b87e70e82400c1278017281600545ca806719d632a415081290a3e00e415e813902b5005e0058d0919d2219c61a4015801600240088ee300023c04084866b0fce400c3f487930e7200bc007940b172a019c61b8ca9264e01cc083818f0051004600780090a1200bc00885cb009d0046004800f1cce3c04004802f0016004400a8abd00ce2b9c07e864f0886466a00ac009005e0044005945506462a6c4ae889b14a10046005920c801f002c008800f1f2500460088017001e)) (q (ReplayFast.packedGroup 4 0xda003c0750029000e0088013002201b4005800300ee000c005801100ba018c006853d271e1ffc3e085b7046630f402b9217001e0c7c00c911080030054005800f002a0004001831f019200cc00f80071ab20804052801900c618cc26187010081001e00a8003063e007c01980010192015c00e8025002e010417f8343064e001c02c401780ae0054001831f003e00740128377001e000406484c3002e49c200ec015013e142c6ec93a70b92027c17f80c103360d0a00cc0c908860092009c00500f1003e0078012802f1e04785401580be003e00880058032000e0008005008a01d40218057001a14dc002804f00f600749a88855002a0c9c00b800308da18f48ef831d04664a9400582a1001d005e00a8327000a01ec068800d003a0f6499f9305276e018c015862f0c72165200ac00d000a013c03d801d063218f4001802b07b24eac031400580ea00340138017000a007401093510029008602583db0086015c29b80210c3a0a7c27183190f320c9c402907a804f00144a24017800a251400e8005001a010c02b8537280a0134a0285f308ea194c03e87ff0f821f7c9b994d6800b010c02b801d02fa01d400b800b001a14dc01a800d000a0a8401094050ba20b44026402180960f6c013805a802f010c02b802100521e5c3df8017211d) (q (ReplayFast.packedGroup 1 0x15c29b831f00de008a004c00500be001c000802f000a002c00493bb00820c7c00780c900b200cc0378019010d004e000800312e60024023803d0036) (ReplayFast.packedGroup 0 0x2320044000802f0012001400980070006003402f800b28f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34297 : (runProg 6 (evenMask 217) (s34297,get4 s34297 0) p34297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h80 h84 h88 h90 h96 h100 h107 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),Z4901,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,(R Z5580 u127 127),Z1951,Z1951⟩,⟨(R (R Z2904 u54 54) u64 64),Z6374,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5286,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z5782 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6574,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4615 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5380 u90 90),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2386 126),(R Z5853 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4798 u90 90) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1735 u36 36),Z5485,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,(R Z6130 u28 28),Z2632,Z2632⟩,⟨Z3708,Z7286,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),Z5211,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z5723 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6422,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4334 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1239 57),(R Z5303 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z5800 u107 107),Z2183,Z2183⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6646 u116 116),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z493,(R Z4679 u117 117),Z493,Z493⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5396 u90 90) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5870 u117 117) u127 127),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3522,(R Z6938 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z4850 u107 107),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1757,(R Z5502 u127 127),Z1757,Z1757⟩,⟨Z2667,Z6188,Z2667,Z2667⟩,⟨Z3760,(R Z7530 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R Z5231 u117 117),Z1051,Z1051⟩,⟨Z2030,(R Z5746 u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6468,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4407 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5323 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2254,Z5817,Z2254,Z2254⟩,⟨Z3351,(R Z6694 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4719 u117 117) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1639 96),(R (R Z5412 u90 90) u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2522 57),(R Z5990 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3572,(R Z7077 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z765,(R Z4868 u107 107),Z765,Z765⟩,⟨(R u100 Z1849 100),Z5543,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z2812 126),Z6244,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3803,(R Z7648 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1099 u54 54),Z5270,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2072,Z5766,Z2072,Z2072⟩,⟨(R u121 Z3059 121),(R Z6510 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4559,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,(R (R Z5364 u90 90) u107 107),Z1379,Z1379⟩,⟨Z2313,Z5835,Z2313,Z2313⟩,⟨Z3390,(R Z6753 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z574,(R Z4780 u117 117),Z574,Z574⟩,⟨(R u65 Z1695 65),(R Z5460 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6050,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3649,(R Z7172 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R Z4885 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5563,Z1897,Z1897⟩,⟨Z2848,(R Z6326 u80 80),Z2848,Z2848⟩,⟨Z3837,(R (R Z7761 u28 28) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3982,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5194 u90 90),Z917,Z917⟩,⟨Z1960,Z5584,Z1960,Z1960⟩,⟨(R (R Z2926 u88 88) u116 116),Z6386,(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z247,(R (R Z4299 u90 90) u117 117),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6602,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z450,(R Z4635 u117 117),Z450,Z450⟩,⟨(R u30 Z1449 30),(R (R Z5384 u90 90) u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5857 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z629 78),Z4811,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u100 Z1740 100),Z5489,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2652,Z6150,Z2652,Z2652⟩,⟨Z3716,(R (R Z7351 u88 88) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5216,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6432,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4350,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1250 57),(R Z5307 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2188,(R Z5804 u107 107),Z2188,Z2188⟩,⟨Z3319,Z6654,Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z4690 u127 127),Z503,Z503⟩,⟨Z1566,(R Z5400 u90 90),Z1566,Z1566⟩,⟨(R u111 Z2485 111),Z5956,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3534,(R (R Z6990 u88 88) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z4855 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,Z5506,Z1779,Z1779⟩,⟨(R (R Z2689 u20 20) u36 36),Z6202,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3776,(R Z7589 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4219 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5258,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2052 u36 36),Z5750,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3019 57),Z6478,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4515,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R Z5329 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2279 100),Z5821,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,Z6713,Z3357,Z3357⟩⟩,⟨⟨Z550,(R Z4725 u127 127),Z550,Z550⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R (R Z5416 u90 90) u127 127),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96)⟩,⟨(R u121 Z2541 121),Z6006,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7085 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4872 u107 107) u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1857 100),Z5548,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 Z2818 126),Z6258,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R (R Z7690 u28 28) u88 88),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4270 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5274,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2076,(R Z5770 u117 117),Z2076,Z2076⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6518 u88 88),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4575 u117 117),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1388,(R Z5368 u90 90),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5839 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z6760,Z3417,Z3417⟩⟩,⟨⟨Z581,(R Z4784 u90 90),Z581,Z581⟩,⟨(R u65 Z1703 65),Z5466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),(R Z6058 u88 88),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3670,(R (R Z7192 u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),Z4889,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5568 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6342 u80 80) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3859,(R (R Z7768 u28 28) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3987 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R Z5201 u90 90),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1969,Z5711,Z1969,Z1969⟩,⟨(R (R Z2930 u88 88) u116 116),Z6398,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4306 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1175 71),(R Z5294 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5790 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6622 u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4651,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1484,(R (R Z5388 u90 90) u107 107),Z1484,Z1484⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z5861 u127 127),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3500,Z6893,Z3500,Z3500⟩⟩,⟨⟨Z637,Z4819,Z637,Z637⟩,⟨(R u100 Z1749 100),Z5494,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2658,Z6166,Z2658,Z2658⟩,⟨Z3733,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4034 u117 117),Z35,Z35⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5221 u127 127),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5737 u127 127),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2957 121),(R Z6444 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4363,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z5311 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2214 u47 47),(R Z5809 u107 107),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3324,(R Z6668 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z518,Z4699,Z518,Z518⟩,⟨(R u96 Z1580 96),(R (R Z5404 u90 90) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2506 u80 80),(R Z5970 u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3548,(R Z7038 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R Z4859 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z5534,Z1791,Z1791⟩,⟨Z2735,Z6214,Z2735,Z2735⟩,⟨Z3783,(R Z7593 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R u100 Z2057 100),(R Z5756 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3029 57),Z6490,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4539 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R Z5333 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 Z2283 100),Z5825,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3375,(R Z6737 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z557,Z4770,Z557,Z557⟩,⟨(R u1 Z1666 1),Z5424,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z6014,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R Z7107 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),Z4876,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5553 u107 107),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2827,(R Z6294 u80 80),Z2827,Z2827⟩,⟨Z3825,(R (R Z7696 u28 28) u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4278 u90 90) u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,(R Z5278 u107 107),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u116 116),(R Z6532 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4585 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R (R Z5372 u90 90) u127 127),Z1392,Z1392⟩,⟨(R u111 Z2332 111),(R Z5843 u117 117),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3427,(R (R Z6783 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4790 u90 90) u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1717,Z5471,Z1717,Z1717⟩,⟨(R Z2612 u116 116),Z6082,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3677,(R Z7217 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z882,(R Z4893 u127 127),Z882,Z882⟩,⟨Z1925,Z5572,Z1925,Z1925⟩,⟨(R (R Z2877 u117 117) u127 127),Z6350,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3863,(R Z7842 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3994,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R Z5205 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1974,(R Z5716 u127 127),Z1974,Z1974⟩,⟨(R u57 Z2945 57),(R Z6408 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4311 u90 90) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1206 u32 32),(R Z5299 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2164,(R (R Z5795 u107 107) u127 127),Z2164,Z2164⟩,⟨(R u126 Z3301 126),Z6632,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4667,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1496 u94 94),(R Z5392 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u111 (R Z2453 u107 107) 111) u127 127),Z5866,(R (R u111 (R Z2453 u107 107) 111) u127 127),(R (R u111 (R Z2453 u107 107) 111) u127 127)⟩,⟨Z3506,Z6897,Z3506,Z3506⟩⟩,⟨⟨(R u78 Z683 78),Z4823,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1753 100),(R Z5498 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),(R Z6176 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,(R Z7510 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5227,Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6452 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4391,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1293 30),(R Z5319 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2246,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2246,Z2246⟩,⟨Z3335,(R Z6682 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z540,(R Z4711 u117 117),Z540,Z540⟩,⟨(R u96 Z1585 96),(R (R Z5408 u90 90) u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2515 57),Z5982,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7048,Z3564,Z3564⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4864 u117 117),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1817 u107 107),Z5539,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6228 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3795,(R Z7621 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z87,(R Z4239 u117 117),Z87,Z87⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R u100 Z2067 100),(R (R Z5760 u107 107) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3033 57),(R Z6502 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4549 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R Z5337 u90 90),Z1373,Z1373⟩,⟨Z2287,Z5829,Z2287,Z2287⟩,⟨Z3384,(R Z6749 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z569 u28 28),Z4776,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1675 1),Z5429,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2576,Z6030,Z2576,Z2576⟩,⟨Z3642,(R (R Z7135 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z827 1),Z4881,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R (R Z5558 u107 107) u127 127),Z1871,Z1871⟩,⟨Z2833,(R (R Z6308 u80 80) u88 88),Z2833,Z2833⟩,⟨Z3829,(R (R Z7746 u28 28) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4286 u90 90),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1139 7),(R Z5282 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z5778 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4603 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),(R Z5376 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2377 126),(R Z5848 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R Z6808 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z597 u80 80),(R Z4794 u90 90),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1730,(R Z5478 u107 107),Z1730,Z1730⟩,⟨Z2623,(R Z6110 u80 80),Z2623,Z2623⟩,⟨Z3692,(R Z7252 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u84 Z891 84),(R Z4897 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5576 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z6360 u88 88),Z2888,Z2888⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z4902 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,(R Z5581 u117 117),Z1954,Z1954⟩,⟨Z2907,Z6378,Z2907,Z2907⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5287,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z5783 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6582,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1439 96),(R (R Z5381 u90 90) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u126 Z2388 126),Z5854,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z6886 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z621 u14 14),Z4799,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1736 u36 36),Z5486,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2634,(R Z6132 u28 28),Z2634,Z2634⟩,⟨Z3710,(R Z7292 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4013 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),Z5212,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R (R Z5724 u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6424,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4339,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),Z5304,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,(R (R Z5801 u107 107) u127 127),Z2185,Z2185⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6648 u116 116),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z496,Z4682,Z496,Z496⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5871 u117 117) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3527,(R Z6957 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4852,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1758,(R Z5503 u117 117),Z1758,Z1758⟩,⟨Z2668,(R Z6190 u88 88),Z2668,Z2668⟩,⟨Z3762,(R Z7568 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,Z5232,Z1054,Z1054⟩,⟨Z2044,(R Z5747 u117 117),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6472,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4411,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1353,(R Z5324 u90 90),Z1353,Z1353⟩,⟨Z2255,Z5818,Z2255,Z2255⟩,⟨Z3352,(R Z6696 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z546,Z4721,Z546,Z546⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R (R Z5413 u90 90) u117 117),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96)⟩,⟨(R u57 Z2524 57),Z5994,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,(R Z7078 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z776,(R Z4869 u107 107),Z776,Z776⟩,⟨(R u100 Z1851 100),Z5544,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2813 126),Z6246,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3805,(R (R Z7650 u28 28) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨(R u100 Z2073 100),(R Z5767 u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6512 u88 88),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4563,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R Z5365 u90 90),Z1384,Z1384⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5836 u127 127),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3412,(R Z6754 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z575,Z4781,Z575,Z575⟩,⟨(R u65 Z1698 65),Z5461,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2593,Z6052,Z2593,Z2593⟩,⟨Z3651,Z7175,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),Z4886,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5564,Z1899,Z1899⟩,⟨Z2857,(R Z6328 u80 80),Z2857,Z2857⟩,⟨Z3840,(R Z7762 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u20 20),(R Z5197 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1962,(R Z5585 u127 127),Z1962,Z1962⟩,⟨(R (R Z2927 u88 88) u116 116),Z6388,(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4301 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1171 71),(R Z5291 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,(R Z5787 u127 127),Z2140,Z2140⟩,⟨(R u126 Z3205 126),Z6608,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z456,Z4639,Z456,Z456⟩,⟨(R u30 Z1450 30),(R (R Z5385 u90 90) u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5858 u117 117),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3489,(R Z6890 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z631 78),Z4815,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u100 Z1741 100),(R Z5490 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,Z6154,Z2655,Z2655⟩,⟨Z3718,(R (R Z7413 u28 28) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5218 u117 117),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u7 Z1996 7),(R Z5731 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6434,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4351,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1251 57),(R Z5308 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,(R Z5805 u107 107),Z2198,Z2198⟩,⟨Z3321,Z6656,Z3321,Z3321⟩⟩,⟨⟨Z509,(R Z4691 u127 127),Z509,Z509⟩,⟨Z1571,(R Z5401 u90 90),Z1571,Z1571⟩,⟨(R u111 Z2486 111),Z5958,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3545,(R Z6997 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),Z4856,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u36 36),(R Z5507 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6206,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3778,(R Z7590 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4223,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5259 u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2053 u36 36),(R Z5752 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3020 57),Z6480,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4519 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1363 u28 28),(R Z5330 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R Z5822 u127 127),Z2280,Z2280⟩,⟨Z3359,Z6723,Z3359,Z3359⟩⟩,⟨⟨Z551,(R Z4731 u127 127),Z551,Z551⟩,⟨(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R (R Z5417 u90 90) u127 127),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96)⟩,⟨(R u121 Z2542 121),Z6008,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7093 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u32 32),(R Z4873 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1859 100),Z5549,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2821 u117 117),Z6268,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3821,(R (R Z7692 u28 28) u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,(R Z4271 u90 90),Z141,Z141⟩,⟨(R (R Z1124 u88 88) u94 94),Z5275,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2080,Z5771,Z2080,Z2080⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6526 u88 88) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4579,Z387,Z387⟩,⟨Z1389,(R (R Z5369 u90 90) u117 117),Z1389,Z1389⟩,⟨(R (R Z2321 u47 47) u61 61),Z5840,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3422,(R Z6762 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z582,(R Z4785 u90 90),Z582,Z582⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),(R Z6060 u88 88),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3671,(R Z7197 u80 80),Z3671,Z3671⟩⟩,⟨⟨Z859,(R Z4890 u117 117),Z859,Z859⟩,⟨(R (R Z1921 u69 69) u117 117),Z5569,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2874 u117 117),(R (R Z6344 u80 80) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3860,Z7790,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z5202 u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1971,(R Z5713 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z6400,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4307 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5295,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5792 u107 107) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6624 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z470,Z4655,Z470,Z470⟩,⟨Z1485,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1485,Z1485⟩,⟨(R (R u111 (R Z2450 u107 107) 111) u127 127),(R Z5862 u127 127),(R (R u111 (R Z2450 u107 107) 111) u127 127),(R (R u111 (R Z2450 u107 107) 111) u127 127)⟩,⟨Z3501,Z6894,Z3501,Z3501⟩⟩,⟨⟨Z641,Z4820,Z641,Z641⟩,⟨(R u100 Z1750 100),(R Z5495 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2659,Z6168,Z2659,Z2659⟩,⟨Z3735,(R (R Z7472 u80 80) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4035 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z5738,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6446,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4367 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R Z5312 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z5810 u107 107) u127 127),Z2242,Z2242⟩,⟨Z3326,Z6670,Z3326,Z3326⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨(R u96 Z1581 96),(R Z5405 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2507,(R Z5972 u80 80),Z2507,Z2507⟩,⟨Z3550,(R Z7042 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z4861,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1792 100),Z5535,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2738,Z6218,Z2738,Z2738⟩,⟨Z3784,(R (R Z7595 u28 28) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4235,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1078 30),Z5263,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2058,(R (R Z5757 u107 107) u117 117),Z2058,Z2058⟩,⟨(R u57 Z3030 57),Z6492,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4541,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,(R Z5334 u90 90),Z1368,Z1368⟩,⟨Z2284,Z5826,Z2284,Z2284⟩,⟨Z3376,(R Z6738 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z559,Z4773,Z559,Z559⟩,⟨(R u1 Z1668 1),Z5425,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z6022 u116 116),Z2560,Z2560⟩,⟨Z3635,(R Z7108 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),Z4877,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5555 u107 107) u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2828,(R Z6300 u80 80),Z2828,Z2828⟩,⟨Z3826,(R (R Z7721 u88 88) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4279 u90 90) u107 107),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),(R Z5279 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R Z5775 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3120,(R Z6542 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z415 65),(R Z4587 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R (R Z5373 u90 90) u107 107),Z1393,Z1393⟩,⟨(R u111 Z2334 111),Z5844,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3428,(R Z6788 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z594 u80 80),(R Z4791 u90 90),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1718,(R Z5472 u127 127),Z1718,Z1718⟩,⟨Z2613,Z6086,Z2613,Z2613⟩,⟨Z3689,Z7223,Z3689,Z3689⟩⟩,⟨⟨Z884,(R Z4894 u117 117),Z884,Z884⟩,⟨Z1928,(R Z5573 u117 117),Z1928,Z1928⟩,⟨Z2878,Z6354,Z2878,Z2878⟩,⟨Z3864,Z7845,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z5206 u90 90),Z958,Z958⟩,⟨Z1975,(R Z5718 u107 107),Z1975,Z1975⟩,⟨(R u57 Z2946 57),(R Z6410 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4326,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5300,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2166,(R Z5796 u107 107),Z2166,Z2166⟩,⟨(R u126 Z3302 126),Z6634,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,(R Z4671 u127 127),Z481,Z481⟩,⟨(R Z1497 u94 94),(R (R Z5393 u90 90) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,(R Z5867 u127 127),Z2454,Z2454⟩,⟨Z3517,(R Z6899 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z687 78),Z4824,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u100 Z1754 100),(R Z5499 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),Z6178,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R (R Z7520 u88 88) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5228,Z1046,Z1046⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5742 u127 127),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2962 121),(R Z6456 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4395,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1294 30),(R Z5320 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2248,(R Z5814 u107 107),Z2248,Z2248⟩,⟨Z3337,(R Z6684 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z541 u107 107),(R Z4713 u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1590,(R Z5409 u90 90),Z1590,Z1590⟩,⟨(R u57 Z2516 57),Z5984,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7049,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),Z4865,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1845 100),Z5540,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6230,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3799,Z7622,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4243,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5267 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2068 100),Z5761,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3034 57),(R Z6504 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4551 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z5338 u90 90),Z1375,Z1375⟩,⟨(R u100 Z2288 100),Z5830,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3385,Z6750,Z3385,Z3385⟩⟩,⟨⟨(R Z570 u28 28),Z4777,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1689 65),(R Z5430 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6032,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3644,(R Z7150 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R Z4882 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5559,Z1879,Z1879⟩,⟨Z2834,(R (R Z6310 u28 28) u80 80),Z2834,Z2834⟩,⟨Z3830,(R (R Z7752 u28 28) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4287 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u7 Z1141 7),(R Z5283 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R Z5779 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4607 u107 107) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1428 84),(R Z5377 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z6844 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4795 u90 90) u117 117),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1731,(R Z5479 u107 107),Z1731,Z1731⟩,⟨Z2625,Z6114,Z2625,Z2625⟩,⟨Z3694,(R Z7253 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u84 Z894 84),(R Z4898 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5577 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,(R Z6362 u28 28),Z2897,Z2897⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z4903 u127 127),Z909,Z909⟩,⟨Z1957,(R Z5582 u117 117),Z1957,Z1957⟩,⟨Z2912,Z6380,Z2912,Z2912⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4297 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5288 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5784 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z6586,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,Z4627,Z436,Z436⟩,⟨(R u84 Z1440 84),(R (R Z5382 u90 90) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5855,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨Z625,Z4807,Z625,Z625⟩,⟨(R Z1738 u36 36),(R Z5487 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2635,Z6138,Z2635,Z2635⟩,⟨Z3712,(R Z7294 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4015 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),Z5214,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),(R Z5728 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4343,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1244 57),Z5305,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2186,(R Z5802 u107 107),Z2186,Z2186⟩,⟨Z3317,Z6650,Z3317,Z3317⟩⟩,⟨⟨Z499,Z4683,Z499,Z499⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),(R Z5398 u90 90),(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨(R u111 Z2481 111),(R Z5872 u127 127),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3528,(R Z6961 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4853,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1763,(R Z5504 u117 117),Z1763,Z1763⟩,⟨Z2671,(R Z6192 u88 88),Z2671,Z2671⟩,⟨Z3763,(R (R Z7578 u28 28) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4214,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u69 69),Z5233,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2045,(R Z5748 u117 117),Z2045,Z2045⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6474,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4415,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R Z5325 u90 90),Z1355,Z1355⟩,⟨Z2258,(R Z5819 u117 117),Z2258,Z2258⟩,⟨Z3353,Z6698,Z3353,Z3353⟩⟩,⟨⟨Z547,Z4722,Z547,Z547⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u57 Z2525 57),Z5998,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3579,Z7083,Z3579,Z3579⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4870 u107 107),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1853 100),Z5545,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2815 126),Z6248,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,(R Z7651 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4258 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,Z5272,Z1112,Z1112⟩,⟨(R u100 Z2074 100),Z5768,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3071,(R Z6514 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z4567,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R Z5366 u90 90),Z1385,Z1385⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5837 u127 127),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3413,Z6757,Z3413,Z3413⟩⟩,⟨⟨Z576,Z4782,Z576,Z576⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6054,Z2596,Z2596⟩,⟨Z3661,(R Z7189 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),Z4887,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5565 u127 127),Z1902,Z1902⟩,⟨Z2858,(R Z6330 u80 80),Z2858,Z2858⟩,⟨Z3854,(R (R Z7764 u28 28) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3985 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),(R Z5198 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,(R Z5586 u127 127),Z1963,Z1963⟩,⟨(R Z2928 u88 88),(R Z6394 u116 116),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4303 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z5788 u127 127),Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6614,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4643,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1461,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1461,Z1461⟩,⟨(R u111 Z2429 111),(R (R Z5859 u117 117) u127 127),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3495,(R Z6891 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z632 78),Z4816,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1744,Z5491,Z1744,Z1744⟩,⟨Z2656,(R Z6162 u116 116),Z2656,Z2656⟩,⟨Z3719,(R (R Z7421 u80 80) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5219,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u71 Z2007 71),(R Z5734 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6436,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4358,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1274 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2210 u47 47),(R (R Z5806 u107 107) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3322,Z6658,Z3322,Z3322⟩⟩,⟨⟨Z514,(R Z4695 u117 117),Z514,Z514⟩,⟨Z1572,(R (R Z5402 u90 90) u127 127),Z1572,Z1572⟩,⟨Z2491,Z5962,Z2491,Z2491⟩,⟨Z3546,(R (R Z6999 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),Z4857,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u36 36),(R Z5508 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6208,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3780,(R Z7591 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5260,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2055 u36 36),(R Z5754 u107 107),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3021 57),(R Z6486 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4531,Z334,Z334⟩,⟨(R Z1364 u28 28),(R (R Z5331 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2281,Z5823,Z2281,Z2281⟩,⟨Z3372,Z6731,Z3372,Z3372⟩⟩,⟨⟨Z553,(R Z4768 u90 90),Z553,Z553⟩,⟨Z1659,Z5420,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6010,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7097 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4874 u107 107),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u100 Z1862 100),(R Z5550 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2825,Z6270,Z2825,Z2825⟩,⟨Z3823,(R (R Z7693 u28 28) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4274 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5276 u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6528 u88 88) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5370 u90 90),Z1390,Z1390⟩,⟨(R u111 Z2323 111),Z5841,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3424,Z6763,Z3424,Z3424⟩⟩,⟨⟨Z587,(R Z4788 u90 90),Z587,Z587⟩,⟨Z1706,Z5468,Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z6074,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3672,(R Z7198 u80 80),Z3672,Z3672⟩⟩,⟨⟨Z864,Z4891,Z864,Z864⟩,⟨(R (R Z1923 u69 69) u117 117),Z5570,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6346 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3861,(R Z7821 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3991,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z948 84),(R Z5203 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1972,Z5714,Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z6404,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4309 u90 90) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5296,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5793 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6626,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4659 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1487,(R Z5390 u90 90),Z1487,Z1487⟩,⟨(R (R u111 Z2451 111) u127 127),(R Z5863 u117 117),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩,⟨⟨Z644,Z4821,Z644,Z644⟩,⟨(R u100 Z1751 100),Z5496,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2660 u116 116),Z6172,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3737,(R (R Z7488 u80 80) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5225,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5739 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4382,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5313 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R (R Z5811 u107 107) u117 117),Z2243,Z2243⟩,⟨Z3328,Z6672,Z3328,Z3328⟩⟩,⟨⟨Z522,Z4703,Z522,Z522⟩,⟨(R u96 Z1582 96),(R Z5406 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2509 57),Z5974,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,(R Z7043 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),Z4862,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1794 100),Z5536,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6220,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3787,(R Z7596 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4237 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5264 u117 117),Z1079,Z1079⟩,⟨(R u100 Z2061 100),(R Z5758 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3031 57),(R (R Z6494 u28 28) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4543,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,(R Z5335 u90 90),Z1370,Z1370⟩,⟨(R u100 Z2285 100),(R Z5827 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3380,Z6743,Z3380,Z3380⟩⟩,⟨⟨Z561,Z4774,Z561,Z561⟩,⟨(R u1 Z1669 1),(R Z5427 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2564,Z6026,Z2564,Z2564⟩,⟨Z3637,(R (R Z7118 u28 28) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z823 1),(R Z4879 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5556 u107 107),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2829,(R Z6304 u80 80),Z2829,Z2829⟩,⟨Z3827,(R Z7723 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4282 u90 90),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R Z5280 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3121 u116 116),(R Z6550 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4591 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5374 u90 90),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u111 Z2336 111),Z5845,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3430,(R Z6789 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z595 u80 80),(R Z4792 u90 90),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1720,(R Z5474 u107 107),Z1720,Z1720⟩,⟨Z2619,(R Z6094 u116 116),Z2619,Z2619⟩,⟨Z3690,(R Z7244 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R Z885 u20 20),Z4895,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z5574,Z1931,Z1931⟩,⟨Z2884,Z6356,Z2884,Z2884⟩,⟨Z3866,(R Z7851 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5207 u90 90) u127 127),Z961,Z961⟩,⟨Z1976,(R (R Z5721 u107 107) u117 117),Z1976,Z1976⟩,⟨(R u57 Z2947 57),(R Z6412 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,Z4330,Z292,Z292⟩,⟨(R (R Z1208 u20 20) u32 32),Z5301,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2171,(R (R Z5798 u107 107) u117 117),Z2171,Z2171⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6636,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4674,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1498 u94 94),(R Z5394 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2472,(R Z5868 u127 127),Z2472,Z2472⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z696 78),(R Z4825 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1755,Z5500,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z6182,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3758,(R Z7527 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4191 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,Z5229,Z1047,Z1047⟩,⟨(R u71 Z2022 71),Z5744,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4399,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R Z5321 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2249,(R (R Z5815 u107 107) u127 127),Z2249,Z2249⟩,⟨Z3339,Z6686,Z3339,Z3339⟩⟩,⟨⟨(R Z543 u107 107),(R Z4714 u117 117),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1591,(R Z5410 u90 90),Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z5986 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R (R Z7071 u80 80) u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4866,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1846 100),(R Z5541 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2745 u61 61),Z6232,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3800,Z7626,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5268 u107 107),Z1088,Z1088⟩,⟨(R u100 Z2069 100),Z5762,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z3046 121),(R Z6506 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4554 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1377,(R (R Z5339 u90 90) u127 127),Z1377,Z1377⟩,⟨(R Z2291 u107 107),(R Z5833 u117 117),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3386,Z6751,Z3386,Z3386⟩⟩,⟨⟨(R Z571 u28 28),Z4778,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1692 65),Z5457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6038,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3645,(R Z7156 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),Z4883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5560,Z1893,Z1893⟩,⟨Z2836,(R Z6318 u80 80),Z2836,Z2836⟩,⟨Z3833,(R Z7753 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4290 u90 90),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1143 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),(R Z6566 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4611 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1429 84),(R (R Z5378 u90 90) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2382 126),Z5850,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R (R Z6846 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4796 u90 90),Z599,Z599⟩,⟨Z1732,(R (R Z5480 u107 107) u127 127),Z1732,Z1732⟩,⟨Z2626,Z6118,Z2626,Z2626⟩,⟨Z3696,(R (R Z7255 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z897,(R Z4899 u117 117),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),Z5578,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6366,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5193 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1959,(R (R Z5583 u117 117) u127 127),Z1959,Z1959⟩,⟨(R Z2925 u116 116),Z6382,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5289,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),(R (R Z5785 u117 117) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3202 126),(R Z6594 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,Z4631,Z440,Z440⟩,⟨Z1447,(R (R Z5383 u90 90) u107 107),Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R Z5856 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z628 78),Z4810,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u100 Z1739 100),Z5488,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2651,Z6142,Z2651,Z2651⟩,⟨Z3713,(R Z7322 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),Z5215,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),Z5729,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6430,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4346,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5306 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R (R Z5803 u107 107) u117 117),Z2187,Z2187⟩,⟨Z3318,Z6652,Z3318,Z3318⟩⟩,⟨⟨Z500,Z4686,Z500,Z500⟩,⟨Z1553,(R (R Z5399 u90 90) u117 117),Z1553,Z1553⟩,⟨(R u111 Z2482 111),Z5954,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3533,(R Z6980 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨Z1765,(R (R Z5505 u117 117) u127 127),Z1765,Z1765⟩,⟨Z2677,(R Z6194 u28 28),Z2677,Z2677⟩,⟨Z3775,(R Z7588 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5234 u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2050,(R (R Z5749 u117 117) u127 127),Z2050,Z2050⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5326 u90 90) u127 127),Z1358,Z1358⟩,⟨Z2261,Z5820,Z2261,Z2261⟩,⟨Z3355,(R Z6710 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z548,Z4723,Z548,Z548⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5415 u90 90),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u121 Z2535 121),Z6002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3603,(R Z7084 u88 88),Z3603,Z3603⟩⟩,⟨⟨(R Z780 u14 14),(R Z4871 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1855 100),(R Z5547 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2816 126),(R Z6252 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,(R (R Z7689 u28 28) u88 88),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5273 u117 117),Z1121,Z1121⟩,⟨(R u100 Z2075 100),Z5769,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6516 u88 88),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4571,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,(R Z5367 u90 90),Z1386,Z1386⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5838,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3415,Z6759,Z3415,Z3415⟩⟩,⟨⟨Z580,(R Z4783 u127 127),Z580,Z580⟩,⟨(R u65 Z1701 65),(R Z5463 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6056,Z2605,Z2605⟩,⟨Z3663,(R (R Z7191 u80 80) u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R Z4888 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u69 69),Z5566,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6334 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3858,(R Z7765 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3986 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R Z5200 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1966,Z5710,Z1966,Z1966⟩,⟨(R (R Z2929 u88 88) u116 116),(R Z6396 u116 116),(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨Z270,(R Z4305 u90 90),Z270,Z270⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z5789 u107 107),Z2151,Z2151⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6616,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4647 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1464,(R (R Z5387 u90 90) u107 107),Z1464,Z1464⟩,⟨(R (R u111 (R Z2448 u107 107) 111) u127 127),Z5860,(R (R u111 (R Z2448 u107 107) 111) u127 127),(R (R u111 (R Z2448 u107 107) 111) u127 127)⟩,⟨Z3498,Z6892,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z635 78),(R Z4817 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1746,(R Z5493 u127 127),Z1746,Z1746⟩,⟨Z2657,(R Z6164 u116 116),Z2657,Z2657⟩,⟨Z3722,(R (R Z7449 u28 28) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5220,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u71 Z2010 71),Z5735,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z6442 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4362,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u47 47),(R Z5808 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3323,(R Z6666 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z515,Z4698,Z515,Z515⟩,⟨(R Z1574 u32 32),(R Z5403 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2497,Z5966,Z2497,Z2497⟩,⟨Z3547,(R Z7000 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4858 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),Z5532,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2731,Z6212,Z2731,Z2731⟩,⟨Z3782,(R Z7592 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨(R Z2056 u36 36),(R Z5755 u107 107),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3022 57),(R Z6488 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4535,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5332 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2282 100),(R Z5824 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3373,(R Z6733 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z555,Z4769,Z555,Z555⟩,⟨(R u1 Z1663 1),Z5421,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6012,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7105 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z811,(R (R Z4875 u107 107) u127 127),Z811,Z811⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5552 u107 107),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2826,Z6292,Z2826,Z2826⟩,⟨Z3824,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4275 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5277 u107 107),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),(R Z5773 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3118 u116 116),(R Z6530 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4583,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5371 u90 90),Z1391,Z1391⟩,⟨(R u111 Z2325 111),(R Z5842 u127 127),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3425,(R (R Z6782 u80 80) u88 88),Z3425,Z3425⟩⟩,⟨⟨Z588,(R Z4789 u90 90),Z588,Z588⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨Z2611,Z6078,Z2611,Z2611⟩,⟨Z3675,(R (R Z7200 u80 80) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z873,Z4892,Z873,Z873⟩,⟨Z1924,(R Z5571 u127 127),Z1924,Z1924⟩,⟨(R Z2876 u127 127),(R Z6348 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3862,Z7822,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3993,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R (R Z5204 u90 90) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨(R u57 Z2941 57),(R Z6406 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R (R Z4310 u90 90) u127 127),Z289,Z289⟩,⟨(R Z1205 u20 20),(R Z5297 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5794 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6630,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),Z4663,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1495 u94 94),(R Z5391 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R u111 (R Z2452 u107 107) 111) u127 127),(R Z5864 u117 117),(R (R u111 (R Z2452 u107 107) 111) u127 127),(R (R u111 (R Z2452 u107 107) 111) u127 127)⟩,⟨Z3505,Z6896,Z3505,Z3505⟩⟩,⟨⟨(R Z651 u69 69),(R Z4822 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1752 100),Z5497,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),(R Z6174 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5226 u107 107),Z1038,Z1038⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5740,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2960 121),(R Z6450 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4383,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R Z5316 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2245,(R (R Z5812 u107 107) u117 117),Z2245,Z2245⟩,⟨Z3333,Z6674,Z3333,Z3333⟩⟩,⟨⟨Z525,(R Z4707 u127 127),Z525,Z525⟩,⟨(R u96 Z1584 96),(R (R Z5407 u90 90) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z7045,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),Z4863,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1797 100),(R Z5538 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6226 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3793,Z7612,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4238 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1081 30),Z5265,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2062 100),(R Z5759 u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3032 57),(R (R Z6496 u28 28) u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4547,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R (R Z5336 u90 90) u117 117),Z1372,Z1372⟩,⟨(R u100 Z2286 100),(R Z5828 u117 117),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3382,Z6744,Z3382,Z3382⟩⟩,⟨⟨Z564,(R Z4775 u107 107),Z564,Z564⟩,⟨(R u1 Z1672 1),Z5428,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6028,Z2570,Z2570⟩,⟨Z3641,(R Z7133 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z825 1),Z4880,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5557 u107 107),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2830,(R (R Z6306 u80 80) u88 88),Z2830,Z2830⟩,⟨Z3828,(R Z7729 u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4283 u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u7 Z1137 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z5777,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3123 u116 116),(R Z6554 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4595 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1426 96),(R Z5375 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2346,(R Z5847 u117 117),Z2346,Z2346⟩,⟨Z3437,(R (R Z6791 u80 80) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z596,(R Z4793 u90 90),Z596,Z596⟩,⟨Z1729,(R Z5475 u107 107),Z1729,Z1729⟩,⟨Z2620,Z6098,Z2620,Z2620⟩,⟨Z3691,(R (R Z7246 u88 88) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R Z887 u20 20),Z4896,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1937,Z5575,Z1937,Z1937⟩,⟨Z2885,(R Z6358 u88 88),Z2885,Z2885⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z5208,Z969,Z969⟩,⟨Z1977,(R Z5722 u107 107),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6418,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z293 78),Z4331,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1235,(R Z5302 u127 127),Z1235,Z1235⟩,⟨Z2177,(R Z5799 u107 107),Z2177,Z2177⟩,⟨(R u126 Z3304 126),Z6638,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4675,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5395 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5869 u117 117),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3521,Z6931,Z3521,Z3521⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4849,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3759,(R (R Z7529 u28 28) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4194,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z5230,Z1049,Z1049⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5745,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2964 121),Z6466,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4403,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5322 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2252,(R (R Z5816 u107 107) u127 127),Z2252,Z2252⟩,⟨Z3341,Z6688,Z3341,Z3341⟩⟩,⟨⟨(R Z544 u107 107),(R Z4715 u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1605 u127 127),(R (R Z5411 u90 90) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2521 57),(R Z5988 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,(R (R Z7072 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4867 u127 127),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1848 100),(R Z5542 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2809 126),(R Z6236 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3801,(R (R Z7641 u88 88) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1093 30),Z5269,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2070,Z5765,Z2070,Z2070⟩,⟨(R u121 Z3048 121),(R Z6508 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4555 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1378,(R Z5363 u90 90),Z1378,Z1378⟩,⟨Z2295,(R (R Z5834 u117 117) u127 127),Z2295,Z2295⟩,⟨Z3388,Z6752,Z3388,Z3388⟩⟩,⟨⟨(R Z572 u28 28),Z4779,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),Z5458,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6046,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z7158,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z5562 u117 117),Z1894,Z1894⟩,⟨Z2839,(R Z6322 u80 80),Z2839,Z2839⟩,⟨Z3835,(R Z7759 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4291 u90 90),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1145 7),Z5285,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6568 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5379 u90 90),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5852 u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z4797 u90 90),Z615,Z615⟩,⟨(R Z1734 u36 36),Z5482,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2631,(R Z6126 u88 88),Z2631,Z2631⟩,⟨Z3707,Z7274,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4900 u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5579,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6370,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34297 ok34297)
