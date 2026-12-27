import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643194891) (lf 792726999885283370) (lf 90117)) (node (lf 125906229502117) (lf 1144039660147474460) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229559387799618) (lf 8412697199984778100822) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 16040960177) (lf 792714907673296908) (lf 16040960177) (lf 16040960177))) (node (node (lf 1269899) (lf 128652189450294) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 7379535397975390371892) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783569098) (lf 138002266488906) (lf 130856783569098) (lf 130856783569098)) (node (lf 1148555360443547838) (lf 909809598033641494) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013707411) (lf 1035947770391609434) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 136353132675126) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410684874907) (lf 1103492971728814136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7453232285785140805654) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 1035937872303685656) (lf 88521223397517) (lf 88521223397517)) (node (lf 17047216302) (lf 8634031099575349706824) (lf 17047216302) (lf 17047216302)) (node (lf 61029942616103) (lf 7231817306008113594376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 855771895499833376) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138823) (lf 136349911056395) (lf 7453340386469849055280) (lf 1138823)) (node (lf 11208532105) (lf 1026915279751790636) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 1117021365078933594) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 7453160222693544607756) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 136351924568075) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 8633995059783214399540) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 87970863185952) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 1053968765970890854) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161703) (lf 139652607197238) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 882787995705966614) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 1026940568519524376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 1117018065336041544) (lf 13624713411) (lf 13624713411)) (node (lf 197919140249672) (lf 8781388844198808289288) (lf 197919140249672) (lf 197919140249672)) (node (lf 3342687) (lf 7453250307880231714852) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 136350985674796) (lf 7453367412465659838520) (lf 4630618117)) (node (lf 58827831894059) (lf 8412634126500250615852) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 1130496974085505032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 1053952271081603083) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 8634058110177997701172) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1103489671851704356) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162391) (lf 999900282278887480) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 918828887084204056) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 1117002671233499194) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826977) (lf 7010393326728413020168) (lf 1826977) (lf 1826977)) (node (lf 3211583) (lf 6494019610548032061466) (lf 3211583) (lf 3211583))) (node (node (lf 10625473221738958618640) (lf 7822230220953321111580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111478853827) (lf 1117010369022967884) (lf 117111478853827) (lf 117111478853827)) (node (lf 9224444022773874507946) (lf 8781415865796572561416) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3244399) (lf 909817290051633188) (lf 3244399) (lf 3244399)))) (node (node (node (lf 40133852209157) (lf 1053941278180196404) (lf 104460584615998) (lf 40133852209157)) (node (lf 8633913990596238000266) (lf 1144034163662995500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472097464460) (lf 1103475376589717516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056429) (lf 855760901994168332) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 963886874261880843) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 1053944574500094006) (lf 3959873587) (lf 3959873587)) (node (lf 1745097) (lf 1130500274902138922) (lf 1745097) (lf 1745097)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389))) (node (node (lf 120407060603027) (lf 139650056749080) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227823600260169882) (lf 1144040761672384570) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772442787) (lf 1071938084302340104) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 909811794104107034) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 1117002669220233244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 8634040113371674230868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943847) (lf 8191237149027105013768) (lf 16040943847) (lf 16040943847)) (node (lf 3383707) (lf 828753597881057318) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 810733704162213916) (lf 7231979454286396899370) (lf 155659)) (node (lf 56628540203047) (lf 1144042958682406940) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899512329) (lf 1117018066275565654) (lf 4899512329) (lf 4899512329)) (node (lf 1949872) (lf 909808497985142796) (lf 1949872) (lf 1949872))) (node (node (lf 42333143965709) (lf 900822189384204346) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 7822320306140008218676) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513254010252525584) (lf 1130494776001740822) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3195139) (lf 765696608980779034) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 136354072313867) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 1053958868151468086) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224362949183415074970) (lf 134702523285560) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 7453250300183650320406) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186389) (lf 954875276826345496) (lf 103914386186389) (lf 103914386186389)) (node (lf 516153) (lf 8412679177889687191624) (lf 516153) (lf 516153)) (node (lf 135805726941351) (lf 693629116385280008) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 882793494874718240) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 94561624227851) (lf 882802290967740464) (lf 1204363)) (node (lf 12416589989) (lf 7379535393577343860780) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 1144040764490956900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 7453178237092054122508) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 918844284206678088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8043735278220454035508) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 90169886244900) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248516) (lf 139653412601867) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 136354877718582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1576312102153994270) (lf 138003608223824) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3506485) (lf 909809595080851478) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 136354743484440) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1144040762611908680) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 7231871349203642138632) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 7453277329477995986980) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 98965106638900) (lf 909828286778523704) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 7896161321232462676012) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1103492968507588616) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 765688909446594572) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 136352864755784) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 1117018063993864244) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 134701181108260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293463) (lf 104463537602622) (lf 3293463) (lf 3293463))) (node (node (lf 1261038684137005078) (lf 1053936877918584856) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1414162721943142426) (lf 1144026468021010490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7010591495007622332442) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 1144013271868014620) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1144034165810479180) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726061) (lf 7010591485112017682440) (lf 15906726061) (lf 15906726061)) (node (lf 3482023) (lf 90166933454884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885655097348) (lf 139650057429044) (lf 909834883848290372) (lf 1188989885655097348)) (node (lf 26941055131661) (lf 8634112148975479734316) (lf 26941055131661) (lf 26941055131661)) (node (lf 663631) (lf 1130514566540247052) (lf 663631) (lf 663631)) (node (lf 2007261) (lf 909804095912099852) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 1053958868151468043) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 954873077803057206) (lf 12550824099) (lf 12550824099)) (node (lf 136353804878024) (lf 1103492970789290026) (lf 136353804878024) (lf 136353804878024)) (node (lf 3522845) (lf 7010483406417541988374) (lf 3522845) (lf 3522845))) (node (node (lf 981870491076804746) (lf 17046093848) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058221) (lf 7822338331533634011208) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339076) (lf 6272568599774962565128) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375437) (lf 6789149504627947126816) (lf 3375437) (lf 3375437))) (node (node (lf 10773348923200854310916) (lf 8043735265026314502172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 8634058127770183745620) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114718439) (lf 8191264170624869285896) (lf 17114718439) (lf 17114718439)) (node (lf 94567328481304) (lf 8191210143922015158310) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 548883) (lf 954848888546885643) (lf 882798990822244394) (lf 548883)) (node (lf 1324114369164197927) (lf 7822230229749414133804) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729796874309) (lf 1144040763551432790) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 1071938084570775564) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 981886979388424203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 8486403092794760036404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1130514567211335702) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 747685509006147616) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 1053967666190827620) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 1035945568885194806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 1130525565012131902) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 7453313350578433622038) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 139651667558424) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825606689) (lf 1144031966518755400) (lf 3825606689) (lf 3825606689)) (node (lf 135255434215590) (lf 7453205256490795139080) (lf 135255434215590) (lf 135255434215590)) (node (lf 3473755) (lf 8781559994178788212768) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 8781560002974881234992) (lf 1597587)) (node (lf 828759099600830600) (lf 7822320301741961707564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 1117021365884239974) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7453205258689818394636) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 963880280480464968) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1144030865664933940) (lf 11879702699) (lf 11879702699)) (node (lf 22817710162) (lf 1130507970812559392) (lf 22817710162) (lf 22817710162)) (node (lf 3293453) (lf 909820593149919274) (lf 3293453) (lf 3293453))) (node (node (lf 47830836387863) (lf 136355146457194) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 17047683126) (lf 3825655861) (lf 3825655861)) (node (lf 17114587355) (lf 138004682096744) (lf 17114587355) (lf 17114587355)) (node (lf 3424567) (lf 6272613645666841002010) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 139653681070104) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 7896161338824648720460) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411962059) (lf 747672311913824264) (lf 131407411962059) (lf 131407411962059)) (node (lf 3228009) (lf 7453313358275015016484) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221601413) (lf 918833285130780683) (lf 8781650079365475319864) (lf 13221601413)) (node (lf 129204361732267) (lf 1144030865128063020) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 134699302060040) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781975) (lf 7010591487311040937996) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 1026932874287022156) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 1117021362528796724) (lf 1450157) (lf 1450157)) (node (lf 16577650839) (lf 1130504672680280102) (lf 16577650839) (lf 16577650839)) (node (lf 3490073) (lf 107762072485956) (lf 3490073) (lf 3490073))) (node (node (lf 32437673631771) (lf 918833285130780696) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 1144031965579231290) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 720657313366802440) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7231979445490303877146) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 1053928081825644572) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 8634112166567665778764) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 828737105206640648) (lf 15906676941) (lf 15906676941)) (node (lf 3473779) (lf 8781415882289246978086) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13490069641) (lf 116553870131211) (lf 111057654382666) (lf 13490069641)) (node (lf 1351106279510458380) (lf 1144042959756148780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 137999447916576) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 76972793921548) (lf 1810621) (lf 1810621))) (node (node (lf 10805715081) (lf 1035945571099918422) (lf 10805715081) (lf 10805715081)) (node (lf 1387139475112869924) (lf 1035937872303685686) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275530) (lf 138000118644778) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 6125057705276382412822) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 1053944574500093976) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8486421118188385828936) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 7453160220494521352200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 7453250305681208459296) (lf 3539277) (lf 3539277))) (node (node (lf 125905692565667) (lf 1117009266290098204) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912925769) (lf 8634103163766457532500) (lf 6912925769) (lf 6912925769)) (node (lf 17114718383) (lf 74773770665992) (lf 17114718383) (lf 17114718383)) (node (lf 109960491499544) (lf 882796793409601574) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 1138821) (lf 1026906483658555403) (lf 8781559999676346351658) (lf 1138821)) (node (lf 15503581351) (lf 900814488306368556) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 1117018066544001114) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 6272568601973985820684) (lf 2056437) (lf 2056437))) (node (node (lf 86321394720901) (lf 1035930175722176523) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 7822338320538517733428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 1130491477735243802) (lf 14430150867) (lf 14430150867)) (node (lf 3547567) (lf 855771900063236128) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 136354743804004) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 1026940568519524406) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810589) (lf 1130525565414785092) (lf 1810589) (lf 1810589)) (node (lf 3522861) (lf 855766397941694486) (lf 3522861) (lf 3522861))) (node (node (lf 6936696433977169445004) (lf 139652204494872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1117012567777820744) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760200) (lf 6272631650169745866760) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211615) (lf 7010510435711887654948) (lf 3211615) (lf 3211615)))) (node (node (node (lf 872488965) (lf 1026915282369413164) (lf 855785089639366712) (lf 872488965)) (node (lf 101166882275464) (lf 1117002670293975084) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 1130485978969063432) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 1026930675532202056) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1117010367412355124) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 1130525562998865952) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 855785094202769464) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044239291965458) (lf 900805692213133336) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 6051162634893771505672) (lf 140202699612375) (lf 140202699612375)) (node (lf 3440955) (lf 7453223280784909303834) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 8633850931400998748188) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1117009269511323724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234498250) (lf 7010528434717234380808) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3441003) (lf 855774096133701668) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 981883680853491723) (lf 8781532989073698357310) (lf 1122439)) (node (lf 129205167022243) (lf 1144031964639707180) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 137998642544652) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089211) (lf 828739304229896204) (lf 2089211) (lf 2089211))) (node (node (lf 2214731789) (lf 1053954470104891403) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 918836583665713206) (lf 3691421747) (lf 3691421747)) (node (lf 16711868629) (lf 1130514568285077542) (lf 16711868629) (lf 16711868629)) (node (lf 3244315) (lf 1071967771921596490) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1117018064396517434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772475619) (lf 909808497716707336) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 882790194729222170) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 7527172387765978988572) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 139654621397068) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503516619794991923246) (lf 855758701360300040) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 7231952430489609371686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 125351036895243) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 981883680853508148) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 134702523646008) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 765694409957523478) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1204243) (lf 136353803845643) (lf 1204243) (lf 1204243)) (node (lf 169328549208100) (lf 954875276826345526) (lf 169328549208100) (lf 169328549208100)) (node (lf 12765570287405265141786) (lf 138000521101360) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227941) (lf 7010501420816051503126) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305635340) (lf 954873077803057176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866543) (lf 7896161336625625464904) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 6051225685288554807304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 828750297735561248) (lf 3342673) (lf 3342673))) (node (node (lf 15369347237) (lf 1144031963565965340) (lf 15369347237) (lf 15369347237)) (node (lf 6912925775) (lf 1144040763417215060) (lf 6912925775) (lf 6912925775)) (node (lf 140203773485263) (lf 720657313635237900) (lf 140203773485263) (lf 140203773485263)) (node (lf 126452897726488) (lf 8781559997477323096102) (lf 126452897726488) (lf 126452897726488)))))) (node (node (node (node (node (lf 155653) (lf 16644136984) (lf 7453313361573549899818) (lf 155653)) (node (lf 125905692565637) (lf 8634112140179386712092) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 8486484176279750525014) (lf 1646665) (lf 1646665)) (node (lf 1949932) (lf 828743704692326412) (lf 1949932) (lf 1949932))) (node (node (lf 1400971) (lf 16644104246) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1116994974249336884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252525640) (lf 16845537360) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1148555359906676926) (lf 82473304850454) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161191059) (lf 1053962168632688730) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 139651667558454) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 1130514569493037112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 747680008495218710) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638235) (lf 1053952271081603096) (lf 103914654638235) (lf 103914654638235)) (node (lf 139650796044462) (lf 1117009269242888264) (lf 139650796044462) (lf 139650796044462)) (node (lf 7047274535) (lf 7453178234893030866952) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 855771897110446112) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 136349911965724) (lf 855780693203468336) (lf 1204359)) (node (lf 12416589991) (lf 1053936877918666796) (lf 12416589991) (lf 12416589991)) (node (lf 58829979607107) (lf 1144042962843156570) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 675616915288408076) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 136351925231674) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1117004869854134324) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1103492969715548186) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 828752501322219556) (lf 3260681) (lf 3260681))) (node (node (lf 954862087519248530) (lf 136354877988966) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633159703) (lf 136354743484470) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909938767) (lf 134703731245130) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 882787997316579350) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615890572) (lf 1053962166686400536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161584323) (lf 1144039663100264520) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 6272640657369000624136) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 765702103586127908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 136350984929291) (lf 882806687403638840) (lf 4630814725)) (node (lf 58827831861283) (lf 8486421102795223040044) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 1103483072902791176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 7010528436916257636364) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1053952273296474184) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1117012566435643444) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1130514568150859812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 101165002719288) (lf 3211543) (lf 3211543))) (node (node (lf 31338296188951) (lf 954857684640038936) (lf 31338296188951) (lf 31338296188951)) (node (lf 1414164371814629418) (lf 1144024268997722170) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810593) (lf 7231754255613330292744) (lf 1810593) (lf 1810593)) (node (lf 3277119) (lf 7231889373497756303386) (lf 3277119) (lf 3277119))) (node (node (lf 10805813393) (lf 8043591149838238384156) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 1144031966787190860) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941739) (lf 7453277314084833198088) (lf 1941739) (lf 1941739)) (node (lf 3285391) (lf 8191264186018032074788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496839159812) (lf 136351522545716) (lf 8781650082664010203198) (lf 1188963496839159812)) (node (lf 8633913991695749628042) (lf 8486529189186280128556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097415308) (lf 1130496974353940492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056413) (lf 7453367388276404027404) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 1026937269984591883) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 136351924568118) (lf 12550840499) (lf 12550840499)) (node (lf 2040021) (lf 1130504672948715562) (lf 2040021) (lf 2040021)) (node (lf 3440925) (lf 7453178242589612261398) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 109955995058200) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 1117021362931449914) (lf 12685107381) (lf 12685107381)) (node (lf 8634112179769926238370) (lf 5903633718300100444168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195211) (lf 8781559990880253329434) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 8633995046589074866204) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1117010369559838804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718443) (lf 882780300735184904) (lf 17114718443) (lf 17114718443)) (node (lf 126452897726475) (lf 8781478932684030279718) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 286731) (lf 85765531074571) (lf 7453340383171314171946) (lf 286731)) (node (lf 1324087980348203042) (lf 139654621003804) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7047094345) (lf 1144039664039788630) (lf 7047094345) (lf 7047094345)) (node (lf 1933488) (lf 81373256351756) (lf 1933488) (lf 1933488))) (node (node (lf 42334217707533) (lf 918836587893719098) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 7896107282434980642868) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252492816) (lf 1130496975025029142) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227907) (lf 855768601528352794) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 136354072715354) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 136353669611574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 1130511271360757822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 7453277321781414592534) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 963882476215304216) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 8486466154184659615816) (lf 4228259873) (lf 4228259873)) (node (lf 135255904018658) (lf 6125039683181291503624) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359067) (lf 909815091028377632) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 94567328563244) (lf 909823887121399856) (lf 1335435)) (node (lf 11879620745) (lf 1116994973712465964) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 1117021365750022244) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 8191048000041778364428) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582794) (lf 918844284475113544) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 1130534358689366042) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195149) (lf 828753600833847334) (lf 3195149) (lf 3195149))) (node (node (lf 30238247673875) (lf 139653412905062) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104703966975552176150) (lf 139653412601910) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12913148743045081579550) (lf 16845176912) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 8781559988681230073878) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 139653278367768) (lf 6375612447) (lf 6375612447)) (node (lf 1017928978064244931) (lf 1117021363870974024) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545428901930) (lf 7453232278088559411208) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 792723701350400036) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 900818890580885556) (lf 8781560007372927746104) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 8043735273822407524396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 1130514566271811592) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 7010555458514021908492) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695883) (lf 139651399606344) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 1144039661758087220) (lf 11879702701) (lf 11879702701)) (node (lf 14967038163) (lf 1130534359360454692) (lf 14967038163) (lf 14967038163)) (node (lf 3326231) (lf 909834886801080388) (lf 3326231) (lf 3326231))) (node (node (lf 1261038683667218440) (lf 136350984929304) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105016045559987) (lf 1117009268303364154) (lf 105016045559987) (lf 105016045559987)) (node (lf 7181475939) (lf 8781280757807751200776) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7453313352777456877594) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 900805692213346332) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 8486529206778466173004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941733) (lf 7231952413996934955016) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 6789167522324991524902) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989885655154697) (lf 139650056749067) (lf 999906875724660804) (lf 1188989885655154697)) (node (lf 24741897609229) (lf 1117019162968637484) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 137998105182220) (lf 6376005711) (lf 6376005711)) (node (lf 2007229) (lf 8191264172823892541452) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 136353670029396) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 963880277192015926) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1130514568553513002) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7231844335302459260950) (lf 3178785) (lf 3178785))) (node (node (lf 981886983818403978) (lf 954865381221548056) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685058205) (lf 7896125307828606435400) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339044) (lf 6493929528659879837704) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440973) (lf 7453232291282698944544) (lf 3440973) (lf 3440973))) (node (node (lf 10773348927598900822020) (lf 8412670146501176623132) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839069251) (lf 1117012568583127124) (lf 5839069251) (lf 5839069251)) (node (lf 16040911055) (lf 909801898499457032) (lf 16040911055) (lf 16040911055)) (node (lf 9060139032) (lf 855775195645329446) (lf 9060139032) (lf 9060139032))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 909820588586516522) (lf 548899)) (node (lf 10847144912193109418018) (lf 8633886968994110799916) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 1117021364810498134) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 981886982677020730) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 8633977045384704884788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 137998776270870) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 765699907515662368) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 1053967664244621323) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 1053959967663112246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853149) (lf 138001460822078) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 828744801788035094) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 1026937269984591896) (lf 121506840682637) (lf 121506840682637)) (node (lf 466977) (lf 8412697192288196706376) (lf 466977) (lf 466977)) (node (lf 135255904018598) (lf 720650712538939400) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490139) (lf 999887084515360800) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 954857684640038923) (lf 96764003221552) (lf 1597603)) (node (lf 101166882275492) (lf 7896107278036934131756) (lf 101166882275492) (lf 101166882275492)) (node (lf 129206375243971) (lf 139654621610086) (lf 129206375243971) (lf 129206375243971)) (node (lf 1728691) (lf 6789140486433576091660) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 963880280748900424) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 8043744285419708792884) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 1103492970118201376) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 828759098391986224) (lf 3326221) (lf 3326221))) (node (node (lf 47832447000599) (lf 17047683207) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 7527172404258653405242) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038159) (lf 666609719791681544) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 7453205266386399789082) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 17047683096) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 8043735291414593568844) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962027) (lf 8781397851398063046664) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309929) (lf 828752496758816804) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 954862082686615563) (lf 1071957873766760504) (lf 11074183301)) (node (lf 102815948431523) (lf 8043744281021662281772) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 137997836943368) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144050661371723990) (lf 7231952416195958210572) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 927837190414745734) (lf 1026932871938015243) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879686289) (lf 1144042960293019700) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 1130507971215212582) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522841) (lf 111060607172682) (lf 3522841) (lf 3522841))) (node (node (lf 50031738724379) (lf 954862082686615576) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772459235) (lf 747678911131074568) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 7453340374375221149722) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 136349911269404) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 1117019165116121164) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 8781478916191355863048) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 6789194543922755797030) (lf 3506547) (lf 3506547)))) (node (node (node (lf 900799099506311300) (lf 117656804573238) (lf 1071967769371410506) (lf 900799099506311300)) (node (lf 1351104630041640972) (lf 139654621134892) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 134701181468708) (lf 7449731147) (lf 7449731147)) (node (lf 1126034063100707004) (lf 693636815919464470) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 11879456905) (lf 1035945568885194763) (lf 11879456905) (lf 11879456905)) (node (lf 169328549208114) (lf 1053952271081603126) (lf 169328549208114) (lf 169328549208114)) (node (lf 1558297154224275482) (lf 1130534359763107882) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 6272631657866327261206) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 136351924568088) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 8633995070778330677320) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 675614716265152520) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 7453277327278972731424) (lf 3178833) (lf 3178833))) (node (node (lf 125906229436579) (lf 1144030864054321180) (lf 125906229436579) (lf 125906229436579)) (node (lf 5839118403) (lf 1117018066141347924) (lf 5839118403) (lf 5839118403)) (node (lf 140203773485287) (lf 999873891047030792) (lf 140203773485287) (lf 140203773485287)) (node (lf 116553869885451) (lf 909818389563260966) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 7453313364872084783152) (lf 1204357)) (node (lf 1035923583015338118) (lf 918828887084285996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490487432) (lf 8634112174264247173210) (lf 13490487432) (lf 13490487432)) (node (lf 2007267) (lf 6493929530858903093260) (lf 2007267) (lf 2007267))) (node (node (lf 112709673787525) (lf 1035930178205564986) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 7896125296833490157620) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1130494776270176282) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 882793497827508256) (lf 3383707) (lf 3383707))) (node (node (lf 117110136348821) (lf 139653278367755) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 1035947767908483126) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804045) (lf 1130534361507938372) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 8191210135125922136086) (lf 3178801) (lf 3178801))) (node (node (lf 8117288054694580748428) (lf 981902372551442456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 1144034165542043720) (lf 565315) (lf 565315)) (node (lf 197919140266084) (lf 6493992579054663139336) (lf 197919140266084) (lf 197919140266084)) (node (lf 3244383) (lf 7453232293481722200100) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483101701) (lf 1035922479140667403) (lf 8191210153817619808312) (lf 2483101701)) (node (lf 101166882259080) (lf 1144024268058198060) (lf 101166882259080) (lf 101166882259080)) (node (lf 8043708269824413548682) (lf 1130488177992351752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 738667311682322444) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 1035937874518523976) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1144031965176578100) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 1103473179177041956) (lf 14295916693) (lf 14295916693)) (node (lf 3260687) (lf 882806691967041592) (lf 3260687) (lf 3260687))) (node (node (lf 10134634630) (lf 136349911056408) (lf 10134634630) (lf 10134634630)) (node (lf 16644513972) (lf 8412616119798322495546) (lf 16644513972) (lf 16644513972)) (node (lf 140202699612367) (lf 6124949611188743929864) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473723) (lf 6789149501329412243482) (lf 3473723) (lf 3473723))) (node (node (lf 2214846489) (lf 1116987276057215004) (lf 2214846489) (lf 2214846489)) (node (lf 97926681079912863791333380) (lf 1144030867275546700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234498218) (lf 7231889363602151653384) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3457387) (lf 8781505953182282924068) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 1026919677798285323) (lf 909831583702794302) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8486484153190006341676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464516) (lf 1130485979237498892) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056427) (lf 8781478918390379118604) (lf 2056427) (lf 2056427))) (node (node (lf 3288473613) (lf 136353133158476) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 963872580610506806) (lf 3959857203) (lf 3959857203)) (node (lf 1761481) (lf 137999850012710) (lf 1761481) (lf 1761481)) (node (lf 3277083) (lf 9932963920) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 1035926877187244056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 1144039662160740410) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 81372987916296) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 882790196339834906) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 7822320292945868685340) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8043744303011894837332) (lf 125907840311429) (lf 125907840311429)) (node (lf 1648378493627121710) (lf 855758702970912776) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3187075) (lf 7453313359374526644262) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 126452897726518) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1053941275965177908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 138001058529336) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 828744804740825110) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812127763) (lf 136353804279894) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 963882476215304246) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 1130525564072607792) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309861) (lf 7453223278585886048278) (lf 3309861) (lf 3309861))) (node (node (lf 156132597514252) (lf 963880277192015896) (lf 156132597514252) (lf 156132597514252)) (node (lf 12819316910) (lf 8043735289215570313288) (lf 12819316910) (lf 12819316910)) (node (lf 1099008066820014244) (lf 6125012661583527231496) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375445) (lf 8781478929385495396384) (lf 3375445) (lf 3375445))) (node (node (lf 12148056197) (lf 1117012564825030684) (lf 12148056197) (lf 12148056197)) (node (lf 1468220762757857346) (lf 1117021364676280404) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 140203773452495) (lf 738671712144752652) (lf 140203773452495) (lf 140203773452495)) (node (lf 126453166161944) (lf 91266445082662) (lf 126453166161944) (lf 126453166161944)))))) (node (node (node (node (node (lf 286725) (lf 774704900767711243) (lf 828755795293700138) (lf 286725)) (node (lf 125906229436549) (lf 1117019161894895644) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416069) (lf 1117012568717344854) (lf 5436416069) (lf 5436416069)) (node (lf 15973843120) (lf 855765302456598540) (lf 15973843120) (lf 15973843120))) (node (node (lf 1663115) (lf 16644137014) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1144016572013559860) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1130488178931875862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162371) (lf 82473305047062) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1053962168901124186) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 963886874261880886) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675162) (lf 134702523088952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 6494019608349008805910) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682651) (lf 136352864206872) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228325425) (lf 1144030867007111240) (lf 4228325425) (lf 4228325425)) (node (lf 7449927719) (lf 693629114774667272) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 7453367399271520305184) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335431) (lf 139648445939723) (lf 7453367408067613327408) (lf 1335431)) (node (lf 11879637129) (lf 136350985011244) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 139654621511770) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 139650459451403) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1144026467618357300) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130514567479771162) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 882795696850763812) (lf 3293449) (lf 3293449))) (node (node (lf 954862087049461892) (lf 136354877718539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 139653278367798) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12913148743045081579550) (lf 138002266128458) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424565) (lf 909809593470238742) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 136354072313880) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8634112164368642523208) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 6789149491433807593480) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 6789194542823244169252) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 136350985707564) (lf 882806689014251576) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1117004869317263404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130504670667014152) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7453250294686092181516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 136352864723016) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1144034164199866420) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 137999715794980) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 882809990501924926) (lf 3227927) (lf 3227927))) (node (node (lf 31337759301641) (lf 963864884028997656) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414164371814629402) (lf 8043699252721969889338) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14899970208) (lf 7453115184498247565320) (lf 14899970208) (lf 14899970208)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 10805805200) (lf 8633886960198017777692) (lf 10805805200) (lf 10805805200)) (node (lf 117111747289283) (lf 8486484170782192386124) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726117) (lf 792708306576998408) (lf 15906726117) (lf 15906726117)) (node (lf 3309935) (lf 909817291662245924) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143287027277828) (lf 136351521865739) (lf 1071961172301643838) (lf 9740205143287027277828)) (node (lf 1417261) (lf 1117018063456993324) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 882782498147827724) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 1035944469373550603) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 139650459451446) (lf 12148170915) (lf 12148170915)) (node (lf 16711852233) (lf 1130507971483648042) (lf 16711852233) (lf 16711852233)) (node (lf 3473693) (lf 8191048005539336503318) (lf 3473693) (lf 3473693))) (node (node (lf 120409073868947) (lf 128649974431768) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1144042960695672890) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 6051207670890045292552) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 84669375315994) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 1117004868243521564) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 1144031967324061780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943823) (lf 8781532959386884407304) (lf 16040943823) (lf 16040943823)) (node (lf 85771235328024) (lf 7231979452087373643814) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 548875) (lf 85771235541020) (lf 855777394668585002) (lf 548875)) (node (lf 1324114368627269666) (lf 7379508371979579588652) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5436416009) (lf 8634112172065223917654) (lf 5436416009) (lf 5436416009)) (node (lf 974899) (lf 999880490532716556) (lf 974899) (lf 974899))) (node (node (lf 42333143932933) (lf 954865381221548043) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 8043681235024925491252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010118275088) (lf 1130504671606538262) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3252619) (lf 909811797056897050) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 139652607598682) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 139652204494902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810651) (lf 1130514569895690302) (lf 1810651) (lf 1810651)) (node (lf 3244331) (lf 7010591492808599076886) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 1026932871938015256) (lf 103914654638229) (lf 103914654638229)) (node (lf 516145) (lf 8634040106774604464200) (lf 516145) (lf 516145)) (node (lf 1108016365720846502) (lf 7010483398720960593928) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 8191264183819008819232) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 837764092583575563) (lf 8191264192615101841456) (lf 1597579)) (node (lf 12416491657) (lf 1144016571476688940) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 1144042963514245220) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 8781343810401557757964) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 954873081225707592) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8634031088580233429044) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1130494776672829472) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 909818394126663718) (lf 3244301) (lf 3244301))) (node (node (lf 47830433718291) (lf 136355146424426) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407757334) (lf 136355146186806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967070935) (lf 138004682096720) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 82470352060438) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 136354877718552) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1144042961635197000) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 747672310303211528) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 7010591500505180471332) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 900818886352863243) (lf 101162049732664) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 137997836746760) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 7453277316283856453644) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 954875280248963148) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 8634112153373526245428) (lf 1450159) (lf 1450159)) (node (lf 16577716439) (lf 1130496976098770982) (lf 16577716439) (lf 16577716439)) (node (lf 3408153) (lf 107762072289348) (lf 3408153) (lf 3408153))) (node (node (lf 1261038684137005064) (lf 139649519812632) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 105016045559979) (lf 1144030866067587130) (lf 105016045559979) (lf 105016045559979)) (node (lf 6778806339) (lf 675621317093015560) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 828746999200677914) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 954848888547098652) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 1117018065604477004) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941709) (lf 7453313342881852227592) (lf 1941709) (lf 1941709)) (node (lf 3391859) (lf 7010528451209908797478) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9731907717) (lf 109960223064118) (lf 107759119499332) (lf 9731907717)) (node (lf 26941055082509) (lf 1144040760732860460) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1130525561656688652) (lf 7449747535) (lf 7449747535)) (node (lf 1941725) (lf 909804097522712588) (lf 1941725) (lf 1941725))) (node (node (lf 10805715085) (lf 136353669611531) (lf 10805715085) (lf 10805715085)) (node (lf 837768498751226002) (lf 981894675969933366) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 138000118448170) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7453205264187376533526) (lf 3211553) (lf 3211553))) (node (node (lf 8043618171440365453450) (lf 981886979388424216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 8043699260418551283784) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 7010438362724686807048) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457357) (lf 747685504442744864) (lf 3457357) (lf 3457357))) (node (node (lf 12148056227) (lf 8486457122796149047324) (lf 12148056227) (lf 12148056227)) (node (lf 6912811075) (lf 1144034166347350100) (lf 6912811075) (lf 6912811075)) (node (lf 16040911023) (lf 8781559980984648679432) (lf 16040911023) (lf 16040911023)) (node (lf 3624075275) (lf 7453367402570055188518) (lf 3624075275) (lf 3624075275))))) (node (node (node (node (lf 9518817198302440800260) (lf 981870486713761803) (lf 8191264189316566958122) (lf 9518817198302440800260)) (node (lf 11745419427) (lf 1116991675177533484) (lf 11745419427) (lf 11745419427)) (node (lf 57729259970569) (lf 1144042962574721110) (lf 57729259970569) (lf 57729259970569)) (node (lf 1666396739890462770) (lf 5903633720499123699724) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1117002670830846004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1130525562327777302) (lf 6107619411) (lf 6107619411)) (node (lf 3416479) (lf 792721505279934496) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283283) (lf 136354743771236) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930791) (lf 136353803845686) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810645) (lf 1130534361105285182) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 8781478923887937257494) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 1053958868151468056) (lf 103914386137229) (lf 103914386137229)) (node (lf 401441) (lf 8486484168583169130568) (lf 401441) (lf 401441)) (node (lf 1108016365720846502) (lf 720650714149552136) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 87967910199328) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 981879285827190828) (lf 7231979461982978293816) (lf 7158066364012550996100)) (node (lf 96768164659336) (lf 8043681230626878980140) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314784459) (lf 139654621642858) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224480056518695862450) (lf 7010501415318493364236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385035) (lf 1026930675263766600) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8486466143189543338036) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 1130514567882424352) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162383) (lf 909823891684802608) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856673923090) (lf 17047683083) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3825655833) (lf 7822320309438543102010) (lf 3825655833) (lf 3825655833)) (node (lf 17114587351) (lf 5534653800828964536328) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 720660608143589402) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 7379472334386467536924) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8486457149184428113996) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411765419) (lf 6494019600652427411464) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342697) (lf 8781478931584518651940) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221666949) (lf 963869282075574283) (lf 882809985938522174) (lf 13221666949)) (node (lf 129205167038635) (lf 8412679162496524402732) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 1130534357481406472) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130745) (lf 7453313345080875483148) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 1035940073541779532) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 139654621200436) (lf 1450129) (lf 1450129)) (node (lf 1108007568553951382) (lf 1130511269750145062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 999910177883537482) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 963869282075574296) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 1117012566838296634) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 828743704423890952) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 8191210137324945391642) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 139648446152732) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1117021364139409484) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 7231979435594699227144) (lf 15906480301) (lf 15906480301)) (node (lf 3539315) (lf 7453277330577507614758) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1138699) (lf 119852807667723) (lf 122052770775120) (lf 1138699)) (node (lf 1351106279510409228) (lf 900818886352879668) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 778319) (lf 137999850569766) (lf 778319) (lf 778319)) (node (lf 140204310388959) (lf 720658413683736598) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879587985) (lf 1035945571368353878) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112869924) (lf 136352864206902) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224209946) (lf 1103492971191943216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 6493992586751244533782) (lf 3178789) (lf 3178789))) (node (node (lf 1279039888305635340) (lf 139650459451416) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148511) (lf 1117004871196311624) (lf 34638576148511) (lf 34638576148511)) (node (lf 1099008066820260036) (lf 8191029983444245594120) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211601) (lf 7010591498306157215776) (lf 3211601) (lf 3211601))) (node (node (lf 12148121765) (lf 8043744272225569259548) (lf 12148121765) (lf 12148121765)) (node (lf 6912860227) (lf 1144039663905570900) (lf 6912860227) (lf 6912860227)) (node (lf 131407411994831) (lf 675621317361451020) (lf 131407411994831) (lf 131407411994831)) (node (lf 117656804573208) (lf 8191264187117543702566) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 1335429) (lf 1035913685531148316) (lf 828759093828583472) (lf 1335429)) (node (lf 11879637157) (lf 954857684640120876) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 1117019166055645274) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 6789077436038792790028) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 1053944576715079738) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 8043699249423435006004) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 909815095591780384) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283269) (lf 1053968765702455398) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 1053962166686400566) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 134703731048522) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 855766399552307222) (lf 3211569) (lf 3211569))) (node (node (lf 8117414157133615939732) (lf 1053959967663112216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 8486529204579442917448) (lf 5033730115) (lf 5033730115)) (node (lf 1621353597059760200) (lf 7453223270889304653832) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277151) (lf 6789167521225479897124) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 1035922481624170540) (lf 855785091249979448) (lf 4630585349)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1130491476527284232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007221) (lf 6789149493632830849036) (lf 2007221) (lf 2007221))) (node (node (lf 647215) (lf 1035937874786959432) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8412697181293080428596) (lf 16040452267) (lf 16040452267)) (node (lf 14832803989) (lf 1130494776941264932) (lf 14832803989) (lf 14832803989)) (node (lf 3293455) (lf 909828289731313720) (lf 3293455) (lf 3293455))) (node (node (lf 117657878806662) (lf 94561624227864) (lf 117657878806662) (lf 117657878806662)) (node (lf 1531963) (lf 8486403096093294919738) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088654) (lf 6272523563778688778248) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3506491) (lf 7010510430214329516058) (lf 3506491) (lf 3506491))) (node (node (lf 2214830105) (lf 1144008873821437980) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115941660810297348) (lf 8043744298613848326220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 7453250292487068925960) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506539) (lf 882795692287361060) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 1053941277911760948) (lf 8191264200311683235902) (lf 1368199)) (node (lf 8633859947400709554314) (lf 8634058105779951190060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990904631520952460) (lf 1130488178260787212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056411) (lf 7231979437793722482700) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 136353132675083) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 981886979388424246) (lf 3557187619) (lf 3557187619)) (node (lf 2040023) (lf 1130525563401519142) (lf 2040023) (lf 2040023)) (node (lf 3293467) (lf 122055723647070) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 1053941275965161496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 8634112156672061128762) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 999880490264281096) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 909811792493494298) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 7896107269240841109532) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8412679184486756958292) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648378493358686254) (lf 7453367386077380771848) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3219847) (lf 828753596270444582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 614411) (lf 126453166161974) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 136351521882164) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 138001461182526) (lf 16040714443) (lf 16040714443)) (node (lf 1148555360443678942) (lf 855766402505097238) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134659219) (lf 1035947770123173978) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1026932871938015286) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066955) (lf 1130507972423172152) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 6789149499130388987926) (lf 3162407) (lf 3162407))) (node (node (lf 156132798865420) (lf 981894675969933336) (lf 156132798865420) (lf 156132798865420)) (node (lf 17047216314) (lf 8412670170690432434248) (lf 17047216314) (lf 17047216314)) (node (lf 1892455) (lf 6272586614173472079880) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7231979448788838760480) (lf 3391829) (lf 3391829))) (node (node (lf 15369412773) (lf 8634103132980131954716) (lf 15369412773) (lf 15369412773)) (node (lf 1468229558850879554) (lf 1144042962440503380) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 140203773452463) (lf 747678911399510028) (lf 140203773452463) (lf 140203773452463)) (node (lf 128652189450264) (lf 7010555475006696325162) (lf 128652189450264) (lf 128652189450264)))))) (node (node (node (node (node (lf 548869) (lf 810733698323546123) (lf 8781478934883053535274) (lf 548869)) (node (lf 8412526040113556504708) (lf 1117021360918183964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1144034166481567830) (lf 7047028805) (lf 7047028805)) (node (lf 15973843120) (lf 882786900220870668) (lf 15973843120) (lf 15973843120))) (node (node (lf 1155085) (lf 17046790198) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 7527172400960118521908) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396576851988690042896) (lf 1130491477466808342) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 720660612706992154) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 136354072682586) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 981901273039798326) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 1130525564609478712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 7010528442413815775254) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 139651399090200) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228325409) (lf 8043744296414825070664) (lf 4228325409) (lf 4228325409)) (node (lf 131407143526567) (lf 8191047997842755108872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 882793493264105504) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 810742494416699403) (lf 882802289357127728) (lf 1597575)) (node (lf 12416508041) (lf 139649519894572) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 1117019166726733924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 139650460115002) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 7896161325630509187124) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 137999044706330) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 909817294615035940) (lf 3326217) (lf 3326217))) (node (node (lf 7822230220957683957892) (lf 136354878021734) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1053968763756265526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1576312102422429726) (lf 1130534361910591562) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3473717) (lf 8191264178321450680342) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 139652607197208) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1117019164847685704) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 7010510420318724866056) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 7010555471708161441828) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 139649519812619) (lf 909828285167910968) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1144026467081486380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1130507969201946632) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 765688907835981836) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695889) (lf 136352864206859) (lf 1695889) (lf 1695889)) (node (lf 1369121227842879504) (lf 8634103146174271488052) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6376054807) (lf 1130525563267301412) (lf 6376054807) (lf 6376054807)) (node (lf 3277079) (lf 909831588266197054) (lf 3277079) (lf 3277079))) (node (node (lf 31338296188937) (lf 1035922479140667416) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414164371814563866) (lf 1117004870256787514) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 630578719991365640) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7453277323980437848090) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 1116991674103791644) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 1117012568046256204) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726093) (lf 8781442887394336833544) (lf 15906726093) (lf 15906726093)) (node (lf 3342703) (lf 8781559996377811468324) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188989885118226436) (lf 136351522578484) (lf 909834882237677636) (lf 1188989885118226436)) (node (lf 26941055131685) (lf 1144039661221216300) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103492968776024076) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 882782499758440460) (lf 2007277) (lf 2007277))) (node (node (lf 5436088337) (lf 1053958870097805396) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 918844280247222326) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 1130511270018580522) (lf 2040009) (lf 2040009)) (node (lf 3490077) (lf 6125039690877872898070) (lf 3490077) (lf 3490077))) (node (node (lf 837755303000948874) (lf 16643440664) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685107357) (lf 139654621249594) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 6124994647185017716744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 7453223284083444187168) (lf 3342667) (lf 3342667))) (node (node (lf 10773132750418740527108) (lf 1144026466007744540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 8412697198885266473044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943791) (lf 909801896888844296) (lf 16040943791) (lf 16040943791)) (node (lf 94560952975371) (lf 7453340380972290916390) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 7453367404769078444074) (lf 286739)) (node (lf 1324114369164140578) (lf 7527082324569524437036) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7047028745) (lf 1117019165787209814) (lf 7047028745) (lf 7047028745)) (node (lf 811091) (lf 81373256548364) (lf 811091) (lf 811091))) (node (node (lf 42334217805837) (lf 954865384912748602) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 8412616116499787612212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 738678309751390240) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 1035953265466703883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 981902372551442486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853205) (lf 138001460625470) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 7231952421693516349462) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682645) (lf 136353132675096) (lf 121506840682645) (lf 121506840682645)) (node (lf 516129) (lf 1117010368754532424) (lf 516129) (lf 516129)) (node (lf 130857387704486) (lf 7231844327605877866504) (lf 130857387704486) (lf 130857387704486)) (node (lf 3440987) (lf 909815092638990368) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 837764098019508268) (lf 909823888732012592) (lf 1335443)) (node (lf 12416589961) (lf 7527172396562072010796) (lf 12416589961) (lf 12416589961)) (node (lf 129206509478091) (lf 139654621593700) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 954873081494143048) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1117009267900710964) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647172) (lf 1130496975696117792) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260685) (lf 91269397872678) (lf 3260685) (lf 3260685))) (node (node (lf 30238650343447) (lf 136355146186763) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 139653681070134) (lf 1515577) (lf 1515577)) (node (lf 14967070927) (lf 1130534363252768862) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 6125039693076896153626) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 136355146186776) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 139654621364296) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307900137643) (lf 8191102041038283653128) (lf 130307900137643) (lf 130307900137643)) (node (lf 3178857) (lf 7231952429390097743908) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074117765) (lf 900818890849321012) (lf 999900279326097464) (lf 11074117765)) (node (lf 102816082665643) (lf 1117009267363840044) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 1130525561388253192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114783959) (lf 792710507210866700) (lf 17114783959) (lf 17114783959))) (node (node (lf 1695879) (lf 981896878281670732) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 1117019163505508404) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 1103483074916057126) (lf 14967038103) (lf 14967038103)) (node (lf 3424537) (lf 999906879348654148) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 900818886352863256) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 1117010367815008314) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 693635715602530312) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 828747000811290650) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 981870486713974812) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 1144039663368699980) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941677) (lf 828737103596027912) (lf 1941677) (lf 1941677)) (node (lf 3424627) (lf 7453250308979743342630) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13490004101) (lf 109960491499574) (lf 999906876395864132) (lf 13490004101)) (node (lf 1351106279510458404) (lf 1117021361991925804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647243) (lf 1130534357749841932) (lf 647243) (lf 647243)) (node (lf 1941693) (lf 8781559983183671934988) (lf 1941693) (lf 1941693))) (node (node (lf 11879456909) (lf 136353670062164) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1026930672914726966) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 1130525563669954602) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 720658410730946582) (lf 3244321) (lf 3244321))) (node (node (lf 981886983751221386) (lf 1026922976333217816) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 851282596235411612) (lf 8412634141893413404744) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1603338648727093284) (lf 7231799291609604079624) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490125) (lf 747685506053357600) (lf 3490125) (lf 3490125))) (node (node (lf 15369281699) (lf 8634031075386093895708) (lf 15369281699) (lf 15369281699)) (node (lf 6912860233) (lf 8486529211176512684116) (lf 6912860233) (lf 6912860233)) (node (lf 17114718415) (lf 999873890375827464) (lf 17114718415) (lf 17114718415)) (node (lf 109960223064088) (lf 882796791798988838) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 909820590197129258) (lf 1106053)) (node (lf 15503515811) (lf 1144013272941756460) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 139654621478998) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 6051207673089068548108) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017453136398098442) (lf 1026922978950807610) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 1144024268595068980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 1130534358420930582) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 828750302298964000) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626117) (lf 136354743484427) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930775) (lf 139652338729014) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810637) (lf 138001863278660) (lf 1810637) (lf 1810637)) (node (lf 3506477) (lf 7453340372176197894166) (lf 3506477) (lf 3506477))) (node (node (lf 121506572181645) (lf 136353669611544) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441185969377509408) (lf 8634058121173113978952) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273498697) (lf 6125057697579801018376) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162463) (lf 6789149506826970382372) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1089541) (lf 981879286095626284) (lf 7453340390867895566392) (lf 1089541)) (node (lf 101166211170440) (lf 8412616112101741101100) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 1130480481410842632) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040053) (lf 7231862344203410636812) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 1026930672914726923) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 8634040095779488186420) (lf 16040468655) (lf 16040468655)) (node (lf 22817710148) (lf 137999447359520) (lf 22817710148) (lf 22817710148)) (node (lf 3211535) (lf 96766956011568) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044749778962) (lf 17047683211) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3825639449) (lf 7896107285733515526202) (lf 3825639449) (lf 3825639449)) (node (lf 17114587343) (lf 5682227753418909384712) (lf 17114587343) (lf 17114587343)) (node (lf 3391803) (lf 6272631660065350516762) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128261) (lf 8634031101774372962380) (lf 46734412128261) (lf 46734412128261)) (node (lf 129207851638955) (lf 6789167505832317108232) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 7453340379872779288612) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 981883683873701940) (lf 882809987549134910) (lf 13221798021)) (node (lf 102816082649251) (lf 1117010366875484204) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 134700107661324) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905708437688) (lf 828739302619283468) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 1035940073810214988) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 900822184887795766) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 1103492970520854566) (lf 1761493) (lf 1761493)) (node (lf 3195163) (lf 111060607369290) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 981883680853491736) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 1144034164602519610) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 855765302188163080) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7453367395972985421850) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 1116994972638724124) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 1144042961903632460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 7453340364479616499720) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 7010591501604692099110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 125353386082358) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 954862082686631988) (lf 97318390292645) (lf 97318390292645)) (node (lf 909391) (lf 138000119005226) (lf 909391) (lf 909391)) (node (lf 140204310388927) (lf 747680011448008726) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 792721505079361672) (lf 136353804247126) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 169328347856932) (lf 139651399090230) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558295504352788506) (lf 1130514568956166192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 6789140491931134230550) (lf 3195173) (lf 3195173))) (node (node (lf 156132798865434) (lf 918844280247222296) (lf 156132798865434) (lf 156132798865434)) (node (lf 11732412989545260630046) (lf 1144026468960534600) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099008066820260004) (lf 8781325793804024987656) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244369) (lf 7453313356075991760928) (lf 3244369) (lf 3244369))) (node (node (lf 11611185285) (lf 1117010365801742364) (lf 11611185285) (lf 11611185285)) (node (lf 6912925763) (lf 1117019165652992084) (lf 6912925763) (lf 6912925763)) (node (lf 131407411994799) (lf 693635715870965772) (lf 131407411994799) (lf 131407411994799)) (node (lf 125351036649483) (lf 909818391173873702) (lf 125351036649483) (lf 125351036649483))))) (node (node (node (node (lf 1597573) (lf 136349911932956) (lf 8781478938181588418608) (lf 1597573)) (node (lf 12416508069) (lf 981879282806997036) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 1144040763819868250) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 7231799293808627335180) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 136351925198906) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1130504671874973722) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 87970862989344) (lf 3211529) (lf 3211529))) (node (node (lf 810733704834072708) (lf 1053968763756265483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 136354072313910) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 138002265931850) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 7453367393773962166294) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939724) (lf 136353803845656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 8634103157169387765832) (lf 614467) (lf 614467)) (node (lf 197919140266056) (lf 8191093033839028895752) (lf 197919140266056) (lf 197919140266056)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1053936877918584843) (lf 8781505964177399201848) (lf 2483134469)) (node (lf 58827831877675) (lf 7896125292435443646508) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1130494775062216712) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 7010510422517748121612) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105864873607178) (lf 1053952273028038728) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12819226791) (lf 8486484157588052852788) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 1103483074781839396) (lf 14295802005) (lf 14295802005)) (node (lf 3326223) (lf 101165002522680) (lf 3326223) (lf 3326223))) (node (node (lf 14362534022) (lf 900814488306286616) (lf 14362534022) (lf 14362534022)) (node (lf 34638576050203) (lf 8633977048683239768122) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827037) (lf 6493884492663606050824) (lf 1827037) (lf 1827037)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875))) (node (node (lf 2214797329) (lf 7379508363183486566428) (lf 2214797329) (lf 2214797329)) (node (lf 112713432342723) (lf 8486466156383682871372) (lf 112713432342723) (lf 112713432342723)) (node (lf 9224435015574619766954) (lf 8191120055436793167880) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539307) (lf 882795693897973796) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122313) (lf 1053941275965161483) (lf 909831585313407038) (lf 1122313)) (node (lf 8633913991695816810634) (lf 1117012565898772524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062962225558880396) (lf 1130494775330652172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056379) (lf 7453340366678639755276) (lf 2056379) (lf 2056379))) (node (node (lf 2214731785) (lf 136353133191244) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 1035930175722176566) (lf 3557187603) (lf 3557187603)) (node (lf 16711868617) (lf 1130534359494672422) (lf 16711868617) (lf 16711868617)) (node (lf 3326235) (lf 6125012669280108625942) (lf 3326235) (lf 3326235))) (node (node (lf 102814874558611) (lf 136351521865752) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224218816401005428890) (lf 1117019163908161594) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772442819) (lf 81372988112904) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 8191264180520473935898) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 8412616103305648078876) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 8486466160781729382484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503516619794991923246) (lf 882780299124572168) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 8191183122324250886182) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 128651921014838) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 139650056765492) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 134703731605578) (lf 16040845519) (lf 16040845519)) (node (lf 1148555360443678910) (lf 882788000269369366) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403094675) (lf 1035947767908483083) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 1053954470104891446) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245001371) (lf 1103489673193881656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7010510428015306260502) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 1026930672914726936) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650796044462) (lf 8486457146985404858440) (lf 139650796044462) (lf 139650796044462)) (node (lf 7449944167) (lf 6493947543058389352456) (lf 7449944167) (lf 7449944167)) (node (lf 3424597) (lf 7453340377673756033056) (lf 3424597) (lf 3424597))) (node (node (lf 15369281669) (lf 1117018062383251484) (lf 15369281669) (lf 15369281669)) (node (lf 1468229559387799624) (lf 139654621462612) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 9372022478413690945710) (lf 765693309909024780) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 16644104216) (lf 7453277332776530870314) (lf 16644104216) (lf 16644104216)))))))
set_option maxRecDepth 524288 in
private def p35598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487632e86590cbe2d5c19f8c8b19de131c295521b8cc2180a90cc0bf242f1ad43ed869d00cd48562228484a42700dc0335199a346466465552118b4a10a2907c0bf0d6a1f6c34e920d807a1024033520b888633aa904d1850eed481e2d28b6488470a9c19f801100260574211824ca40b103c8b6520388ee11bc69352018d6a02fa8ffc40d091547f68fe82ad055e334a8feccdf055634528fdc265058d4436886820c8fbf119c05f47cd8fbe1f3430a51f18cba196432f91f106e62d5a855c053215547e606f806aa3ef00ec03151f58282037c14f9116a3e733cc8ea8ccaa2a7198c2a25117a2a61e7c382820b001e001488b51538d4a1b248a9514da29a08428f8c65d0cb22c823a1c7c30e8547be07d81ad00f60cfc18f815923a21b1436c512d802a02fc8968688a3db1e7c38851eb81fa479a8f4c2b70bfd47560e891d4a3cf016c267813c8ea31f5c3a851e581fa46328f1c7450ebd478603f865b0cbe09ec12f51df88d246ea8eec6b7017d44be19f80bf225e05628edc0bf2123122c84886b4a3b30adc30151d7810647028eac65b0cbe020c13b8260a3a7461435651d181f604d2122c33f0489473e03d8244a39b0ac413151c18cb6197c8e047378fbe1cda8e5c7c30e1d47263bc91c78e8a1aca8e2c7110f3e1ac28e1c07f01de0a148bb51c183ae0ae413151bf8f3e1a3a8dec6c50e1946ee35e80bea37332848818c8e8efb1f7c3be51b785b60bca8d2c2db068942568d29094a36b07348b9d173220d458e32d865f220e082c8b18c9ca3671f5c3809106a347468c84a51b185b60bc28d7c0810cb6197c13091ad805e43e28d1d1a5234546ae15891a9857a181a8d3c2290c1546961b986590cb62cba8d1c65d0cbe448465091a1810205bc07f8c7ca33f020432e865f01fe061c0b6519d85860ad4892519b81da43fa8cccc9d0b4a3292847d08f1875465e330860aa32b16442ff5193873e00528c8d0f52249463e07586fca31b016c09d518b817e44b438547098fb61c228c4c14100c5461e3eb8700a30b1f5c35047c1817e453c09c47358fc21cd2346c7010d1a1f042ec5151a2a21aaa8c1c2672303091c8bfc70b22a34544163517d808e42da8bdc58519b145e63ee86aaa223185488887a4a2ef013c052517580f607348b09173848e1bfc8b8c7dd0e1545368a68700a293014405446fd80fe0114052469180b601cc3328663008a011c0d046878dfa1c1434386910d3a1d748a4516f8d7202fa8b6c0bf0d6a1ae4343868d0d3a1d648a4d14900cd45ae05f83fd0d7245a63eb8758a2cf0a0412f51658e0a1e7c3ae5163838e098a8b0c1cd0419457e0c581c4a2bb0e7c2638400a2b700bc13151038102440a8acc03901ae05148805157817e1ad434391558e360b1a8a9c063000604d28a8c7dd0e39452e8a580be8d8b1f5c362514f8d8a45363eb86b8a2971aec8598134a293001c1fe514780f201ec64e50ff80fe062c87f46c18fb61b028a2c03b01be0504880c063017e440434e51438f861b6a8a0c46501a5444e88986fca27f05c40e2513d835a04d289dc181224544e63ed86fca26f1f7436b51358fb61d52899c469036244c605f86b50d0e1dcc242512f8dae44b63ee86b6a2574494894c65f0cb2449e15a837ea24b198430246eb8dd60702891c65f0cba05ae040816aa243197c32c837ca23f197c88ec65906fd446e07e813aa2331b1c3e18702a22f04d403191158d82444e3ed869ca2231f843e5510b8106442a856c0852159443e3488704a21b1c1405f86910d79440e32f865d2205442e15d825ea21302048815107839a082a882c4cf0a79440e082816ea2031f6c35a50ff809a029287ec4bf024943ee062837ea1f3197c32e90f7810205ba87ac65f0cb243ce161837e8e6717a433f46998d321cca876d0ed0e69076e0ec81db0c6943c604f8462a1df054c0bb47238fbe1c8a396c7e10e5943b63f08720a1d7124c25850e982660ca23e7c7cf0c29439e371877f8fb21dfa3c5c78b0fc21b823c6c6590c8e19fa34ac13309e61e3434a87890991439632c86470bde19fa871c6470da318dc32b46978d2e1b4234dc69b0f1613c2870c7930f461cf286fc77b21bb1f843c550db8c2a1e3c3ec87cea1b31dec3c3c7e10f0d435e32f835b06ba0ba412e50d585e61ca434b87830961434e37187258fb21c92868c4dd0a79433e01780310ac5433628f809f0386067a865c1df057a0972864c2bb04b5431e15c825ca18b146c2e883d708b5430e24884aea183006c01883e0a17f0d6c85c808303a20aec12e427f83a209fc12d50bd8606040408f50bb858e1bf43ed871a86bf197c1b2835ea173197c1af50b780b203c403950b58eb642ce3e186c6a1630d8c171830a911f020c1af888ea15f032c0678034a15b11ec22150ab860e047a854c0f10389429e301860b056e429623f80d2a147145c23050a181e2427e02c841900e542761838128a1371f6c3cb509981fa048284bc51708c5425632c865b0cbe2d92849c75521231f6c3b9508f989613b4627508d8c7a07f42bd41f389461294319861d061608140f98034a1171754315861d2113147c1b68672a10f147c3395085857a097a841c1d704b5420620f85aaa0ff145c339507d883e13da83dc49d093e00d2831c2e106e60d0a7f4d0630b0a3fa283cc1d70572086a83bc49509e1) (ReplayFast.packedGroup 6 0x108e63a82a70846488c68f840d00f206bc05f86b90fae1d6435a87db0d3a22746709216913b001c03344238cc2182c63a82a700f206bc05f86b50fb61dcc66a82b3084647fc68f442398ea0a9c03c81af017e1ae43eb87590d6e1f7438586d70d6a1f6c3b9869d067e055c32e86590cb6197c2118ccb081a32f41fd8445083e11242629213113a092429e8265018e11fc0548c6e99ab055c31486210cb2196c66a8d2708fe465266acc75054e01e40d780bf0d721f5c3ac86b70fba1c2c36b86b50fb61dcc19f81570846335466582b71a59335632e8659081a32f41fd841f098a093429e81cd08fe337a665c65d0cb2196c665853d098a10042be85ff1a59332e23f8d2c997b10342424c75835e055c03c8c75197a332c916847708d234b2665c46919d932f632e865908f614f426280850cb6110c1d0839906e232f48e0922d23fa02fc35a86b90fb61f5c34e87591a360fec20084090b0a335265ec65d08f6021432d844307420e6421f844519ce32f420487550fb61dcc2428cec98eb055c678920319960abc0d78079017e1ad43ed877318ea475c8ff8cec997b197432c853d098a0fec2068cec98eb332c0ab916701060abc03c81af017e1ae43eb87010eb2196c32f8c7519b245ec1068211038e004c18f8263080232440668d1898eb01e405f86b90fae1d6432e8659073e48ac63a80d10a7a13141fd840d19b531d604186b50fb61bd434e865b0cbe097c1318265003a00bc0e381d1197a00ec0f3806705de102463a90fd19a948ae1cf8083017e1ae43eb87590cba196432d865f0b0a1004262853d01a2098c0e3910ca2cf0abc03c81af017e1ae43eb875919d633342c2922919d9332e0ab8cf11a4e332c2338d2c999733cc04191c106e247f40d78079017e1ad435c87db0fae1a743ac839f199610346964ccb8106197432c865b0cbe0fec03384c5007200ec29e8c6f199603448b351f38d721f5c3808cf30106470466f837123fa196c32f91f305620724131820b004a00bc18f813b192d33c60d780792486475c922922b19e21d5420787db0ee6122c6765247863e445a922c46f08d2347a921d241232d48ae32e865908fe14f4262865b19860e7c20083fb0afa103491585fea483196423f86290c4248fe32d9195856e465291ec0fb063e1f0291dc585221948e62c28b5ca3c30ac48f05237849a003c0ac523386fe343a918c6b50fb61dcc8ff522fa42a1102906d231088534c62c18d30a2570fec2428399088a110268ad12b1a29346e9068d1aa41f00e404a50938b0a45b268cc4c5027d177605f86bd0f3e1f142ee4ce18afe34920abd21b0cba196c6708157010a11f421f8443088a0e641d08d19007a10248498d28a2934614386509380f2038c234909305360b0c68881af2431424e23480e30cb2196c2ff857d090e424c90b4cfb81c211bc902415799c2055c15b82c319f60e34688415799c234a432c865f02ae483c6779149035e48ca8a4c6590cb617fc2be8ce11a42489c68891492453119c1cf9216a44f196432d85ff0afa119c0718079054e02fc35b86b90fba1f5c36b870b0eb2108c90bc40d07f9483e32d86610cbe020c12f8263004a034c169860a82af33846908d290cb2197c0ab9232a293348423380e300f21d643eb86b9017e0a748948cfa82af338420680c70196119c071815700f206bc9058cef054e02fc35a86b70fb61f743b9870b090e111420f84470892092468c8c6d04ca4522905c65b0cbe47041318cdd03a20aac90b8cc6a267038423a85832409338667082c30536034406484ed0cba196c8998d0d1a1e10fc2229228a267338415b829b01a2032427681b100f2197432d9133087e110c22283a1245233e468b80e108ea483a899c38d19ed3386331865d0cc2196c9058ce1010a44ca670c65919c2489a905cce109da196432f847d24153386331865d0cc2196c670808508fa44ce917843e99c33384153923699c313b40d880790cba196c8998ce1010a11f40138442a46f13b40d880791a3e038c23580bf0d6a1f6c3b9923588d6038c8ff5193898a04f2670c1b119c144ce68f846b1985055e0aa8157226648d416191931a2148d632c865f232648ce1bf8d10a463009c069522789da197c905c37f1a1944ce90580790cba196c913808508fa10fc222923105360b0c8998d0ea463198432d9227010a197423e843f0cc648be22183a108c6009c06980ef232d489e90584ed245d482e276865d0cb6197c19f9227004a008401380cd019e098c905519380f2196c32f833f19de020c8e082bd245a098c66e8d21038e07441558cc7007634a40718467017e1adc3ee8689232548be32c865f21e63432916c65f0106196c15e82630066197423e8442a44f0cfc0aa8ce1a44e11d427680790cc61974330865b1986021423e843f0886111401983a108c63384076922901a648ae15e8cec9987196c32f8ceb1a3e020c8e082bd01c6330a913c47509da01e4331865d0cc2196c32f9227010a11f421f8443088a00cc1d0846319c248a467682bd04c548a603c913381c610348994ce18cb6197c14d82a101a6098c0778ce0a44f196c32f8cb519d6347c06f808323820af4661c263081a33640e882ab1986485e05f803b242d489669784c7192d1afe35f80bea4470cfc32c865b0cbe481a910cc9509da324290fc7d70d15)) (q (ReplayFast.packedGroup 6 0x110c3aa910322ba324a66dc1510cba196c32f8c9b19b63332670c1510cba196c32f8ca519d6336e8ad816e921b05448d1841f121932560d981b7192a440c654490d80fa1034898415182a24644894815082af334c68a865d0c52188432d85950b0a306a0a8c15702a2038406b80e312192b7616680d2921b197432c865f19f2343c2118cd48f2f44dc3ab43f7867e0c7c56e4151a32e0fdc0a8846908ca11bc6708d1e8d57197432c865f084505461fb82b3223e0542221c47f1a5105460a883f723ae055c32e86590cbe343c2118cec82a30fdc159805d02ae01e432e865f0f2e110c0d79213225203d4069807f010a224c6328d0d02a21aaa221c44307ee197c159911c88871e5c486921b081a0fdc15991d7198a110c6884cc5881a197432c853d098a345a221c15700be197432d865f19de489c19f84431a4124361fb82b30f2e196402e81570cba32f407a890d01a532f629091528887224c59c843f08860efc20d479787ee0acc32c865f06fe486c23f8797183f06bc0d88d108f2f11fc1fb91d700f248c405f8c1f02ae103424587730fb61e5c2934c5f8372151260fcd11054e33ba1fbd12907ed2d4e8a680be92030a9488343f787ee307c68748fd9a2a334c32e86290c42196c32f85850b2a23f44808c1b16a6034c1588ce5059608fc52d4c1f87ee307c2328ccb08ee34b260fc3f719b606bc03c8c5f199647f405f81570cba18a431086590b2a32f42c28c1e98bf06bc1fb815700f2197432c865b0cbe032c0688c5f23fa02fc35a87db0d521bd45ab833f19da33548ea826304be00e4662801d005e071c13281e701220bbc0b8811f190532f60ab865d0cb2197c21191f298bf06bc1fb807908fa347c66d839f055602fc35c87d70eb21d541fe840f1a551d562c18d2a87ef11a462f8cd307ee197432c90910a7a332c262840d0eaa32f2848c15700f211fc23d8d151a1a16141cf92292122464e3ab90938fba1d8a62fc46907ee317c66591fd2125459e04182b101a5424e32e86590a7a13146658079035e02fc35c87d70eb232f2661c085087d32f62068cc298bf06bc1fb815700f211fc23d91fd017e1ad435b87db0fba1dcc3b1909319b2337c1cf8c5f1979424e206862108fe18a42ca80cf00f206bc05f86b90fae1d6435b87dd0dae055c32e865f21260cfc0ae8b5301f2004407d858507f6464c64b509380f206bc05f909323e5453e07a80d2a25703bc06951278cb6197c041825f224b0b4c0695091a4221094672844923c23192211c33f16ad0fde03c8469081a108c66591fd07ee34440d891da87ef108c66591fd081a11a40ab80790cba196c0d780bf0d721aec3eb87c30eb21e7466184c522a603d41fb80850886009c01880d3056204f490e43f78d721f5c3ac86b70fba1d8c31086290b2a11a40ab807907ee485c848917b0b0a109462fd211089233348f08c5ea1231ae43eb875908d2055c31086290b2a0fdc90b8d319a62337a1fbc65d0cb20fdc60f4cc387f60ffc1cc839f238245ec6934423881a11a403c84231a22334c0d88cc323fa476a661c46902ae01e423e8d0d073e330c9148d138b06344a661c7570eb21f743eb87630d72109405f8449054a1d7e63291e119c9108e206846900f206bc21191fd090202fc35a87db0ee61d7c2628cc3019e032c32e865b027a00c49174cc380f206bc05f86bb0f861e7406880cb02ae196c32f921d244a482c13184c7038e48ec644475f8d721f5c3ac86b50fb61dcc065840d08d2197432d912a884706bc06880cf019611a403c865b0cbe108c262875f017e0a9c1558cdd199a131c1318c89005e04f23afc40d08d24242211c47d035e0344065840d08d201e432d865f084602fc15382ab198633341cf91e104be0fec62f82650ebe11248e3920e88471adc35c87dd0fae1b5c3ac842307f543f6067813d035e034406580790cb6197c01780f901fa098c0ae833f18ed108e0d7815700f200441cf815d067e330a0abc6590cbe108c0ab80e101c6343c8938cf8a1e702fc8a781369a37001c1fd41579a3644940ab86590846197c8798d0e9a2f0b0487e41579a3619740ab86591a2e14f42628423224a103423490fd05861d541fd8399073e47046864d1b8846459c68d9202a427196432f81a5070632c2901c2b30cb2197c9194d1ba2ce345c67084231a3644a46864d1b9a2e055c32e86590a7a131420684691a3543f623486590cb617fc2be90fca2cf108c8b391291a1d470632e865b232b021422151678846345c6658d1522ce16148948cd2a2cf345c0ab865d0cb214f4262842319963454206847721fb1d541ff4d1b873e0fec3aac7550fb61dcc2454d1782ae11fc90d46ab8072112404986ab0fba1dd465e442382ae108c06f80e30a8232da678c05d0566034a66acc6b23c233b263ac03d0826019c35087d70eee1232211ccd502ae108c23d8c750cc211a46788ce10c1533c6042865d0cb611ec22183a1073200c4013807919b6345c0e6803d0812019c34e87db0d0a005407d813b1925335632e81570cb2108c23d853d098a021432d844307420e6421f844518ea0a9c0d78079017e1ad435c87db0fae1dcc3ac8cd499cf104c2424ce1810a197432d84430742009c21f86610566034c077909699ab32f41fd84091a2d108e9228422999718a43108659247d31be0d780792479) (q (ReplayFast.packedGroup 6 0x198c330807d0842107c5a28b5d0366222c35d8461233e30ec88387050f3e30da61dccad070e334261bc6bd017e31c40738c8296bb321c1c38c8c968b32bc1c38ce295bf107c35d488b862e0c7c66846578b06443230cc14f2346440c04081510cb6197c61f8c4b187a30e415581a9063e186462a85a518820ac48d682628c3301f40a8865b0cbe0adc6268cb708ce02fc35c87d70e02186410981c7039a098c620461982a2160c6294155a32e18640aa8151044a30ea30cc1550c32465c0a88b5c8c33465c0aa861918ba08940a88c4b2446315230cc15502a22b7c0aa8c5b18ba089419f80f502a21864310888b00fe088c32b8c650cba197c5aa488b82a2313407a86630cba198432f8c3708c211244458b4518cb423c23f8cf098bb05548eb8151044a310262dd19702aa05445ae815502a22b7c62d8155044a475c0a88c552446310262dc15502a22d740aa91d7228e06bc62d8ceb1a3e336c69282a708d2102c8ed4c5b835e055415986590cb6454c23f85ff0afa475c8a38225183f05446208cb7189a314c1538467073e2ef6205916a96bb08946234adf844a312a56dd18b04992b66041908491fb099c8ab475f857a17fa35dc65916051a46074846b017d18ae02c83f688471aec05f415582aa465a1fbc4db00e5055e20c845a82ab486c32f81550cb6020c158826323c2198c31086610c561184211847f07ee32a46508ca51936329c62e81570892321426a831f098e2bea1fbc155084611fc330866323c2118432f865b01060ac4131823d0cba188431583f71a1a343c3af8d1102ae11242768c8f09aa131c5de44238cbe196c04182b104c6009489343f780f2108c32d815501060ac432f826323c24904922815707ee33646488d1f18d23484155831f01f610fe26380dd0f810fde920807923c2197c32d80830562098c0e3825f04ca47541fb80fb18ee34a46638c6d073e00fc22480dd012a005490f86ac87ef198433184610cba19649108c9318b611245e44157805e009409d41558c52188432d865f07ee108c8cc81af1a1a334c6728d150b4a16540ab858502aa2d72211c4231942490464a4423a482307a1fbc43f07ee188421181510c52196c2ca8691188e34346698d15191e16142d288fd164d1a4631083f70c52165421f91990846197c19f869119b23244693917b063e2b7a348c43f07ee4664211833f0d221884314859515b2337c2d2909495b3196c32f831f192e1d5491c46918c4218a42ca865b0cbe2b8456f85a51a6110fe1fb842319ca3334645831f087d110e0e4820a887f18a431086590b2a10fc59543f788460fdc6508c9b190a0c7c31086590c56490426a8ca9098e2c5a1fbc4230886188432e862b248213541fb86911a1a334c6888c8f098e13b458788fd863208bc67e46918c56188492084d50cbe0cfc8a991f124421a4466c8d21063e131c56d46ab99120c5464646918cc6198432d865f244213b466e831f15c2107c56c852588c231ac22d43f782a2197432f8c3f1872311c84783f6888733946758ccd19160c7c645865d0c4218ac92084d519de131c2768b0e8847327c21191990a4a110c079865d0cb21a4468688fd09da441468846918c4218a42ca80f300b6197c19f869119b2349c2c2889b15b91a4632e8659220a0cfc32c865b0cbe481c3558d2e8a4b108c3b185330901110e0a886290c42196c32f8c3f188e312c62a833f0b4a165491c44239996110c07a81510846149461d442388fe110c07a81510d22108c2928c4e8d2303d40a88c4b0a4b1d8c85484db0d21108e2218c9f228e108c3ee87990a491d8e02d813e8a4b13b4232805b1a321492211c4ed08ca1d8c21186ab1a1e0e7c2128449088e31946858c6b808a4282211c4ed02a2197432c865f0846311a221c6b50886329c64c80e718d6332a221cccb193e1ad423f8c6b198a336c3558cb901ce110a66dcd1f01ce32d2662cd0f01ce32c2355c4ed0d5532de0a88c3d01ce313264fd21b199633ac64e8ce508fe31dc67746b58d6a0a9c1528cd28d6b1ad46724c6b88fe11948a38151017e31ac65b8cc5194230ec64d8315045e327a662c465017e1ae43eb870108fe33146698d1322c133160a891f1211e08bc66284ed19ba0c546834cc599b20c546814cb788ca02fc35c87d70e02032c15b8cb722c6326a65bc465017e1ae43eb870108fe441c6698cd919ba31de27691f098d71aec3e1879d0d6e1f7436b846519ca33ac64e8cef09da149426290fc82a305448ce865f223a05423aac755192d243618f910682a3465c0a8921a8eab1694645443f99e61614666415182a210fc8f846b58556333221fc43f02a30544650865d0cbe468221fcc6b056e054433286630cba197c63b843f194e0204891816f004603fc66d80d2887f196c6358c770eaa0a9c03d81510cba11a42068ccb198a325405f890d0d6a1f6c3b99235090e32a46908445010210fa635c15101be035c0718cb718d644ec6534c7782a211fc64a847d08ca032c3aa82a70cba197c63b8ca702de03fc6414c7782a2197432f890d194a05bc07f8c808eab1d548eb8c7699b703bc07a81a298ef054464e865d0cbe02040b780ff18ed33561fd8759a26a1a723aacccb0eb20adc0a880cb08fa11fc66d8ce1192a0aac3aa475981ae038c66a475580fa11940a880bf0d721f5c3ac890d194e) (ReplayFast.packedGroup 6 0x3f475a43f79ffe0aac03c81cd067e093438687d70e0245842c1902e8337084c22186b107ee307a0ccc19b0ce206625a2c46b202524361b485d505211bf628f819d0db719bc30543f780b604ec00d813f01e20fda358c6db0dfa24340e6807b05420cfc12686b116892d7618a8e548e3b03e407e86c70e233a740b98e088d630734358826904ce08b471c46b1854201ec19f824d0e1a1f5c37c838b1c62036c358871d008e3a72358c07b067e0934388879f0d621b1c00180908e3b05c47188e9d01fa047c17783071ece00fc0f346fd921a073403d82a1067e093437e86c701f2463237ec0eb02e21bf4132871c968b1c343eb87010542441c18a87df87163dda38ec70b0fba1c743ef80e901ca3e2a3efc2a1058d1b6e02d813b01f203f436d8e8c8ddb091c388879f0d6244fc04846db839a0a84363817121511b5e13482671c711b1e03d81af067e1f7c0ac469180f61bc437687c30fba1c3c36b92368887016c09d80fd1d59084e10984431fce40848058f171ea61a447bf86c7072240da363cf530d223dfc03c86db01ca1b1a36dc267045a3eda363c1cd053e4602348c0790d22397c14f8079039a09a4123870b0fba1c7436d46918d8e40dc348874181d2416a363c1cd053e0c6488387010fae1c345a282468d23073414f822d23063eda221c4431e8e3f547ff8f0b00f206bc19f82ab039a0c7c3a0824c8887110c34886c71e8a3c2472280db16b9307e1c58f7096bb0c7c0d780790542405c80984690b062d4a363c2a100f607343638ee31c420cfc126870b0fba1c7413486db81b60b1a363c31f039a01ec15086c71c5209a48b946c7863e073403d82a1067e2d72348c2a11f9e3cfc7808e4100f606bc19f80fb04d20924388879f0dba05640b8817321523daa221c2a10d221b6c7a28f0900f206bc22186c71ee203940a19003045a405c7d0901303921c0e23486568d8f0114075807f1d62062c8cd90a1014e145c2ea845a8d77150480a4443863e1ae436387c30e060a8422186ba8e0b03a48094443845a110c7d046db8db63b8c18f82a10e0a24361c58f328e0b073403d80eb220e1c043eb870d048e099487f8e8c8db7073403d82a1067e0934386870b0fae1f74380871d0db603a44868f248db70a84883831f186e2b7c07591fb0df91ae60d7831f23a11a4679f869101d23fca348cf0101f606bc7e7833f00f60a84348817102b21b6c3e1870f049a072c7cd822d070a3f6a348c0eb05421bf461c826522fd084e10987051fce40847a9900b1bae3c5c0d680790d223dfc070829f20b6307c3eb86b908d202fa60fc1410d42103403544898ee61222348c1ad039a01e414f80ed1d8e43fc2a0826520ba091c38587dd0d6e1a4482d4b4584ca222e8cd8ec68e0b084c3828fd51f9e36ac79f8f0100f60cfc0d780fb183e0564445838b1ed5222e0b8807b054203b461c8b450e161f7435b888a987301ec03f824d0492072c13291771f35307e070833f00f60a8436c86db0fae1f0c350870f049a09240028265183e46247b54c1fa3363ab2382c2130e0a0c7c7858c1f186f0e2c7764c1f81da071456fc18b1d011c1615587051b063d1c7a28ee300f607340d991f5220e3ccc38087d71d1a1c348cd8265048d1c161558079183e06bc03f8fff1e1236f467491f51ee20e1407690031d62062c026919b014e17542a1867308b60c1425f812884272b7c10987051faa3f3c6d58f3f1c820a8403d833f01c206bc01c826904921c2c38887dd0f3e1adc358809102e63dac5a2888b85421a447f94705863e1c14771421395be222c56f8079035e084c7ea8fcf1c820a8419f826904921d0638587dd0e820dda5a2c5411fe9084e0d7807905562d146e18fff1e16393419f81cd01f6035c01c824d0e1a1c2c3eb87dd0d161c0435b801504260fd405f4b45855601e45a28c1f867e07345aec24d23661c325a2c1af1e1236f48fa8f710a82405407082ab202611ac2638c6e95bf3f9c8108f532016375c72f829f00f2073407082692301222e79f8f471c523d14155807704d246d23efc75504991d9e2f186828eab472c36d470580f20aac18f8f0b1ae23c2471080e1067e0734134917f04991b560d68319222d1aee7ff838520051ad635a8f01062e3f6a35ac31f062a3c42355c7450ecd10fe3ed86d4884344a40aac155232d05be00a91bf0e0905560aa9103029e054421091d72346088c1128c47189630e46208c4502de0a9c2d28317227603d421f8c5482df10840aa815102de312a30cc03107cd05be0a88c3d035201f415991d700ba020432e865f183e15f410d802f02dd10860aa80810cba197c210912302de05fc01786bd0d6a31f4040865d0cbe05bc01786bd224605fc07a913b029e468c88186bb0d5610fc331866108c2186464046bb845e1aea35ec65b0cbe473221fc65d0cbe02040b780f90046053c8d191030cc6198415b80d308c2119423f8c950d7a33ac6488d1f18d2348403d843e8d7b2b7c8f846ab91161aaa35dd1f102a2198c3308c3f189630e418f841f08c21aea210c155029e054421091b9188e34346698cb1034e08bc67e83190eaa01f466986b519ca441c382879f0d7a343c66287de8eab0b448d74619a3e21d5420f86bb063e33342d28cde8843055430c822f05a246bc0aa86b5084232d41c38d02884347c4881814f2346)))) (q (q (ReplayFast.packedGroup 6 0x3ec09b83f9237533ee67c917d052608b466e826918aa03f426d813c99f342a428c86db034132d6134821298ab39546728e208daf160c8b04293839a1b5c109428f852619bc14745258d42149402686b1196a32cc6c880eb19f2463c0548195032e315464a8f6698ab099c62a894899f3073413282128dfb3ddc6728eec8a4b1a840e685251b2203ac022821304ca463c37e80a899e7073464bc29d04ce04ea292c6a10a4a325a678c04f01da0a2c676c1910149325e0768cdd04ca099c6ce804f014a06440c98c490e82325a66fc67b05860e02292ccdf017e1a8402280ed04ca02a48c7819319c208cc649852499cf00bc083830d040d339618c8901223231aa671c2c301a5338602280ed04ca02a42228267039a0a741168fc500e6100c7e0848d0eee1dd48c3917122c209342c0833d1f8e0b0c1bd4cdf8d4233760e6821299b706540cb867299a71b046354ccd82b2332e19e837a8d431a841ca8f6a998f3ab40a087c2998b461403546998d32185265cc04d0252047c056802f218a081a658c1cb0076091c8a48062995b00fc0e58c85812247141234c8382e2463a3e1d1e51e011a8605f8c831d5a39043e18fdb195a36ac01c8c851f36036c134829d0d4203147f987db1e0203f409e8cb102e232de04886ad230a10340334cb180a6135c84c47db835a1f6c235846d1fea3fe4657c67b07011a8601c81c502e2024435086ac995b036c134829d01e207140b88cad0e12091c0028ca8995b036c8aa47c39c8232147cd80db04d20a748f2822d1e0236ac01c8cad1fe608b46d58e410f86145425f84e109ae15047f6845d1fea104c22684c716d532b60b88ca9a2a20242642c0db04d20a746424ca78322064c3394ca1993e19ca1d2c3a5074618d264fc04f051a11640544c9983621d8264bc0ed192b19cc649c04f051a17340544c9180c644546354c8fa31a1d8c08390b9191b0dec1be82c31917193c644c5350cf9321e3968720990b072c09d4c838d623ab209fc045231a00bc083830d027e0a34339413f81da04fc05440bf82aa02fa640c70d230e24023f0c7e1202d31f62a08b45202931de126870d230e082a638c265088a02a2637c21118db45941fe488f80fa33ea3f0c29f22651f760d391448fb701dc8ac46c7854e1b1a122c07b04891f660718ce68faf11ac24547d588e245723e9c081111d1f3e32f90be8f9311a490b47c780ee483a3e2c2a522e91f0e029909c82b301e40ac409580ee0252125c07b0495091e03d824682b701e40ad415d80f20572048c0770121109e03e8426884b01f4212409380ee024a04bc077012d093603d824c885301f4214424980f609223b3c6590ecd1ec63ec87ce8e631f6439846cf8fb21b3a3d3c7d90f4d1a2e3eb868a8f471f5c3d846f98fae1be23b0c7db24011a163ed86848e971f6c3b047498e961d2239fc74b0e7d1cae3a5872a8e331d2c38c46e98e961ba2369c74b0da51e4e3d187928f071e8c3c1476f8f461dba373c7a30dcd1eee3e487ba8edb1f243b647a98f921ea2349c7e10d251ede3f087b68e8b1d143e347b58e8a1ed23d0c7450f411de63a287788ea71d143a9479f8f3e1f123d9c79f0f651bee3cf86fa8f3b1f0c3ce46f18f861bc2344c7dd0d111d3e3ee874e8def1f7437b46158faa18523e8c7d30c291f2e3e886148d271f2c30a40158d260052347c68f00291a2e34580148d131a2400a46858d0a0052635c0fb22791cce32c873298cb020c8654c5d8106431a629c0832191313e02990bc84ff020c13f443b810a10ea056c07f015902a603f80a88aef18e42bb430f8c7a0c3a188c63d062110f6042843c8883021422045bb8cb616ea10dc05d0435098e041826284b7020c12d425d8106097212fc08304bd3136041908284c3020c13046838cb21a0a33fc6590cfd0d6e32f835a8cfb196433e46818cb21a02282c65d0a0916fe32d85be8a0f197428345098cba1422281c65d0a0501ce02c8072814f01fc05340a580fe0292055c07f015504f602d813c8aeb18e42ba457b8c7215ea2bcc6390af1130e31d84c28b7b196c2de45c18cb617022dcc65b0b710c3631e830c862718f4189430b8c7a0c2a1b0c65f06c10d7632f835c86b3197c1ac4169810205a20b3c08102cd05b6040816c8a1719742854421883a108235ec0830d79312e31e90b0988f012c8504c4580ba41e2620c151189d307e0a88c4c8e830544625470b82a23112380c151188d1ade0a88c528d63062c61c43f780b2119406982c31ff211b47f94213853a04ee03d9180817f084c05f813b1fcd066e8f28ec6827704ec7a9413f87ee081a09dc0792016408402d813f0e8204ec0d884cf20b904ee0e6829f20b61c0c82f40bf8426066c60f86b11882479474691e500b63ab409d82a100f60cfc0e6824d0e161f7435b870d0fae1c0434581af01f2356407080bf22c2382401c83f50029307e1098c1f0d6130de02d813b01f230da60fc19b0426307c620cf45188236f262dc55f006931562e38672988306bc03c8fcf0542016c09f84cf202a44cc80b4c3f84e630f639387158f921c5260fc213183e016c88d838b1d39307e1098c1f039a0a8402d813b01f203f461b8e8c9877170c3054c3981da071261bc0ed227e1b1a60fc44304251a863eb86a100ce10347f943f78ba219ca0cdc19b1e8e0fdc7ea46b1a31a) (ReplayFast.packedGroup 6 0x40540d887e098fb01e40d68e450072404c63e87610d3a34bc0334ca987ca1744851471f81b60a7c11690a91f4205c4136803f19511a8679f86a11f9d055e0ab871f1faa3d1c7ff8dc31a623dcc8108d2720550fd607d82a5039a018c34e91390ec21a141fa9160a04305047e3ceb523ca3c2a693c0df034a01e4693869d00d6105c8174d27854a349a698c6b11d691c7e0ab871f1f9e36f414f80e11d621ac47b8901323ca3c247a281ad00f211a40a087610d3a01ac697c417202d32ce65986a29a4f11a43b04c8f81da07140c88c8e9a4317c40694d1f860e12fc092802f040e15cc3394d0780660f8a38fc3950e3d33f631b86728e3f04ec241cf330d623a320abc0bf02ae3f5481580eb008a40bc03984031ffe0a9402c807f0b061f148b082650e0e02a43bc84450e3e120a679c4c702711c7e232846d01a60b0c8184157817e055c7e7901301d23d1403c829f008a03ac02c807f00e608b420190171f421c7c13280a9088a33cc7b881a52262119423680d305864062679d19b1d6133768318cb58e7e185238fc1c9053e0b1c38f9187192f160c106415782ae3cfc7ae81cd01d208b464b8f3882af017c09d86a1017e055c06280eb1bce03940d281cd053a01ec65a8cb9a37647b463a4cb588d611b46f48caf1bd9055e05f86a10276055c65a80e5034a379c6248741009a073414e807b08d246ec3b091ed0ee6091c1328267014a02a46ce8195032e11143398c9f1bba37ac2088486996b01341168073080601fc0d281cd196a039414e807b23761d848f68773048e099413380a9242a3f0265ac059039a0a742328cb5048e099c7e0846d19c63f1a65ac29d0e1a461c8b0846919e532ce37881c099271194769846d19c63b62640c0c506f531fe68f837a989f133c3b1428b8b7e154c2b0820682af35640e680e5045a324a09dc6a1039a055c070813b19fa04ec0ab86a1017e0a2c0628c4f01c2073414e91e5196a07347348e21035a332c03d824d22e2477423585411cd5313e0e68e0901c232d2376c28d0d39148e146869d00c601ac01c8e69082e39b2146c1cd0e1231d2145c13b02ae1a8405f828d01c2073414e828b0a46073403d91e51c4206b42a08e691cd611ac8dd8423221e1e7410581330a51148e0e6828b01c20a7403d91e5038a38840b881ad01f639b4376806b0d3a1b0421f91390ec204dc0ad815922c2148c19e85811cd60df433d8e6e8ddb105c734428d8d4207340ab828b02763822145c0e1053a01ec13480390dd904ee0ab80e10d4202fc63f828b1d3a0a347bb813b018a3e2c8f28eed01f606b40e6829d00f6337413282671ece0c1c65c8171189e31d6665824c989f1c3c8b8914323ba0564235846d067a3e346838f90851b3a740a28d20827731fc35081571d3a013465980e102a204ec0ca819719ba099413380a91ece11143398c9f1f0a31d47c5413b809a03840e6829d014a099409d428b98fe055c35080bf1a4e0a2c7bb8ce51a410a2e8f28eed01f606b46408f67060e03840a8829d00f60a3406280c71f160a2c0b88c4f0d3a1b0421f8761026e056c291846d098a13ac7c68f911a5b19ec29e4c4f80d6105c7c7428b9972313c14590b906f50a36659828d032a065c64a475582b21d541264d2b867a0562146c307009e32e40538129051a0a2c694c51b0ce5349e63f8e9c9a4b0a4c8d84c7f82ae1a8405f80ed01c20a7403d81c50a32062c0c88d25191e013c63f4d03a30a019a63fc0ed02a231fc7408ed30ce6340c2228c7f02a206b42a08ed50ce611ac22c87611d961dcc3ec4d2581da07140c580e1039a324e64b8ea69903038414e82671961149631e863706750a4e349872082af1a840e680bf0a4a055c1498e31042709a406d821285270a4c07480db1cd10a4e0e68293196a3512149c0f119260a4c0248073080632040e6829d19ba09a473686d70dfe1c1c8b887790f6a093419e859f0b02122c737846b058639ac683c67b06fd32060e6829d1cd2411c1348c81048d324e116829282af1a846498d9102ae03a47c541579a0e3ddc075804500e6073414e8f8b042609948c780a902ae3454690d1e51dd9345603d8d1482af147c0ce866f02ad320619a8c809a0f07341168c971ecd324e3508d071925347e161867c9a0f03a4683826523363b4a68cc5832091341e3e28cf38b0641c2649c0ed017e14943508c9319e636740278cdd04ca02a42228cf11bce341c6478d709a0f0a7403d81ad0a8237a423584898ec21222681c28d0151324e05f86a119263374132804501da02a4222919b045a01cc201829d1a26341c681833512021c1c3bc848c9a2f1e8c2d04d03a31e064c8cd8cf1045a340c680813e9a0f463c0c9919b1a0d344e0e6807b1da6344c03d8e811a2b06b418c8901221e477a689d0491e2206b43814ce188d24432649c233039a338410945258a4a03a406d8c931cd134461cd83fc992714940748f8b192603a46f34c93992633ee0c590a8992703a406a8cfb04ca099c7e0918f032606446498d1f1a3a19ca67dc6a119f608b407480d5038a064c6838d0fa08e33947924d0d8c9e19f2683ccf1045a347c68e813e99f7011406a90a9032233ec4a480a90b8e182a67dc5cf0521149635081cd0a4a33ec67eccb51c6133ee0e6829d00f633ec6a282690f8a091c38691ed0d8a35648f28d71035a)) (q (ReplayFast.packedGroup 6 0xa9436b822b045e3d9c1c38fb09e8f08ac77d4d19810e0a940e6817102e61c446c88f7f008e0cfc126870d0d8a1be435c8eed0e3a08ac08f8f6705de00fc13581e6990b44fc68c8dd723de321279fd1e51ae1346615286d71d6a0a940e6833f0d8e093407c870d230e46341fbc22f07ed04fe09d82a5027e3cfc3ed8d191bae364419f86918d22070268cc13b017e3d1c8f28d191d8d3d1e68c8f17045e339481b4d19854a073419f824d0e1a461c117890122c20c5468c4f3f9e7e35148af8d589e7f04fc09d81cd1e7e397c36391ef01f246347104f3f827602fc11790a9031634c66988ec69d6b08ac7db4d31854a07345aec33f049a1c3475e9187062a240209fc0bf02760a940e6807b027e3ad43ed8b5d1bae351419f8d3096bb0a940e68f3f1cbe0cfc126870d230e08bc5ae89009e7f01643ed8171054a0734785c07b00fe463c132824722e245048ee4eb5827e05c409d82a5039a01ec8548dd71a8a0cfc0d78d3180fe093438691710d8a477435c84651ae2349e02d80d287ef1ad44804193835e06b478b413f827602fc09f8d4505920fda09fc2b7054a07340c9813f1cd1064e0b881928fb706bc0d28f7e87ef05c48c780a5009a35620c9c2c9231d04fe03d8e5f1cde0cfc0d7846d15b504ee09d8dab027e390406b8039032602f403186a70ef247fc7f94193817e3f3c09d813f1c82064c7568f3f1b560fdc15a80d70dae3e6c1148fdb1fe63cfc3ed87c299b715242b6448d8072018a1fbc17102e63dac124c0f50389064e09d8dab027e390406b8fcf1e7e3f9c1258f3f1f9e04ec6d5813f1c82035c01c80631fce0cfc15380d70d3a1a9c38487790492023c7fb8ff3082e123209fc0bf01de04ec6d58f3f19b23f3c66b813f1ed6064c1fb803b007a3e6c7f68ead23861f8664f8cda87ef037c0d287e08497092c34e806300060014363424b867e0a9c21f870907ee003c126419381be0694077817123863ab47cd804d039600ec052806304ca1a74658870921360a6c05e82a70552092c7f38ff9067a054c1bf867b0a4e3fd20abc0ef238633c4027828503261a84054413f82ae04fa67bc0e31fe533d61148f9a87ef0cfc0d78158827f02fc07781c4827702fc7e7813f02763dac72080d91e7e05cc079822b1f36072c01f826b1fee02443568ead0df2011c0f48cf700e504ee05f8f3f027604fc7b586a919ea3f9c75681a519b2335c6938171032e065403f80f3008a01cc1fb840319b2335c7f981c10de61de4242844501520a243394d27808a03cc115918f014e0a1c1448d1f9a5233e6090812902020c2a67bc56708323fb267ac3871fb51aa60738ff2858f0e6c1fd413f817e3f3c09f82c70d523902670c5e501a51aa615a80f3045607147cd81710d521c1606e8ff28d5309ac01f81cb01221aa43848ccb04951a862e68672858f03cc0e2815783163ab209fcfcf1e7e02fc7f3813f1c82055c1158f9a82af06bc19f82a700f2072c12691711fe6037423491dc827f33ec756413b845e02fe05f815702763d1c80d8705027e370c0a28fc6827f04fc16386a11ee50b1e69882c6827f3f547ff81cd00f20a9480d813f1ee606940a18eb51e1603f48f3902d205e160c32bc475221904fe7ea901b01e23384785813f0cae1a36014918c8caf3f5402c8079054a195c0d8902d187240bc81885830d19195e0e682a50cad338603c82a5035a0c64480910f23be40aa32bc657205d1c1609d8f471ffe3f540ab870520351f8665980628e3f03f409e470599ca3f1a35dc5850d1b1a348b046a181ce40aa163d0911c9904fe234902a8277055c350813b1e8a400c03c82c7027e36f40a287e084270e941f2413fa00604fc7b88143210904fe3828f45027e084c0d886ba842739147a28079053e3ac4623917d201e100c809844d0e3d04fe078829f008a04fc0398403202e404c234858304260842163c1570276400c16383911ee132563b6844e98d70c6463542c782761c141634c71841a004c1fe42c782ae0b1c11c4c398586429238dc5530b7d1ac60268eb0858f04ec7a282c7036206b480a8c4f1e110b1e09d82c70d42055c7a2901319f247948018079053e3c2418c8c6b216611a421144838b8616fa163c0f102ae04ec6758ce9187206440c98c950465084e89c871b0e0e1de41638c71090d04fe6748ceb0d62400c18c8f09187206440c9813f046504ee35081cd0426055c09d8f4b072204ec2418e288bb719ec2ed8f6282770e5409d4c859a4e35c238fc46922610fd68f28f1087db073403d81431a3233848234157817e055c38f8fd51e8e3ffc726807907da3dcc0d280d9190a370c81080391d6a47941fa8f0a990b39347ea82a51e8e3dcc0b980d90dae08b47d446d784d632b21f6cfff039a3d1c03c82a51c9a33d467b90951b86035c01c8eb523ca3c2c0d680fb07da05c40c6818f190a09941358fa900a6347c812902f054a1054033869d22721b5a1f6c1cd054a07142a080c5205640b4146846b0d3a45bc886806707da1a2a642c03901ae321284acfff054a393411690a91f5205c41358cad21230374815471f872a1c7a847c141210b3ac4841d1e51e1141e616d8342a0bb11340494d2f88d2379a693d1e51ab11c7e35081570e3e3d1471481cd04251c7e350829f02ae01e409d8e451ee2036c38f8dbd18fa1f867848763099e) (q (ReplayFast.packedGroup 6 0x3c2c0c882b51fda3a02125c537063902ce342824b027602ec05980bf06ea08bc24b81cd01660cfc126870d230e240418a8f7701ce411a342c24b017e04ec05d80b301aa457c34281e701660fdc72f80dd20b50fde0e6833f049a1c348c391e507ed1a16059822f06eb47941ba454d9b22039c6f344979efe039c82d448d9d3a0364704424b827602ec059824b071304fc05f4375839a375c6b8833f0d7246f4126424b839a2d7476341e7839a375c6e68157867e0c5463b413f845e356205dc13b017e02ec7a2813f02ae092c8018eb103ce391401c80630d3a1b046359082864714d418ec5ef0cf9079e18e8eb11e8a33ac67480ef03ce062c0ca81971ee20c8c8fb80631f4200f4650900e86470694659431d9e8a05c40f383751c89079e758824b20063d146758ce901de1ac48e180a5014e3e841328289050e072401d91f70d3a1a7c36086f718d6079c78482ef01fa34a4093424b856a3d1475891e51e1206b407d824b1c8a00e4031869d087e1234666424b9d62479478480fb035a0cbc15a807901de08a40268fa1039200ec8fb8c910d3a1a7c191831d0d8210fc34286f7026e125c6668171014a09940f381e905e6153414941578176055c80583892005055e05d813b027e02fc805815704963912246c17106eb05cc1248f70849700e403182ab0d3a44e41148fa1202e072464b4157a0163d14077807f055606bc9238f0900b601e41148fa1202e07248fb869d22721d8410684650b02406415b80d2827f02ec09d80bf1b7a08bc7a28157027d064e7fa81c482af4794758413f9b7a405c1158fa10392400c784831918d61b248878583041d02ee09d80bf027e064c05d81571c5200e415a82a50dda018a0abc0ef0176328c0a883750d3a47dc0318f39007a470c7ab87e11d1902ee246824b056a054415286f501760a3434e806b081a3f0468e8156817703bc03f81b1034a02ec1528fd51f1a016c61c8f911f161614206868722c11bd615a82a50dda47da291c46d1cdd092e125848d856a0a94291424b84961a741bac2a5039a1c24126833d1cd5092e8fb806300d600dc01e824b01de0ad424691c3050a02a428f86eb032a05441ba90691a4632821bac07f082e0dd468746eb9dae105c769448d81de01fc15a8ce506eb016c810424b84523f1420b8fc0832704fc09d80bf03263d4c375824b091a0dd434e448d891a38a2125c13f032602fc09d86eb1ea638a401c82a5039a092c03182470d3a09ac89c8f3912020c541148f4a86eb0a940e691390e1224041ba824c8dd73d4c37a8f331f8e0a940e686eb23ee08a479c46f581de32140e246eb8d3a44e4384890106e6093236ac64f0a6a1a0235dc0390826113403285dba3a6024a0cdc6a70ef2122a0c9c13f02760a9405f8193035e066c72f803900c61a7489c91610b06417a0cdc1af0fb60a942ed888a832702fc09d813f03260a940e6824b049a0cfc0cd424b854a01ec12543f38b8e16fa1f7ccb323ed092e3869171230a461c8ee806b07de45820c9c2a5039a064c78b833f049609340b8870d230a47dc0318efb00721aea0c9c2a50daa064c88b831f206e03ec1f982291f6d0fce15281cd00f600ec8fb869d0d821d8434283f3026d1aee8e18e208bb709941428cb11f6d04fe09d80bf027e1aec6c186eb1dc61bd405d82b5054a07341158f610ffa3ccc0d58f5f0bb645842c083810cf63d8a3fecf39215205c436b8ff51c511d162fc867c8deb03cc02c82b5054a073465c828d08ca1bd40698019005201fc7148d1904d600fc36b8e8d03ce05c4177811e8dd70a940e687fd017606d47af86eb0bb70ad437f870722e21d14126833d0bb60dfa3fec0f300b20ad415281cd045e3d2c18c89010dfe45c4123822b1e724084135807f1c511bae4808319045e3d2a35dc2b50d7603cc07780f51a8a36440b981a5054a0a3437546bb8d761ff46c881a51a5e35c402d902e8ffb1aec3fe9085836215046f447fd856a1aec6978d7100b631243a08cb908ca034c6ac81c50ffa14640c690318b8619ca812c1730dae08a46ce4f47a27e3c2a697c1ad056a34bc65c46bb854a1aec7a39025210a1b5c11590311ecd421604382b5054a07340b881730e22011c07e822b023e3d9c177803f04d60a3437a81e6a04b3d1c152822f204a1b5c842509588d23e2a848c5530ae942161158ce59df633947d8502582e61bf27a3c2b5054a3d1c854817107021b5c1158059056a409406984650a6e32e40d88fc29e8f0a9489f86d71e163d1a735c2b506f51aee73586bb1c6240c60d28059205f0ad481082b50ffa0e04816c5c32057178c2de46bb80b20ad403f80d308ca0a9481581a503623e3461c86bb1f2140ae02c82b500fe4086069846519713f560d281ad1dd939ae02c82b51faa40841c0902501a6119429b8cb9036239aa812c019005218aa810d0a9056a3fd60c88fed86f6463408390b899730a940e6807b19713f560e281711e162b7c7104f0b856a0a940e68eb5835a1d5607d8ccb0ea91a4602c8f0a827f04ec15280bf027e03cc07780f51b06375c6c88d450fb60cfc0b98690827f04ec05f813f1ea6360c75a8f33045e3f1e1c38f4a9ee70c7c4804eb5854a42a40b88c851c521b5c68cc22b1e7132160c58e8c8c5718ac09e413f827602fc09f8c851a323ad46eb838f1b213ad615286d71d6a) (ReplayFast.packedGroup 6 0x8ac7d081c901e63d1411790031d62011c1e58e45007e405c09d862b1e1104ee03c80fb0632311c8078583073605bc10740b1817e055c05880df01c6035c7c58e691a3a0544769919b05120a1c2a186728163055c09f813b027e055c05891e5092d04fe0ab80bf027e064c6c183cb0919064e0ab80d5027e07140c580b101fa04f426d917d0d9104fe7468157017e02c476980dd027e035470482b5032504fe3fe815701aa02fc1fb83888163055c05980bf0162039c6f38f25045e050c82340b182ae035422181cd00f602fc09f80b11b223bb4146822b008e03ec7bb8f6700e60c6420c89011f0a1bfc1cd80430d1102c609f81570162035422182a5039a02fc29181e7056a07140b8818b0eaa0fb2291c0d507ef08bc6f380dd22be351209fce9d02ae02c406a8443054a073405f813f1a620ad474081c502e21d521f6cf2501ba38820f3c1e7045609240c583f711150a361178d9082af02cc1f68157051a3ccc74681410d410a360ab83ed088602cc14680be86eb158462d428d8cae0a341ba91e5056a3f5434281410a4632e2342c2b50dae32e21bac28d23d6195c7ea870d056a42540a08caf06e9195e14691e50cae1f6c1c781cd054a0cfc126870f0e863bb418f83768caf3dfc0a08f16851b0734152828d00f61ae47358763067a09348b884cf0cae069434291dc8d731f6c76386b90d1d1b5e7c5846b1f191ae6232828d00b63b4c342846d1db2479c15b802922561c72342c6851da50a3674081411d39055e1f68443016602fc0ab8e8d054a0a347a581450d434794771428d81ea07140b8818b045238a436b8f3882af02fc059844307da0a3415281cd02ae0ad435091e50d711b1e30086728d7315042918f27036232e2350c0f5038a05c415a8eb482af1a840ab9037028a479478b4157839a06bc0ab8ada8d4303d415281c502e2062c35082a5039a1b1c07d91e51c421b5c1148efa86eb3c942368f2a851b03d415283750e060ad41c086b91c1200e4146869d0dd6019a35cc6b9056a01fc69384650a6e1c340d88ed48e1b0ad465c46b98d723a02381c3751a611ae60a28ebc86eb03d41ba81c50a321ae40d083671cd51ae61ba82b5191e3a040d68ed30a8232e4342c46b1da90dd615283750d091a8611487c28d2319bc301468581ea07140b882290d090dd607a8ec7054a073419f824d0e1a07148c38f7306ea2b7a291cf2508d63c9a1f6c443016602fc29183ed1b2235646c186911b9a050c79f46919bce0a9434880ef0d711a461528691034a1a8435cd0251a891a866248741054a073403d846923ba45c41238265014a02a40cb81950d411a4602680531a8a1ae46ce46579f1e3e342c183f58362195a1f6c0bf08860a940e6807b01661a4411783ed1e663d747a58f6102863b8c07e91e70b0611a47af81ab22190fb605f80b308861a4411783ed034a06c47ea91eb1f190fb61fa82a5039a01ec8f287c507da3ca43818f2487eb0a947bb81a507da0fd20abc2a5039a055a56dd037208e11a434747c5854a3e2c68a8eec8d7305cc36b469181e63a3411786911a62066415a807f00b23a7464981a519711a4611580f3054a08bc69882b50d221c443424691854a073474e81a50d21148e05f80f508860a9435c85230e82360c6248de7038a05c40c5818f031a351436b8d9d0452079c15a86730c0237b423690851971079e15281e68a47110c05f822b0a463ce47b083cb0f8a38a2291c0bf22fa100c023822b01ea110c152824902e2062c0c7818d07ee222c15a85230dae3f0456d862b1df52b6e0d68cb908d615047e14523854a0ad41468773225239a463386730c02148c24543f7854a0fda445ce5f1f6e417c3e2c26b0b061f1235cce8d017e110c09f8249111634c415a86b8911702fc221813f04920a940c88d130ffa0ad47f647fd9a62110a3e1ce5f0dae3eda342cea70dae3822221c0b30d0a36ac2218cc71ed5110e3428dab19ee02cc3428dab0f863f6c0a284431e011f0e7f986851b5602fc75687051c8203d40e2817119ea00e41358cb68e0b03d48af46a980f60a9c89746858d0a1c143548f6a8e0b1a1405f8ead07961c147204685817e02cc756822f1fb61a147b581430f851bee1b5830a8d1f01ec153833f15b51a1605f80f31d5a08ac7cd8cd919ae0f2c720826b038a14640b8818d195a0aa433986011ff10f2e079804700e608bc11586852336062c1448cf9014e0f2c2a6c51708b502ee37d868e816702ec059854d1b7a1f8607190128dfb444c106454d816602ec2a68f7101ce404a2a6c0b30a9a391405d80dd202515360598ceb19d202ec06a80bf008a08bc2a686852336062c14482851a3e029a2a6ceb1016702ec05980d701c639a405d80b301c6037c06a854d22be3e2a37ac3a507c1153605d80b301c63b4a1bac1cd186d02ce05d80b306ea123671480dd1eb90dd606a8e8d22be04ee79980e71eb902ce05d813b017e02cc1ba848d0a9a1b22376c1250a3a067a2a6c22f008e03542a6862b81fa18aa2a6cc5501ba343a246c375091a03548af854c891b47942464685850e06548c7448d845e33ec342437586ea1234364cd4501ba379a246c48d056a42a435cc51903420d9c1bd437581aa0dd42a68c8f1e8e35c2358c7b10f1e13c21bac375092f125c74e46858dfa039c687449781ce3b4a1bad0a902e2))))) (q (q (q (ReplayFast.packedGroup 6 0x12d230cc01b0c313e4602880ac8ad7152c2b58c37986e1eb2100c07f0106174c10082969f1f0c5c7cc4f8b8ef61e1c2644ca9810a01fc016801919521172711c0850106188c24147338c9a1cca70fcf8b1c46111c70f4f8b8892112c7904f7f8c921b42763c5c31d8d3df61da8f778fa23dce3c184ae9ed7172c3394f678a3e11827b1c5e10c093d2e2868f4a9ea7145c2e68f529ec315ac7afc7a90e4d3d760fc828e9eaf0b6417945dd88e617727aace6104d63ee2725c26b04ce392a71ace3504d23e9a7a9c08500fe11827a8c54b0ad53d2e04280810a62141a744c0831d123d2c0b98e929e9701fc0418dfe9e8f107c2784efb810a02042878efa9e7f19148744f398c8a3cce09984c921b212c2784c23f083e402c784831f1f9d3ca62a5823f1e37107c2d64f1789264352785c2f31e031cac3c246ed80fe00a400c80810dda066277dc49b0a113b9629086809dc714842794349847e0d242d48ee18f761cea76cc7a90ad13a2604180811d113b5601c849788de125a763c085010640aa745ce8b1d4f3a9c74c4eb58e6e1cba643cc8706513ab62f186069d4f05cc7024e8d80a202a2715c1dd03be18d26f6c63503be42e26bbc07b053a46ea698c46f073e10048c984289a5f03ec8794d299efa05cc7a84d23855606dc8b74d1f888e113472f427b81de09ec0544d0d86aa059a488c2b104ee074412d48d1809201ca306c60d1222343446849118a6a23461c082b50c1118360e284d7191a146466f87d309b618323e9c4a10ea91836161838119be137419d860d038a0dac8908c8d067a146446887d311d61f0a468d12106d6146431e867305860e043278cdf191a17bc2f185e90b96173c2e686011a3a009402c805b00ba22d412e823509aa42e40f1848f029e241c25787810ef61ea486e891120fa234448ec54b0ad92446488891d117e165c2b74d1d99d2034c04090b8916b22d445483b311a122d61da83af1169322622484471c0d183631382e319110cb60768e0a864b0c94306832c9a3300e422480929a2b13b42124d0f84d2343a689c0530249343e04891c5239d33ee0d680fb02b133de66f860899eb48242434ce981060aec0694ce58b8e16ea66cc5130341335e07d8df68d131a2434f4ccd9aee16946b84cc780ae00d265cc1cb04d6473a644c37b06fa0b0c6444cb781420a52659c29d0396099c1234cb188ee15fc1fe4cad820a04f2651c35505760dea650c35518a5324e26b84db07c10a261448c8f81de02a2642c5410a0931f62a4856a98ef12442584c678a2a19ca494c4a10a0904a607f8166824704a400d812284e309c44944c5f85760e0262dc5690f4e1ee23f0c5cb0c150fa63f0845087bf0f7c00f83e898ab0e841f04c498c4615da61bc72b05e12d7621a813a968b0b8c85c4adf8936130a56dc2010621247e3bf84ae874718bc2bb857500ae0e8c1f0490f8f6e1c4a47fd0ed236d23ce12a835e91cb1dfc39c48998aa616e241dc511086a140a3f1c5130ea91f863db87688eab058c282474f80f201f437584930f1e1c0e3bf84b08b571d3c3ba45018aae155401a43478936140a138c50104e10b4e165912484e316ac29b83470f221eec38187150fc601d403b807b0c0e0b143f0867f056a034c1698271107516ae44c8501868e1e443dd85aa89f30d94339434780f201f41a3848f09f213dc47f44f989f20d1c312867d0bde17c43aa87e300ea01e403e807700f6128425488f30a02151435c8e2b098e04f470945018952189433e85ef0be21a0428087c302ce0d542a286b91c89206e3e18682868f0d1c40d84f90eaa1f8c03a87c311331f8433e47c38be217bc372c9250a890d1e3aa84f90a8a06e437288e5068e1f8434046e589f201e403b86170c7219f448785e302f2247c37287bb0d690d1e1b8875509f21f0c47f85050cb201e403b807b0ce605e41a786e111321cd41a349258386034a472c07900ee1c0c3df888b8dd2317c0bc47fd82360c423f0c647124913e603c807d0a4214c429a88ff11e6125427c47db8d7215123e2c7710e3209ca3e1c07900fa1bac27b88e5092a135c479475580f201f4286851511fe1bac472471d8c3616e238dc7350dc11c3e3b687908e1b0b6c1a4470583a2097235ac07d00f61bda0f5c67906b5064e0f586b503263f9a2d5c07d00f6175c2f185aa8e0701f403d85cb0b86243c48f86f78a9616b22d5c5ab123d1bae24984f68daf0aec1aa83828d8f1d748b4910f22de002c10646b980fe03b406946a18a221422342c051014d0dde19f83768caf330c8ca83a1212d148e32b81ad0a45195e32b8ee1036a3d5232bc1b3035e06dc7724523836206bc78d4497873e103c246c3fd0eb2019a221c2a3055e392a1fbc4c70faa42d409c43ed807a038420a8066879715642dc43898a32068a146c5851cdd0a1e02280a683d71ad478b41e7820a46320c9c31f063240da0b7c4a10a05055e0828166827f0c5c09a413b894214342968502817f03fc0bf81668167171438d40b1817e02cc0588fcf027636f409f908f1ee104fe09d8dbd0fc23ac4841813b1b7a3d14758870501ea33ac6748c7d038a0ab40c7818d0d8e406209dc0f304563e840e4813b1ee208bc80181431e123ac407e804723ce01cc80a9017080610645a2900f0086159c2c1839b07fa1d5c3ae86f7221e07ac199820e8277) (ReplayFast.packedGroup 6 0x74416a807900fa01dc1f68e2906aa163e71880f104690fb6075823480171ef42e78c5d1e62172c00580b500fa01dc8dc8e410b1e39348df81d1040e0974736804900ae0af46a28e631cde0fb42c086fc8b1f01dc03e8c5d1c8218041588e6d1cde09742c081df0b1e09c28dfc075046a016430491bd88fe397e15e80d29c6301f403b8e5f1c9a0e2c71851b998ba20c422280a9003a01140278f4184ba0ac411a4f318f7a20c42e784450cde01e403b807b08f610f46618033003e0ea427f91b91c4e02a414480ed1e820e5479851b980f201dc62e826104ba031415d82bd01520d6c7168e250c4e46d62c2859504e120fe2e7883e90670ed441948d98c4e0d6244ac07700f6211c469891a905b01dc03d8895105a234e0f2827290bf058c8cb485189c223b2418c5cb1062173446948318b9a173c03b807b1062170c0f288d904e6243c35a47bd8b86217c2e5885b0d6a1ef43b7807d00ee173442884510b9e209c03d87bf0e3246d42b38272a36b172c42d85c310be1ad43dc87a70a9617344288569076221341da84e110a546ce1b18358a3470d6c1b0836518c933b60768ceca34318c42c846878aa617142bb40e181c212362468686a33f0ed448e519da17209dc3e7519997ee0ed45e9428781d60a1a84cc0472131465e24d8504a327157401a5191873a111c2124c5d83ae31728c5c0430822159c1dd4c418a320db46205189839e086a8c1c255052146067598d5504563a8a8bfc051014944b603c80fb035a44b285ac58521691be635686f903d145ee28d84c2a2ef14d480a5175892612ba8b5c4ff02d109fe1a6827e9aef473c8f68d769c8301dc03e8e40a2bb08a42bb515b8a22118289fc0c303890fbe6c784051b2505461f7815100b244fc6498de2a27f101c202916aa24f06e429085449f8b19442c84db1880a35ca649c40b22b531466d484071b6123c613680948e83172c7e243ef881e1034204906d02a305442018027002e0fbc3a083e1097e457402c8403004e005c1f084bf07c6017402d8d4d1aa6357c2638583227e324c27188f10aa215dc0fe833a8e830fbc20180270046005c89384bf18a20f9409283070aee18a43a051739a9a103c7425163830607128b0c23f20c5457e3c2872b05f10fbe02c83ef097e35542068ebe87df01648af83ef1b9d457e2018059081a355402c870b22c543ce070829f0ec243cc34e800300c5447e06780cd004e470488f8154a2ab0734886456f9ebe15ba843c2a522c131062e786728e8312fc8aa415182a2449c2018059004e005c3a08c411bde10148af8de08e83449c0a89087080614fc8b984050e81455662891548e8301643a08de318a312fc8ba474180b21adc02c8c5122ee378a210c4210e8145de25f91150ce545ce8938151210e45ae02c8df0a29b379c2258d46a10f100c02c8027002e102c2038ddf183e457a0a8c40902a10fbe207904c82a3449c0a88403004e005c1f7915f22990fbe893916b0a8245cc29f908707de138c3ff43ef82a2100c0118017222a0494090863d060e05c43399175081a037c02d8f211f7a069c1f75175804e005c1f285d107c145ce0a88403004e005c8af840d1f0d45ae0a88403004e005c206906b22bf12fc8af5163804e005c8afc3e507c217448aa508782a2100c0138023002e457c25f83e507c2049409086390ba2421a8afc05b081a41ac790854102823e1a893d12722bb10342078edaa24f01648938d5aa2b7101c6ef51598aa215da8aac023002e049409091538c7a421a8a8c2ab248d164e2c986230b1d3cbe0d38f2ea29b103c82251498812410a8a3c00d0801451636081349ed718e47b551418baa028c231513f804e005c2e685cb07c543fe32690fea257033c013912aa27b0e7c2124d2f835a34ba899cd511a6605cc6a7512f802a478c200512b8b9a170c21e512780b2102c6af4f8b8c8a12447c584b2891b004c002848ca24b172c2ba51218a9215a288bc05b00b2445a095c12f025644b288ec059223710342058df2841347dc34e82090ec1445e73a91171aaa44660a18d4ca22f016c73a80591aa14456011801702420dac0924e759cea051c0a08e7a9ceb3a5c0a28e74a2271c8c17951078b063a12882c31f1f05440e0a08e82a1ff01742f48592a1fb0d8c339508786d6421a874c5130ce5436663b90cb9e0246da3fac7f90fde0fc43fa50c98aa216422cec75d0f661672863c29f22191a1e343820ca18b18bc31981e0a17f0d941ad50bd839242d6156820c9a07121468187768dbb011407580728b8315642e04245818e031433d85fe82b30e8421d4091867e09a404881590006003c68740918dba450c8f686af048a001404850b1814a02a4852c367210d4286276815c9a1f0a746874139835a03ec09c509d836a46ea84ac0ed03020292847c4a3210b0ea431a4129830e04a2841c47d0b620ea421e505b924a3f52817c7bb0f2140ae32b90a2a04b1edc3905021883a169a80cc54b0a9e2f2a3c5c78b02f13e6e0478f9aa02b17a47fac64d0cf90bd61d984b70f021e143d4872b0ada184417a4ff387663fb62a585689fab14642a24fcf894213527e3c66f0cda067c0ce804d01513f162a885749f871dbc3d54c558aee15d402b8c5498b7152c62d85a69f83152c3d287b70b4d3ede1b685d501460a527d3c3c307aa00d27cdc17d21ce)) (q (ReplayFast.packedGroup 6 0xe4c17951e18b020c9a143c2870531477e28684f8a3af12a40b28504a3ab0b4430551c7876a430a758c51302c63ac289fc3650a220b3c4198454996f11f42ff4455859e0d9422a82cf196e13e430f854506be471c0e2445588aa44fa65bc2cf010a10b42888cb691b3236434051d387663d0a8e8c4930922300289fc2d1052932de1b2854509f2187c1ac913f05a632dc1618606996f0b4c65b80d289f3197c27c51cd8cb2193c31a51cb84f2181a3aac085006a047c3aa51c782d2031c0189194a1bf2314441833102a10b3e16790dea35346a430150dfa1be472c1b2865f238e145c67e8bfea3970d9432f823d083a471c28b8cfd0ce618e461a8c25185e124c38186f6a38f0d9432f91c70c2e41fa8e3c365049e197c8d1831d0d0246541a883a707520e8431a8d1d0cd2028423151c5805e00c413180d1232946fe018801f024946e63dd86f6a36b3c04257491b879a246a8d1c027234546ce2518034a35311f48ca83a11235468e0679194a3230b4c3035183a1da41e286fd0df0c05459e3c187aaa1bf11f415e90de8b2b19342ca514187520e842ba50df84c600cc8ca50db85b2153c86d50b18aa2422a850c1f90af51c0e38187b8a11719242c5505d874e00c43258fffa31a13527b8c03505d6129431a4f458c8e0c727a1c4930dd6437c2574f379e6e0c727a0c6811e6f185c339443188fa181a167c431059d391e15d905a886310c42888f4088630214218842d1e86028c1b681611e8a098c79b82b11c8d1c3638690ed23613d1601281d105a60a627a1c51102c63d0684585049e731ec43dc85ac9e630ecc86142cf859e144428285110cba187479886729e6f098c06680349e6309e43054eb18a0a187432e84f89c9b0cc47ab42cf885a3934288836504a6059421880850a8a071406180a1059d3a560e285449c9b39340b3802f0046098c8b391a89cdf0b446324e69896e439c0bb4e63a2be12da72fc1d70572098a1c2ce95070a3a62726c0c504c600bc0b34e4b8c8e1a02167c2cf0069391e0fb8298859f118c02b82cf05313916248891f923e1ee2720c6390ce5340e0718d0281230a840484ce78cbe42c2354c1af0d511a3e0d7868e81fb03f46734d0f81b6343a71ace4b1c690fde0da83f686ef0a9c1bb4e318c62468a716c5c9230523c601f88f09927103c6494ca98a2e32a2655c1b12141329606e905c993b0ad48a74c9b89223ce209fc1b3027d31962e6860a8d77037435d47d781ce1f5a3b7c5130edd217e287885e989b119c8c8491b8a3e45023e9c5130fa51f1e06b87c6913301e403e8ca500f632748eb8c9b245a32ac31486212369211e17191b28f7b171444c427f857609fa100c36904011bf62d98c648b1f0ae4626428d8b9e170c2e680af051a031c05580a9107e007c220428d8b9e170c2e680af198610f441f801f015902be1f688c1015100062e180008017013c10340018dfa01e403b807d000238a403d8e4500161ef42e785cb18ba390405780d104ba097c0e883551c72163c341828c8b1f01f403b85eb1cda160c138428d9236079442340af8dfa000405780770dfa01ec03e80011c8a173c62e80791c52031412e825f03a20d5416a858e815f01dc03e80af1cd102de12e82bd05621822057c07700f601f472285cf18ba390403e8077015e351402c80b7051a38962c98270816f01dc03e807b1c8a01d472f40af815e02dc05a807d00ee103424685831cd920c6661843d09361d561d084c280031ef400585cf0dfa20c4222866d00021d5403b807b00f2389c6ff817f0a891d5603c807718ba1c5c068847d04ba097c01981df0882058c2828e251c5a18948da4717998610f401983a70eaa0982000c7170dfa01dc03d8e471c62000469e80471bfd38c637e807700f601e47138dff01fe047a489c22f0c1100060578001081a019c05780b70335230600e801f112b0974068843c8e2f1ef400585cf18ba1c5c46082bb057a1a0c44a48c198ba20c4222825d04be00cc220843d08fa23a444ac5cb00fa01ec2c98271112a2302474c66d0cfa1a0c31288e386aa141244ac7bf0e322252460c54f0b5922de2c2848c8dfb1ef400586fd116e19b40768544916f173c41884450152013403e807b1d621114054804f008a007462e8f408edf058c28346fd8f7a002c41884450cda1bf406380eb198610f4019801f07420e9c28285cf07da02b40c384c30f7a20c422280ad0b96081c3b746fd9062111433685cf1d1a02ac054801d003e011402786fd088210f4068825d0edd20fe337866d1067058c416c5050c6642e23b7c8310cda01e403d85cb0ede20b479b81810a8920b620d882d116e0ebc471482d83ca20ca3b7c07900fa01dc03d84511e861da43b881630e6a1c6467b882c8e2f20c403e807700f620fc2e5891303ca09cc38b876f08a20ed41d888e909c2230267bc07900f61c3237ec01f009a2b7c22043ed818a031c12e80330879002e3de8831088a01e403e807700f6173c798800b1e8a391437e804f051242541f68ffe8dfb01f403d80771c8a172c41885cf088a3e8437e80ef0512405c8098e8d008a403c6de84130ace106c45b46fd80f601f403b8e451062173c2228fff0dfa03b467b807b00fa3dc47ff838b20151bf603b807b00fa391403c8f45015606041f6c3951ee1002e79885cf18ba002c062825d04be) (q (ReplayFast.packedGroup 6 0x1c843d487bb0e5a3fb48f085a68ee317342e585cf0cde19b450a8aa3159244fc04783b5047a11444168771029e222a1f6c5cd2256173c33780850d06236423e85f107da034a533c65f0c8e392c7a2867d087a420c1d3850506a618d2504c23d0ded27261a585cd0b9e107405789c9141217343368a67179e47ec5eb4bcf8b9630b2533c5cf14e127264e48a67179e3c2c0f28fc3876a47ca785c34b0b9e173405785cb14020d2c3368a67179e10740479201075e172c5d184e7185d2f3e4e48a67069617342e58bcf03ca2f6490391eb123932568fe8f5694cf3c2c20e834b14ce0ed42e785cd015e17342e585cf14e6139c1ef8a3b024612dc768878108163252785c34b0b9e17345234a678696173c2e58a6691c7238c3d549c98696173c2e680af139210741a5866d0cde172c7858acb1f860ed404784510ed21dc43db86e90dee08f4416814f02f206e433685449f8717345524f0b8696173c50b40af8cda02bc41f4bd18c4a1a021a5cbd1069530de16c82931c992fc616c86430d252f4628889c113c52ede16a860a95bb18442d348ad82a222b2501c2d905e127f67af82f893df476430549eda3d2182a4f1c5451d2a03d430549cd85aa034a4e0c65f06ce058c8f849b78a9624741d684630c06182c04385d7058a169c48782748ed71e043c287a90dd21dac48e489585f2398c39483ad0dce118c043817c8f7f3c2c63b476b82fa0eb4043846287270b5456e434f84d61bda1a5c393083a1efc80a876b23ea0d3c1a589b713de27b44e689eb138207942a791ab0e4e1eec2d385d713e220ce323867c86970e4c3df91f5069e20cc1a58a4d176e2c245f881e5011e46ac393871523be09d21a5c65f083a22544f181e51e821c9c8d5834b1615278e32f834b149d26e616c833103ca0bc244ac65f06962fca419c7bf23ea0d3c32f834b155d0d3e1c987bf0ed640541a78833112a278c4dc8a0313a227f41da81e50a920b641988a21986e15b244aca210ed6197c1a589fe90671dac32f834b138d1dae32f851306ce20cc79b8716869f1efc1c9876b112a0d3a247c4511f8615b21a7c41d23fe0d3c1da848f011e4212247c65f069629ba1a7d0150cbe2bfc5e88bd505b2393432185491c961434395861519fa123c1a751ff8cbe0d2c61551fb876a023c900489587261efc3b588951443107451083b51e821e0425b4f418a961eec7a04a218a96405432f841d1442079480c86370fb6191c21e867d074e0ea42eb86350b4e0b5c3dc872505ed40665808bd305b20cc432182f10e4e1c843dd86930b4e12442eb8c8b1781288632f834b14890d3e1a78504912b10743df901507261dac57e8a21011e05c40428a13112a1f6c725843d06f200cc0138031003e034c10380ad024e37ec6ff82671c6f0b547004a13a3f6309c591854f0c860b647ab850d142528865328a631442191c2a78e3695fb40645e68afd0c8e38de71b87269d630cbc8714a219c9a288257ece4d15f9284e39087290d261b9c8ff476ba02a10747588aa114262b1c56683b5011e1524228876b0f4e1dfc2b4859715a22a4c26f90c3156d3ac620e8eb10a96483c1da9211011e11443b487b71e833d042d352118cbe0d2c50a520f8cbe0d2c5514eb18cbe2b241a5c6370fb6191c725843d0a1a0e9c1d48cfd069618d271bc7bb0cfa175c2d347bf9d6220cc3df89f323ea38da905c04f015938de3df83931d622ac44198bbb17fe29445fa808f03ca2fd45dd87db087a00cc00f83a1015a081c71b89f9876226f62738b848f7f3ac441987bf141247d41c98eb110661efc4e489bd13ce282c50081e5076a467c3d584dd0f06430c4fc48338a260d9c41947bfa3ea0e4c3df841d17ae29c40478c2d076a421628692009cd3143467e48c1874e42123dfd1f50a1a39a420e8393118205c48eb920b011e1efc9008c2f075e139c5d1520b97b22f3c0f287db087a00cc00f83a1024e081c75292078766139c5bb4e698a1a39a2901d1fd05e539a68eb8393148e05c432f8a7314ce33f41da87db087a007c1d383a1024e14140a7834f1d8a0e3c734520188a21dac3b8877f0dd212d48ffc17b091e053c28247bf83ca0ed43df51fd91c61ca28fdc3311645230646091f5a2821f6c21e48c18a1a0e4c32f841d15aa33f4565854b154a0ed450b808f08a21da43db85a70bae1a4227dc08f08a102be27d88c1015e0d9c0b18125034147c628291ef8c3a19ca8efc2c50c1546ae16c82f6a27f28545648aa3011e0ed41f486f69d630e4c44ac7db087a00cc8d5825c8fb711f430144fb805e00c444a439386ca197c042913f1d620e4c3ed8cfd09f60d748ef8f45087a009c169860aa3bf47bc1c047db86ca44fc758839323de197c8ef87db17fd477e1b2913f1d620e4c8f7865f23be1f6c61a51df86ca3ac48f7865f0fb60d9456a91df0c722f6461783b523e247ce8cf91eb8f561eb4395878323d60bda8f8c1e305a20a423edc0850a1a3cdc21e802705a61f6c14a51ef818a0344165843d052a007c05351eb8c2612d27a0c5d70c05238e3c184b68f7f467c7e1845087270e4c47187bf17fd0e4e1c988e38c6e477a1c9c3930c72477a1c9c3930f7f0d9432f850d23be3d0430e88e2872730d411e913f1d62107428691df0c3a14140a78ad517b2282c61786f7076a1ee43df87250efe1ba425a81770c26) (ReplayFast.packedGroup 6 0x19fa8ffc5cb0af547f60ce81a101da02a28fdc49320f947d600e803307c147ce0ff857aa3e32a5419b8984a3d726744af47ef82a21fba425c151109547a604080212351095e878835883c300940f0825701a5474e8e9913ea3c3020401589bca3bf330c23d847d106547660998956a3a7033412e51a986b60d7404190f0a3470204041835ca28312648e6513f86ce43c401a815f82be26f2878c2e905d600d286dc08100fe06824cec331066e259a4c5c99d083e262a82ec2b104b93fce1ac86fd0c693cde2e58cfc985b18e42e88cec97af30b41da8bd69d4b1c8c3c4475587421102167c5cf09f10a361668230815f02bc31d865f010a0b3c8d185150a8a0a34661844101a200cc018801f074e0e843aa84c306ce05fc33985cf137a435c1c086270639339e52f89b9163d33062a78c2693fb00c400f811e93c7013407780a4937b42e41ad82bb04b90a3628d85cd0c7633b427c828c936f18c41ac428d8a3617342a2828d19cd1f462ab81ef0aed0b3e057885f0936143c8eb82cf0b9a278a22ac6510c690fb64fe891c859f0a3421e8033004e007c3aa428d818e3a52057c7d10b9a02bc146863719da11541f6428d851a0b3c5fd48e98b9645023e8c28d059e02bc6618bfb1e8a2ff2167c8e90fa20b3c05785cd07db197c1f648e98fa217341678637198213e241fc5cb0c051f460578cc3059e3d1422083a908fa422c146905d137a2fe41f88be48ed7125452442cf815e23a43b58ea5051a02bc20e87d10b9a0b3c5858bf3149e079428b883f136d1f4620e8cc3063a189c31f864f17d62fcc5858be30a960b6419884950fa218543d887930e561ee427b82f10dee053c0f2823d06be293a752c28d17fd391e1c083588fb70b4414c476b955e0a3605788e9051a02bc8d180850fb6392c7a283790ed6330a3edc7db051a02bc32f8e470b9a0b3c28b85450372339c79b836715a22cb45378c2b1d4a281a7b9c1e51129391e3ed828d202a02bc661831d0c7e193c5688c1318622cb46158bd50922152416c8f7c8fb70a340578e4711d21f6a723c0af0cbe3d1466185cd059e0fb23edc0af051a1f6c2e68517059e391a752c1e50662225257eca671fd929b624883b31fe6299e7b987aa8fb702bc1469015083a330c22080d1063a00cc018801f0742189c31f8a67040e097453689c90a8a1f6c33790b9029e05a40bf90db15fa0ed47528f4303ca297a86dcc19184e2c8c24990db0dd5272633885191391429624990198922301257ec54b203207945224a6d863a189c89f866f2172053c5648ac306962a8a533c0af1986173c57e48e98b9623a23b5c0d30b9a2eda1a7c51f21e10b3e2e680af2346197c042836519820b3c79b82d286970ed47a1428d815e1dac336866f0b9e0a342e585cd088200c400f90a509ce1374092834f0882007c019820706962b4a1a7c0af0ed61734220801f00624294092866d09ce13742e780330b96081c146866f069e0d2e22083a9198611f484580d1006609741d08031083a29b453381e52352053c0d0834aa35346a41da8ea4a3532f248e98b7694db296453683f114750d3e2e685cf0b9610741a750a58ed602bc2e6866d0b9e172c146866f19860344220803304ba007c018841d185e0d2c61281250342053c7a19095876a2f621a7caa51596285c56283b5092612bc3c087a90eda1eec8cf834f08a12f3e3cf875c8ed702bc3b5865f07da02bc3b5863709f233045e748d9876a0ecc5b9476b986a02bc32f876b0c6e236428b84f907d93d0624983b3095d33b632f90a49983147c22a476b815e23a43b580af19da330428b8e478a8a1f6c6734cc1888200cc00f83a1040e2b5432f8bd9185e29cc50583670a320ed40f28cc10ce533b63b580af083a30942498a0b23522f647a08c2e99cf468c04291950cae007c0768ced19ce4254052861f2172391c1ad513f95922b0c55184931e8144ae0a7823d21713d061da8f410f0212ba167c455059e3eda785c03304b91dae785876b015e197c61a83ed8fb60fb4661476b815e1dac474d1410fb646523b5c8d91e1623a4057865f07da30946178a730926145c0f2854503721dac2585085811e05f2785c171015e11545e7ccc315fb0b442184a67981630a41f88ba2942709741ac49c982d242e2474c171015e197c46c845515aa0fb63ed83ec91b302bc3ed8cc29117185c30d858a8ee327bc65b43eda32a195c28b854519fa007c676434b82d20e041ae40af883a0d2c333866d0b9e172c2e683ed015e299c38b8bfb13e240545578bf716162ee45278bf30a9e079404791ab13921c9a057c3ed17fa0d2c2e785cd015e0fb44f9877106960fb420e888b0a9623640f288e9011e123c1d889bc93931c543dd82750b4e0b142eb8608937b26f45ff48e98b9a2eea46cc5cf14a1222e2e58bf48ee32ac41f6c34b0b9a172c2e7866d0cce10744e48a670e2e0fb45038bd5185647ec53743ed8696173c2e689c90e2e19b43338a670b960fb4445877113fe27944e981e5233e20fe7af91aa8e2f19b441f871708fa23a23b8d12b0b9e02143b889ba911719b433385cd14ce44ac04289c70ee319b441f87c311d10fb64e4834b0cda0fb41b886670b9a299c80a85cb0b9e10743b8888b11b2152c0f291fb2031236657e808f1425222e5328a45144a29ac2a583b505b2393432183310e4e)))) (q (q (ReplayFast.packedGroup 6 0x22d60af83670f9e26f400e812518e51c0e28c836702c627041ad90b9219a14bc674469583c60794558860f86720c2a255c0c70a790d3e1b3834f0c8e12ac3079291116a191c255860f252218fc28c8367143a239c34a8c1317aa2cb41da9275095e1dec3c287870da626bc0998149224e132234ac64d0c8e0d9c5048bc116022f4c34a814f0c8e2c0446d898f24da148428c854502fe4a6234ac3670f9e0d6c381830b06e20cbc258898f0ef604cc3968694943b191c948815f027a19341b38be317f62ee45858bf70a96107c9358a1d029e41f43c787910e621eec37b85a7047a0d644cb837102661a5250ec64d0c8e2fdc5858bfb0e2e0d9c1ad89bd21720dc433b8033047a110437b89970f7204cc3988f2b0d2b1614192460f8c8e1c5c28c8beb180a2f1c58f8491076a12bc3c286d3134a0cd40998f8b224e0522255c61724dd0d3e1b3834f0c1e1a5494884ab116b22d450e8a6f17aa2cb41da91b5137128762a58a09148a268e5e088d585262c0245acbe3149e2fec2a58293161512ae1a7860f0d2a4a4438b836723c222d4473863d0956053c4d1836714120ed449684af252623543bd49a391b62f0458092930a4249b44c7499587662dd2473caa314122b4245ac69525221c5c1b391e117c623ac557863d09562c2c0a792930a4249b44cb46958e2e0d9c8f08beb120e30145e383b5163e269409992930a423e2a307c4e70c1e1a5445a8613092612543b58bb117c22de458281e507620cc493348b58d2a0bbc1b384e70e2e18dc255814f23c2233445a88d9095e1dec3c290dd0e5613cc2909293248222fc199887e916b0d9c50488a90a4213cc3c787250efe22d2466c8cd149a265447387212526235686e8ee2919b23343c7872511aa29244dc8b04919b41f427988cd252d23562a587a724ba287457c925915d11a5634a8493092a48dc553469586ce139c38b86370956053c8f0869511aa2364257877b21ba13cc29092931d6222fa46ac36709ce1c5c31b84ab029e478450488a90a4213cc3c787250efe48dc45acf41247122a680a929311aa22a445a929a90af13cc3c7877f22ea0ecc573926d12ed1a5627386950a9648dc54c8a89243e0ec43d29243081615a2307c36724e6139c38b91e110ae292c42088350c1e184c2488a21161e294c198890383ca499a41ac4e7095e1e043c287a90e5648fc4d18903106a079448e49a3895e1e1439587810f524a4c29b80d313462bf448e859703ca497c2f48a5a94972fa45258b0717662dec0f2833105b20ec4933485786ce1c5c8f09237153a2acc554885714f20ed43228491252612bc290877b0f0e47642644841876a4a521a7c71706ce478492b9261252249bc31e8667069e49cc94e892d1082220c47b929f8a960a4a94ed2930a6e034c04f902aa4e70de42f8867e8527191414989b8869f2abc431929d029e4a4c29084f30f1e1dfc8ba83ad069e429a930c4450e2e30845f58c050a961244939863d1586339e58f926119cd4a761b3835b2172433467485372525495e1b3851924ad4a6e2cb8afca5330d9c8f08519061a0c4411486090cea1f0a4cac9b916111a565f088e716124a4c32285210d2a265294bc52125254a561d98b6ca52714643e1867c8ed7124c3b55291892612545f1524b9fe619fa38bc36723c214640b1853106b626f43b789c106f2009438b90cd2496034a947d02f20f9499e93382f0a327474c7ff455b8ca218d42ad91928abb157410b8590a51b0f14261528b86ce058c62f52898e4a0be2943c331163d211e0f681fb108d13d648e841f0f4a437427a528583da07ec01a52838f9e05fc186528187020b0c15f8592a4ff28245ec527d8b9a118a93dc3b511c6467a93cd1c9090949de2f486028e070b8c85c823d0e0549d619a89aea4e749bc5e34d77853a35da938c6451eed49be2e68ceca4db191434a526b866a265a934c2d906661efa933cf5f1239459e1da81e523561ca43c191748e1f459c48e444f8e1e113a92bc65f24ad1a6e34d87a4a45719149154a6794ce467a752c2f31d4a1322932c77d18ed057e1b3802f02bd498e1b38c5ea4c31914149c2d905254836042920ca4bf0b54304523d85b20ccc17949a3963a297491e89a2a4bb0b6432287b0a4b732b409e802f05d626f292cc1e507622472381c70324a9495e2e68cfca4ab152c2d4427383ca09cc61e82f89bdb197c6f689bca4a71c643d65251a3563d7c7a8524f83ca15aa919c2e906a248ca926c7230d99492e29d842d0a0d492600e802f0249491e3759245a05e169a921c41f243e1da42274c7d8b2e31f2510cb1d14ba0cc40f28a20a48325244dc8964a47f2bb44dc8a34a47b0ccc91dc1e5140548e65178ae713722a1a91bc33921c5282620f83b522ea3d0c3c0814f0f76282485c44ab8cbe26f485c802f095548d6305822b083512ae01984ab1c55487e86e87b7243d48ce3c682bd04b948c616c8f16a45f06740cf804d024948ae2488f769fe7197c7f952278bae14844195225894647328e9c47b1985211e1b382e323c200d48e980cd0702211a102c117040a0c42911c12523f948868fe80510341487e20f907d09ea183c90ec5210b4e175c41948bf82a222fa90dc6270da1317e85c8c5f06b5485e1358450a42b11ec21e5213875e430a908c5ef0c05483e0e8905ca40f172c8ac52018c4e) (ReplayFast.packedGroup 6 0x184419d926f03c218cc31382e90c1e49cc12e83790e661a0433f835d043614dc2a086010102330c22181a30dba002c11844438c6218cc08c84bf08850de60f08627013213840af84e30a3218441b3835306f2436c454819c86f30784174862724e60974319860f0c62026431d926f02be138c28c88410676138430883670cbe19cc19e8119097e081c1bc85370a82330c3768443875643c21bcc171202a4a4c33e821b00fe2114433860103ca22fa0f0c0990c7649bc0af84e30a32210419d84e10c220d9c32f867323c20de41ac881b03c215040d186dd0912130c22181d1001512260288e8d07c6031478544438c4a19fc300823a83c31c5c31d926f06ce478440d853719860d6462e835b09ae496c2718119097612fc0bf81872496188c33a83ab227e07440f080d505aa1f7c24488cd0886236422584492085236652281e51545110e03e8e1d1c7a394422181b30b0a1772466d01f1ef60e2c81f448980fa3bdc7cb8fa51c663eb47d98faf03660a7c225846709111f7e80d87df206d206e28c881a86f302640af837889033e747da85a51f610de61b384e109c618441bc84811faa14dc66f925f1a3922fe7cb8fa51c663e747d781cd0082343a240c37906ce47844548541124a19dc05784809083267442048b58a96169a42bc47d2419211e11c88d1046521068f5833514f9057e04c884102bd1b96255854482bf197c28c863b06ce0b8c08d83110f9e058c186815f23c2135c19c821f108e009c24e84c3074a194c2c985eb0bda14f43724841a46e0d9c171811b061a0c440f681fb065e057c8f0863b0a32197c27087d3250a41ec2619299074920d620f8bc08fa70544462476b8a423f5227ac64f25250d3e80a85e90e6614dc3048379139902661a7809909e91a561da899489eb187c93782e305d6189c16b863309ea239c5ff8ad50fa6309453981e5212a1c0a27ac60f09ea1dac3e986950a6a3ffa3e9ca6f17aa30848b38b2c8d2b152c34a84930fa6295c522890714491f4e249854b03ca1c0c1da89a28ed72a8c5688a7d15860ed42a584931eee19143218ab922ee2b3a27ac8eb11de2abc27a853525251da606280a88d2b30142488ce689eb2f8c5278bfb16162fac24a929e8133137404c87690c4e1a5427382d711ce13d43b58c2311b245d43c2872b0da20cbc179476b8d2a1da404c88e705c622d427a862709ce0b5c368832f0ed61efc52c476b83ca1c0c1da83b316ed13d65fe854b09ce239c5258be5092a29441498b0c813313d434a86330c1e477c31383670a32197c67e92730ed2139c1ef82e305d618c416b87d310c648bc0a783530f1a392c87285d70c0214841d590e3065e1dac45f80d321e2026403680f68ed7139c3b58493092221044818a528ed7152c273876b248e13cc20f878f10ae2bec39289b9147d1dae2738841106913d6319860f0ed21a542738a4b0fa613d45f08495119913d63b483670a321a5427382e305d61f4c91783531c9614841b3851905c60bac917814f0c66183c52588cd092a1dac5d88b7903ca13d2466c6330c1e292c17182eb0c4e14641b38863245e053c46647d386ce146417582e310c6189c2a088a91c96005c1a992228ed30b8c34a84e707be1da4569869509ce0f7c3b488e705c60b5c2a587d3116a124c5528abb14fe241e1da927091cf0b8c17586330a320d9c0b187e30a1214bc21e801f24451f4e34a84e707be1da41718ab08ed30b8c175862705ae18cc28c83672466183c8ef876915422adc4308aad10ba29ec1da84910c8a3ddc2a48acd0e6622a41a9922e8ed318cc30784e705c60b5c2a587690fa6438c473832f1095239e24982e30a96189c27383670a320bac43188a9245e053c1a9878d1c96175c2909247083e215c54d48a98a824a4a431c019024a436a3e9cab314f2210491547698a962a645538a7714222aa45448645083e12541d88693201e1e943b488e68d2b187c937460f8a621f8a1a7c36723c20d3c26e860f125a14643e98c348c1f218c1a7860f09ba136c38783670d2a1c3c1b391e10a6a322c32789070926282445449078a32241c3e14863869e13741b391e110c62ffa473d2171239218e47585190fa714d43e18c8a8e1f14b43e9460f869e13743078c350c1e29cc307928b17fe173432f9153184a2b540f284db0e060ecc5d747038e1e45d2307c36723c214d432784db09ba183c9498611a1be218a307c63d24dd0d3e1a787030c1e184234ad27f184918461b38bff2516309493f8c3489eb0ec427a460fa4c6058c307869518462ff45eb8a7115a645d40f287810f0a1ea4395856d0c220bda34ac60f02be139c09e83df17fa236460a89b1165e04cc19a88e68c1f498c0b183670c1e22d44c884950a96498c0a783670d2a28245238aa505262c0a45acc07179229845f68ac5076a12440f28a668c1f0d9c0af9263027a058c30788b513232f945048bc2916b498c0a78367092a1a545048991116a2c0a473c3391e1d22d624a814f0a3249b4099852109ce15141ef8b7702fe0ecc188830d15fa3c8411684171add1a565288bbb0d2a41f43c787a713f22472307cbc9180e2fb41da8491095e1e043d4919f03c6183a381c34f24ae197c53989330b9a454c56a81e50e06239c04f89330b9a197c8a9926f06ce478428c88b50302429c2a248e78b9a428c057847b0cad)) (q (ReplayFast.packedGroup 6 0x15ba511cb0915e62bfc1d78449011e3e1c51183df0ba613e24f6c4dd1626138c584849109ce2bcc4b288570a1a146428b853f13da2c744e88aff23be1e140de83af0dd205dc0be8e3309da3a747c28e3580aa43040904e339f2611247c645fd9c6617f45938d2f0a6a2c4c27383f115e538ce697853516261e3415f84e715e60fc42c98b269c3b06f43084d2f8c8e19f41618e4a9a43011c0394cb786d207d41854c558b9649da60ac5750fa23e9a553c3690ce5296602a83e094430b9c18649ed8a2e12bc1d78afe91df43bc86991b690af15044778b0910ae150c0dc888110fe19f4340831d05863274492837b13a22cb431b84dd059e2c4c5118c770f0a1ba40be808f18ca2bfa477c4e31659215e3238b2c8e8317bc6904611892612c487390ee8a670adc8a744218a6215121ebc9ed0c05044e31c85cb02260dac0fe88568227044c28f85330c220f5c21045338b9627bc30187410aea116c2a98cb68843172c0898f530c160b544f786030c720f6c3e884e901a617ac477860b05aa27bc3018f5301a614cc23e8fd52146064421049078102021428448ef867623bc06282cd00e608ea477c33b043623bc16a823291d30b342f6860887b7172c1ed91f290bf0d9c064838123d1044e2e5863902260db40fc88578aee18a43ef470d85aa429a25cc803066e219a21bc0eb01510f262aa83c90ae9108648387df04561082089c8410225024606d8090874715ec2bb855507c107be06b8ed48227044c3f041898b960f748f941138312172c08991590452087411581ef03c60b543a08e8d07460f741e48437059a387425c84bf09ae0df438685410ec6215a0c4c5cb0226456411582290e160e8c28e8e408227387421b83a30a3a172c31c837d14b207fc0f7822b043a08a438587df10be15d431785550986135c089813d215e23a40c48a2090bf29641d183c9045608a438585cb0c721f7c16a81ff043a07bc0f18e1d086e0b3425f80a906fa135c38687630972150442bc69110be215c5104a59859a0b541d185cb0af615dc1ee8557043623be19d8073046d10de16682d5074638742e585530aee2a9c52c84370fa63bec06943a38b960e8c2bd81e311de34ba386c19903ce1c321d1c5cb0746182a268c5890c690e8e16a82cd2182387460a85cb074618e471981ff0ae207bc115821d04520f8462a82ed084200b4013863509a2164c2f580d289a30df4329813b09a22882386c19919ce053c3864e33859a172c31c91590aee18a431886230aae1bd410d804b067608da60ac5cb0aa6315460a4e1d8c72172c52541f18aae07c42bb4d138346067c07f8d129adf015409242cb852e0a64165826284df08fc1374d558a5a24a2697cad51cc62ffa673ce751aa9062624d85090312130a652d0250b5131ce1f88c16957717842dd4aa7957624445534c238b1e164a60aca590d0d2fa6040808321712f8671c8fa904d23e825ebc5cb0aed2f264c88608978738d47fe8e4304da3e7a57dc08515f520b61b98a7e82c3058441648e991d210f25ddc2b104b52ece02b8574976301046524afd83a20982553ca5915fa2a9a582c2e306192bf62e585e508621ef2386c973135e257c4a5823f0e1920d6602883518252bee1d080348af311042aa83a10af12be616d8f169577154c2e585bb0b7e1794553c8e9087523be4778bd8954303bc4ca4a9b8576098a508ca11142929de8e08154874f0e9c21d4a71858617fa504ca0914e5299e2638d2e94c32d9c1b98b3094b3154c2e587bd0b7e07444e6485f8a26217c282843d02c242ba526d29120322faa525c65f06ce1f7a524c0ef0c1528865988c3517b2309420f8192943b042431a4a11950608fc5684a09986a08fc5b349f9a23641d24e6c5bf0bce096a4e0c5770c6215542ab83111363044401a49a385ca0b9c01a49958c0e264606280c70bfd241e3ef860521ea0552481c11b062523be5d783af17fd239e0518f66919b0dcc4ba48bf8a3233f2454c101020618d242fc5130a051a3e0e6868e905b12a4282481b86da154c2e482550b76206c0b18513105a337c1ae481b985a154c2e482550b7616fc23e843b074207e42bc47df8a3219ca3b4c36725060c2a38bc7e30ede183e253843c89031204851456f88c2120632b842b2159110e014886285e315bc178437982662892174cf21081a35ba146c1331e21057e8e980ae823310240a5409982c61422005c5190132002c271815f10820de431982d70232130c1d68ad50ed2499c61a41198e2e0de4174815f0132138c19d836709ae138430885190c7649bc0058119040e120414686ed0a8a14f423d8442851b0d9c0bf917d06ba3174146825c8903058c77d885f0a82183a1bcc36702be002c04c84e109c618ec93787df06f22b543b48c3509020d64420833b1036007405b481b9036081c751481b83a23a8a240c16310820cec30083550702034415a82c3057e330c24088d104711f7e0af809909c6210400584d706ce12ec38b835b06b2058c0bf8ad50ed24a243dc8c3518ba08f404c863b0cbe3f5492a853d0bae03442c9825d0ca638aa3b4c1e514e51c5e04c815f09c60cec270800b0c020e0415a82bf108d183e28c8367033e1da486b4601818a0e02244ca6b03ca2b3a1bcc51906ce26f400e91fc83c31524149400b8cbe146404c863b06ce19cc0af84e109c6) (q (ReplayFast.packedGroup 6 0x3774120c4e307c904de04280831b7a01fc6a2847500ea1d5c8b4917122de32e406d8d9d0452370a044c57d00fe02043ea8757226e04dc0448d37067e03ec65541378faa1d6c3ce84c708ea06cc04180811afa13b429540898afa1f548b48475036601d404082a7011245bc06e8d84825702146eb807f1a8200b400c84e709c60f946498dd508ba023622588aa811306b407d839f08de131c27683f70faa34c43ab875b226e424c8598cab02b6109409b824104860224046812a87eb24dc01fc03f0e6506ee041808106ca0d7201fc0c9007e438c0dd8867016a0dea0ddc03f21c6221419885f3007e438c4988085010636dc6e685e90b4a374a05ac08301020d8c5a2403f97c20fd431b85f30c9a15f406480c100fe00a40418081016a00fc1bd81bb067a087c111828f231a1e5c33d908b0c5e18c46f68367038a1fa46be8db51b82434c151845e8fd3072c6bc8da121a60aa422f4797801e02043cb81cb1af2367c3648d648f2f020c0408d7d1ad236fc364c7d50f2e32aa05ac1bb044601fc05a8d3f01d2351a05ac0db01ba371201fc3f5073e11bc03f80290106020405a8d7d1a7a405433d85931b82087c6cc8223007e46346da8d69054644b205ac3f5073e11bc2f9857d016a06ee2f48592816b032403f80290106020410f837b0446463414781bb1afe34fc6cd8d6b007e09ac07d912d0fd220ac09980b4837701fc0dd826904ce34e20ddc029231a0cf406087e9105620e46bb800b037604bc0e28d6287eb17cc06480c1010a01fc0418d451b7a1b241fa821f1b3a088c01f81cb04d60dec1478dc3067a1fa441c8d0f037a002c0e28d9087eb020c0428dbd0102360c2be80751b56164c15281cd0cf60fd46f446c9810a01fc3644be18be624c42f4807f0106164c10f8223051e21145f08d4b0b4a34f46cc826d1b69352e6a58dc704da36825f0c08500fe020c6a28be11b7917ce32685590be548ae48c8597119200b400c8f5321aa106a8eac66f23a9488e8e18c64a39719bc2f191cb16250bb6019803105d9487e16885cf0c15486e2e78cfca42f125420f925d0f72169a906c6590ce502ce0418085016547ae14b80ef014d47a61b481f50521478613a92530ad947661158c64a2234444557519781e223428b3c08101a54596333860aa2230ed45514569a22215a23acc29f041901a63ac8068a27f44d43a6512f8a922fc242bc0e310ad446e0e88e38a233112468150f58e82322a873c95f03ca26a2872c5f10c09438629986029e273f84789831f207917ce2f9858a9a0f007468350df809a02b20fcc1f90ba615da299c47f0a651dbe21a876ea1af0cec11950d587ce13841f150d3835a06946b144378a1a14640b44045808a10da53bca770742055234dc4930a960ed42b4841f0d353d1e24a8f469447156451150bb84da036c85d50a18ba215ea84fc0ff0206141284ac51d09850f2e2f083caa0e7160c7eb503fa2ca421a45bc477116d406e06b8066a0330af41314ffd876215a27fbcff91fee16148394ff98b0615fc7fc4fb5923221140f288668df300fc13686f911e13ece01d80649f6300b41f14faf81f6056a7d4c47b09fe05627d2c40d1db53b762638edc9f4338ac6294f9f807201927cec5cf0b9a28e40478b749f27023c4a54f7b82ce39ce00d8f7a868b0b841a24d4f9ce605046a74f8d837239d488c8ce69c4f01ec03c8e269f172f040998b009ef700c41f14f41806600c417683a49e57050c7014ef19dee0c547784f178096427a788c7530d653c2e2c18f0a9e1f0db42e488be9e173e642b38fe49dcb011c0924ee38b062f3e2ce83fc960b1b1c1fe8a47801a290e009910c94830e8490a4a3f8afe10045e785d88aa717142a946a1886a1a8250dc50d0a621412194c3291489283e233848686530ca426e8a3e8653290c1978a41141e138c51e84911282286c09982d90c8a0bcc52387210c8e1cb43c38329160a1322521c6d10c9628fc3248a4309ce0fc45174a41948a312452083390da21924521859709ce28ba624c33903fa486c185866f18913b561b183109d6307f49034ea388f610ea746c23d20f1312662486d09c8310e42814e3980ae2bea719d0e109e52f8611e826b17c1038614f80e09c5b2ca41988ace9aab03a424340b5817a02d48974cf3888e462a636c46f073e0fea593c25f04b6077c2dc4b1d836a33ca2a9c5530b752c4e2f185ba9613143c8cb47eb866e0cc43f54b0586e23b9257fc75107752b86869817683d7189c31281630fc60d9c0f5487f88ee072443f4abb8b6a10f2344c68900cd29ee31d863509760c421bbc1af06ed288e2e18aba8133144c04c420586d608124f6c6591ed527462e990a092cb0d9471648f181b623c2440c50d1aa90586289816083e3174c0f845dd86c62c1222fc07d0bb9117622f866d08b921fe2c28c6d2169215e209803d00c917f616881f5047510862868420813f2cb44b2809f13a206f4511409f8bfa138c584885713da15142988b1d09ce2bcc26e8b13092214841f88b27110221fc29b80d312ca196404f8aff24261dec86e84f3029e38cc67e836b06ce29ec570833705b64352719c66f033a067c02682890adf17a4304409f813e15ba511c4e31612215c4f685450a622c7429084dd1626124427386370c2212c4570877b0f0a437437484f102fa021c511856f8b9a) (ReplayFast.packedGroup 6 0x64014811f231a030419d81c519cd008601f819910ce2214401833300524634064833b00421bb41b388a306f60dcc1aecf7502823c32010c33b10ce22144018333005246341ae802106ce063445183731d7100861998021005a006404091a911460dcc786893702661e621aec51910ce2214401833300520b64064837106f60d9c43184d705e61e5c47d419983321c4422e835d06ce1bb222ec029231a030400c8081023e07143cd840f08b91e6e02f8d4f1d0d0c9e2c18f3c833301fc014801901020c9c1ae819909c604923cbc6450266321a344c49517e10d76016801906ba1a2442f871189ba138c273840f0fe22224437884f115e22cc19a90d88d131504725435d8a320324014837b06ce138c43143278182071400c8029023e021403f83270e22103c1ae845d89ce1fc21aec0c900fe00ac0de8df901ae00e424b857d0b06086c7484327803200a408f88090d12203c3f283370052020c040918d101a117416c82f30e421ca43968783064e0dc41b0835d0c6619c448384e3102e43ac409432780be0214193879701be05041928e8122e60a94237848c8f2f021403f8df903de3a72193c6430b060c9a344c33d019200a48c6837b08ba0cfc344445d81063a24749845d1cf11a2603f8ea71d3239f422ec1410fc90d7e042807f00ea020c0408fcd1e7a38fc7f38eff1f32072c06b803901f6103c1cf868884df30f4137412b912608fc482408b8afe160c7e8403f807e1174045812b240e08743cd412b8e6606ec49b408b88ba00fc05980c900fe020c015821b06be229c3fd87e90116312409588bd0452207441c88d711ea09ac4158797105d23d62c18d9691af160c6d1481d8fd2020c44d887d124220f411f83731b7104ae3fd87e9007e11741af812a8ff700fc31c80c1019211742e58a4b016a0d7c015821b0052006408f81c511ae20743fd81bd1aa1235e2c18d52917b00fc22e835f019200ac10d90e3110a249c43383310b063692453c2d108b90d7e0418081114e08040fc822f0c62188c1af88bc914f0324015821b0166020c115822f114e312405a88851262211445189270d1a1fa411f837320e63c1c18c8fcc914f172c2bb862f0c62188c45388bd8da203241bd802b0436221443388a3124e0cc41b99072914f172c05986390192021403f808301020d845258be9070219c48718907110a24c443388451046242c1988f5311be023c20f8e549073160c69d479b819243243268380811700fc0598931110a0324041802b0102249c10d808b0a9e1e5c45180b506c20d7443386330c6219bc33889070aee242c0f191ab0e422fc424a87998daa23ea3cbc3730b06369a22ec7e1007d06ee2e581ba825700fc059812b1242022e2c1808a83771544324859122b2087c368403f81920064015803f08ba22144018799124e086c3cd88a7066a1e5c1b988a3016a06ec41c479780fe020c839822d0f2d229e064837b00fe0064041802b016a229c10385cf06ca0a52453c0b521ad1e6e22e8799124e0324015821b00524634401888504560b4411783350f3641cc1bd80b51f6a160c7cb479b86e6228c05a8fb51dee0c7c7cb479988ba1e64064879b070120e610390d68fd303241bd479b8bd2164c11286088f331ccc49b4797851e2f0c422445f8c4e468222ec0190182139c03943f79bf6159c7034243810a020431281378a1a142201fc03f07ee090c045c0c90056086c06580830102368c6bd808b0bfe0fd431883811b4e0d8419f88a681170324015821b010a36ac237807f1a7602046bd80831b4604dc6d9857f124216f42e485c7107a235c1c0845d011e022c3548da687ef0324015821b010a020c1fb845f1b5604dc6d9857f205a248222fc0290b06249c43e845f098a04f404280831d8e1fec4908133199a35a222fc583010a00b400c808311ea137c26c88bd07ca101c6dd8ddd1bca0a94237839f0b4a28fa1fbc02d00320fdc2c1892708be23d426f84d9117a0f94649445f8b0621f404280290106131409e845f0ff604cc6b48d7108de0e7c81f83fc88bf102c3fd81331ae511760408d7b005203ec22e43f7819200ac10d802907ee11768c68d6687ef0324015821b010a36ac237807f1a7602046bd80831b4603ec1fb8daf0cf6369c2a08dad1b1603740b986a887ef02046bd81ad010a36ac1cf846f005a006426384ed0a561e6c3cc916921260fec2128403080e11141f18da887eb0214041848282571a34064802b0436032c04185a30bfe04ac09b82438b0624aa09bcda30b4a36ca095c0c90056086c0428dd71ae236ac7fc831f10f902260b981c0807f022401f9280811b12fc1f24089807e15f4042807f00ea020c04083f50d1a04ac0468523011234d46b48d751ae20a9c23a839f1ae603745de408d825604dc77d824307ee020c0428dbd00fe34f4016801909ce0f940468dba87ef04dc77d808500fe00b400c8081067e34dc6c184e707ca3604046c45d19260232121c1371df60214016801901060204273850d07ca14243198c9306c2222209bc0cb21a102267bf812b0afa01fc0148083010202246a48d871b7e0cfc15381370eae45c489b8cb919f6367c0b890ab1ab904de0428de9073e11bc016801907fa100c20382411bc102260d9857d010a00b400c8083010211d426380891b0636f419f82a7026e10041ff839b0806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ee33d8b51095214f269ccdfd054a37fc1568e110b6a38242d182ab1c0a34d41aa8df7067a02f407c84ed19561b7c3558d37873e10a269acdfd05360aac1bd8e04924337f41558e05053634d41bf82ad1c2211f4704839f08fe383470582a51bfe0aac70280bd01f20cf41aa8df719561b648b48937124134d61568e1108fa382423f8e0d054a37fc1558e05017a02e414d80f9005e17e4131833d06aa37dc2768cab0dbe1e842934b6183562d82698ce03027e38141bd86010bba438c4204011836646146638a3f1bfe1a7489a800900221d8415582a11bfa38041128d33188a15f43e44d0f807616aa67ec2250b2533ee707859d1bf533ce6ff88fd80f623f2673c4171c1d336635387790fad33363bc8484998f038c0738cc6858f10141634ccb9c56098a663cdf9001e34ca1ffc4c707fd321e18b892b8446380a034c57f081e01a41ff489d81c648623fac29d190e38022d5c21d1bf51676234803b082e22cc213c6a70ef2038c24543f788ce0e742134221844a1ecc700420f8afe383a007c2210a8238346238e070b3a37f4707802101e2160c203839b08ea0ff43ae9169221e1ddc8438dff057a003c6fa8d2708fa382c70483f71c0203a43fa400f9bfa383c2c18c471c0e101c1cd85411c1a11d41fe875d221e421c6ff875b2166167400783191c0608b41178dfb12563802007c20f001e2c722cece0f0b3a382a110c2211bf6383c70585ab113932e60748e0a92570af404180f100b2382c49580d299270cfc0ae4c8999be383250ec13d020e2872643ce0b08d203d46fc80f31a66050470580d5081a066c7d94be999be38425f0d18d1be92f0e14e82671996473a5dec4c5098e22f25d4d135188a15f443783fe96c311ac8ed4b5b88da382a5a8c67b0b6a04dc29e4b459c06087c6fd4b178b46098a2dcc0590b712b760d482a10ec128fe03d82a722dd28b64808dfe941f150470649f9874a331a4e6d16f0356069c0d28e0d1bea37dc08291e6926f102c707492b83920a7c23480e908fe11f47068e0900fa24ac6fc81ab120a431a495c07d08d2229c495916922de218e0da81b110c637d2495c39f12430ff4482c5831c1d23d6078832d1a66229c46bc03b1165233601d8496917b04f46fa45ab8736229c23480210b3a0fdc2b38e0101d22f3c2c18dfd058222f423e8e090fea16ac67948bd81e2016406948b381c6019a1fbcc471c0e0e6c453846904560fdc77182251bf916766238e07073638442cf8e0104561672457c0e90915229e20684051a6622766238e068b3b15fc70383f7080e1674658489b8d7e443435580130851225e03d9154912737fc6518df69113100c0394887802642d243ec0e9055a103445b45d98b4617623d9ce0f0b3f03a420584690b3e1e8e3bb848a8b3f15fc20587a30b3d1a9670080e9081a383c3d9875d0d4a227465847b38afe1ecc2cf486f881e383a434c4691c15218e0f38df690bf150426a409d86da02740d1484f8b9e0b448f4483d96c20dcc5954839964a0dcc5ad4837944e0dcc516482f919a25a2415d1890475207640e826b04ce386a40ece1704d23bd240bc4950255204e28f845a870f0e1c1c58eb2901f3224766480d901a3b4c2258e0a901b11342238e089013466461347fb809a049a3fac447141d1fc6015829688bb103c22e47b59dde44147b7479b8216059a386cb0d06e62d3213ccb5106e62c5a012c5c309c6137401286030bc214843cb8b8517522e444c3864115ee124479942419cea3e346a84025804a090413c4025804a179664985e520da10246f845e5881a10146f14241803200b40598240804b170c30185e513de182c01280f300e6006406945b981e6034a13cc5c30c16009438640cf803a009e01983e4804b170c32d84dd004e180c2f080cf02a20cbc271802519fa445413c85410b7109e602c911d13f2103c6f74025819e054419786d10a2e14fc01240cf8f2e232a013c797004e1b4419781511195009e29080c30f2e170c32d80270a2e33f42a288cb038a05443f5836b10d1009e29080258b86033c013879b0876137430586490c46030c0118017004a195427182790a86146409085b9a22e1fd213cc5c30b7216fc32d863719fa151413c81c5149627323cdc6250b86196c2868cfd0a0a151406191628f2f170c24cc5e30c05115624c84548a3b046c1b5851d21b51bb603f808119b1170628c920c86bf1eec56e402b803200ac193c2d1040d04ae20f924509e1022e2e68602807f175484440218b82008405a803f1146226c62488970b2e139c444403f8b820324015821b004202d4346803f00be0dec376808b110a0dcc095858306bd04ae010803f00be07f4915408b819202d41bd802b0436032c042808301020ce487182370f2e07d419386d10c96388c121853d0bfe3fdc0458fe909da04ac41b46ed8192008405a837b0b8200ac10d803f00be249c43e833906e608dc37681f5107a08fc4908e230da1170601085c10f330ce47bf479786e6221a376c07f01061e622e0c57d004202d401f807f0106228c44286ed0b261c443cb88450fd20dcc2e08931047e1e663cc8e428b83021404185c08f3300e406b80850106125c805479780fe020c0fa8cb704460a3a388c6270c62162a376c5e9126d117601c85a1203606663da86a6804300fc0cc8867110a017c40183330042) (ReplayFast.packedGroup 6 0xddc70044d3826e37d409a8dfd09a60c647018477035a0aa403c91bb221e161411490bd1bf5134e23b81371bea06b41548079026a37f42c28b52826b33f409a8e1100f204dc6fa81ad08f30aa43644135826a00bc239c2c10435083e33d84aa826b382c09a8cfd0afa04dc6fa81ad00f20aa4234820f0d7e38448f18e0f08160ffe1ff8c88826b04d47074423826e37d403c81ad01f20aa43e084c71c1a0e2c19fc5411bf104d67028869026e33f42be8df5035a01e415480f9084642cc09a81371bea06b403c82a9062e380c11392051a650c6e18f8cdf1c090abe1548c451bfe01ec90c424d826e321c6fa4137826e0c6c70882c11bfa093415e8dff039a0aa4482820c849b04dc18d8e11058237f40828df70586381415e8dff067e073415b8e0119720abc0688079055203e401886ff230e45c489b916f049a057423785a308e50c6e23c86ff026e0c6c70082b31bfa0ac46ff81cd216911e60828df7026e0c6c70082b51c0a0ac46ff833f056637f40e682af01a20aa407c803122e244dc126815d0b461694239c4eb232a382218dc31b1bfa04146fb8137057e381415c8dff1972031407c84770d5205c41c581c51bf110a61c58df8863732e46278e0d08f20c6a1bbc7b31c150c6e15781051bee01e41548d34855f04dc06880c5020a37dc0118029036206940d78e0d1bf2381461c800f193a0afc7088d331c0237f443e8e0a826f10a470481371c2200a4011831b01a603541578dfd020a37dc03c8109055200c42c2847706ee37e40d291bb189e1e7c2ec8d3c885304dc708802900460c6c06980d5055e37f40828df700f20aa407c802f08e616141bb8df9034a108c8dd8c4f112e450c3cf8e0d1bfe32ac49085de86ef0354007832d0643229c45b8d32826f04dc70283810052008c18d80d301aa04dc70281051bee01e40848107055200c462c8c570cee19ec31a8e0d03620c84704847106ed0c862d88d3c8637382c1578dfd19fa0c6c6ff8465020a37dc03c82a90642384423f847d1c1a38240d8837789da108c3ce85268643073423281051bee0aa400d90b50b0a1c1c44b91e303620c84706839f08f6382218dc465055e37f40828df705520c6c0d881a51c1a37e423f800f1c22382c6998585114e123218dc465055e37f40828df700f20aa400d8423237645bc35f9143221e45a4355831b1c22382c2c288870643119406383fd0f922224699431b88ca03e4017847f08fa383470484ed19560e7c58b4137820a37dc03c8107055203e40178371035e2d6c67e8d39228604dc232847f08fa1afc7068e090d5634da09bcd3922862d6c67e81051bee06bc1b882af1bfa01e40848107055200bc62c8c57063615f41908dff10de04dc2d185b51c1a382423a84ed11350c860d782a901f200c40e6833f112e421c0ae846f0dfe13ac7049171232a168c126413790de16cc2da8635026e134a18dcd3922862d6c67e81051bee06bc1b882af1bfa041c07c8031005e21a469f831b1c1234ec43790ad1bfe13ac649431b96b634fc67e81051bee01e415481af055e37f4083810910d21afc3558d390e86450c1b880f9005e316462b839f085221bc2ff8dff0cea0cfc35483770c6a0574190831b0a8e13bc3d886e3071e05f2214cc5918ae168c21484eb09a618d42d9868e89a719d4269853c9a7f2d6c67e81051bee01e415481af055e37f40188107021221a435f86ab1a72450c1b880f9005e383469f8e091a6f13b4655833f1bfe21bc2d18d369a7f37dc69d8d3da32a10f428885049a77168c2da868f8d1e37fa69cccfd020a37dc0d78079055221a42114b5b99fa38440828df7035e0abc6fe807905522d6c69ad16f22d21d8c26285851487290c20048cd96b6225a437c263217e0972364ce0b041f11dc1108d33081a083c8b642af98ae31640848107005e086c2688e11020a37dc15482af119a34cc67e886f0362383423d8e091c161b243524cfd998e382a58bc42912430cf458b486f98ae316426888cd1a66384423b857d00f221ba466c00f19fa089c6fc8e0107230e4470142af98ae31640848107005e086c2688e11055e34cc1108e0a855f00a401180d301aa315c62c8109020e00bc10d84d11c2211dc2be81051bee01e415482af10df21bc8b642af8052008c06981a51bf20cb48a786a485530a6c15482af1c2200bc49085e1043504d658e81351c1a15046fc81411e56089c69946c9843608742be8cfd1bf634cc4668e0e855f0abc70282a912420a6c017821b0be60e02154c9210d92384415482a31bfe380462e82771bf60894707859d9a66167470546c992420a6c017821b0d9211f4704839f08fe38347058921017a03e4018801b004600a462c8c570afa383c20583fd0eae44dc69a833d21e232ac268810d1bed34d636485fb053600bc1318dff054e0e0c70246c98536008c014802f01a61b241318dff053a38da364c0290536008c4908031003600bc62c8c5721e21b24696c21b09a3161c26846c9806200a4011801b21e20cf4490829b01f200bc08484a9021a12946fa91951bee382410d857d1a6a1b246968e0c9a6b42fc62e836092430a6c0118029005e37f414f82a51c0237fc4908d3505a6097269acdfd054a37fc1558e051a6a0d5401880290046006c8788921055a38440178c5918ae16cc69c8e0d1a7612947b884d3021d)) (q (ReplayFast.packedGroup 6 0x34cc0d9829b036a069c7068df9065a21f45f4429b84e238040708df501f203540078d330ec245bc88090f30d3a461c002806b07e20832138c009027e06ce03d8079112504fe0708df501f203d46fc81a71c1603540078d330ec21a74034cce700d500260708df501f203540078d331c0a06cc1388e0101ea37e40a0806901c237d40078d3301f209c470080f51bf2050470280d5043a37ec01d87dd00c6002434e86c1027e24aa0e7cdfb039e03e406280c3001e34cc006821b0afa2bec704888f1c1d09c61c68e04849b03e406a8376844300f420988b2839b069c6fc412f801a04bc5f0410d801a131409888bc81f3382c07c810d039a37f2086c0f9058a003c699810d058238443528e0a821b382c02e80f91c1e008406982210b3e043410d42219c1e15f4232800f1a66105c07c859f1c2211f4704922922d21ddc45740f981f23802108c40d116503e6707824d0b06003c699821100b601746fa8cfd1bfa103c110887b063e0c647028e03045237ec0e4803b00ce1a7489a913901f2083470880bd07fd0886108822100ba164c0668cdf202a0e02110c00f1a6601746fe8cfd1c0a0aac434822084230844126cdfd043a37ec007859c84230844708800f1a660ab467e84770443103c24642118042003c69982b71c16034c663846508fa11fc7048e0d245201f43ae9169221e125c01d8dfb043a37f46919087042238146ff85f9122209fc1aa83512339084669183811c0904de151916e801f33f41088e01044a37f47078021001a08842dc8465001e02e41568e0b1c2204dc23f85831c123834205839f07fa1d6c3ce8bbd0a51003e70780210422380411085b908ca08946fe800f1bf20934708847f1c163834205858303562c12126ce0f0042084470082210b7211941128dfd045637ec0078df90b0242f48c389cd1c1e37f42c085d71c4908861088e01044a37f4707800f1bf20a6c15b82b5056238447028dff0b0206a446642119c16003c6fc81cd1bfa089c1c841cd9c1e0a7c234840b0b0622bc3bb9169230e31c209bc47d056e16e209ac469080a3442086ce1108fe38346638465039e075c6fd8dff053a218c47e40f9a27244d485a801319610386006918c80d345446fe400d90d2382c67e80f900d237f409b8df5055200346fc81a706ed00360348dfd114e00a4011810d1c22003470685331c02003c699890501c1043670580691bfa161467e80f9026e37d415481cd034e37e4007832081f333f409b8df5001a383407c80691bfa0434702800d1c1a08440348dfd026a37dc1548897194637fa108c58517d1043609b8df5098a01a46fe831f021a0844708831b120a0aa40348b531bf9084608680691bfa0aa42c28b5300d237f42c285d7001a383409a8df70062008c014807b00fa09c46ff8e0908f613fc8ca80d3095616dc2ca410d80d237f40068e0d026a37dc01880d1021a01ec03e8dff1c120af427f91951c2214f42db85850b2a09c2086c0691bfa0aa48b79187021a384415e8a2c821b0aa42c2821080d304341598e01057e38140348428821b04d46fb810d021600bc62c8c57049a382c1108d330d4a087467d42af9a66050419f424d9a5a384207cc1a7067d01a6507800d826a37dc086810b026e37d40178c5918ae131c1c18dfd001a0afc10d84d11c2203e465c8e01044608741128e031bf6383c699803b028a01a207cc1351bee1484006802f070637f415f821b18ae3164086810b09a203e46ff807b1c2204dc6fa81b508f103e67fa86d6801b33f470280f9026e37d41268b1d0d96478c36283831bfa06d426382a9005e1f0451f800d1bfe100415c857d043509361c18dfd026e37d40da84c70552093418b8e011c0632e4113821f084634cc6fd803b00ce1a9c157921923c615f48a34423844e383c2078d32870733f41c1431b826a37dc018802f00f601f46ff831b1c110fee2da9018870704dc6fa81b5098e0aa41bbc90503990c6e23e85b504c605948ca41cd8d8e291c2004135826e37d41548079035a04d46fe831b1c02073465c857d06ee383426384750d7e478c521437790d20ddc70884231c0a19ec014831b1c02134c0118cb907f6034c09b8df5035a01e40a782a901f200c400d91dd226e0e0c19e90f102ba043c27584a50955108e18d8e01026a37f409b8df5063e108a18dc3771c2204d46fe81371bea06b403c82a901f2008c01482b719fa0fec06985b901ea34cc6fc8e0b028211a4533914b063638321fdc3771c2204dc6fa81ad00f20aa4232847d08fe1afc7048e0d1c16478c1fd41cd86ee384409b8df5035a01e41548e011972149c35f91e3039a11f423f8e091c1a382c1fdc39f098e24dc1fd41cd9c0232e409b8df5035a0aa403c85270d7e1e848ee9171026a37f4277831f1c0a134c1bb8e1119be38342d98dff026a37f40e681371bea131c0d682a9006214ac27584ed1c1246542d18c748b6704dc6fa83771c22380427781351bfa0c7c7028cdf1c1a131c65c81ad055201e429386bf0f4200c429584eb09da38242da91948a4f04dc6fa81351bfa13bc18f8e051c02134c1bb8e1108ea32bc70644ef90d238042118e0519720ddc70881371bea06b403c82a901f2008c01487c1098e383461c8c3b0489108e65c842289a732e41bb8e11026a37f409b8df50586381418f842390d2108a1bbccfd09a6) (q (ReplayFast.packedGroup 6 0x1f36237913c8f93105c46b431b80b20c6a163c469058d02e62ea80b88a37146c946454d8b9a15323e1c65b1e1d1f0606b8f9e8f6700e480d47a18b862c4a1a3c50f068d1e7e0bf827e8b8b171484843238c9e0c8a1e5c5c307951e7603b8e268ed30dac4e0475f8a321f0a306c1c30c191d7617187688eb714344e440fd803603f23a1c5a3015d03669438ac2811303640444453853e325a1f1c0510742114c1f1471b89fe42b2384c2bd0b6a1c1223bc2ad08ed0e461c887328e0f0cd437fc3730d911b7e1b88f3e8daf1924864821f22b11b2e1b6921a8d930b8479f46ab8d563cc2360c517241913e62ea84f88d1f1a3c5699015159a1b045498ad109ba0fc455b46c79c9634bc1bd46c189ce2b4235fc63b18cd1abe28b85448d1f2b4426e868e8d573b643c0468f8d1e1aac93b8ad28d572adc2738a9307e22b32352c0a109011a3e569854115a21a3c3c683710cda139c54986470a622b0429a8ab7092a14dc2e58ac70cde148442e886109c62ab44ae8f310ef61e1486e874909e6053c30486d1058a0ad4197839701a606f4077819f13891a3e29a8ab70bd22b3456884e707e22a4a2fdc5311065177e2c08c4506b1009e02b8027040d17661ef83e500a2428a2dfd0071cb609a480f435d86ba372223bc4770b0a31ba2dbc299051e0d9480c45b3a1c2182a046c05501190ff61fe881d1c3116ae099832a84d704cc135459f80aa12fc860812485ef0b6c17b459d86ce058c4de45959ed23bf40a08da48b030afc10d456182a606f41b990ef0e360d12295c41f251e169a293c5c719d913be17087cc89a711a4243448380820ee47888092806f00dc31786a086eb0dd4241431f9f2e3eb418f8ef6891b23948d24479834e0702238c5490c821852178c2db05e1113e32685370bf619f2214c3cd2141043623d810c8847377c2248ddc8803387c78f43ff80aa46fc1f243fd810e2074779826d1e090ea600e802f02410e4615f837a870703140e24377951e0cfe54383b515110cb602a8212864303b4055431b81e233a215ccc7f0d010abe2388d14842308442348cd48553014c02781a0854b040c8d9429b8b523b841a142838ebe29c41ac427f81fe05a2138c04d014d09ae1998149249a3d5a126c561006d08361d484408417173483f41f78b9e07dc3ed42098bc619fa0e7c65b2061073616690e4836730543e885011f4e47ca0c2c5e719c104de1ec917a825f118c230810d87424652006c00d1c9e38ec1338e4881f33a0c6ad81451d7d03de20f844f1e8d038686584b6817b0da4173811115b502e632e851100d718f4553406986d61ff2031c5c904aa16fa01bc43507e500462ea88e6801f039409b400788d6037422484ed02b61b7c8a186ab0d5e10940038092801b0034800826b1f55003613682691f4500260288afa800b03846fa800500d237f400880091c0a0a8418b892b1c0100260348dfd01c237d40078d33006e37e40a0800501f20354062800d001208746fd803b0fea018c6ff869d03ae1b0404e822319ae34c2004c00f006e0022008c0691bfa03846fa800f1a6600dc6fc8141000a03e406a800d0022380414e82a11bfe381470781d7081e01ac04e869d19a637da008c0691bfa00140708df501f200446ff87f50b5500460088e0500d237f40708df5001e34cc01b8df9028203e406a800d03ae02746fb8d0f1921004607c8e0b00d237f40708df5001e34cc01b8df90282001405e80b901aa343c031869d0022451204ec3551a1a328487b8513013901a601b800501f2031400682ad05560a947088e051bfe01a46fb83551a1a43dc289809d04be178c1bf406981c237d407b8e0301f2382c0078d33006e37e40a080d518d642cc351806881ef00141558e05055a384407c8e0b01c237d40078d33006e37e40a080d501ee37ec8fb86a70ef2383c20b8cdf0fae383207bc005053e08a47004037800a03e407a8e01053a37fc14f8dfd017a03846fa800f1a6600dc34e8ba9098e283a01bc0f9065a003c69980f51c021034002829f1bfa03846fa80d500d623d40a28b44801303dc07c400590d200146fe800901c237d407c80d5001e34cc01b81450282380c6fc821f01ea37ec700810d025e383447a84c70d3a2ea4679413f85c63b52097c03701c237d400782ae821b003c69980e11bea03e40a08df901ea0cb40da8e0d19be1a94708403781c237d401b81cd006e03846fa81b5141d00de00480051bfa06cc09f8e0101f203540078d33220200dc01e803b039e381a002c00f1a6600146fd81c901f203540628009021a1a7489c820b025e1c241388e01178637fc10680e11bea06cc6518209035a37da097c0051bf60724086869d2272082c00480f901aa04bc0d98760821b00146fd800f1a6600ec0708df501f203540318067028237e4673832c800b03846fa80f90186003c699800d053605046fc832d030a1a741108e07000a1c1c8c391e3021a01ec03e8dff22363822086c00f1a6603e40708df5028237e419680d522de04342068d1b0421001607c80e11bea003c699829b028237e419681850d3a0014105812f02660932002c00f1a66001410841858012003c69980e11bea0a6c0a08df901f203540068c5918ae44e40d98761025e06b410589011bee071c6ff8d0d194209fc0c282830ce50a6e1388e01001203846fa80f9001e) (ReplayFast.packedGroup 6 0x1fbe81687ef0f411f2e5ba8b9916822e843cb8b830f96405429084931756107c278879124ee1eec2e78f2914711f2e3e5802117562e9c44d8c8b171e19041a0434b8a6e0e4a1a0c54b083e124c1da834b238e3ddc3c083412371226e00b854b0926175c2f785f1025614ac290815320b627823e5c493076a2eac20f854b0d363fb43a285210f4a1ea42eb867d21ba1edc31f91fb0b5a0d043e54745883e316a27ec41f076a124c8ba87810ef61eec86e88b5244e13c21d3c625074e13f43a2483b8c82152465a47e3a0de41a42768f5a8d43005c3508165107610d42e1835506ea16f461c809b22b50aa612a89b700c50966289801706c6058c15487e3022e096244bc36721d1220e5c1869517411dbe00b89371c8200d2154c13f05c60d8c0b1876f055223cc8fe487b8a1a14c431786230a0616c43ff48738a1a14c43e9486d929e07944bf484b927e225c0de89b4903f0bac171811e8fff14c433e47ef8abe3a8a3f5c5c31d591f4e274864f1252079c7e747878b9a425a3b5c17f03891aae00b81171361108e4c2833515e90c7e2118d42862f10247f74151863e229c7788ef8818718ec28a920c80bb0ecc2a486aa80b704cc16c8ea480b31534357841d0a4241da011c50f15bd005e02d84e100b60c5c00b84e71245005e02d84e700b61ffc26d88f7113623ac02d802309b623dc2488641002e06e402c877b0f0e1dac264405980b6136c63b88f68047016c02c832f09b6139c3ff88eb11ee220c0998876802f016c00b84e7103d005e02d84e70ffe06f40a8805b0186071401180170242139c18b805d1d22248c2c18ea082a3138402dc059065e054402d833911890cae31984c280b70c5c02c832f02a222ec4628059065e212c3f781510046005c271886d024a0b6491e87210e5a016c09987ea80b7190c02d910706550c5e02c832f02a20c5c3e9833910da212c16c84e3115a1efc3f5c4dd11610c5e27390ff12650c561b680a30baa0a6202cc31700b20c543ff40cd8356070202cc7eb062a016c02c8023002e033443984ad024a09042a084db11ee39ec2638ec090e71fac18a84e111d5033618a887311d621ec88b87eb09b623dc63b87810f52008c00b81210a3203340f191150c7a447c10581cf1ed6236c496919f1229033643d8315019a016c02c8c4b11060dec44f837306b921ee3f5831510f6136c47b487b862a21cc475887b113704cc441487b837221de0a492650d9921ce27087ea9093046c1b590950ff318cc18647eb862a1f4c18bc31511060cd43ff431589ce0334871838110e605443f583151136103c02e805b00b2369c18c8d6c862b054402e805b00b2291c18b8315081e359a3f5c0cd21c60e0443981510ff221dc62487eb109121ce87188ca8ff3438c46581510da21924325887310f60cd43fc48738b2e29c4523887294e3226c439c3f110e5299e0a18d8e80d7173c0354a4786e2017402d8f13062e0c54781489b80ba016c789889b1fd5290e1b1820a84b318cc49b8259217128fe3228b8e945b0aec3fe4a0fa0ca417c2d2900c941b11243e349cd800a05cc74f45d18cce180a1bbc37715560ebc54f409182e602421c3c3e507c217448ac43859d160e141c38e96939311340208405073604d489f83ba938b01dc03e8e2889fb13f423d83a693830d941ac434b883e0d2a233c467089212148e4809488eb41ec261446f88ea11bc793495d8b9e181249bc4a9094e00d2495c37313ad100670f84011c42113479249218cfe14f2482c46d091524064d48337159123f647e81a5035a3b9a47ecf2f1dbd23d66ab81451d7123be3d98004870b0e1c1b883848eb71d6c2a248e788fa2aea46bc1650952043a466c083237922f603c8c9886a70d4c3cd48b396e22ed41d98bca915f02bc1a348a786323e3a44dc3191e39225e519893f143209ac5064893a0a616147f0488f86d207d4189488980f60a748b748878a2e182c23080ef08b5080e2e9820303e23e9a034c633093a127c9428068910311ec87c80312381116e230917f08b521f606381c490df165c2a48ffc90c7054c8db87210e521cd437391a5071e43ba430c6431eed04be338866f025d1d2672690ed10d11d1e00c8fb08d870b443f042038aea1404101857a891b054c2498e330689019e2018066872f135c26d84dd10c60da41b2886110de21f4440864f0a6a19f43408371072e26944b990eb02a612321cbc863098a0d9419b81bd0d862e645aa80e1236e0ecc39087290e46306439a86e70e8e41e40be8397047a021c1628f5c8d8706f419b85d706ca099457c90eb0f021e143dd87490da61ba43958397029a05240bb817d05f239341628139010e078c361828f0bc645e411e8b6321021f1a440c9b316ce3874612487d932e0cdc0de8b4b11de2faa437caaf15062b0c70e895e90c313741b68369138e0da426e836d10c2135c431836513e227ec57c89d690c713741b4884106ca22040a7836d10c613741b48ad514162d9c4d991b7037a2b82416c82d150921a61b9834490c714e432782b890c3271c19b893a855739cc26142a785560a9c7e5485da106140a17bcf0105ed055e0ab8fce903b059c4404157899e055c49447fd8c4e187c316863319951fd6083813c8fbb059c28447db821605b2044c1a50111115631d8454835f11b46aa400b8aca002a048c1af0121)))) (q (q (ReplayFast.packedGroup 6 0xdcc4348eb50d9111d623a8a94913f08dc43d8232913708dc119804b10f703cc039447583ca28e21c4cc470dba0e22097c3a90621004623a863700222df409786590886276c91b887b1511220e07780aa90f72ba426e897916f209ae0de826a88eb00445c1434d869a1fba00bc01708e921ce00b88cc90db005c8b34861802e24da034c01700d1080e00b82028b67005c2d94393802e0e4a1bac01706e90a9600b82a49097005c82d455b802e156a0c2c0170309002600b80089067005c4fc4813802e38e23e5c01719c5140600b850084af005c12b47b1802e43d23a0c0170e8114ce00b85328367005c0d94769802e1da23b3c01715f50d3e00b834e8ebf005c4d14749802e4a1239fc01721e11cae00b91a88e2b005c67446c7802e347235cc01719390b4e00b82d28d63005c35c46a5802e24922d2c0170ebd14fe00b8c3889f3005c85341f3802e07ca069c01701a500d600b803485ef005c83d40278bc609542d240118022137409780110d8e14fc35285210c6e145c27c85cd05ee048c39f86b110961504013897b151606f419b8f72804f1244258877b0f0a4374374872b00b2009c38a89631c9a253a38ac1bd19363a3c0f28a748d4b005c2e68647049649cc352883280b31e1c043817d037206f4210805912f914fe363873f025e004417b81230d620f7c29f8977150e2dac19b87bf05b22b9a29fc3b505ee18dc25b87810f0a1c54395853f0e922a2c7268aea8a7f14fc2a082cf1d36212c0de8395011e21b413a47498ec63b3c2638e7e8e7f1b1c097801105ee13744ee89bf12720cdc3df82d913951b1e91b80108d63004491b8a8f12fe0cdc26e8b890f7e0b6457742f78c6e1964221801709ba2e2445c864712fe4a4c17b8aee8d4b1abc2f186b9015e428a30ac63d1485183e24c8baa8b4b1fbc33e44438a320d9c62081cf001500465d0812f0b4a47c40088123130a278454a81bd0c1e173428b844306ca3dcc51c4443a3e2110a307d1f107be220c19d8eba88871964105833b18f100462d28ba1025e0d9c28c84430c1e18540088a95174e2e644418549092612d43bd8bf115e9004600b861506ce196410580110c2e186c0059273049608243d080d306aa433230ac0170a6207ac949460fa2ee13a22d2cba1025e196431e836304162dd444184e91916175c2f1887317562e6420f8493123e22d2295cc77066e457a12cc0b50a62096227ac3b512ed0bde2908c9a82af13e4293800a825f04bc17b8156869714c450d860f0a0d0d0e24886410a923dda0abcb83068604bc298850d09d2193c0ab43438a560d2c0978659174216946208343002e3d2c29884f48b4b005c7a585310c2e4a4a1a1ca39171e2bd45d5849106e60d0a2cccc8d0da914ae277812e89e718f41b581ce89df178c29887ff10f61d9c31287a11946286a238c2e10a96113e11f829a874f3b7474243438a9608fc1a1434b968204bc17bc5310d8d04be1a583a7025e2dec59a8b7d05ee276c91b8a8915d2054c3a442f78b9a18dc32c9153007e2a245188ae913721c8439a9063047e1e5c5c0412f802e0bdc1a586470c6e0e9c2e68517241a092c227836f08e220cc69786af0bc61ae40974471802e3d4c2e682d30c0e178c3528740889f48dc1a542f786960bdc1d344318e5611c217bc6590c6e00fc2e6915324ee10c429584dd05ee28d45c38a8d172a25f419b81e50922190416d85491a490bde2e692770cb218dc01f915309de13cc24984dd05ee113c4c081e112f50bde24982f689e713cc49f44ef8926173493b865922a62a444a7854909ba29d454582e106e6190c19a84ef0e5e3cfa295cb93151e25fc279c33715f110c659d8b3914522a0459e84930a922b5c26e8293166d0d2e5c18b41074e13cc1a5852b174210c42cc8b988863145c21845998b9a2a5451c8bab03ca08fc38183ad212e204c043841d11a6243c37b452b973219642e6915313c238744c2434b802e3d4c2e685e30c0e0d2c735876689e70e9c28b8b41002210c65cc849313c2054c875877b0f0a437437484f3224e43ba008c5cd0146004416884311d5a195a227c33315f10bde50c8a7503ca0bdc258434582a643ac47283448693152c1a4434385c20d0c14d87390bae1ec46458a3e874f1f2c2278b6d16d22dbc24983a716e6152c5998ae70a562dc41c8c5e90722164a295c37305c218dc32c85990c8614ac2d28cdc8b330b84321861505361cfc11f8869145e31040a989d8874f22ac32386370bc6170c10488330fde0aec00b824b23210aee15d8659164e0e9c7d0444f8f96113c5bd8b7d0f2e2e0459a8599092a13745bc4599883e16645bf9277202a173c2908a3109e240bc79445998a96107c574852b85c2190c3d886b10f724872227c7cb07be14ac1da87970b32113c5cb8861172a49dc2e78a351136430c8bb8b86913708fc3bd873520c62bb2430c7970b32113c430849109ba2e1a430c3b510c22bb2227c017076a13f4461889b174a17a422783930c11226e2498af310c3152417088608b332ce427e8b3e8a572e4c59d852b0afa49dc80a87330be6173c8e98b9f146e442c20f823f202e403c2cc87af202644d409a452b802e2cec5c984931172191c5ce8797173e107c2a7852b1066148427887910f76092c2d6823f146e173c8c8452b802e22e42eb812b0a5614840a9875f13bd) (ReplayFast.packedGroup 6 0x23c0a98e12891b12345f94345984a2cc45ff8a0b068a2d9a573c8b51982169a219cc3517b22ffc93d8c2e87e710cc1f943418c860d02533c8d100e6011c1894a3d880a3c8a251c4a30d55198e1d883b3147919868f2885e87df0f1453383ee88c7198c32e86610cb6055453b846295c325e44bf927b12ed2b7656e85e494434794510918c95bf464c018844095bb12fc71a4ad389da37aa407cea102823a12308c9ff18322d643088bf28813203c2048ad2901f41542068dd4901b20344078eca95b700c41f24aada32e2ab218eccc323a60c7256bc53d0a890ff609983fc95a710146ec4ad1956e369249cc31905d30ba42048db087df0fbc49c81431b612b365b9831f1305156e3af855a8ff31fe42614ac7844a117a560c89d2432035c72b4abb8b0615fc7f14ab7881a3f72556d17d06252aae33b8652862f0c5c628446388c6330a553c031003e048254fccf9062509de13b920e9527029c0628cca95033f047a84317881a0c5a533c14508120ba249cca6705d122de49c8a92878b2a048a48dce826f12fc1e281368eb3072445b875895273744206904c952318c41d5455b8ab60c32547c13316452a365f1813316152a2611f8a4e891b27fc5ac8b23091a3062540c40d080a372a046c055011a00c40904a2f945e0c4a53ac2c10cfd246e1b6891a8fe30c8421041e98b9e020c03f87f1052902ee05d81e894e30e4c3034a4788fa0e4a456c8ad09f104de09b830c93470ed43a2491b8a3e246c4d14a43a15a02ba035c65d0a1a01aa51fcc8b0a6a1692108c39b042128e686791cc85d707f45eb85550b961f44846861505d6296409f4a378726319251ac65900d528b61c186b092c700445c248f38566086a175c0b505d606ca259c5cb2119046608c84b28ed3172c101c2050ed1080631e88f2817b080405e8202920b173c16883690c761454167920d06fa258c30341378c6604da44bc65f112d055e28f81568a3b03a448241ab88d606aa1e0c51d07810aa61b282a8938b00445d146bd80f2271228dc3511459127624e851a852f199433082990d7a0a5a45bc29f217514a623f8b508423103410840e581ca2b720d5c1ab0a51001e0d88006855b0ab445b4257a346095a518c3651c8d28be02a8cf89453173c35f4a19824203fc62f49f99bb6102482b49dfa032164a4edc05507cd26261d983b11311127e319849f093a1d24187490386d6240a086c10d09a92766319851b026f0b942ad81370ebd0a161428c8e939700c421e42f78a620d1a10bc21705ed0ef60a78178802b00543a983bc842f094c10b43d187a247fa4aec2d112b926fe81c903720763d240038e50850f0b442e78369109e31140fa8286849f093c069482b905608e246bc02103fa1da237dc99124bd0bae175836303fa26f407f813e87a70bac46b43c182360dac424830d07a60f043af46ab8df607ec0f686aa842f085c86249b7894205847ff46fb86d61bec18981170ebd1aae1b586ab0ebe0c324dac38105c60d8c625870506b104be172812e88470b84211493f86d2173c42781f505a2311449f829890bb1434311885c936331942f78392934727b4089497b8bd6034a4b1c06b109e48b40aa493f8dba08d249cc40b081e373a487c021121d24de2f487330b260afc1a7837a926743dc29882b8925b048c00249298a1a1f72492c0c50432211a491c5eb0b252176317853110ba1ffa143c287046922a64548120923f013c02981a2922b0b543f0490f87261f8229cc5350a8905be29c816e91ef457c63b48f386d61f7a475c51508fe3a52472d215015d0f76010857b0aee0f7428043c7806a14041e391248257153c09548cb81161734465888691b7197c22148cd9f22011420d46158cbe18523b8c08b0b9a1dc444348cb8bae4082462c3930469230e286867291772c9c2de48b980463dec58448b18fba03fc28444a98b86178430144a7894e12a421e81670a0d22be2e688868ab704742ad4437886e1512456c5cd18ca03bc24048698cda180a3c5c0ff02d9156e08a80348947128c2ad46ff81fe0482249c493236a46da367c011175d17de32e820a8beb17d42fb80d28c1f2d0c1b98af688eb38ac130444f9ce6005a15dc5e30b860aec104444786e6113a008c01109c60162211c23f1e7105f60a984950dfd016602c898480d313bc29888ae80b3004426b851500d218ec5d0842323e2111c1678a3908ea2a545c781bd05f21c9c39087290f524374373817d1f3a023c5ba8059075a247430744238022135c28a80690c761964035844706c6185435f81cf171e3e740de84230f16126c50d814f02f22bd437181330d9e05223c5cbab16ea2e3c0b88b99092a107c3c5814f10d204cc57a478b8f1613da434c2e306c626f43b18033088238841908eec888f108c00880691682111c26b8b8f10d22bd237fd28f1e5101a657a806913c2004426b863b17421964620833508862d045c78a95147248ec390872d0dfd01a657a89e10022145432c806b066a18ec08d836b0a3a01a45d0820b212a48840a784430022135c5c7886916810aee15d87ee888f053c0a984471731125e24a912e888f126c50d433381c6125a02dc6450666016a18fc401063e051445688b10892111c72948b1a082113472a431f863e4534223844d1a8922b672b90470896410a455c29d1f95229e08d85dc90d3)) (q (ReplayFast.packedGroup 6 0x252c23889728783135c2f0915907820c3c443863305ce04f43ee88f502f904de016879906c629841be867109661b3c09b83a50656030401088d113f104de332863d06020c2408e84bb026e1a4223bc04b08672edc039442b8752106423143efa13e485445841439d723a640a18e7c878b29cc61a8b6722c22cc202ec839107a2bbc386805d04f10436274881d231a04321e0c085061e2764036432b86560c3a1d2c49f09850e2641c83b30e19090e0fe8686826f134444f407196b208fc532406d8eaa290445c402d8c7a01b428c81cf005a0b8c62582cf0f9e26d43ae816301a201c426d8ad680e30b8c62582cd018a07b45338136805b18f41be802d00e2082c31086d114c24764380407180e200b427381fd00da0f0428c863d039e078c219415190fe2d1a07ec70108360e9486a407180da146401681fd03ea01c407e81fb02a20e2436884e3105e1894313862307be0c341e282430d560eac2fe8519033e13fc2a243c580da146431e81cf005a07f40fa807101fa0e2427186e507be0f142f289c4878b078c1ef85e516ee258c93d8bac87130df453084e9023621241c4834991ea26ca0a8c02d03fa07d4036807101fa146431e81cf03f60df43cc8a6109d2046c424830d23fa0e2438882d7029e23d42eb8973135e26a41a4894a80e3136c03685190c7a073c26e8a6106fa01c42e6820b1ea6230c0aa87010d5610ac36e865680e3137401681fd0d9e01b428c863d039e298426b81f515fa07ec0f1837d07be051c804885f00e20c340888151028e30bc47183ee82a3342c31e90570042128a038c1fb03ea146431382e7060614b487b91fc805b0df403685190c7a073c189830b120618cc316862705ca31043ef820b1ed61b4453083c509d200b437d846302a201c423b85fd82fe321223bc5190a8a3f1c78b84ff0fc901c61be8a6109d201c4617415180da146431e81cf06fa0c4c185862d0fbe082c7b586270da229841e2890309d200b41728111022e1aac2fe88f280e3100c38f84190fca0e6466180d108fa086c0a88476805b18f43168c410c660444481851911d200b42a289390a5e241c069839300e208ea016c8e90c4e1b4408b818b038600b435583e70042198446f402d805a25ec38849398a32151425590f71f8d0f160368519061618b47b586270da218f40e78a61041618cc1be852d15be136c18586330c4e1b44318890307be0f1436748f591ea39f2291c5231e1a3d2407d89be8dcb299c55686e4905f0a140548045105d14b629689b6924b03441c048f380420214041837d12622984507487f960229148b08bd490bf2fec5448b4a905f031441547e58c662a420a8c7e502a2159c43f8fe48fcb41642b38fba88ef41947dc887f1fd505467cc815108ed19867309061089a415a2fec6ab215e03242ff433380760cca1e2c8490756051c355802120ad0c5e1e28939062d17de6ed840d20c10c7e8f58290828f051c18f8bf288c708ec479823687df051c63e891d18610c7e1d783b31799051e1d883b317710236422823f114501b6046806d189607ec1f741458a1a475a036c06d09ce487c4d9808d00da051c0fe806d011a051c0f1863d028a298421985f706890516036808d028e0df431e81cf187608ac2a18a610289051e5178a9f00de106a07ec0fd0279051618f8144811b1384036c08d14ce01b40a38a9f03ea0234533806d028e2a7c0fe80c70c021b7423180f3155a17f43cc8c3b179117f654f81e30c7a17f41058c3b135226bc4cb927b131d17f61f786cf153e0c7c5308a8c87df0b8c50c85dc863f03f48c64147811a299c30080c50c7a14540a382e318960d6465b81ed039e09720a3c08d14ce135c3b184e30c0203cc55687e10d9e298454689b2811b023417185dd189607ec0a38a1883e714542a24147811a14541718c4b03da32dc31e81cf136a0b3409bc239124a177a046c37d011a006401480c1038a1f9409084e3011a0064014837d018207143f28afb024102362fe8137028e023418686270da22884319862710be13a205fc3b30e0502360a3813703e63124046887d06fa466c231863d04160ea41c18799043621f4624863d0a86466c8f280bf0a82179436881cf0c4a08dc28281e316ee330c18f8ae1159907ce0a3813709d20fbc0fe81f30616189c33043ef826e0df43678a61011a10220a3c147061a189c3688147061a0b9c09b84e9231a0c34313862d0c660c4c1be863d048220bc1f787db0416482c745893a87df14b426a4147826e2bd4624808d15ea137438f837d07de051a461c65d11852bd61be91e515e904de482813692530c7c3fccaf313c904de28a837d0c7a135c2718b0506260c343fc81ed03fa07ec31982e70ece04dc367813d1252073c530817d162723d407c840d1ad92c16271851506fa12fc582887d2336118c5308f6b08121b3a582c4e315f7135c1be871f15eb29840a289b28fcb1a3403f8081048220bc74587e495db2bcc68f8aec95e72d1c5808561178d2bb66948e5c86bb0d7481c4a8d951a2bb4205835d9e32050c7c041478c1e261c0a2c35d028a051c0a18d6c828b3ba40a28d8c95df20f42cb883887df0df420483ef105d178651185e118452bb6205903895d305a462f4a8d9e3a3e0c0a1903c82fb26bc49d899f134a25cc4d4898f02fa252a0a9c9f11696293c5dc8beb151a) (q (ReplayFast.packedGroup 6 0xdf4016833901fa173c0358905014e0d1207ec06f06fa00b419c832f16ce26cc6178b3114e603f428c80a709e6173450483c5186a2f6439c873b0e621eec36486f71e52305c20e813a81fb00b419c8b31136601bc5b3832f141603f450483c5186a1ce439d87310f761b2437b8c17083a158409dc13b184903f601683391366282c0de8a73166201bc5b3837d0c7a170c07e8bd9011e158461288c3060a3a64190800481fb170c4d98a0b037a2cc428b8561184a10d45ae845b214603f407687631dd1029e1008701045e182a037c1d500de18f432f8c4080df07540fa813f06c6173c1688299009a0f640378615132a029a0eac2e3016a075412181fd0ed1090e0ea863d0cbe00b419c8443185d077e7d28d5e83ab01bc0ef81d504860f020eac2e306c60a0c06881d508fa11fc1c3802f069204ba1e0c5c306c6197c35f85c3005a0f3c1e085c3005a2a9c30a860b045e276c20d43cfa34e04fa1e0c3630c7a170c4618615005a0ce40378c2f17fe3094619869521d61e043d491210b2e2eba0efc02d12260f040ef82290c11077e03782e306c602d432f802d06720f5409783cf046a135c16686531c8e077c53d43cf988a0f3a1eac5df03aa23121e0c3630c7a21a40e742e993522c8c6048ba102660ba218cc25303be0b2613f89bc84a709fc85c406f8cbe18f40378c41095201bc01683391d62085e0058c2e80df487c10b84a905c60d8c18c82c90bda17ac723870509c204fc1718363016a04bc4de86ff072601ba10bc4a905c602d432f863d07aa0f040fa82d10b9e094c2db813f0dba013411a858909a2161c10b88a887830d8c17183d50bda391c2f584a9005a0f0432f83390e0a097437e813f240e00cc09784550c2a10f486f8d0701fa10045ec43d592ba0b2625482e306c60c6405a892303e30e4c30440bd83fa10a431e83690ba602f44e881f903e20f54317862305962a4c18f428f97562dd420f8b9884a7094c0fa813f05c60d8c51890b9018a0b24486828f030e09c21ecc2e303ea09544b282c914610f3e10a8e468783079c62f43bf96b226a459186c918110e9672f89de870f1c14723406f80de08d21a4c34715d10c6610c8c5d1c8d0c062ac8ce50b1e163217fc47f0a7907560688925142504364d48bf318322d6470e89fe81fb305c4d98133166102c64078d5e80bb165c890402d805a0da41b586710cde02c402e810301fa043463283cf077e0b5422d80850ebe0c3c11584e706c60df453084db0ec60d22086c05d01620434016836906d619bc0ea847707ca0c020eac4e300ba02c408180fd07b21274086802d06d20dac332866f0c7a135c7a98653093e1d7c31a830f03aa158c30185b1110d040e0fe8bd70c620c3a07ec10309ce017408180b1021a00b41b1837d0c7a298420c830109b607ec17f865301f90c0618782e508c5040e02e810d005a19bc23b810307be47d40fe84628207138c02e802d0cde0434081874708ee341c231863d0cca39cc17f883309ae194a081c1fd0312040a09bc63d10660c3a02ec05d005a19c41b58369021a0c0427381368603319493e82d5231e470c052801d08c504de016836b06c60df41b4810d016212cc02e813714c219bc180860b0c06136c3b1841b246a01bc112830f063200843af87e508fa0f5c21c89b31d8a0df40a181b910123c2c3084319a07a19847f58f1d06322c02180cbb7015504de02e84e5026d017625980b1021a00b41b583630ce219bc18086d10c96189431384c3061e017423883872446425a1c3c37d1d920e1c762835d0ec623d21c3c407081e37521aec97909ea25fa02ec05d0c1d0c06016836306d60da405881370d9e19bc1809097231e1792180c3c10d9d076e0a386ce826f02c4016836306fa0dac33883a5010201fc0608a611046071474540b1805a0dac058830903b6043409b842a84773d5480641038fa22edc0398462816300b4184810d06c60df41b4836b0ce21994337863d23fe04dc1d481db0806139c305860308c6278c1128bbb00de426426d87870dfe048411d86530206168c4549083116202c4530830113661e1c1be835d037218447858c3286bb0df42a2835d0a4212345768f0b14090c0682b8fb920c23984806804301ba3d5423341db805a19bc0ed80470865076e016830906d604dc1d4810d08c504de0168309021a1994337863d023a138427184d70ca62edc44f807308c612ec0ed410d805a0d8c1be8799021a136c5308763026e0c0420c8348860304dc086802d0cde182c26d87630f320d8c530837d060208ac1a44301861e2b1c20d4137821a00b41b586710cde182c301836306d212a409b87990cca18f4180830913c608ec20c8055046e048408184d084772a9c530927d083601bc090810307de0d1209bc4e1021b00b41b1836906d619bc09b823b070e0f940864409809601ca1f2c1fd03f60f7c1f283a1110d04362f0879922b20c3c1ef86330c4e0b9c0868886870f0dac1848055154e0e1a11dc02d06c60dac1b48799026e29841be84b30d9e08ec204918f0f0e0f02238c22b0c150f06530837d028e3b1211dc4b306d20d8c2f0879906d619bc1848bb71a420ea4130823b13c61e1c0a38a09201104de016879906c629841be866f026e12fc23b836906c617843cc836b0ce219bc1e081fd0c061b3c2eb84d70ec62c4c4d489af12ce) (ReplayFast.packedGroup 6 0xd8c05a806f004618f409f81fd017a1f3c06981690e92322c36a85350c1a489437e875a817b02ac09f80bd00dd034e2528a38815701bc2cc802381a6008c31e8519059e01bc01180d3015614c412c81eb04961c5a055c19700de18f4011836b0a32034c055811b05fa196419c84f3037f110c5f98bcd181230ac6138c19083e31dc2a787810ef61eec86e85ad225647ea0cbc0d3004602ac08d83070d0e0baa069c02301560c1c1b5806f01a60b440cb40d3804602ac03780d3033b1084298817f068e0ae2069c06f00460dac28c80ab02360ce4197879713da062485284b10f021dec3c287a90f761cb439a86d302a2087c0ce838f077e06fc17080d30d92304c6028f2914ad06fe4b98b5f169e2d545b181bf10de04cc20f814b064a0ab4573421f95c62c8c5128b1f1e522cb20cec19d135225cc17080d2833b05241ea81331826301452b8f29169d06265858beb17c62fdc5f98b4b03124a44170883a83132c2c5fd8a4f22c22d2a0b0c2d10b9e213c3f581cd0ff902ae90f80ab00460dac0378161027e054c1884161804602ac037853106d61bb411485a50c11054e29881610c66189c1a4412f8ada24742a48c3081a7259c4c789ad133e265c321854909223df2055c02306d601bc28c90db01560b8c09f81ed045213cc05b860906b216941228740815b440c6ad40ab80460dac28c90db067202ac0f681fd03f608b48fe90f7006206241f380ac8157008c1b5851900de0c4431382e721ee0eac0ce4023850e008a036c21b0b0229d2011c06f00460c1c18282fd00da02d405580d3025e177c27789bd01fe1bfc023823505aa41741c9876b0a761d6a069c0ab0046034c03784e1002210848be8adc815701b401182fd060a0c1c03780ab025e1e5c16440ab80460c1c18282fd00da02d41298c4502a61c7c19c80d3015601bc0a282c909c200cc22080111a0e087c4a5898f135a26a449d808f0b2e0ec4733421f843e2f344f28bd31f1606f42cb8eee843f087c1d88283140a0fc44fb4283837a3e147178eeb106a023c1bc421f93fe29941ea828282a7094c43e879f06b61ae418d823480db01bc0b580230e3e034c055806f06721e2c3cb817d079e0c843fc806d02a6077e85283b5096a1dec39683c5037a3e6a036c33901a6008c037879702fa1fe419083cf015601b4270801103670ec40d989d3140e28144fb89d713f6190c2a5859705c212542b441b3837a023c25f8e2e80db01b4270917c80db138456e80108047034c19c806f00da02d41b182e3027e1d8c0f681fb045a02f401181b307a6218428685310a061f4c409841a83671f3c0b48619015b106c274402386c60b8c09f87cf03da07ec05a81b30ec602d40378023015a0e8417b41b382d2062628a84e1089d01b619c80d3015601bc036816b02131e5c084817c82d713bc21085310a1a21f4253834b0a06272c0b341098f2e0424503816b13e105b631187a082d704244e98a0513ca27fc4fb89d7068227ea084c0050642023c579406d8672034c0378109028a01b40be410981a614540b5813d02121384155416b8672034c0a2806f00da1454055818903da07ec11684e1002205ac0588021002e39cc0b683d082d701bc069814500da0ce40c4822d09c2004457e82fb043e08a40f685150cb218f443e88310bca1d1c73981b31066182433b816b06e906ce116806f03be00420c4c51501a6051403780ab0cb20ce431e8189062218cc31387db09c211d400883ab03660f461ec81bd0816273479a41b3816208bc113800d078218242a28a25037a337c3da4189815619bc0e684e1002206240d983d107b328142cb89fe87a3138400881bd07a2101c74d43d187b239cc0b6840f226506ce058822f0db50626008825f0a2a21f41e888310c4a130c62387471a0e182c35c821b06ea077c0b5c59716be30c460e8b2917a63c2453540d380de07f42e591ff039a05ac182805513da13040909211122a00a4069416b83fa2f5c2ab806f0b96073410d87630a8e1a1c19c813f031205ac4a58967135a267c4cb89af12e6190c24882e1196a45820b5cbd723fe172c31186310c5e21740b5810f07a20f640588021036613a21ecc41908ed0f4615c81c5018216ca0c4cbd70c6218bc8ff85cb03120f4423b823510ba0b540b5810f0a020f7440181c501610f565478c08879f27fc5918c190ac22d621e2c9d313ee1c1c4eb406d804614c4270806c815b04fc1e987488157482c441918f015602b411a80c5003a086a0cbca350b9e065c14c43478c4a286a036c06d068d0f064e989bb07fa27da1d5c54105710e1e56c910b0cfd0dd65e68c1916b22c8c6158f0914c90d264998a1a868b208c40188a3110a158448543219456252c51289bb0ac2297a15dc5bb0b7a157c21d4283811e06f470a426186f619fa121c5e5002108ee16a8184840b170c31e820513b6292c55342058b8648d2101c21d0c09080610083f4806b00d421c8374840318bc48341d5897e0eaa0a2c5c3093201ba09dc5e3057619f207ec5310a1a05143b740bd84521faa053c1bd02ed01be07e80a703fa2f5c31486871d6201bc05e893e81fb00b419c806f014e07f43438a6117ae18c42e587d11d6247fc1be826101fa1dc47c88a73141628245ec808f1c8503f60fe8203040a235c03f823b1089029e053806f005a0ce453040a780de))))) (q (q (q (ReplayFast.packedGroup 6 0x7343e8825b024230c411f91610e721cec39287bb2362078c5eb85470c4616a42eb826085ef19ec2d24165802e38b201ac16500690bb682884c71e290bae23e908308764494019801f064d043e3178631021d0ba625f8d6e85cf0a7c136807708d2455a10ac215147a3cb210ac40708163c820ecc21503b2391a170c01715a90b2e82484491cb10b268c191b685731c8c3be82e6855b0ab400b8a8a855b0ab41988aea855b0ab451982b90d862e22156c2b91712172c1568b8b05922e342a78b910c720bbc5c7883f0bae138c5bc82cb166e292c09182e10f721c943bf82e785e6184c25842e193ba09941568b8b0a9e169c4658b6b011e107c00287f1170d0b2e11f8ca5236d0b265c882b91712178c41f42b98aca00445c842ad972217a45c78b9121620042055c01901550aae39f8360855302142e587e1148e180a0eac33b1055068e0d1819f01fe3b9205bc1d10a320aa432f83671ed6081c48f81c3016e020c2e181cf03aa061438e41d58b860752154c1d104b6244457e85e70b861812103c1d1002e081a152c3cd02250a260f2828885370df40aa428b83ca336a144c01714f90a1e00b833a850b252c11f897281b7036c44440e9880a134a022c0e922ae44c413284450089019601e806510ae037c7b642838022261a13ac01b15b5096632383aa84a705a44de4245856a1e320f7c58303dd090e873894a8483249c47d83f1119102360468930846b0b6c14d421f8b961f441ed83c684131d9c23042059d1a1e820fec8e3224107ee0f28a2a83ef27f424e41f587662a620f6cc6503d70f7c2f240f981f230ca0efc42f117507562da8602837f1c8c8db41b3840e0744145419d89aa13a20cbc09f165d018e21a8063055218bc35041938bc6322a08dc11b059506261da84b482fb170c7b1416f811e107c736416d931a264c1d7897e82d726241ae41618abe0fca0a9c0c711d505460738b60828b153c40b414385da230209fc081010a141a09bc47d0d49046e026811a825f00641c941218bc6154a08ec2790c1e0fc441e411b863e09c40628262822f143428241159772023c5274111968e107c5aa410d934a107c4c74109979a306420f8c2a804f09540b6802681fb013c14240b5811e107c247406f80de2c543208b2880df190c3228c0e802f03f400b806f016a0d3a081c6990e0d03f60378391002f005c03740f998e62eba05ec5cd0bc63b1c5384059a386182a016c2d50c0d005e00b802381163d4c4d84017804600b491b8023005a005c01180590bba044462581fb03da02d48c680bd0c9e0a9429a84d4817b008c02c82e3196e312c0fe81ed002e229c32f836b0c7a03e42ce81be80b3008c016802301fa48dc02c40ab818201ca036c41b0485016600b80f9004601640fe81fb00da046c0558c8b0daa14d419185f10fd2212a055c1e3033a062485284b10f021dec3d48735015602f40a8406d8a320dac18691fd05ce054c87b40598046005c28c865906d618f4189830b022e044431382e500da24cc1d5867300b2067a07ec161196d03e600b836b0c7a14640e74059808a0a241184017804600b402c8023002e0b8c65b8c4b03f617741b180f90dfe1f3a07cc0f90046005c62581fb03da02d407e405981f2008c00b8c4b03f607b41718363016a197c31e850f0ab648dc02c864f211e05ba02cc023002e0b8c65b8c4b03fa17741b181fb022a47940f685df016a156c07c886103c6217450d84e10a62075425f8059083a10dc85b831705d228944e98b011652152404783b1091d03e6011802d0046005c62581ed016a17740fd80f9054a0b8c65b836304a618f48e686fd191503e6011802d246e040c07c801705c60d8c01185dd189607b465b82c903fa0812081c4e101f313a407c8023002e12f42ee40f9804618f400b82e3189607b465b85dd06c6073c1644017804600b42cc801681a70dec104407180e230aa05ec3b5025d02ae5918c2b16b24584532401782d648dc00b80ab0f2e008c05e80d303ea0da454f804d03ed034e086817d06421fe40ef8188817b02ac00b8023111e13a44668108802f02ac270801109c61e5c28a8a3502fa0c841e787f90762005c0f1812f0f4a1eac39686e7078a06f4842401789c6005c1a28797023a02f431986270c621d7c1258cc303a902f600b80ab0046138c3cb8515146a05f41e784e100221fe41d883210e3e437c08e830b0cde034c1c3824b198602f48be84bf00e60a0c16a83c0817b138c27080bd0021034e270801109c6145405e917d00e6151416a86750c0d02f63fc83cf0e3e06cc43e8cc3097e24a200bc4e10a2a28d401184e30f2e02ac0be80bd2416005c31387db0ec60eac120822b11a203141bd8143070a24ac4e94017817a07ec0f680ab0046138c3cb8515146a05f432c830d0cde11c406984c3002e18941d5868d0481034e011830d0cde11c40f6817d1ce61d1c09b813d04821d541d68afd03c605f41c18c472312180c07c8aab06ea23d409787a50f5a1cd43db871902a2087c0c98373071a112413a8a2a817b1454011830f0656189c172806d113502ae01181fd0156040c2e591ff176e0154301812100521d02055c1fd0046040c25f91fe8047487c03780230c7a02ac17180bd094221748e640bd81560b8c1b180b5004601bc31e80bd028a28fc18c914107520b2205ec0ab05c6) (ReplayFast.packedGroup 6 0x3f7c0018f691fba0c1466c91f8801f002404b8fde80073aac00780091fbe1e7c79d81b10006014c0e980c5018e1ac471e807701e2369401c80f51fa63f740048fdf08d60c143d98ac10d3e0a84151829d22f23f5c7f18fcb0a360d4412d85b504ca28347ed4053818a031c3588e3d00ee03c46d2803901ea3f4c7ee80091fbe11ac18280d51f2e1ecc560826d0d3e0a8c14e91791fc63f2c506809506323f6a007c00f013a3cec0608e3d02e63da475580f101ea036c029823081b7000c007809d1d5604040048b09024d030600480030c66027428285110ce219b4584850b001e05c40608eab0202013486f87fb06060b8c3af82e50872046a04ec00f02e2000c1a98fd7013a38f407780ed1fa60e2c7b4409d8006003c0b8810b02ce0d5c7e5807b06a63f5c15380091fbe06dc04e8da501e63aaa04ecfdd00123f7c235830500722272007c00f1c7a3f740048fdf08d6000c18280d500ca04d47ec4065889a49e45d8400f8006003c083918c801f03b47b480eb01aa3bf42ca84790dde46140d5400980060c1406a80db0a823da400780091fb202746d2815100ca1a8c37881c1020a00247ec83050a8202740a88da500ca1a743a580e51ed2000c7ee817301d23cec7ed810b02d213ac626409d81ca15047b4800301d638f404e81731e763aac3cd80f3808e207a072c17100123f647ee80e51b4a054435d810481cb05c404ec0091fb215047b483051fba03cc0758fd31c7a11345d886b30ef206bc7f18cdf013900262a080091b4a03cc0ad8fd31ed202761c58fd6801f069c3fa8efc801315047b481c71dfa069c02f815100063f7406a8469033603bc7e981a9230a22247e581dd001e01f403c8fdb1e76042c004400f8006017c2a08f69033603bc7e981c71dfa069c7ee846901aa05440d4918511123f2c0ee80db0c6603947eb800f1fc6146c1a88529021604a404e40e580be15047b4819b01de3f4c7ee846902a2039434e81aa838f000c06d87f482a3150406d80030c62189c6678cd1143a165206dc1c702a23f640758e3d00823f7422684c5058e1d5c849917901b5071e26281511fb23f746d2803d042106ae6d281a9860a47e20adc003018a3aac0808055097e0494171837a824f05c400b812682a3000c09aceab002e040417440e985f63aaa06dc0eb1c7a03c47b48eab01aa024c0d5817102e613ac13f8f3a8007036c7ee80d508d2054471e81c701e23da40018fd9089a01040ad8fd71fc203a43bb877522d2424c8bc82c7026a06ac2628abb09d6083a0adc0f11ed203cc7e98077060a3f7406a82a1035244c2001c1c702a238f47ee804b0832000c22284491fb60e841f084bf1d55000e0e380f31fa6054471e8fdd08d20c1406a80031f2e49e44784003838e106407981511c7a036c1828ccf19a2079c00180110ae6182a001c0f11ed23f74234830501aa12ac27584850eea44dc849917903561f340018fdb1d5613fc17d871f1e7623f40ad41e78832012c26684cb0c6a15c410984d90d9d071e06d8151033615047b4419b9c7a36947ee8469060a03540dc826f05ee1bbc3bb819b1fb212140448445089206d679d8fa91fb506ae06a80930f9a0c1a0cdc469089a121a0a8c0db060a03ac0768da51ed20bdc8fc8fdd08d20c1406a819a820b0c4c71e40db9fbe0c4c71e8097812e3da407880db06163f6a06dc0f11b4a00e40d58fdd08d60c1468180f51fa603c46d280771fba11ac18280d5018e111422683191fb23f2c1d0829d087a168c06d917123da477484e81b103cd036e134829d048e32cc0e38f9710260c4406d81b1036a3cec0828efc812f01dc7ee830502a206ac7ee846b060a0c5c6d280f31fa60a8414e8fd71f960c343bb877522d2424c8bc80971fb60e7c2248c6d055e10942638f3b09d63bf41aa9108812f3f7406a80c50b6a0c644788f9703a21c141fd826506aa0c3c04b4319888a113447383a11fb10c5e7ee846b060a03543d1826f80be06e4182918504c21f020d5cfe3062e3f4c0798da501ea3da41828fdd0fae1ddc3b9918521361f040d58595098a09ba18bc0771fba11ac18280d5054614743b98761117a06d40f3cf3b03ce3bf2189c0ef01d608e2188d1850f650c3e0b98f3a861b0c147ee80d509150c2e6d280391fba11ac1829118860f3aac17d8fda860b3f742058fe085f705c40b98f3b01fe45aa17bc595099e09be38f8eaa84c3165411fd1e51d5507e613791b0839b0e4c36d41658c92194427441218e2a21cc490406f8a3e0db448d921b0c5207e2034d21f1866005c567812116be08fc5fb84d700d2303c60e849502ca078c2448c2717ae151c594806f186d059600b823f17ee2b3c0b282f90e521a5c26b8c0f039a28140b289ad037a05240998b28847f005c5678a6b039a281411f8261037a26b2130c1cd140a059417c87290dce42145e985cd0a2e225211fc017159e05940f18489184e47fc59483ad192907360908b5f06ce197c28c8f6b184e073430f88da839b30cc0908b5f0cbe0d9c28c8f6b184e487c493823f06b202dc0e6423f85ee174446d41cd802e2b3c0908b5f0cbe0d9c28c8f6b184e487c53581e502ca0cec65f88da8243487c6198017159e05940908c27091246c4390873514d60cf4594906322c208f461887a10b86188c0e680d28243172c6198a6b002e2b3c19e81651652)) (q (ReplayFast.packedGroup 6 0x2342ba8c470a861504273860b01ea27bc41f84dd00a6020c31c8f3719e245748718f7f0ec60f5c1c081c508fa22dc0b88a4b0306183c291408d80a6172c31191a70da1014e2e5860b01ea07140468bd70c52172c2a18f3709ba139c00b85410c721b0c3b1883f0bae47fc62392070a8e18bc02684e30106292c0c6818304b20df408781170132087c050809d0152014c5fe90d916c9014e16c80531692485c5ab405386e6111c0298a3a81531a3c4b08a850082285a04ec09d14fd02861be82ad04f2014a04ecb0d21b22b9204dd2070106175c3a08f5300d224c446f890b028a23ea046c5cb013a1f8400b883f0106481c07a82cd038a18e452582d117ae188c2a3832f0a8202342f7811309c2136c04d408d8bae17fc352868110ce24c4451808d06e208d204ed2070b9615dc8ff8557188e118a04dcbff15aa2d9c86c8c168133032406585fe812b263c7c9893a81071f8415480b304761ef2031c0051d8646040f78ebc80bf2aec449403580c600d402f4037a4020d8201ac5cd0a2210d41008037049a16f401a81850136428a02fc08300bd024e1448b22810714442e680630cba020c05784ff012619ac30f90b88127197428885cd085a02140e68672810718f487e406380be10b40418a3680bf17348ad851100be1734031889708b6173403185110cba19cc07786da80c71734031915a8113173430240638c3a026402f85110b9a292422d405f8b9a0d9402f82d100c60a6414880a110e6181a031c0630b9a14441b2865d0ce63dac05c805f01120a048ad408985a2187c1b281e90b9a0a544e080a10a7e181a031c42d010a0b4c632405f8a2204fc02f85110cba0d942e691ef0a05017e03180b9015d0136197805f009a259c8718968809b017c00b83310099019674285831ced017e197805521c6005c19a833714fd015600b884080a717dc205840f1bb1013619788410da2191c4b040498c8e42c44ac89530ffe255c3cb808b0d1e13f44a8404589ce253a021c5cb246901063838eb522c100e68c482c1040500560348a6120e640f2009c3551535000e0018eaa801f345c3bb400788b20f7a001c003002600546d2800f1fba2b4423480e300723f6425f8007088a12140218776800f00e47ec80e30026001c001868514b238f41d087c11fb61a9c2248ccc801f1384009800e8073004c003804110ae48243ec40159a4213840074013800e000c0b880391c7a01340c581871ed23cec03c81a5008a3f647ee80e703821bbc8c288571b4a004c02f8efd073611a407d8014808b000c022809d1b49011601c8e3d03163da40c38f3b034a001c0b88fdd01ce07043779185032a000c6678cd1156e3ecc7cb8c9f0fbd00e60b880531fb201546d280391ed23f7456880d7000e1f0402286a31fbe1bc4066403980aa014c7ec817102fe3cec01c91e51df900e66d28fdd1fc206b401c80d7000e105c02487c1088a112434e86a71fb610fc3bc8faf09d60564232848a80ab014c7ec80030139014e02980dd1fb9014e0b8800300a634847ee840308d20192029c171000e369435d8fdc80931f0406b85da808b039c00380390f821a7c35191790de2024c68c8089088a06d2021cda5000e331200ac0e7000e11e403286f31c7a1de400a84848083000c222844d04e238f2012c5cb107e0094871847f1efe0f5a00dc47b07ad00264c5899a800f3f74020800700863da40c58eaa800f00247ec801b047e3bf471e80dd00863da40018ccf19a23aac02a80451fae07143b58171031a063c2a08f3b0ce63f7c07d846b000e1aa47ed8fcb074216bc158827d0e56097a022c2b51cd60e0400b81c50ed60d9c17485c1005e04042e190b904fa4172020c0431ed2000c0e2401b80123f640218f69188e08e2004c009002710447f040099c7a113402080130036002402280851fb60e741dc8017095a00a400c81251d5501166d2844d01ba010c7b4809519ea0882004c0131b4a38f43a980088037004c6d28fd31c7a0c4422686ad0eca1ddc3e388f1035e09941348f971fc63f2c0e88709057a09747ed85a307ed004e71e844d0082011400c801b00923e5c7f0856700a63f4c47886f90d5a004c57f4053889a01040218f69073627241dd8abb0e9a14cc89a8fdf058e131c262813d1df901160218f691fc2008402980951c7a08ac7cb844d008a1d441cd918a808b113406e8044812f1b340a6409588da11ac7f185331fbd014e71e844d008203747e9823308d2121c3ba9179012a09941348fcb0fc2081a021c00300a63694755809d008e3f647ee839b080a11a400b80e701823cec0218e3d02e60192021c0971dfa3aac0298da5008e000c04e8fd91fba0e6c202801701ce030479d80fb00f211a40d380150152031c0218c828153014c6d28003013a3f647ee839b080a039c7f0846904563e5c8c58751008b1ddc24240159fc2000c22280a904ca010c115827b002a3e5c7e583b5076e072c05d40439fa608cc022828111550056115827b1f2e3f2c021856703960052063c0791fa608cc022848705420a743ba8fd71f9644dc0e882811a56314a060c0ff023e04940b88187095a38f42268482812f025c755409d8832012c44f822b108d025e0298da50006017e023862a80a706e402f8260801f005c09140098d4e1eca001c003001e38f40758261001e38f40758da50012) (q (ReplayFast.packedGroup 6 0x477a009c36d0f86004c00b80a8802701f403b807b0cbe197444c801318c602cc6344013913246b432e865f014644ec05c801304c605540688cc28173226403e807b19d632f44408cee810701f403b807b010622648d78c6319d644ec4408fd48107005c27384e309ba02a41b380830172214a041c07900fa020c426800910b60ecc7a18859003621aa041c04d0e9e020c448801b114902ee00487f681731fcc470888d19ee1ce4398870710e102ce8e290f8815f448c44c40a9800222fa050c09d0dc61c943bf80a10962184c02682f2814331dc42a409d80f201dc0bd409b89ee23b424a84d711f102660048916812733dc046c01710c9020e47f8cf680ff197c14d4065a2fa01cc075819e80c731e463d867280b31b240df872e80a7003c164804480a3002460c4049856e0912022c97312ea139c014801b12da00244b78017001e01143cb803912d625c40f280be808b138c4b940398052487c01c85cd0b8625044a4854b127a137416c89450c8a0124909804480931dec3498491008b138c4a140398052487c26e894500720fc44a34039a43e49dc4a6402980120a0a00ac01511c9009676d84131da1006e298901508423d2c29880090036138c7a284e70bf6392c3e586b9002203c40f6401b89de14c4286801700d2006c01487ff004a189428180af06f60afc02a833b006b161400140298036005c7a585ef05861d0435c80f103a9009600b84ef0a62143432e8c8b0ffe189430b8503143602bc6568ca3190239ac1bd80d106760714012805518820bb42df8a568037005c2778f4b0a6214343408683003618942f785f10a06286c35280af02ce00c4632843c803703d4298850d0d021a0c31282b70a0611f400d4025830228b200dcf4b0a6221b43e58bd1143500660498a24802b00d4521400f92c2257c007895b09c617a4024400f92be01144af84dd07e22552004c009002a1f84210800f240e154400c8625043a164200cc015001214343f085450a5e241c1c9400f8012143400a80830b96151429783d68013014c0dd84e30b96014c0288bd700b2003c00d803901061d54014807f07c20e6400483ad09ba009400c80150aca005c2cf808d00ca166c3d7913500c6103c6ac8d5d0faa3532031c063179e2bc4099846e80cb160c1f880651d22354c0a08062811b0ab42078d591aa6160c04d4063811a26044bc89830a9e15fc72285a68013006c041805900a61374012800f0032005403184e3001101fe860807e801343043aa8ed7027a0022031c059001e006c00b859e80a3006c02c805309ba003c27190c1027a018c02c805309c6006c31c86290c62003c31186f500a2155452c855109ba155c0128019002a020c0048005013235746a684c70136160c2bf8d5308e6358204dcc0d1806107c5df40998aca1172046c97d1306107c4bb400981620e9c004406380a6003c311805909c6006c31c86290c621bd4028855514b2020c3aa80250aca018c76b407f89ba04f2031cd59081e23bc0cc85a080b3014c26e800f0b9615d400b84e30106006c106857b03c601340128019002a182c7ea85e501fa048c156880d150e23dc5b44053804a003c00d808300a60a3c2f280830036005400c8fd500a6005c2a285150ce2003c02683ad218247d403f805915462f1c5dc8af92406018c088407f8d1e30845fd8af924062d8c031c2d70d86094a02cc41f15862fac90182d9163d014e041801b002e172c301860b00fe005400c8fd50a8a145409185d7001e00940318b9913c22dd454a8059075a014c5d5407f8b9615e43aa82ea80c73b5c76984171ab101662e5857b05d603f44064053809a006c029805905e61c9c3b684510d86045202cc2d91615014e875878106be480a025c10d135d010e1988b2c80532ecc2bb4025801e006400d80150b9611c42bb91ff0aaa012c0f983e0801f006400a84e7009a3f5427084030aca005c091833b1d823afc7618e97001e1f5a00cc0830b96180c3f0847f056e00642ff92070aa208747e28042803300943f082c50b96180c23f891509c2005c00d808323a6148429a8741121e139c00c802900fe0134092809b043a078c11480631fc1009600d808323a6172c301860b08fe0b4401280530a6a0e4c089807f013100962e5860308fe182c00d84e3004a08a409783a280a7172c305860308fe014c62a82410725014e2e5804385fe180a00dc015003610843578f530106172c456401b802a1abc04185cb0036139c41f802513de11fc36b85fe8037006c08982a5008610a200dc08300a6481c36185cb00362a841ed80a48037014c00a86af0106172c903851700361182029c0150d5e3d4c28b80830b96014c02c84610f0e12041d0871b006a13e436190fb06de29841848e8b141501662e5805880a7005435780830b9618e44618059090100562e5860b00a60874114804d013a180c4f78541011a18e40508a4b0d4a169473585eb002902862a185cb0c16014c114804d04561c2c7b581ff010609dc3618017013a03d430189ef0a8202341b7887d10da1f2c6938e3106c20aac2ba86330c4e0f0c1e4819c813b172c30585430a8202340298f53027e005c11484b90042021403f8081209e41348248f4f059613b4467409980422114411893111be05bc485408d8b9602342ba883f0c160264894815508fa29da04cc04d0b96) (ReplayFast.packedGroup 6 0x76017801d0c6e18f411788411a12000c2c18068805f007431b8069005e18dc02a807d013e08a42c18cba813f160c001407d999208a4684402f83c6149411b402b8c7218dc617402985a218e431b863d004200ac7da8cc8803b088c15986690cd618dc31d86670c7a015410d801d005e049403140118012005c0088a97002201f426e8af700520ab493484e3170901f600486ce80972fcc26e8bf309ce01f40088bef07e22f72018c5c70bf2077a00cc84b1faa11f46538f66802b173428b801b032614e4358902a80271e5c30b8019002617548ea86c08027185c323864f0c9a02dc00d8a4d0012006405780690166005c31f8013002200541d985970ad20b640cb8a6d162900565918c0912020b643df40138032191c327801b149a00243268617016e02bc0098b23181249a401940138c2e191c327864d016e006c5268009003202bc03480b30026027c609829314dd004e05b801b080601dc00c86470c9e2934004864d00d202cc30b80af00260eb4025926f00aa0fb424981fa8027196430b820b0b9a3d4c84b801303221abc29b8a36802715342e690970cb2185c105801706de00543a1803122d6004a057c0690166005c32c8a7d15721a3c105921f142a02bc1b7804b075a00cc2a68c9b0a421d0a057d26f15060104019404b895e012c3c040198c8e193403480090166193c00d8a4d016e005c31f801914fa2ae45648ac322221a3c551841f243e28542118a8321861e043bd800b0eda13ec0574019a43e191c00480b70c9e02e458a8019017714ac01940b98c8e006c3268069001202cc3278a4d17e21c8491e8032816f002400d80170c8e1934327806917d62abc5f18b0b17e6152434487211c9902ce2a4854f185502be4ff89c713ee125c4e940a5802e19640a184408143005c55a8b1101420cc49188bdf09c601a2050cc030036304202dc2d9009a3d5c02d87210a421cb436f868080030004691409d80021a2a04dc5370241026619f83b103e9024e27186470aca024c03b84030da208bc04681ea8127005c04c809300ee319404d886f1539026e3d58783002e026403b8c65153a0ec427184b71551026603b8093243e026c0f284dd0131026e90f80770126165c3cb809b14ba494450f409b80ee024c2cb90e3065e152404a82f509c62c1a049c56f002e2afc049856f1635024e16c856f21c60cbc3cb921f00ee306c52d81e518ca024c933409987e2294a04ac1e51ec246aa049c3b1178902361258f53146d01f632386d10bd2164c111860880f706f44fa4079809a0bd203bc06b001200442738c1909c22fac26d80171586301490f8a5f006601d60f2852a80d7309403584e7173501ae61289a709ba301c2718017158a2fb4248804d16420b64099923d22261ca436687830231014e31d863709d1013e00d8c2e806f00240ed83670a32002c5f98919179a042460c91751e861e040a7876d08a2021c0cf81c309d21ec410b4033a43e00cc00489a9002e003c4ce8243006e01ac4d789670a96280c393804b8f76232a022d27700d100de00b8009129626a44d9801b134a003c0278033012a263c00b8009048626a44d9801b001e26bc025854b1f86123c4cb83b109c22612019c075002e002490f82430a3226cc007899d1006014c3f5804506ce00dc05b8032808b26cc00d89a50326267c24a80170012090c4d4800f133a01142f982db236210c40344053802e002490f8243129626a4007899d135e002c022828503f20e340294075802e002490f8243129626a44d9801b134a003c4ce898f00d626bc037800b008901be8d890251e5101ae90f894b001226a44d9801b134a005c007804f8326267c24a85f312ce07840344037839e0a1c65f403380660d9c28f82d5059a00dc027805724f900de0b085c704ae06cc39f842f0d8d00ce1688fb68027005c28b86790cea006c30b90ad08ae00cc00f920d014a031412e803706dd0006000806b0026005c413401380d600043f3806b0002004c03c8077037a05d43718725247a20a2035c06b00de1fb405d807700f6234c61e89b880df01ac009807900ee01ec0de804d04e605d43718725247a002443c406b802e004c03784dd0142138c42940138026202c0098017100e0004402807700f601ac61f91aa80d707940048818800301bc271806f00f201f403586e30dc21c9486e80010dd613dc24a84dd11c1000600b800110b2393443a406b8002004c03c807700d605ec40a406b802602743a788108003006c000806b10d5000600d8075114a0d94177806f002602bc0008e6880eb004c03a801b104901d600d807900ee01d439e86e702f501d667b801710d501be05f8013104201e403b809b0f2a1ba40bc81bd1001004e03c807d00261464037871321ba1cd43db80750126242445086eb06ce23b431d8009039e245c35a892e80eb004c05c406f802601bc421807700f6002448b88d3011901be00980b9002601bc46e80c100fa01dc48480b30f221db43dd8075125e206c48b845107620ed442888c680eb004c35a809880df030432f801323aa01dc03d80a300de245c03a890901661e443dd86b5125e09546308c4080eb028c03a8163219a1af43ce842d049d030600988a10026024c39e8793016602fe48480b9803624d2059c013013701e403e86eb0135020e1c4860e8027004c04140a98036)))) (q (q (ReplayFast.packedGroup 6 0x1ba00ac05b09b600442b2805d0036064c645917709ae0054012801d0bae01a40a385970e8a1c0c5dc405d80b6136c00884d717fe015417a82e080b7136c008856500b6196c2e1819300da29cc1cb84d70172029c5ff8025028e01b4539917505a205f43c080690f52017202dc01d03c6136c008807100da29cc2e78397017200941688291053208f4043805b18ca2f62038c01d0022159400b801b191645dc26b80250bae01a42cb921f002a051c3a288d8802b322c2f88323002901b60f282e080b7152c20f8f1b07620fa200ec01d1869010e2cb8010803b005c3478043165a00745fd8f570e521e0c00d90eb0049007600b868f165a010c00e89310036135c28a802518261254004805b000629bc14980b3069e01a200ec0170d1e2d8c00e8a070036218c012401d801201b45b180170d1e267400e8a6f000607948d887210e5a00cc044803300da2d8c00b868f133a0074537800303ca46c4390872d0a32070c29c807081132d8c49887b100e3304c3838b2c80db146402d80090016000a027c2d10629010624d8024806f172412885e7057500c600b8aca805f0ebc008401d8cb202da001cc2f0066005c564800313fe2c8c00e826b1811007600b8ac9000627fc0198b23247a1ca437387270f7606f40278c8b09ae14d401281770bae178c2f4802f09da2b9c6154003850e005c027800316b201b4029815f006e30240848033003a2c8c3b1828c8007196405b833d0b32000c5918a65067a00cc6048041006230aa001c04f067a00745918287011230243278193070e01c40848003200502261b98a65067a00cc00b8ac900821c1c615872f017e1cdc31182048063178c04482cd006202f2028c5cd00a100de1b38519013a197c053805b0e1e136c26b8036811b1ccc340867f00d214842eb812a80db170c03c40498092030c27380c0809301b429b84e70156023402485b8811b139c871822d0dba030c046801109c6487c06a80a50142198c06b90331f9239c405486f9044e07247fd40a981860234273801109c60ebc225804b20e2171405440d789ce0336203801081430294273801101861b74871822d01aa0234036852109ba487c00d802520da0ca405080090c1217a452a83f114c502862cb87eb0c1217a453480f70141029626e84e70022030c0368541019a1014052840b21c608b436e80111cce3efc07390e3044e1d8c7f88215034e0b9a06ac0d5080a02942058e6704da3efa06ac0d5080e409c7de826d1cc903568198fc904da39c2066c0cd1f2a101c7c340cd880a102c7c440c3811a139c271800907bd0236323808c80db0024697864709c6139c125808d07be030c036860b015619b442590a90a89032e0f282f8819336042768ddc818f0db4689405787be015c13a85170baa0822061c0c3045e438a061c4e709c60f7c060c5e50021026e00d809a814b102c81440038006029200cc003003102fe001813a8173000c46140b780063102057c0030a4d029e001820a813f000c196409d8006073a049c0031e8100fe001803e80fb000c65340798006292a03bc0030fbd01ae0018ff280b7000c1674051800619ca017c12300aa0a1c760402b8c8a16aa014c5e30cf9009600b8029004a002455e4025805e0092014c02500d6024c01480090056138c012402b804a01ac049802b0c8e2f9c26e8c0123a2016a015c02500d6024c0154025800601ac32c805118820092028cc25002e2b0c03c8b5505b6002460c8a5f03ca01445e38077076201f493382f11842165c2f9806880fb005c06c407b8006236a03cc003004a002446d8c1880c70ec4030c4e10021014e001926e80a301445aa8033000601ac00b804d004a196401f8a5f00a6135c6028ac3001230640f291b10e421cb43838b1e80a7000c0358017158601dc32c802517d600fc52f80091832079403c4051800600940ab8c2d18310096012802b004a00bc019404587660042012c0770006013401280510a2a01840048c1900a6018c5e385cf059e2d548db872700d61ea4437804480c7014c2ea805100d647540614053804a002460c8053037a01840288017009a297c0f282f90e4e1ca43d486e718fa01a403181f7011622bc25481532329018e8428bc680c3009400b8ac280a3009400b8ac300a20eb40298025080601345f581bd24060ae407084b705b20b7c366878502921ba405381ad02ba1b643628139098a13a2028c02500a2009400b804d17d6048c1d982871d75014e01289fa805f024c035402589ba009403d84e3037a27a40179269139d009601784e3002e048c26e804d00a62f6c15c86cd029a2c3c16c9203075a10540124053809a138c017806300c2014c3668149026604b40988b07139e436463b87bf0f0a0b7437480a702ba1b641f5809c80c70134271802f029a1b34029c04d0e463d5c3be8c77160d00be00b84dd1566270c0de8a790266138c0268877155100ae00489a08053002458c401d802e2402001d165000600740294003805218dc31e88410c36185c2928d090726000c2be859111160874112847d197e310c68283331a01000e29286370c7a2104684839308ca100c0348583000608741128cbf1886341421387c8803b149400e866724ee00ac017807d09b6018a03ec6370c762ffa031c0110cd218e4335863b0cce18f41d9806307fe33fa017c63700a9) (ReplayFast.packedGroup 6 0x1f4036801306ce030494082270b26164422f8040803301b42a08543000e00740e18018803b020404280ab003900662ac807d0bea162a003c1c300fa01b4047800907be32a400c80070bea02bc1804019819e0f7c01f80a300ae0a5a003c08f001201b41ef800700960092003c07d011e002403683df002e0ffc2a185410066001c00c81a100f2428c06882190cca024c2c8862f1a7900ce0c1808f001201b41ef827521f200ca00cc08f001201b41ef8ca9002e0ffc2a185410032001e33780070341006600c80770342012e1f180288033199400c808a8093013400284b10f0a1b4c0a68049010e3b42024c04d000a01fc0a6402581da01248bf401d803a0092023c04b013100d605180c7009d005600b808f002a048c036804d017d005600a804d01390056026806d002a1b740558519011e004c00b80a5014e02841b381a30386011c04f8035124a1ae442340a780da004c20480470c02023481e40a580da018c00a86dd0a32023c0098017014a311c0d18367023902960368047002201b40469044814301b4047806300260df40508047023a027e81a806f20790276036809c806b0df401a8580813701f42ae403987fe0bf404f40038072000a04cc6cb0005025e26f800281231954001407d8c92000a002c00300fa139c02382271d5e08b475481c901223adc14f8edb0dba001485d845280fb01f400140918006011c117807d89ce034a038c07513d501962a29061019a01c482a8c471bb1012622c807c808f0134036809d0006139c0018017009a025c75f80471ef2348436e887b018a395c80e804909c63b94924812301fe14647a6806506da0d9c1bf825b207202448024097800603c402684e70812410c066904c811f138c00140758006012400b8ab1161a01a4135899880db139c001406980b6018e26e800280b7004c5f2405585b60b64572405181320dda020c62f00d5009e05a86b6803b0074013804100a201840658d8480a3419c2768f58808301fc03780c8804f009c03f806f1bc1009e6f7806120d5007605d87e3010e035200dc2b9012d00567bf80038012487c020802700262d9c00a84e100a20b6c00180c303ca015400d801d24ce03342b5401b8026005400d80f90082009c2f04051802e026a020d21f00a2004c5058a7317b2023c00a801b182e000c036851500c601a40208075003a152c48e848f23c21eac20e83950dce0ef402d407580060054031801300da006c03a84e101f101d604780a480d3000c00a8063002601b404780b3003a01d403480a58796288c20e823d0f8a13ea03ac01509c2017a028c0511cde005427080130006006c5398c1700da017c03484a9003a152c7a887a50f6e232a028ce6f002a1384066801509c2029c0098003011622bc25485d7083a007445a854b0f7229cc3d3806d0ad900ce28f8050802b02940048003243e005c0098033013629cc00a8075182d02960098bfe813b0274038808d1b9d02760528dd0802b005404e40d59eca41d4276907081a7356c0388eda8197379c2768dee8037002426c801a8187004c539405d88fa0172010c02102d902fe761808d1d7d02f60228342817737cc5698d88817302e47ca80711b2502e6044808d1b2902d60468c1e8167152c539806d17b202d450540a981963d7c14540a780d2010c00140a581124132050c4e902ca1b4204ec0090005026e0098ad480231014008408d88160042044c40d0021021e209801080ff105c0084071881e0042037c4110021018620a801080bf0fc4008405d89d6330a012c5070049016e28480248097144c01240378cba009201ac1d703b100b60258bf48053196403f402383da0042010c56502d5006e00a80028027008c00d80250092004c01084d71782125490f8a45002e2a8c00480030f2e00742a588d4804301240048003002e004c551921f148a0794010402780f6000a010c049002e2ee4551801501762f02009c049004e006c0128049003a107c014802d149a004c01b867d0a4213c43c787a704960024001801700421a6c7a88035155d008601081f0806f012400d8025003a00a4009841f005a2934046824b088a002400180170bae17c42f4867b116a01a43dc87a70efe21bc00880370042212c0c489f1243e233408a892c806f107c0048003116a1ee43d384451fda3d444d19111006b079490f8a4e805b012400e80090006136c8bb8c8b002201c403485d70b2e2a02014c01b004a012400480030052175c2f485e300d2007420f88b50f721e9c43780608053138400b80490c06173c00480030b8600742a5866f09ae006c01280110066015401486270c9a01a443785970f4a43743db8f1b047a00b483e814f2172016c508402d8c26125455c924f14ad00a60248009000600441d884450b86006c18e8025003a107c02a8029005a1d1c820402d80920154004800300220ec433f84450b86006c18e8025003a107c014904b2082341c49b8581006a01a2014c049050d009e22286590052009c3118013239628a2014c5e30326170c222801b006e004c01487ef005a026a01bc5e30b86111400d86590d7e00dc014867f069a02fa01bc5e30c4619343d08069188a0154143805e804f006c01380d3049600da02dc54b002a016c24a805d1456289416d86450205017624a854b03ca01bc1498ae280b72ae45a78a5703ca)) (q (ReplayFast.packedGroup 5 0x160098003001a005400e801900c601ec010801f00b20012000c001001e004c00d400f802600340008c29001e2caa010c08f00b5007e047870c803b023c4cc401b811e2fe200cc08f16190056047802c800b023c5a64003811e005400283df001a048c00d8075008a006402b81e500050066047801900e9006e002801b0026279c006803905b2275200dc01300f900560098a01011e048c0028071002a26ac0478123000a01c41ef800d003306f403b8613009100560478001001a008401788b3037a006c0038060800b023c632803302460012008c08f0a3e00d2000c00d00220b64000806d0086005405e808f0a92004c04a921f14a1005600a808f00d10056000806d00220034007c2d9001d00060478011002600240068015012e26ac605802d0c860b64248813300ca1b3439787890046012c037802b0992037c1fc8001230a019c01d803d236a46aa00ac0130012017c0318c0a8023004c0048b250022023c0098b0c8023004c0068011002a39bc00c83ad00f2289a00ccc650066106a00ac013001a005403c83b516050056009921f144d0046022804303f9003e0228076801b00fc047800900da003c1ef800d0026030401986dd009e182c61d866d002a1514008899100e6007c90a808f00da002400783df001a048c009880d15490046047806d0012003c1ef80c1009e00cc305866d0026003461d80150a8a337c36d86dd0082009490f857d08be1644008862f00d620b200ac00710fa0e0c2ff400f811e0034091806d18ca00cc002400d811e003c009800900da00647a985cd0116319402989ef007e00cc416837d0e02003404985d9026e005200cc0130012006403d80308033023c004806d00a2004c1be83df105a006482b4015811e018c00e802704ea005409e804c806f00dc023407d811e01d44f94051811e014200dc1bd003501860308ea0809b02e4056808d016100e60178076802b00e400a401b809a006a03cc04d015101660268058805701340154077809a480a037c04d1e7d0196026911280af0134731404f92260052025c04d029101061138014807f024400a4033845e0052012c22d0029008e026814a803b106c0604005800a02340448d5e800f023c0368009003a311c011800704910076003806d21520302003d21f000d00460088019819a023482a40119fd639847dc875920450036006801100de021c6ed40119bb20184830400da0aa375403f9056800f0054009801d06fa006400385430a8201b40478009013603041d286dd045e08b4006808300220192006c01306fa0034046806520223ef48138267106d00361be800d106e415a00ec015000e) (q (ReplayFast.packedGroup 1 0x18c0008013000a00344d58c0b24d22c92000c0010952001c001800b006e2574008805d005202da005c001000612a40058005008a004c006805500ed) (ReplayFast.packedGroup 0 0x3680170012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35598 : (runProg 6 (evenMask 217) (s35598,get4 s35598 0) p35598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h10 h32 h35 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s35598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4043 u60 60) u76 76),(R Z7641 u116 116),(R u1 Z4 1)⟩,⟨Z908,(R Z5046 u63 63),Z908,Z908⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5790,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u120 Z2908 120),(R Z6890 u10 10),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4356 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5328,Z1108,Z1108⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6148 u10 10),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z3260 u128 128),(R Z7047 u10 10),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4632,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,(R (R Z5462 u60 60) u91 91),Z1320,Z1320⟩,⟨Z2339,Z6546,Z2339,Z2339⟩,⟨Z3501,Z7221,Z3501,Z3501⟩⟩,⟨⟨Z680,(R Z4844 u76 76),Z680,Z680⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5668,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2620,Z6771,Z2620,Z2620⟩,⟨Z3712,(R Z7456 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4115 u60 60),Z7699,(R u65 Z24 65)⟩,⟨(R u84 Z999 84),(R Z5216 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,(R Z5833 u60 60),Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z6911,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,(R Z4415 u60 60),Z289,Z289⟩,⟨(R u7 Z1137 7),Z5369,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,(R (R Z7080 u10 10) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z488 u76 76),Z4696,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1359,(R (R Z5487 u63 63) u91 91),Z1359,Z1359⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3563,(R Z7267 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z703,(R Z4877 u76 76),Z703,Z703⟩,⟨(R u65 Z1692 65),(R Z5696 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z6805,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,⟨Z3757,Z7506,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4246 u60 60),Z7742,(R u1 Z42 1)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨Z1922,Z5984,Z1922,Z1922⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4499,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5393,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6370,Z2180,Z2180⟩,⟨Z3422,(R Z7134 u10 10),Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4773 u76 76),Z551,Z551⟩,⟨Z1464,(R Z5530 u60 60),Z1464,Z1464⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6722,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3608,Z7332,Z3608,Z3608⟩⟩,⟨⟨(R Z780 u48 48),Z4942,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1740,(R Z5723 u60 60),Z1740,Z1740⟩,⟨Z2771,Z6828,Z2771,Z2771⟩,⟨Z3821,(R Z7552 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z156,Z4300,(R (R Z7789 u104 104) u116 116),Z156⟩,⟨Z1074,(R Z5291 u63 63),Z1074,Z1074⟩,⟨(R Z1974 u104 104),Z6054,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3197 126),(R Z7007 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4555,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5427 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6452,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩,⟨⟨Z632,(R (R Z4798 u63 63) u76 76),Z632,Z632⟩,⟨Z1499,(R Z5580 u63 63),Z1499,Z1499⟩,⟨(R u121 Z2551 121),(R Z6747 u10 10),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,(R Z7386 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z859,(R Z5000 u60 60),Z859,Z859⟩,⟨Z1760,Z5757,Z1760,Z1760⟩,⟨(R u120 Z2852 120),Z6860,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3881,(R Z7595 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4060,Z7652,(R u1 Z12 1)⟩,⟨Z935,(R Z5053 u63 63),Z935,Z935⟩,⟨(R u35 Z1822 35),(R Z5805 u60 60),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6895 u10 10),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z262,Z4376,Z262,Z262⟩,⟨Z1118,Z5353,Z1118,Z1118⟩,⟨(R (R Z2054 u48 48) u56 56),Z6184,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3319,(R Z7056 u10 10),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4643 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R Z5469 u91 91),Z1331,Z1331⟩,⟨Z2346,(R Z6562 u116 116),Z2346,Z2346⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩,⟨⟨Z684,(R Z4849 u76 76),Z684,Z684⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5674,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2657,(R Z6777 u116 116),Z2657,Z2657⟩,⟨Z3718,(R Z7466 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4195 u91 91),(R Z7710 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),Z5223,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,(R Z5856 u63 63),Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z6926,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z296,Z4470,Z296,Z296⟩,⟨(R u7 Z1145 7),Z5374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R (R Z7090 u10 10) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z492 u76 76),(R Z4707 u63 63),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1364,(R (R Z5501 u60 60) u91 91),Z1364,Z1364⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6680 u104 104),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3569,(R Z7281 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4892 u60 60) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5701 u63 63),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6810,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,Z7516,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4254 u91 91),(R Z7757 u116 116),(R u65 Z64 65)⟩,⟨Z1047,Z5268,Z1047,Z1047⟩,⟨Z1928,Z6006,Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z6980 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4508 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z5406 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u44 44),(R Z6394 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3428,(R (R Z7143 u10 10) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z569 u10 10) u44 44),(R Z4780 u76 76),(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5541 u63 63),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6728,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7353,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R Z4951 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z5731 u63 63),Z1746,Z1746⟩,⟨(R u126 Z2807 126),Z6839,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3830,(R (R Z7559 u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4310 u63 63),(R Z7806 u116 116),(R (R Z165 u3 3) u20 20)⟩,⟨Z1079,Z5303,Z1079,Z1079⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6080,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u126 Z3205 126),(R Z7022 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4575,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R Z5444 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6470,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3458,Z7193,Z3458,Z3458⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4812 u63 63) u76 76) u91 91),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 Z1544 126),Z5653,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6752,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3671,Z7413,Z3671,Z3671⟩⟩,⟨⟨(R Z887 u20 20),Z5013,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1764,Z5764,Z1764,Z1764⟩,⟨(R u120 Z2856 120),Z6871,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z3984 u76 76),Z7602,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R Z7662 u104 104),(R u1 Z16 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5198,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1830,(R Z5810 u63 63),Z1830,Z1830⟩,⟨(R u57 Z2946 57),(R Z6900 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,Z4391,Z268,Z268⟩,⟨Z1124,Z5358,Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z6212,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,(R Z7069 u10 10),Z3326,Z3326⟩⟩,⟨⟨Z472,Z4678,Z472,Z472⟩,⟨Z1339,(R Z5476 u91 91),Z1339,Z1339⟩,⟨(R u126 Z2382 126),Z6592,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,Z7251,Z3524,Z3524⟩⟩,⟨⟨Z692,(R (R Z4858 u63 63) u76 76),Z692,Z692⟩,⟨(R u32 Z1623 32),(R Z5679 u63 63),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6787,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3738,Z7478,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,Z7722,(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),Z5248,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,(R Z5864 u60 60),Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z6940,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4478,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5381 u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z6316,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3378,(R Z7112 u10 10),Z3378,Z3378⟩⟩,⟨⟨Z500,(R Z4716 u60 60),Z500,Z500⟩,⟨(R u32 Z1395 32),(R (R (R Z5508 u60 60) u63 63) u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2430 112),(R Z6712 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3575,Z7295,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4900 u63 63) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5708,Z1724,Z1724⟩,⟨Z2757,(R Z6816 u116 116),Z2757,Z2757⟩,⟨Z3795,Z7525,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4271,Z7767,(R u65 Z68 65)⟩,⟨Z1053,(R Z5276 u63 63),Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6022 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),Z6992,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4530,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5413 u60 60),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2225 108),Z6412,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3437,(R (R Z7150 u10 10) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z602,(R Z4788 u76 76),Z602,Z602⟩,⟨Z1484,(R Z5558 u63 63),Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z6733 u10 10),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7362,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R Z4962 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5743,Z1752,Z1752⟩,⟨(R u126 Z2815 126),(R Z6846 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3839,Z7577,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4331 u91 91),(R (R Z7835 u104 104) u116 116),(R u84 Z186 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5309 u63 63),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6112 u10 10),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4602,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5449 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6488 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,Z7202,Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z4822 u76 76),Z652,Z652⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨Z2596,Z6758,Z2596,Z2596⟩,⟨Z3679,Z7428,Z3679,Z3679⟩⟩,⟨⟨Z897,(R Z5019 u60 60),Z897,Z897⟩,⟨(R u35 Z1773 35),Z5775,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u120 Z2860 120),(R (R Z6876 u104 104) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z4004 u76 76),(R Z7610 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4099,Z7677,(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z5210 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1859 108),(R Z5826 u60 60),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2950 121),Z6905,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z284,Z4403,Z284,Z284⟩,⟨Z1128,Z5363,Z1128,Z1128⟩,⟨(R u121 Z2112 121),Z6236,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3339,(R Z7073 u10 10),Z3339,Z3339⟩⟩,⟨⟨Z484,(R Z4688 u60 60),Z484,Z484⟩,⟨Z1349,(R Z5482 u91 91),Z1349,Z1349⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6620,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3534,(R Z7260 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z699,(R (R Z4867 u63 63) u76 76),Z699,Z699⟩,⟨Z1659,(R Z5685 u60 60),Z1659,Z1659⟩,⟨(R (R Z2687 u56 56) u60 60),Z6794,(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,⟨Z3752,Z7492,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4232,(R Z7736 u104 104),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5256 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,Z5964,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4492,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5388 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),Z6340,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3385,(R Z7128 u10 10),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u3 3),(R Z4739 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u84 Z1435 84),Z5524,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2439,Z6717,Z2439,Z2439⟩,⟨Z3593,Z7314,Z3593,Z3593⟩⟩,⟨⟨Z758,Z4933,Z758,Z758⟩,⟨Z1734,(R Z5715 u60 60),Z1734,Z1734⟩,⟨Z2766,Z6820,Z2766,Z2766⟩,⟨Z3805,(R Z7537 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4283,Z7775,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,(R Z5284 u63 63),Z1067,Z1067⟩,⟨Z1969,(R Z6032 u10 10),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6999 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4539,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5420 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2271 108),Z6428,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3445,(R Z7162 u10 10),Z3445,Z3445⟩⟩,⟨⟨Z620,(R Z4793 u76 76),Z620,Z620⟩,⟨Z1495,(R Z5575 u60 60),Z1495,Z1495⟩,⟨(R u121 Z2544 121),(R Z6742 u10 10),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,(R Z7372 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),Z4991,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R (R Z5752 u60 60) u63 63),Z1756,Z1756⟩,⟨(R Z2848 u56 56),(R Z6851 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3861,Z7589,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4347 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R Z5319 u91 91),Z1104,Z1104⟩,⟨(R u7 Z1997 7),(R Z6130 u10 10),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,(R Z7041 u10 10),Z3256,Z3256⟩⟩,⟨⟨Z387,(R Z4615 u60 60),Z387,Z387⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5454 u91 91),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z6516 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3491,Z7206,Z3491,Z3491⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4839 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1594,Z5663,Z1594,Z1594⟩,⟨Z2611,Z6765,Z2611,Z2611⟩,⟨Z3696,(R Z7448 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z903 84),(R Z5028 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u35 Z1782 35),(R Z5782 u63 63),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨Z2865,(R Z6886 u10 10),Z2865,Z2865⟩,⟨(R Z4030 u76 76),Z7622,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4044 u60 60) u76 76),Z7646,(R u1 Z5 1)⟩,⟨Z909,Z5047,Z909,Z909⟩,⟨Z1818,Z5791,Z1818,Z1818⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6891 u10 10),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4362 u60 60) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5338 u60 60),Z1109,Z1109⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z6152 u10 10) u104 104),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R Z3261 u128 128),(R (R Z7048 u10 10) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4634,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5463 u63 63) u91 91),Z1322,Z1322⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨Z3503,(R Z7225 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z681,(R Z4845 u76 76),Z681,Z681⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5670 u60 60),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u35 Z2623 35),Z6773,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3713,(R Z7459 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4116 u60 60),(R Z7703 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),(R Z5218 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1888,(R Z5834 u63 63),Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z6912 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z4416 u60 60),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5371 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z6270,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R Z7085 u10 10),Z3355,Z3355⟩⟩,⟨⟨(R Z489 u76 76),(R Z4702 u60 60),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1361,(R (R Z5497 u60 60) u91 91),Z1361,Z1361⟩,⟨Z2412,(R Z6666 u116 116),Z2412,Z2412⟩,⟨Z3564,(R Z7270 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z704,(R Z4879 u76 76),Z704,Z704⟩,⟨(R u65 Z1694 65),(R Z5697 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,Z6806,Z2719,Z2719⟩,⟨Z3763,(R Z7510 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4247 u60 60),(R Z7743 u104 104),(R u1 Z45 1)⟩,⟨Z1041,Z5263,Z1041,Z1041⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z6973,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4500,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5395 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6380,Z2187,Z2187⟩,⟨Z3424,(R (R Z7135 u10 10) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z552,(R Z4774 u76 76),Z552,Z552⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5531 u63 63),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6723,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3610,Z7335,Z3610,Z3610⟩⟩,⟨⟨(R u112 Z799 112),Z4944,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1741,(R Z5724 u63 63),Z1741,Z1741⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6833,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3823,Z7554,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4306 u60 60),Z7795,(R (R Z162 u3 3) u20 20)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨(R Z1976 u104 104),Z6056,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3198 126),Z7010,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4567,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),(R (R Z5429 u60 60) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6456,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩,⟨⟨Z635,(R (R Z4801 u76 76) u91 91),Z635,Z635⟩,⟨(R u126 Z1533 126),(R Z5582 u60 60),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2556,Z6749,Z2556,Z2556⟩,⟨Z3663,Z7387,Z3663,Z3663⟩⟩,⟨⟨Z864,Z5008,Z864,Z864⟩,⟨Z1761,(R Z5759 u60 60),Z1761,Z1761⟩,⟨(R u120 Z2853 120),(R Z6861 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3955,Z7596,Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4063 u91 91),Z7654,(R u1 Z13 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z5056 u60 60) u63 63),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u35 Z1824 35),(R Z5806 u63 63),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z6896 u10 10) u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z263,Z4380,Z263,Z263⟩,⟨Z1119,Z5354,Z1119,Z1119⟩,⟨(R (R Z2055 u48 48) u56 56),Z6188,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3321,(R Z7059 u10 10),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R (R Z5471 u60 60) u91 91),Z1336,Z1336⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨Z3519,Z7242,Z3519,Z3519⟩⟩,⟨⟨Z689,(R Z4850 u76 76),Z689,Z689⟩,⟨(R u32 Z1614 32),Z5675,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6780,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3733,(R Z7474 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4196 u91 91),(R Z7718 u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R Z5233 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,(R Z5858 u60 60),Z1898,Z1898⟩,⟨(R u121 Z2959 121),Z6929,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z297,Z4472,Z297,Z297⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z6292,Z2131,Z2131⟩,⟨Z3373,(R Z7097 u10 10),Z3373,Z3373⟩⟩,⟨⟨Z496,(R Z4708 u63 63),Z496,Z496⟩,⟨Z1365,(R (R Z5502 u63 63) u91 91),Z1365,Z1365⟩,⟨(R Z2427 u63 63),(R (R Z6684 u104 104) u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3570,Z7282,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4893 u63 63) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1706 u99 99),(R Z5703 u60 60),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6812,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,(R Z7520 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4266,Z7758,(R u65 Z65 65)⟩,⟨Z1048,Z5269,Z1048,Z1048⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨(R u121 Z3047 121),Z6983,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4510 u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5407 u63 63),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2216 108),Z6400,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3430,(R Z7146 u10 10),Z3430,Z3430⟩⟩,⟨⟨(R (R Z570 u10 10) u44 44),(R (R Z4782 u60 60) u76 76),(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,⟨Z1474,(R Z5549 u60 60),Z1474,Z1474⟩,⟨(R u57 Z2512 57),Z6730,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7356,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R Z4954 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6840,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3833,Z7568,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4311 u63 63),(R Z7809 u104 104),(R (R Z166 u3 3) u20 20)⟩,⟨Z1082,(R Z5305 u60 60),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z6084 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3206 126),Z7024,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4582 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5445 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6472,Z2295,Z2295⟩,⟨Z3469,Z7194,Z3469,Z3469⟩⟩,⟨⟨(R Z649 u79 79),(R Z4816 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u126 Z1545 126),Z5654,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6753,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3674,Z7417,Z3674,Z3674⟩⟩,⟨⟨(R Z888 u20 20),Z5015,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u35 Z1767 35),(R Z5766 u60 60),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u120 Z2857 120),(R Z6872 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z7603 u116 116),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R Z7673 u104 104),(R u1 Z17 1)⟩,⟨(R Z943 u3 3),Z5204,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1831,(R Z5812 u60 60),Z1831,Z1831⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,Z4392,Z269,Z269⟩,⟨Z1125,Z5359,Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R Z6216 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,(R Z7070 u10 10),Z3327,Z3327⟩⟩,⟨⟨Z473,Z4679,Z473,Z473⟩,⟨Z1340,(R Z5477 u91 91),Z1340,Z1340⟩,⟨(R u126 Z2384 126),(R Z6596 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,(R Z7255 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z693,(R Z4862 u76 76),Z693,Z693⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5681,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6788 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3739,(R Z7480 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4215,(R (R Z7725 u104 104) u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5249,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1903,(R (R Z5868 u60 60) u63 63),Z1903,Z1903⟩,⟨(R u121 Z2963 121),Z6949,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4480,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5382,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),Z6326,(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨Z3380,(R Z7118 u10 10),Z3380,Z3380⟩⟩,⟨⟨Z503,(R (R Z4730 u60 60) u63 63),Z503,Z503⟩,⟨Z1397,Z5521,Z1397,Z1397⟩,⟨(R u112 Z2432 112),(R Z6713 u10 10),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3579,Z7301,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4903 u60 60) u63 63) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5709,Z1726,Z1726⟩,⟨Z2758,Z6817,Z2758,Z2758⟩,⟨Z3799,(R Z7526 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4275,(R Z7768 u116 116),(R u65 Z69 65)⟩,⟨Z1054,Z5277,Z1054,Z1054⟩,⟨Z1957,(R Z6024 u116 116),Z1957,Z1957⟩,⟨(R Z3069 u91 91),Z6993,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4531,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u120 Z1224 120),(R Z5414 u63 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2234,Z6416,Z2234,Z2234⟩,⟨Z3439,(R (R Z7158 u10 10) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z609,(R Z4789 u76 76),Z609,Z609⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨(R u121 Z2538 121),(R Z6735 u10 10),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,Z7364,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4964 u60 60) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,(R Z5745 u60 60),Z1753,Z1753⟩,⟨(R u126 Z2816 126),Z6847,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,Z7578,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4334 u91 91),(R Z7842 u116 116),(R Z189 u76 76)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5312 u60 60) u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6114 u10 10),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7037 u10 10),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4603,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5450 u91 91),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6492,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,Z7203,Z3475,Z3475⟩⟩,⟨⟨Z654,(R (R Z4824 u60 60) u76 76),Z654,Z654⟩,⟨(R u32 Z1554 32),Z5659,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2605,(R Z6759 u104 104),Z2605,Z2605⟩,⟨Z3689,Z7438,Z3689,Z3689⟩⟩,⟨⟨Z899,(R Z5020 u63 63),Z899,Z899⟩,⟨(R u35 Z1776 35),(R Z5777 u60 60),(R u35 Z1776 35),(R u35 Z1776 35)⟩,⟨Z2862,(R Z6881 u116 116),Z2862,Z2862⟩,⟨(R Z4011 u76 76),(R Z7618 u104 104),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,Z7691,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R Z5211 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5828,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2951 121),Z6906,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z286,Z4404,Z286,Z286⟩,⟨Z1129,Z5364,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6244,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,(R Z7074 u10 10),Z3341,Z3341⟩⟩,⟨⟨Z485,(R Z4691 u63 63),Z485,Z485⟩,⟨Z1352,(R Z5483 u91 91),Z1352,Z1352⟩,⟨(R u126 Z2391 126),Z6628,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z7262,Z3545,Z3545⟩⟩,⟨⟨Z700,(R Z4868 u76 76),Z700,Z700⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5686 u63 63),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R (R (R Z2688 u20 20) u56 56) u60 60),Z6795,(R (R (R Z2688 u20 20) u56 56) u60 60),(R (R (R Z2688 u20 20) u56 56) u60 60)⟩,⟨Z3753,Z7495,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4235,Z7738,(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5257 u63 63),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1919,Z5968,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4494,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5389 u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),Z6350,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3386,(R Z7129 u10 10),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4749 u60 60) u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5526,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2441,Z6718,Z2441,Z2441⟩,⟨Z3594,Z7322,Z3594,Z3594⟩⟩,⟨⟨(R u32 Z764 32),(R Z4935 u60 60),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1735,(R Z5716 u63 63),Z1735,Z1735⟩,⟨Z2767,Z6821,Z2767,Z2767⟩,⟨Z3806,Z7538,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4291,(R Z7782 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5287,Z1070,Z1070⟩,⟨(R Z1971 u104 104),Z6036,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7000,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4546 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5422 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6432 u104 104),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3446,(R (R (R Z7165 u10 10) u104 104) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4794 u76 76),Z621,Z621⟩,⟨Z1496,(R Z5576 u63 63),Z1496,Z1496⟩,⟨(R u121 Z2547 121),(R (R Z6743 u10 10) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7375 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),Z4992,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5753,Z1757,Z1757⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6854 u116 116),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3866,Z7591,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4350 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5323 u91 91),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z6132 u10 10),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,(R Z7043 u10 10),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z398 1),(R Z4616 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R Z5455 u91 91),Z1316,Z1316⟩,⟨Z2330,Z6524,Z2330,Z2330⟩,⟨Z3495,Z7209,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4840 u76 76),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5664,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R Z2612 u116 116),Z6766,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3707,Z7452,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z904 84),(R Z5034 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5784 u60 60),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2868,(R Z6887 u10 10),Z2868,Z2868⟩,⟨(R Z4032 u76 76),(R (R Z7625 u104 104) u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R Z7647 u104 104),(R u1 Z6 1)⟩,⟨Z910,(R Z5049 u60 60),Z910,Z910⟩,⟨(R u35 Z1819 35),(R Z5794 u60 60),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6892 u10 10),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4364 u60 60) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5339 u63 63),Z1114,Z1114⟩,⟨(R Z2052 u48 48),Z6172,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3317,(R (R Z7051 u10 10) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4636,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R Z5464 u91 91),Z1326,Z1326⟩,⟨Z2344,(R Z6550 u104 104),Z2344,Z2344⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩,⟨⟨Z682,(R (R Z4847 u60 60) u76 76),Z682,Z682⟩,⟨(R u32 Z1611 32),(R Z5671 u63 63),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u35 Z2632 35),(R Z6774 u104 104),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3715,Z7462,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4119 u63 63),Z7706,(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),(R (R Z5220 u60 60) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,(R (R Z5837 u60 60) u63 63),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4419 u63 63),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5372 u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6272,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,(R Z7087 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R Z490 u76 76),(R Z4703 u60 60),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1362,(R (R Z5498 u63 63) u91 91),Z1362,Z1362⟩,⟨(R Z2423 u48 48),(R Z6668 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3566,(R Z7278 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4881 u60 60) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5698,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6808,Z2735,Z2735⟩,⟨Z3775,Z7512,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4248 u60 60),(R Z7746 u116 116),(R u65 Z62 65)⟩,⟨Z1044,(R Z5266 u60 60),Z1044,Z1044⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z6976,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4506 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5396 u63 63),Z1182,Z1182⟩,⟨Z2189,(R Z6384 u104 104),Z2189,Z2189⟩,⟨Z3425,(R Z7137 u10 10),Z3425,Z3425⟩⟩,⟨⟨Z554,(R Z4775 u76 76),Z554,Z554⟩,⟨(R (R Z1470 u30 30) u61 61),Z5534,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6725,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4948,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1743,Z5727,Z1743,Z1743⟩,⟨(R u126 Z2803 126),(R Z6834 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3824,(R Z7555 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4307 u60 60),(R Z7796 u116 116),(R Z163 u3 3)⟩,⟨Z1076,(R Z5301 u60 60),Z1076,Z1076⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u126 Z3199 126),(R Z7011 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4571,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R (R Z5430 u63 63) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2282 108),Z6460,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3455,Z7185,Z3455,Z3455⟩⟩,⟨⟨Z644,(R (R Z4809 u76 76) u91 91),Z644,Z644⟩,⟨(R u126 Z1535 126),(R Z5583 u63 63),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6750,Z2560,Z2560⟩,⟨Z3665,(R (R Z7390 u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z882,(R Z5010 u60 60),Z882,Z882⟩,⟨Z1762,(R Z5760 u63 63),Z1762,Z1762⟩,⟨(R u120 Z2854 120),Z6862,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3976 u76 76),Z7597,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4064 u91 91),(R Z7658 u116 116),(R u1 Z14 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5196,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u35 Z1825 35),Z5807,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u57 Z2941 57),(R Z6898 u10 10),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z265,Z4383,Z265,Z265⟩,⟨Z1121,Z5355,Z1121,Z1121⟩,⟨(R (R Z2056 u48 48) u56 56),Z6196,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3322,(R Z7062 u10 10),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5472 u63 63) u91 91),Z1337,Z1337⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6580,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3521,Z7248,Z3521,Z3521⟩⟩,⟨⟨Z690,(R Z4853 u76 76),Z690,Z690⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5676,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2661 u116 116),Z6784,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z7476,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4199,Z7720,(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R Z5234 u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,(R Z5859 u63 63),Z1899,Z1899⟩,⟨(R u121 Z2960 121),Z6931,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z298,Z4474,Z298,Z298⟩,⟨(R u7 Z1148 7),Z5378,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6300,Z2136,Z2136⟩,⟨Z3375,(R Z7101 u10 10),Z3375,Z3375⟩⟩,⟨⟨Z497,(R Z4714 u60 60),Z497,Z497⟩,⟨Z1366,(R (R Z5504 u60 60) u91 91),Z1366,Z1366⟩,⟨(R u112 Z2428 112),(R Z6688 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,(R (R Z7285 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4896 u60 60) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5704 u63 63),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6813 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,Z7522,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4267,(R (R Z7761 u104 104) u116 116),(R u65 Z66 65)⟩,⟨Z1049,Z5273,Z1049,Z1049⟩,⟨Z1937,(R Z6012 u104 104),Z1937,Z1937⟩,⟨(R u121 Z3055 121),Z6986,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4514,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5408,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2221 108),Z6404,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3433,(R (R Z7147 u10 10) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z572 u10 10) u44 44),(R (R Z4783 u63 63) u76 76),(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,⟨Z1475,(R Z5550 u63 63),Z1475,Z1475⟩,⟨(R u57 Z2515 57),(R Z6731 u10 10),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R Z7357 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R Z4956 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5741 u60 60),Z1750,Z1750⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6842,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3835,Z7569,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4322 u91 91),(R (R Z7810 u104 104) u116 116),(R u84 Z179 84)⟩,⟨Z1088,(R Z5306 u63 63),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6092,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3207 126),(R Z7025 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4583 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u91 91),(R Z5446 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,(R Z6476 u104 104),Z2310,Z2310⟩,⟨Z3470,Z7196,Z3470,Z3470⟩⟩,⟨⟨Z650,(R Z4818 u76 76),Z650,Z650⟩,⟨(R u126 Z1546 126),Z5655,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6755,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3675,(R Z7418 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u84 Z892 84),Z5016,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u35 Z1768 35),(R Z5767 u63 63),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R u120 Z2858 120),Z6873,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z3991 u76 76) u91 91),Z7606,(R (R Z3991 u76 76) u91 91),(R (R Z3991 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4091,Z7675,(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z944 84),(R Z5206 u60 60),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1834,(R Z5813 u63 63),Z1834,Z1834⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6902,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z270,Z4399,Z270,Z270⟩,⟨Z1126,(R Z5361 u60 60),Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z6224,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3331,(R Z7071 u10 10),Z3331,Z3331⟩⟩,⟨⟨Z476,(R Z4686 u60 60),Z476,Z476⟩,⟨Z1346,(R (R Z5479 u60 60) u91 91),Z1346,Z1346⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6600,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3531,Z7256,Z3531,Z3531⟩⟩,⟨⟨Z695,(R Z4864 u76 76),Z695,Z695⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5682,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2665 u99 99),(R Z6791 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3741,(R (R Z7481 u104 104) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4222,Z7733,(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5250,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1905,(R (R Z5871 u60 60) u63 63),Z1905,Z1905⟩,⟨(R u121 Z2964 121),Z6950,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4490,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5385,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6328,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3382,(R Z7122 u10 10),Z3382,Z3382⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4731 u60 60) u63 63),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u32 Z1400 32),Z5522,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2433 112),Z6714,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3589,(R Z7302 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),Z4925,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨Z2761,Z6818,Z2761,Z2761⟩,⟨Z3800,Z7530,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4279,(R Z7771 u104 104),(R u65 Z70 65)⟩,⟨Z1058,Z5279,Z1058,Z1058⟩,⟨Z1959,Z6028,Z1959,Z1959⟩,⟨(R u108 Z3107 108),Z6995,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z334,Z4534,Z334,Z334⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5417 u60 60) u63 63),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2241 u99 99),Z6420,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3441,(R Z7160 u10 10),Z3441,Z3441⟩⟩,⟨⟨Z615,(R Z4790 u76 76),Z615,Z615⟩,⟨Z1487,(R Z5564 u60 60),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z6738 u10 10),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7367,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4965 u63 63) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5748 u60 60),Z1754,Z1754⟩,⟨(R u126 Z2818 126),Z6848,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3841,Z7582,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z194,(R Z4339 u91 91),(R (R Z7846 u104 104) u116 116),Z194⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5315 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z6120 u10 10),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z3254,(R Z7038 u10 10),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z368 71),Z4604,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5452 u60 60) u91 91),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6510,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z7204,Z3488,Z3488⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R (R Z4825 u63 63) u76 76),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1565,(R Z5661 u60 60),Z1565,Z1565⟩,⟨(R Z2607 u116 116),Z6761,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3690,Z7444,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z901 84),Z5021,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u35 Z1777 35),(R Z5778 u63 63),(R u35 Z1777 35),(R u35 Z1777 35)⟩,⟨Z2863,(R Z6884 u10 10),Z2863,Z2863⟩,⟨(R Z4014 u76 76),Z7620,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R Z7692 u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z5212 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R Z5830 u60 60),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6907,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,Z4408,Z287,Z287⟩,⟨(R u7 Z1132 7),Z5365,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z7076 u10 10),Z3351,Z3351⟩⟩,⟨⟨Z486,Z4694,Z486,Z486⟩,⟨Z1355,(R Z5484 u91 91),Z1355,Z1355⟩,⟨(R u126 Z2393 126),(R Z6654 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,(R Z7263 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z701,(R Z4872 u76 76),Z701,Z701⟩,⟨(R u1 Z1666 1),Z5693,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2690 u20 20) u60 60),Z6800,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z3754,Z7502,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R Z7739 u116 116),(R u1 Z39 1)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1920,Z5972,Z1920,Z1920⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6961,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4496,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5391,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2175 108),Z6352,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3388,(R Z7131 u10 10),Z3388,Z3388⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4769 u76 76) u91 91),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨(R Z2453 u79 79),Z6719,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3595,Z7323,Z3595,Z3595⟩⟩,⟨⟨(R u32 Z770 32),(R Z4936 u63 63),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1736,Z5717,Z1736,Z1736⟩,⟨Z2769,Z6823,Z2769,Z2769⟩,⟨Z3808,(R Z7541 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4298,Z7784,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5288,Z1072,Z1072⟩,⟨(R Z1972 u104 104),Z6040,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7001,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4547 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R Z5423 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6440,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3447,(R (R Z7170 u10 10) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z625,(R Z4795 u76 76),Z625,Z625⟩,⟨Z1497,Z5577,Z1497,Z1497⟩,⟨(R u121 Z2548 121),(R Z6745 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7383 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),Z4993,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5755,Z1758,Z1758⟩,⟨(R (R Z2850 u56 56) u63 63),Z6857,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3868,(R Z7592 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4352 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R Z5325 u60 60) u91 91),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z6136 u10 10),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3258 u128 128),(R Z7044 u10 10),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4630,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R Z5458 u91 91),Z1317,Z1317⟩,⟨Z2332,Z6536,Z2332,Z2332⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4841 u76 76),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5666,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2613,Z6767,Z2613,Z2613⟩,⟨Z3708,Z7453,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z905 84),Z5043,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5785 u63 63),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2869,(R Z6888 u10 10),Z2869,Z2869⟩,⟨(R Z4036 u76 76),Z7634,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4059,Z7651,(R u1 Z7 1)⟩,⟨Z915,(R Z5052 u60 60),Z915,Z915⟩,⟨(R u35 Z1821 35),(R Z5795 u63 63),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6893 u10 10),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4368 u63 63) u91 91),Z247,Z247⟩,⟨Z1116,Z5352,Z1116,Z1116⟩,⟨(R Z2053 u56 56),Z6176,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,(R Z7053 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4642 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5465 u91 91),Z1328,Z1328⟩,⟨Z2345,Z6560,Z2345,Z2345⟩,⟨Z3506,Z7229,Z3506,Z3506⟩⟩,⟨⟨Z683,(R (R Z4848 u63 63) u76 76),Z683,Z683⟩,⟨(R u32 Z1612 32),Z5672,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2652,Z6776,Z2652,Z2652⟩,⟨Z3716,(R Z7463 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4191,(R Z7707 u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),(R (R Z5221 u63 63) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,(R Z5855 u60 60),Z1894,Z1894⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,(R Z4420 u63 63),Z295,Z295⟩,⟨(R u7 Z1143 7),Z5373,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z6276 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z7089 u10 10),Z3359,Z3359⟩⟩,⟨⟨Z491,(R Z4704 u60 60),Z491,Z491⟩,⟨Z1363,(R Z5499 u91 91),Z1363,Z1363⟩,⟨(R (R Z2425 u48 48) u63 63),Z6672,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3568,Z7280,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4882 u63 63) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5700 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6809,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,Z7513,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4251 u63 63),(R Z7754 u104 104),(R u65 Z63 65)⟩,⟨Z1046,(R Z5267 u63 63),Z1046,Z1046⟩,⟨Z1925,Z5996,Z1925,Z1925⟩,⟨(R u121 Z3045 121),(R Z6977 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4507 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5404,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u35 Z2207 35),Z6392,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3427,(R Z7139 u10 10),Z3427,Z3427⟩⟩,⟨⟨Z563,(R Z4779 u76 76),Z563,Z563⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5540 u60 60),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R Z6726 u104 104),Z2507,Z2507⟩,⟨Z3615,Z7347,Z3615,Z3615⟩⟩,⟨⟨Z811,(R Z4950 u60 60),Z811,Z811⟩,⟨Z1744,(R Z5730 u60 60),Z1744,Z1744⟩,⟨(R u126 Z2806 126),Z6838,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3825,Z7556,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4308 u60 60),(R Z7803 u104 104),(R (R Z164 u3 3) u20 20)⟩,⟨Z1077,(R Z5302 u63 63),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z7014 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4574,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R Z5443 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6464,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3456,Z7189,Z3456,Z3456⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4811 u60 60) u76 76) u91 91),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u126 Z1536 126),(R (R Z5586 u60 60) u63 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,Z6751,Z2576,Z2576⟩,⟨Z3670,Z7405,Z3670,Z3670⟩⟩,⟨⟨(R Z885 u20 20),(R Z5011 u63 63),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1763,Z5762,Z1763,Z1763⟩,⟨(R u120 Z2855 120),(R Z6869 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3983 u76 76),Z7599,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4068,Z7661,(R u1 Z15 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z5197,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u35 Z1828 35),(R Z5809 u60 60),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u57 Z2945 57),(R (R Z6899 u10 10) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z267,Z4384,Z267,Z267⟩,⟨Z1123,Z5357,Z1123,Z1123⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨Z3325,(R Z7068 u10 10),Z3325,Z3325⟩⟩,⟨⟨Z436,Z4675,Z436,Z436⟩,⟨Z1338,(R Z5473 u91 91),Z1338,Z1338⟩,⟨(R u126 Z2380 126),(R Z6584 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z7249,Z3522,Z3522⟩⟩,⟨⟨Z691,(R (R Z4857 u60 60) u76 76),Z691,Z691⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5678 u60 60),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6785,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3737,(R Z7477 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4200,(R Z7721 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),Z5247,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1900,(R (R Z5862 u60 60) u63 63),Z1900,Z1900⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4476,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5380 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6304,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3376,(R (R Z7102 u10 10) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z499,(R Z4715 u60 60),Z499,Z499⟩,⟨Z1394,(R (R Z5505 u63 63) u91 91),Z1394,Z1394⟩,⟨(R u112 Z2429 112),Z6708,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3574,Z7294,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4899 u60 60) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R (R Z5707 u60 60) u63 63),Z1723,Z1723⟩,⟨Z2755,Z6815,Z2755,Z2755⟩,⟨Z3793,Z7523,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4268,(R Z7766 u116 116),(R u65 Z67 65)⟩,⟨Z1051,(R Z5275 u60 60),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z6020,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3056 121),(R Z6990 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4524,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),(R Z5410 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),Z6410,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3434,(R Z7149 u10 10),Z3434,Z3434⟩⟩,⟨⟨Z599,(R Z4787 u76 76),Z599,Z599⟩,⟨Z1476,(R Z5557 u60 60),Z1476,Z1476⟩,⟨(R u57 Z2518 57),(R Z6732 u10 10),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7360 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R Z4958 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R Z5742 u63 63),Z1751,Z1751⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6843 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3837,Z7572,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4324 u91 91),(R Z7815 u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5308 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6100,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u126 Z3208 126),Z7026,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4584 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R Z5448 u91 91),Z1288,Z1288⟩,⟨Z2313,Z6484,Z2313,Z2313⟩,⟨Z3471,(R Z7200 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u79 79),(R Z4820 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1547 u96 96),Z5657,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6756,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3677,(R Z7421 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u84 Z894 84),Z5017,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u35 Z1771 35),Z5774,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u120 Z2859 120),(R Z6875 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4002 u76 76),(R Z7607 u104 104),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R Z7676 u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),(R Z5207 u63 63),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1837,(R (R Z5816 u60 60) u63 63),Z1837,Z1837⟩,⟨(R u121 Z2949 121),Z6903,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z271,Z4400,Z271,Z271⟩,⟨Z1127,(R Z5362 u63 63),Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z6232,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R Z7072 u10 10),Z3337,Z3337⟩⟩,⟨⟨Z483,(R Z4687 u60 60),Z483,Z483⟩,⟨Z1347,(R (R Z5480 u63 63) u91 91),Z1347,Z1347⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6612 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3533,Z7259,Z3533,Z3533⟩⟩,⟨⟨Z696,(R (R Z4866 u60 60) u76 76),Z696,Z696⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5683,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2669,Z6793,Z2669,Z2669⟩,⟨Z3750,Z7491,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z35,Z4224,Z7735,Z35⟩,⟨(R (R u84 Z1020 84) u116 116),Z5252,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,Z5956,Z1911,Z1911⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6951,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4491,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z5386,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R Z6332 u104 104),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3384,(R (R Z7123 u10 10) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4732 u60 60) u63 63),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u32 Z1406 32),Z5523,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2435 112),Z6715,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3591,Z7308,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1730,Z5713,Z1730,Z1730⟩,⟨Z2764,Z6819,Z2764,Z2764⟩,⟨Z3801,Z7533,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4282,(R Z7774 u116 116),(R u65 Z71 65)⟩,⟨Z1060,(R Z5283 u60 60),Z1060,Z1060⟩,⟨Z1960,(R Z6030 u10 10),Z1960,Z1960⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6996 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4536,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5419 u91 91),Z1235,Z1235⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6426,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3443,(R (R Z7161 u10 10) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z618,(R Z4791 u76 76),Z618,Z618⟩,⟨Z1490,(R Z5565 u63 63),Z1490,Z1490⟩,⟨(R u121 Z2542 121),(R Z6739 u10 10),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7371,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R Z4977 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R Z5749 u63 63),Z1755,Z1755⟩,⟨Z2825,Z6850,Z2825,Z2825⟩,⟨Z3854,Z7588,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4346 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5317 u91 91),Z1103,Z1103⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z6124 u10 10),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨Z3255,(R Z7040 u10 10),Z3255,Z3255⟩⟩,⟨⟨(R Z386 u104 104),(R Z4614 u60 60),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5453 u63 63) u91 91),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6512,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z7205,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4838 u76 76),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R Z5662 u63 63),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2608 u116 116),Z6763,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3691,Z7447,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z902 84),(R Z5027 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u35 Z1779 35),(R Z5781 u60 60),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2864,(R Z6885 u10 10),Z2864,Z2864⟩,⟨(R Z4027 u76 76),(R Z7621 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u60 60),Z7696,(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R Z5214 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z5831 u63 63),Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6909,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,(R Z4414 u60 60),Z288,Z288⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6256,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R (R Z7077 u10 10) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z487 u76 76),Z4695,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,(R (R Z5486 u60 60) u91 91),Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R Z6656 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,Z7266,Z3547,Z3547⟩⟩,⟨⟨Z702,(R (R Z4874 u60 60) u76 76),Z702,Z702⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5694,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),Z6803,(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩,⟨Z3756,Z7503,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4239,Z7740,(R u1 Z41 1)⟩,⟨Z1032,Z5259,Z1032,Z1032⟩,⟨Z1921,Z5980,Z1921,Z1921⟩,⟨Z3018,Z6962,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4498,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1172 71),Z5392,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2177 108),Z6362,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3390,(R (R Z7132 u10 10) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4772 u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1461,Z5528,Z1461,Z1461⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6720,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩,⟨⟨(R u32 Z775 32),Z4940,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1739,Z5720,Z1739,Z1739⟩,⟨Z2770,Z6826,Z2770,Z2770⟩,⟨Z3809,(R Z7544 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z141,Z4299,(R Z7785 u116 116),Z141⟩,⟨Z1073,(R Z5290 u60 60),Z1073,Z1073⟩,⟨(R Z1973 u104 104),Z6052,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7003,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4548 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R Z5426 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2276 108),Z6448,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3449,Z7175,Z3449,Z3449⟩⟩,⟨⟨Z631,(R (R Z4797 u60 60) u76 76),Z631,Z631⟩,⟨Z1498,(R Z5579 u60 60),Z1498,Z1498⟩,⟨(R u121 Z2550 121),(R (R Z6746 u10 10) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7385,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),Z4996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z5756,Z1759,Z1759⟩,⟨(R Z2851 u63 63),(R Z6858 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3875,Z7594,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4354 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R Z5326 u63 63) u91 91),Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R Z6146 u10 10),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3259 u128 128),(R Z7045 u10 10),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4631,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,(R Z5460 u91 91),Z1319,Z1319⟩,⟨Z2336,Z6538,Z2336,Z2336⟩,⟨Z3500,Z7218,Z3500,Z3500⟩⟩,⟨⟨Z679,(R Z4843 u76 76),Z679,Z679⟩,⟨(R (R Z1603 u79 79) u96 96),Z5667,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u35 Z2619 35),Z6768,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3710,Z7455,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z906 84),(R Z5045 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R Z5788 u60 60) u63 63),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2877,(R Z6889 u10 10),Z2877,Z2877⟩,⟨(R (R Z4042 u60 60) u76 76),Z7637,(R (R Z4042 u60 60) u76 76),(R (R Z4042 u60 60) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35598 ok35598)
