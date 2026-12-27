import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27554 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 128655746220096) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 909828290133966874) (lf 44535120453641) (lf 44535120453641)) (lf 7315742797)) (node (node (lf 352267) (lf 85769960816668) (lf 352267) (lf 352267)) (node (lf 59926403915789) (lf 1053967664244621396) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 909831590682116158) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 10134659219) (lf 8412634126500250615852) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 1103492972131467326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 104576584825608357357961290) (lf 3178765)) (node (node (lf 18143888187405) (lf 1026940568519524404) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 828743704692031500) (lf 106115691389105) (lf 106115691389105)) (lf 15772475619) (lf 3408193))) (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 119854821228616) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 909828290536620064) (lf 120410416455883) (lf 120410416455883)) (lf 69826438291535)) (node (node (lf 112711552868493) (lf 12214255656) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 8634103167064992415834) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16040845519) (lf 1711434936395595868)) (node (node (lf 85771907383428) (lf 981879284820557868) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 7231790284410349322248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869909) (lf 3227927)) (node (node (lf 8117414157133615939724) (lf 17046683700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6644342851) (lf 7453277316283856453644) (lf 6644342851) (lf 6644342851)) (lf 7449927719) (lf 3342667))) (node (node (node (lf 1409392645) (lf 100060390408199) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 13690896460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 7453376408669798318116) (lf 42336231399437) (lf 42336231399437)) (lf 1144045712696787118)) (node (node (lf 1187975) (lf 128649974775848) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1053967665184194660) (lf 16040468655) (lf 16040468655)) (lf 6107603027) (lf 141304358953151)) (node (node (lf 12416458903) (lf 100060390408244) (lf 12416458903) (lf 12416458903)) (node (lf 1581245) (lf 7453223270889304653832) (lf 1581245) (lf 1581245)) (lf 69825498701855) (lf 3277089)) (node (node (lf 12819112095) (lf 9371864823832450269238) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 909828289731313684) (lf 55531042021443) (lf 55531042021443)) (lf 8121016421) (lf 3359067))) (node (node (node (lf 188423) (lf 1138808) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 1053954471044661324) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871693) (lf 7674755353052736733222) (lf 130305886871693) (lf 130305886871693)) (lf 2007251)) (node (node (lf 11879456909) (lf 94566053478444) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 101165002874900) (lf 106114751783085) (lf 106114751783085)) (lf 1728663) (lf 3195139)) (node (node (lf 1269787) (lf 589876) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 7305793433487435923464) (lf 17114341567) (lf 17114341567)) (lf 1585320401457348640) (lf 3211569)) (node (node (lf 106113677910173) (lf 12214599734) (lf 106113677910173) (lf 106113677910173)) (node (lf 56629748359235) (lf 7674593214670058078230) (lf 56629748359235) (lf 56629748359235)) (lf 61030076604459) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 981896874993221704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 7674737332057157451802) (lf 4899512329) (lf 4899512329)) (lf 7315497005)) (node (node (lf 1400971) (lf 918828887084204072) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 15704342612) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 909835988728627270) (lf 6375989319) (lf 6375989319)) (lf 2089207)) (node (node (lf 10403111059) (lf 9371864818334892130348) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 6124949611188743929864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610379350171) (lf 3293453)) (node (node (lf 88521223397525) (lf 1144034160575987764) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744801) (lf 7453151215494289850380) (lf 141300197744801) (lf 141300197744801)) (lf 15772442787) (lf 3547567))) (node (node (node (lf 1204363) (lf 112159246352395) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 15435874376) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 7453376406470775062560) (lf 129207314784459) (lf 129207314784459)) (lf 13503584176538449985582)) (node (node (lf 112711552966797) (lf 112156629106728) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 9371999951612480929882) (lf 3288719399) (lf 3288719399)) (lf 53331750395977) (lf 2105533)) (node (node (lf 1252030385236402182) (lf 11543511084) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12886417590) (lf 5903633718300100444168) (lf 12886417590) (lf 12886417590)) (lf 6510321693) (lf 3162395)) (node (node (lf 2214846491) (lf 981884780365283382) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 7453376395475658784780) (lf 13624713411) (lf 13624713411)) (lf 131407143526567) (lf 3178833))) (node (node (node (lf 4630683653) (lf 1138760) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 8634058123372137234508) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 828759099599880230) (lf 59928551661581) (lf 59928551661581)) (lf 958547)) (node (node (lf 1302667) (lf 1144039658134208552) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 1728707) (lf 140204310388959)) (node (node (lf 1515671) (lf 100062001020980) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 7674593206973476683784) (lf 12953559197) (lf 12953559197)) (lf 12913288357382577569822) (lf 3227943)) (node (node (lf 14966579355) (lf 1035927976699134006) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 7674728321559367811092) (lf 55531042086981) (lf 55531042086981)) (lf 6912811049) (lf 3490139))) (node (node (node (lf 1237127) (lf 819740898920677404) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 119853210615892) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 7453340383171314171946) (lf 121509793800333) (lf 121509793800333)) (lf 1859795)) (node (node (lf 14026940553) (lf 8043600165833586163756) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 101165808181280) (lf 97318457409680) (lf 97318457409680)) (lf 2023623) (lf 3318163)) (node (node (lf 10404368998033136959498) (lf 112156629106740) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 8191246156226359771144) (lf 12819292319) (lf 12819292319)) (lf 6913040483) (lf 3391797)) (node (node (lf 106113677893777) (lf 9371972910223507357750) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 7453340372176197894166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288167125515646877738) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 6443139144) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829174317131) (lf 828753601639006240) (lf 58829174317131) (lf 58829174317131)) (lf 15906676941)) (node (node (lf 9887652997285959254020) (lf 94566053412904) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 17046683732) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 999913478834339920) (lf 14027448519) (lf 14027448519)) (lf 2023607)) (node (node (lf 1220629) (lf 1053936877918912556) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 7674476113383164837896) (lf 105015777091735) (lf 105015777091735)) (lf 120410684874907) (lf 3244303)) (node (node (lf 88521223348365) (lf 1053967664244621364) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 7453160222693544607756) (lf 141300197630113) (lf 141300197630113)) (lf 125909316706469) (lf 3211591))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 983112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 8781559994178788212768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407411994799)) (node (node (lf 7527046286980775231620) (lf 125351037141032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 15301640288) (lf 4228243499) (lf 4228243499)) (lf 1513262256791076936) (lf 1153055660864929980)) (node (node (lf 1302679) (lf 125355869110316) (lf 1302679) (lf 1302679)) (node (lf 12819259547) (lf 7305604282303086018568) (lf 12819259547) (lf 12819259547)) (lf 14832853197) (lf 3293467)) (node (node (lf 2080595991) (lf 100063611781174) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 7453205263087864905748) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 3293521))) (node (node (node (lf 10000375941) (lf 119854821228555) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 1053954470105055308) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 891813892429758502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974899)) (node (node (lf 1433735) (lf 983080) (lf 1433735) (lf 1433735)) (node (lf 26941189365801) (lf 1144042956669255786) (lf 26941189365801) (lf 26941189365801)) (lf 46734814781461) (lf 1153061708850118846)) (node (node (lf 12416360585) (lf 100063611633716) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956087) (lf 7305703361494888349704) (lf 69823350956087) (lf 69823350956087)) (lf 140202699612367) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 1144014369366638646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 8191264177221939052564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8120770601) (lf 3318163))) (node (node (node (lf 1188972292462395396) (lf 85768350007324) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417261) (lf 14630469716) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 7674755355251759988778) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 991349)) (node (node (lf 7674638256168252833928) (lf 100067101294636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 101166210834470) (lf 3691421747) (lf 3691421747)) (lf 16577716423) (lf 3547567)) (node (node (lf 14698127515) (lf 1144026463994478644) (lf 14698127515) (lf 14698127515)) (node (lf 9371810785588483047582) (lf 8781559980984648679432) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7181492323) (lf 3408183)) (node (node (lf 2617548835) (lf 9371999931821271629878) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 8781587010278994346006) (lf 13893165251) (lf 13893165251)) (lf 131407411765419) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 8053751880) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 7453250305681208459296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438324327)) (node (node (lf 86321394720901) (lf 426024) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 14630518874) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 7674755366246876266558) (lf 14966972619) (lf 14966972619)) (lf 1007707)) (node (node (lf 10182836931262867980292) (lf 981879283209945132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 6272559592575707807752) (lf 100617327796375) (lf 100617327796375)) (lf 990912328639266970) (lf 3178773)) (node (node (lf 121506572181645) (lf 15704342580) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933327044768) (lf 7453205258689818394636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 872488965) (lf 1053936877918584839) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 112156629172300) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 828759099465662500) (lf 1679437) (lf 1679437)) (lf 140203773452463)) (node (node (lf 647199) (lf 139646433132584) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 17046683744) (lf 7449600047) (lf 7449600047)) (lf 114912791199888) (lf 14093884496544902529086)) (node (node (lf 10134659209) (lf 1053936878858616876) (lf 10134659209) (lf 10134659209)) (node (lf 104466222563482) (lf 7453205256490795139080) (lf 104466222563482) (lf 104466222563482)) (lf 1826911) (lf 3522845)) (node (node (lf 6375596055) (lf 918834385984782390) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8781397857995132813332) (lf 1613893) (lf 1613893)) (lf 1071983720075411622) (lf 3424597))) (node (node (node (lf 13221666949) (lf 1053967664244621319) (lf 13221666949) (lf 13221666949)) (node (lf 25841543503907) (lf 1026932873280389196) (lf 25841543503907) (lf 25841543503907)) (node (lf 121509793849541) (lf 1071957877524906022) (lf 121509793849541) (lf 121509793849541)) (lf 811059)) (node (node (lf 1695919) (lf 94564442865708) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681343016) (lf 909801899774525448) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 102762974726246480931749908) (lf 17249067201)) (node (node (lf 1319049) (lf 105561169854516) (lf 1319049) (lf 1319049)) (node (lf 11732696719070564040734) (lf 936849886690279432) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1144036915530023070) (lf 3309867)) (node (node (lf 1297071879269629980) (lf 119858981978166) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 112163408068740) (lf 7674566193072293806102) (lf 112163408068740) (lf 112163408068740)) (lf 61030211084363) (lf 3490145))) (node (node (node (lf 1188989886728839174) (lf 112160655638556) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 59926403964941) (lf 128649974775892) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 999900284157935664) (lf 1695823) (lf 1695823)) (lf 2007269)) (node (node (lf 5570207763) (lf 11543314476) (lf 5570207763) (lf 5570207763)) (node (lf 1466531) (lf 134703731900490) (lf 1466531) (lf 1466531)) (lf 1794139) (lf 3227913)) (node (node (lf 1286173) (lf 128649974677556) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 6051198665889813790732) (lf 175926223028256) (lf 175926223028256)) (lf 15504023779) (lf 3277119)) (node (node (lf 11476967587) (lf 918839885153534016) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 828753601236353050) (lf 44535120453701) (lf 44535120453701)) (lf 1071986469458493610) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1053947873974894656) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 936849887898239002) (lf 4899528713) (lf 4899528713)) (lf 7315742765)) (node (node (lf 614411) (lf 128653330300956) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 15301640276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 891820490707484740) (lf 5302214727) (lf 5302214727)) (lf 8523800679)) (node (node (lf 10403094675) (lf 8633995055385167888428) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 1103492972534120516) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 104576584825608357357961242) (lf 3195149)) (node (node (lf 10478164982626875818004) (lf 1035947767908483124) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744825) (lf 7010429357724455305228) (lf 141300197744825) (lf 141300197744825)) (lf 15504007363) (lf 3440961))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 786504) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206509478091) (lf 7305766425083811184672) (lf 129206509478091) (lf 129206509478091)) (lf 69826438291503)) (node (node (lf 95118293049477) (lf 100063611633704) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1035947769116541018) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1712209) (lf 2105589)) (node (node (lf 1237015) (lf 9371927868729675431980) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7305577260705321746440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241869901) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 139646433427508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 909828289194442764) (lf 5033746499) (lf 5033746499)) (lf 6912794663) (lf 3375437))) (node (node (node (lf 2483134469) (lf 100060390408203) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 112158239785036) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688525) (lf 7674737337554715590692) (lf 51132458688525) (lf 51132458688525)) (lf 1144045712428351662)) (node (node (lf 1302673) (lf 786472) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 9371999957110039068772) (lf 11745452199) (lf 11745452199)) (lf 5704933443) (lf 141304358887647)) (node (node (lf 1319063) (lf 918834384642424884) (lf 1319063) (lf 1319063)) (node (lf 1548461) (lf 828753600028393480) (lf 1548461) (lf 1548461)) (lf 12913153249393756454942) (lf 3326241)) (node (node (lf 14966595743) (lf 981884780365381686) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 7453340371076686266388) (lf 46734412161093) (lf 46734412161093)) (lf 6913040425) (lf 3391835))) (node (node (node (lf 319495) (lf 10469310492) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 9371999943915899535436) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 7305703380186586021930) (lf 114912724033677) (lf 114912724033677)) (lf 2023651)) (node (node (lf 14026940557) (lf 819749695013699628) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 909811794976522266) (lf 106114751766673) (lf 106114751766673)) (lf 1827015) (lf 3227907)) (node (node (lf 10404098780955983101962) (lf 8053653556) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 7674728314962298044424) (lf 140200686117039) (lf 140200686117039)) (lf 12986944728738600452128) (lf 3244337)) (node (node (lf 12953329823) (lf 100063611977782) (lf 12953329823) (lf 12953329823)) (node (lf 56630151028807) (lf 7453250300183650320406) (lf 56630151028807) (lf 56630151028807)) (lf 58830516477995) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 112156629106760) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 7674755346455666966554) (lf 5436416009) (lf 5436416009)) (lf 15906726117)) (node (node (lf 1663115) (lf 94564442800168) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 128650914381908) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 936857586492899398) (lf 7449731143) (lf 7449731143)) (lf 17114783927)) (node (node (lf 12013756563) (lf 981879282807242796) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 6493884492663606050824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245066955) (lf 3326221)) (node (node (lf 88521223397517) (lf 125351037239348) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171377) (lf 7674512144379207122956) (lf 106115557171377) (lf 106115557171377)) (lf 1876069) (lf 3457347))) (node (node (node (lf 1335435) (lf 9060483083) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1144040757645852744) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 7674737335355692335136) (lf 129207314800843) (lf 129207314800843)) (lf 13503584176538181550126)) (node (node (lf 6346382602072256233604) (lf 13690830888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 14630715482) (lf 4228259887) (lf 4228259887)) (lf 12396644407632502292552) (lf 1941725)) (node (node (lf 10256632915856606773254) (lf 94566053838892) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341483) (lf 7305586267904576503816) (lf 12819341483) (lf 12819341483)) (lf 6241820749) (lf 3195163)) (node (node (lf 2214846487) (lf 100062001168438) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 7674737324360576057356) (lf 14161584323) (lf 14161584323)) (lf 127008828350631) (lf 3211601))) (node (node (node (lf 9463472261) (lf 8053653511) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 119860458373196) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 7453277330577507614758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1007735)) (node (node (lf 1433739) (lf 15435874344) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 15436021862) (lf 16040452263) (lf 16040452263)) (lf 1728659) (lf 140204310388927)) (node (node (lf 10805747849) (lf 1026920777309929524) (lf 10805747849) (lf 10805747849)) (node (lf 12684992669) (lf 7305676339897124077576) (lf 12684992669) (lf 12684992669)) (lf 14967070927) (lf 3260711)) (node (node (lf 12819095703) (lf 1053942375477051446) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128261) (lf 7453376399873705295892) (lf 46734412128261) (lf 46734412128261)) (lf 8121000009) (lf 3162463))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 1026940568519524436) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 7453367404769078444074) (lf 130305886822541) (lf 130305886822541)) (lf 1859763)) (node (node (lf 11879587985) (lf 819749696624312364) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 1103490771094913056) (lf 105564995960976) (lf 105564995960976)) (lf 1630359) (lf 3350935)) (node (node (lf 10671595675) (lf 1053954470104891444) (lf 10671595675) (lf 10671595675)) (node (lf 17114325175) (lf 8781541966586139164680) (lf 17114325175) (lf 17114325175)) (lf 7181475939) (lf 3424565)) (node (node (lf 12953329809) (lf 9371981917422762115126) (lf 12953329809) (lf 12953329809)) (node (lf 12027736542807803314182) (lf 7453367393773962166294) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 131407546245347) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 126450682986568) (lf 55528894308389) (lf 55528894308389)) (node (lf 50032947060803) (lf 7305658338692754096160) (lf 50032947060803) (lf 50032947060803)) (lf 15906676909)) (node (node (lf 9887797112474035109892) (lf 5637570600) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130304007577765) (lf 139646433427540) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 7453367415764194721854) (lf 14966989007) (lf 14966989007)) (lf 206716307161204)) (node (node (lf 46732801122323) (lf 11543412780) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 5534689829625983565832) (lf 135802505339063) (lf 135802505339063)) (lf 999920078253867210) (lf 3260687)) (node (node (lf 103914654638221) (lf 15301640244) (lf 103914654638221) (lf 103914654638221)) (node (lf 7121298999747529801888) (lf 7305604284502109274124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1099008066820260036) (lf 3227975))) (node (node (node (lf 1597603) (lf 112159246352424) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 17046683720) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478226456714) (lf 828753601907441700) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140203773485263)) (node (node (lf 385035) (lf 126450682986536) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 15704342624) (lf 7449468971) (lf 7449468971)) (lf 14027440332) (lf 2089087)) (node (node (lf 1499287) (lf 9371972904725949218860) (lf 1499287) (lf 1499287)) (node (lf 12819194011) (lf 7453178234893030866952) (lf 12819194011) (lf 12819194011)) (lf 14832853149) (lf 3326235)) (node (node (lf 4228112411) (lf 1144014369366540342) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7453223277486374420500) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 3342673))) (node (node (node (lf 11074117765) (lf 1106016) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 13690994764) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 909828290939273254) (lf 114912724082885) (lf 114912724082885)) (lf 1007699)) (node (node (lf 1695879) (lf 918828887084269612) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 17046683768) (lf 35737416622125) (lf 35737416622125)) (lf 51132995510293) (lf 1153061708849987774)) (node (node (lf 1220745) (lf 1144014369366392884) (lf 1220745) (lf 1220745)) (node (lf 69823350956063) (lf 882806691161735176) (lf 69823350956063) (lf 69823350956063)) (lf 140202699612319) (lf 3195179)) (node (node (lf 1318945) (lf 981884780768084022) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 7453178242589612261398) (lf 125907840311491) (lf 125907840311491)) (lf 1621351947657871400) (lf 3342687))) (node (node (node (lf 1188989884648439812) (lf 1053928081825792028) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 119854821228628) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 8191264189316566958122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958565)) (node (node (lf 1204243) (lf 819749698234925100) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 909818392046288934) (lf 1499315) (lf 1499315)) (lf 14966907031) (lf 3383707)) (node (node (lf 14698143899) (lf 119852807913524) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 5534689831825006821388) (lf 1581121) (lf 1581121)) (lf 6913024067) (lf 3522871)) (node (node (lf 2885984291) (lf 12214796342) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 7305631313796454940698) (lf 15503777987) (lf 15503777987)) (lf 129207851638955) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 139646433132616) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 7305703374689027883040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076833839)) (node (node (lf 95117487743109) (lf 139646432870440) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 119854821277786) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 8191264200311683235902) (lf 16040714443) (lf 16040714443)) (lf 1007725)) (node (node (lf 10182981046450943836164) (lf 8412697176895033917484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 6493920521460625080328) (lf 105015642742935) (lf 105015642742935)) (lf 999919527894007962) (lf 3195157)) (node (node (lf 6936696433977169445004) (lf 128650914381876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 828753600296828940) (lf 1597507) (lf 1597507)) (lf 1099008066820014244) (lf 3162443))) (node (node (node (lf 1409359877) (lf 1053936879865249836) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1026932871938080844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 909828290805055524) (lf 44535388921925) (lf 44535388921925)) (lf 1144045712696983758)) (node (node (lf 647215) (lf 14630469672) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 139646433427552) (lf 11879702699) (lf 11879702699)) (lf 14027440272) (lf 14093884496544902398014)) (node (node (lf 12416376981) (lf 9371999926323713490988) (lf 12416376981) (lf 12416376981)) (node (lf 104466222497946) (lf 7674566185375712411656) (lf 104466222497946) (lf 104466222497946)) (lf 53332690034767) (lf 3178785)) (node (node (lf 6375858207) (lf 8633995060882726027318) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 7453250299084138692628) (lf 42336097181763) (lf 42336097181763)) (lf 1108012517094375590) (lf 3473749))) (node (node (node (lf 13221798021) (lf 1053967664244621323) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1035940072535146572) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871749) (lf 7453340380972290916390) (lf 130305886871749) (lf 130305886871749)) (lf 679987)) (node (node (lf 7600842271574581133446) (lf 1026915279751774252) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369121227842879528) (lf 666609718516678668) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 12544308438262509764628) (lf 17249059008)) (node (node (lf 1515681) (lf 5637734452) (lf 1515681) (lf 1515681)) (node (lf 12953575607) (lf 999900281473581064) (lf 12953575607) (lf 12953575607)) (lf 53332690051105) (lf 3457325)) (node (node (lf 1297089471455674396) (lf 981884782378696758) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125357547602052) (lf 7453223278585886048278) (lf 125357547602052) (lf 125357547602052)) (lf 61030211084331) (lf 3514795))) (node (node (node (lf 79174032212100) (lf 918820093944234012) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 786516) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7305766433879904206896) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 1812127763) (lf 94566053642284) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 111063023444042) (lf 1466515) (lf 1466515)) (lf 51133398212635) (lf 3260681)) (node (node (lf 18143888236565) (lf 688180) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 6124985642184786214924) (lf 175926222913568) (lf 175926222913568)) (lf 15772459235) (lf 3309887)) (node (node (lf 12013838499) (lf 981890277923520576) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 7453232287984164061210) (lf 4899528773) (lf 4899528773)) (lf 1062978719843958954) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 12885884992) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 7453340374375221149722) (lf 5436416069) (lf 5436416069)) (lf 7315693645)) (node (node (lf 1155211) (lf 10469965852) (lf 1155211) (lf 1155211)) (node (lf 11068532857727317475340) (lf 15435874388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 909834889216999492) (lf 6375989323) (lf 6375989323)) (lf 8523800631)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 5460866824533992112136) (lf 1499191) (lf 1499191)) (lf 104576584825608357357895706) (lf 3244301)) (node (node (lf 10478164980977407000588) (lf 1053962166686400564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 7231790286609372577804) (lf 106115691323553) (lf 106115691323553)) (lf 15504007331) (lf 3506497))) (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8053850184) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 7453340377673756033056) (lf 120410282221763) (lf 120410282221763)) (lf 13503584176538450182190)) (node (node (lf 112710479093893) (lf 5637734440) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (lf 53331750412365) (lf 2105581)) (node (node (lf 10256632915856606773254) (lf 1026915279752134700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 7453151213295266594824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321749) (lf 3293463)) (node (node (lf 8117414157133615890572) (lf 8412580088802280210486) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97322144410151951708749891) (lf 7453340366678639755276) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 61029808136231) (lf 3457357))) (node (node (node (lf 4630618117) (lf 100064618512438) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1144026463994544204) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 828755801064947750) (lf 59928551710733) (lf 59928551710733)) (lf 9372022478413690945710)) (node (node (lf 1433745) (lf 1053967664244621352) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 15301804132) (lf 12819226795) (lf 12819226795)) (lf 5704933395) (lf 141304358887615)) (node (node (lf 12416376969) (lf 100061195714612) (lf 12416376969) (lf 12416376969)) (node (lf 1548445) (lf 7305658325498614562824) (lf 1548445) (lf 1548445)) (lf 105785658228184424664121374) (lf 3162407)) (node (node (lf 10671579287) (lf 100062001266742) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 7305793440084505690132) (lf 55530505183301) (lf 55530505183301)) (lf 8121016393) (lf 3440987))) (node (node (node (lf 581639) (lf 85766739230748) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 13691191372) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 7453277332776530870314) (lf 121510062301325) (lf 121510062301325)) (lf 2023635)) (node (node (lf 10805715081) (lf 7527091331768779194412) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 1103492969715548186) (lf 864788446912544912) (lf 864788446912544912)) (lf 2023647) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 112155823800372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 7453376393276635529224) (lf 140200686117023) (lf 140200686117023)) (lf 1585320401323032608) (lf 3309873)) (node (node (lf 10805813393) (lf 1144014369366736950) (lf 10805813393) (lf 10805813393)) (node (lf 56630151012419) (lf 7453277321781414592534) (lf 56630151012419) (lf 56630151012419)) (lf 109412288176133265261609034) (lf 3359083)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 13690830920) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 7305649331493499338784) (lf 1663051) (lf 1663051)) (lf 15906726093)) (node (node (lf 1155085) (lf 1053936877918584872) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 1144042956669141076) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 936859785516154954) (lf 7449862223) (lf 7449862223)) (lf 2023655)) (node (node (lf 14161240211) (lf 94564443127852) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 7305541231908302716936) (lf 101717107957927) (lf 101717107957927)) (lf 122610245066907) (lf 3162383)) (node (node (lf 86322065875085) (lf 786484) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 8191020978444014092300) (lf 106115288670369) (lf 106115288670369)) (lf 6778560549) (lf 3195205))) (node (node (node (lf 1597579) (lf 1105931) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 15704342600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 7674755349754201849888) (lf 129207314768067) (lf 129207314768067)) (lf 140203773485287)) (node (node (lf 7526974222789667537028) (lf 119852807913512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1144034160576233562) (lf 7449485359) (lf 7449485359)) (lf 1513254010252525640) (lf 1941693)) (node (node (lf 1237139) (lf 1144008871808598060) (lf 1237139) (lf 1237139)) (node (lf 12685041819) (lf 7453160220494521352200) (lf 12685041819) (lf 12685041819)) (lf 6241820701) (lf 3244315)) (node (node (lf 4228128799) (lf 1053942375476953142) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 7453160227091591118868) (lf 15235326147) (lf 15235326147)) (lf 135805726941383) (lf 3244369))) (node (node (node (lf 11074084997) (lf 8053653515) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 981896877006602316) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947084) (lf 855785095410728998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 974947)) (node (node (lf 1695883) (lf 15704342568) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 15704457322) (lf 16040583343) (lf 16040583343)) (lf 14698569923) (lf 140203773386943)) (node (node (lf 12416458901) (lf 1053942375476805684) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 7453250292487068925960) (lf 1564735) (lf 1564735)) (lf 17114587355) (lf 3309863)) (node (node (lf 14966579351) (lf 12214501430) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 7674737328758622568468) (lf 55531042021381) (lf 55531042021381)) (lf 8120999977) (lf 3244383))) (node (node (node (lf 1630343) (lf 864776898415689756) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 1035947767908483156) (lf 15771984035) (lf 15771984035)) (node (lf 8707854109071898132676) (lf 7453376411968333201450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1728691)) (node (node (lf 14027071633) (lf 8412535047308448284716) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 101166210785318) (lf 105564995944592) (lf 105564995944592)) (lf 2023575) (lf 3416479)) (node (node (lf 10537361555) (lf 13690830900) (lf 10537361555) (lf 10537361555)) (node (lf 17114325167) (lf 7674755336560062316552) (lf 17114325167) (lf 17114325167)) (lf 6778806339) (lf 3506485)) (node (node (lf 864779649745649808) (lf 128655075131446) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736546106405347334) (lf 7674737329858134196246) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 131407411962059) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 128649974677576) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 7453232291282698944544) (lf 58829979623499) (lf 58829979623499)) (lf 15906480301)) (node (node (lf 9887797121270128132100) (lf 119852807651368) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 1026940568519573594) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 7453376422963449479230) (lf 16040730831) (lf 16040730831)) (lf 1040507)) (node (node (lf 46732801187861) (lf 94566053740588) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 5903624711100845686792) (lf 101717107859607) (lf 101717107859607)) (lf 999920078253867162) (lf 3293455)) (node (node (lf 121506840682637) (lf 1144039658134208564) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545776) (lf 7453178237092054122508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1099008066820260004) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 9060483112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 139646433427528) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 7453232293481722200100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140203773485231)) (node (node (lf 385031) (lf 688168) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 128650914381920) (lf 4228243495) (lf 4228243495)) (lf 114912791199888) (lf 69826438225983)) (node (node (lf 100615985488019) (lf 1035922480349102124) (lf 100615985488019) (lf 100615985488019)) (node (lf 12013887643) (lf 828750301493461000) (lf 12013887643) (lf 12013887643)) (lf 14832738461) (lf 3440925)) (node (node (lf 6375596059) (lf 918834385179476022) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 828753600833699860) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846534) (lf 3375445))) (node (node (node (lf 13221601413) (lf 8053850119) (lf 13221601413) (lf 13221601413)) (node (lf 3288670217) (lf 112158239883340) (lf 3288670217) (lf 3288670217)) (node (lf 121510062301387) (lf 936849888703545382) (lf 121510062301387) (lf 121510062301387)) (lf 1007667)) (node (node (lf 1433759) (lf 94563637559340) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 909801899371872264) (lf 35737416622121) (lf 35737416622121)) (lf 12544308438262509879364) (lf 1153061708313116862)) (node (node (lf 1515669) (lf 981890277923356724) (lf 1515669) (lf 1515669)) (node (lf 11732417495893667069982) (lf 891813890416492552) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 17114587343) (lf 3244331)) (node (node (lf 53330676293663) (lf 8412697182392592056374) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311429) (lf 7305631311597431685142) (lf 125907840311429) (lf 125907840311429)) (lf 1621361843396739112) (lf 3375457))) (node (node (node (lf 9740205152082650513412) (lf 10469572636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 1144034160575987796) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 909828291610361904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958549)) (node (node (lf 1543675923) (lf 9371765739143089799212) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 909818392448942118) (lf 12282388643) (lf 12282388643)) (lf 16577716375) (lf 3178761)) (node (node (lf 14698111123) (lf 6443139124) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 5682263784414951669772) (lf 35738356162593) (lf 35738356162593)) (lf 7181459523) (lf 3162431)) (node (node (lf 2886000675) (lf 1144014369366933558) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 7453205266386399789082) (lf 15503843527) (lf 15503843527)) (lf 1071986469458690250) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 1053962166686400584) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 7453277327278972731424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826438324303)) (node (node (lf 95118293082253) (lf 100061195714600) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 1144034160576036954) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 8781560010671462629438) (lf 14966972615) (lf 14966972615)) (lf 1007709)) (node (node (lf 10537312403) (lf 8634058105779951190060) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322647) (lf 828743704423596040) (lf 135802505322647) (lf 135802505322647)) (lf 1810525) (lf 3162391)) (node (node (lf 8117288054694580748428) (lf 1144042956669141044) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 7453232280287582666764) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3195211))) (node (node (node (lf 2483101701) (lf 1053936877918584843) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1035940071327039564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 7453340379872779288612) (lf 59928820162635) (lf 59928820162635)) (lf 1144045712696983726)) (node (node (lf 9961593105864873558022) (lf 119854821228584) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 14027423888) (lf 14093884496544365527102)) (node (node (lf 1237141) (lf 11543707692) (lf 1237141) (lf 1237141)) (node (lf 103366039781530) (lf 828752500516749320) (lf 103366039781530) (lf 103366039781530)) (lf 69825498701915) (lf 3211553)) (node (node (lf 10805829787) (lf 112162400469046) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 7453277320681902964756) (lf 46734143692867) (lf 46734143692867)) (lf 1108016365720617126) (lf 3490133))) (node (node (node (lf 1105927) (lf 983047) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 9371981929517390020684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 7453367402570055188518) (lf 112713566560397) (lf 112713566560397)) (lf 111830139851395718072385586)) (node (node (lf 9731940489) (lf 1053936877918650412) (lf 9731940489) (lf 9731940489)) (node (lf 1369129474381430828) (lf 1103463281961631756) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1827027) (lf 3162371)) (node (node (lf 1515657) (lf 119852807815220) (lf 1515657) (lf 1515657)) (node (lf 12953575599) (lf 7305766411889671651336) (lf 12953575599) (lf 12953575599)) (lf 53332689952801) (lf 3522861)) (node (node (lf 1297089473536073758) (lf 9371927874227233570870) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 125358017388676) (lf 828753600967917590) (lf 125358017388676) (lf 125358017388676)) (lf 59930565173323) (lf 3391845))) (node (node (node (lf 106507) (lf 10469670940) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 8053850196) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 7453340386469849055280) (lf 5436465223) (lf 5436465223)) (lf 8523817079)) (node (node (lf 5570224147) (lf 918828887621337132) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703204) (lf 114361558327376) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 52232909840411) (lf 3293449)) (node (node (lf 18143888236557) (lf 8053751860) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 6272559594774731063308) (lf 106115691421881) (lf 106115691421881)) (lf 15369789635) (lf 3350935)) (node (node (lf 15235063971) (lf 105561170018368) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 7453250302382673575962) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 112155823800392) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 7453367395972985421850) (lf 44535120437257) (lf 44535120437257)) (lf 7315693613)) (node (node (lf 1269899) (lf 819749693805658152) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1144040757645852756) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 936856486981271620) (lf 7449731147) (lf 7449731147)) (lf 17114783975)) (node (node (lf 14161191059) (lf 918828890037256236) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 5903588682303826657288) (lf 34638307581975) (lf 34638307581975)) (lf 104576584816600607743361050) (lf 3260685)) (node (node (lf 10478164982626875768844) (lf 119854821228596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197744817) (lf 7305577262904345001996) (lf 141300197744817) (lf 141300197744817)) (lf 15772442819) (lf 3522881))) (node (node (node (lf 1597575) (lf 9060024331) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 15301640264) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206375243971) (lf 7305793446681575456800) (lf 129206375243971) (lf 129206375243971)) (lf 13503516619794991923246)) (node (node (lf 112711552835717) (lf 589864) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1053962167626055770) (lf 3288719403) (lf 3288719403)) (lf 53331750412361) (lf 2105565)) (node (node (lf 1252017190627065862) (lf 1053936877919010860) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526455) (lf 7674512142180183867400) (lf 12953526455) (lf 12953526455)) (lf 6510321741) (lf 3326231)) (node (node (lf 1302559) (lf 918834384642572342) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 7453367388276404027404) (lf 13356277955) (lf 13356277955)) (lf 131407143526599) (lf 3490125))) (node (node (node (lf 2483200005) (lf 1105992) (lf 2483200005) (lf 2483200005)) (node (lf 2751782949) (lf 981896875395989580) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 7453250308979743342630) (lf 44535388872717) (lf 44535388872717)) (lf 958563)) (node (node (lf 1695889) (lf 15301640232) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1144039658134372452) (lf 16040452267) (lf 16040452267)) (lf 1794259) (lf 141304358756543)) (node (node (lf 1237129) (lf 981884780365135924) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 7453232278088559411208) (lf 12953559213) (lf 12953559213)) (lf 12913288357932668928030) (lf 3211559)) (node (node (lf 12819095707) (lf 1026920777310175286) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 7453367392674450538516) (lf 55531042054213) (lf 55531042054213)) (lf 8121016361) (lf 3473755))) (node (node (node (lf 1122439) (lf 10469408796) (lf 1122439) (lf 1122439)) (node (lf 15772000427) (lf 1144026463994839116) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 909828291207708714) (lf 130306155323533) (lf 130306155323533)) (lf 2023603)) (node (node (lf 11879456905) (lf 819749695819005996) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 909811795379175450) (lf 105564995961004) (lf 105564995961004)) (lf 1826967) (lf 3260675)) (node (node (lf 10404368998033204142090) (lf 981896874993221684) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292335) (lf 7674737322161552801800) (lf 12819292335) (lf 12819292335)) (lf 1859683) (lf 3375413)) (node (node (lf 12953329821) (lf 8634103147273783115830) (lf 12953329821) (lf 12953329821)) (node (lf 12027628456416746422278) (lf 909828289865531414) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 109412288176133265261609002) (lf 3391851)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1144026463994478664) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 7453223284083444187168) (lf 50033081294923) (lf 50033081294923)) (lf 15906726061)) (node (node (lf 42334217805837) (lf 11543085096) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 983124) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 999910180299456586) (lf 14027448523) (lf 14027448523)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 1026915279752036396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7453115184498247565320) (lf 105015777091751) (lf 105015777091751)) (lf 122610245001371) (lf 3211535)) (node (node (lf 103914386186389) (lf 8053850164) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 8781316788803793485836) (lf 141300197695665) (lf 141300197695665)) (lf 107598678076771388835266596) (lf 3162439))) (node (node (node (lf 1335443) (lf 1053928084040663068) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 128650914381896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 8191264183819008819232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407411994831)) (node (node (lf 7527046280383705464964) (lf 6443139112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1053967664244621408) (lf 3154468903) (lf 3154468903)) (lf 1513262256791076940) (lf 1810621)) (node (node (lf 12282224791) (lf 8634103141776224976940) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 7674521149379438624776) (lf 12819259563) (lf 12819259563)) (lf 6241755165) (lf 3277083)) (node (node (lf 6375612447) (lf 12214403126) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 7453178241490100633620) (lf 13624729795) (lf 13624729795)) (lf 135805726941351) (lf 3260753))) (node (node (node (lf 13221568645) (lf 119854821228551) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 1026932871938179148) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 882806693175001126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974931)) (node (node (lf 1302663) (lf 128650914381864) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 14698569875) (lf 1153061708850118878)) (node (node (lf 1319061) (lf 12214255668) (lf 1319061) (lf 1319061)) (node (lf 35738356211759) (lf 828759097586614280) (lf 35738356211759) (lf 35738356211759)) (lf 14967070879) (lf 3326247)) (node (node (lf 14966841503) (lf 100063611879478) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 7674755343157132083220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778593321) (lf 3277151))) (node (node (node (lf 1122313) (lf 918820090991411228) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1053962166686400596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 7674737340853250474026) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1108019663920054450)) (node (node (lf 14027202705) (lf 8633895976193365557292) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 134702523793446) (lf 1466419) (lf 1466419)) (lf 14967005383) (lf 3449251)) (node (node (lf 120407060603027) (lf 112158239719476) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 8191264170624869285896) (lf 17114325151) (lf 17114325151)) (lf 6778806307) (lf 3522869)) (node (node (lf 1335331) (lf 1053942376416755766) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 7674755344256643710998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411962027) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 688200) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 7305676353091263610912) (lf 58829979639883) (lf 58829979639883)) (lf 1957999)) (node (node (lf 9887797121271134789642) (lf 128649974415400) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 130304007577741) (lf 1053962166686449754) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7674737351848366751806) (lf 13893198023) (lf 13893198023)) (lf 1007723)) (node (node (lf 46732801122309) (lf 1144008871808499756) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 6124985639985762959368) (lf 135802102669479) (lf 135802102669479)) (lf 999920078253801626) (lf 3326223)) (node (node (lf 103914386137229) (lf 126451891093556) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 7305631306099873546252) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1099004218327990436) (lf 3293511))) (node (node (node (lf 1089541) (lf 1138728) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 981896874993287244) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 7453250307880231714852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203773452495)) (node (node (lf 385055) (lf 8053751848) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 983136) (lf 7449468967) (lf 7449468967)) (lf 114912791199888) (lf 14093884496544902529118)) (node (node (lf 10805764245) (lf 128654404042796) (lf 10805764245) (lf 10805764245)) (node (lf 104466222563498) (lf 7305631303900850290696) (lf 104466222563498) (lf 104466222563498)) (lf 121510666272924) (lf 3490077)) (node (node (lf 4228112407) (lf 8043699250522946633782) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 7453232284685629177876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720846502) (lf 3391829))) (node (node (node (lf 11074183301) (lf 8053850123) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8634103159368411021388) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 999900283486847014) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 1695903) (lf 981879282806980652) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 1103492968507588616) (lf 35737416605737) (lf 35737416605737)) (lf 12544308438262509879316) (lf 1148553160883421374)) (node (node (lf 12416458889) (lf 1026926274868150324) (lf 12416458889) (lf 12416458889)) (node (lf 96114251527134608588390430) (lf 909828288926007304) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17114587295) (lf 3260715)) (node (node (lf 53330676293661) (lf 8634058111277509328950) (lf 53330676293661) (lf 53330676293661)) (node (lf 125358017388738) (lf 7453205264187376533526) (lf 125358017388738) (lf 125358017388738)) (lf 1925227) (lf 3408225))) (node (node (node (lf 9740205152082650513412) (lf 918820092333621276) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 125351037239380) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 936849889374634032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958517)) (node (node (lf 1812111379) (lf 864785694508711980) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 107764488560708) (lf 12282388627) (lf 12282388627)) (lf 1108007568218308758) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 125351037141044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 5903624713299868942348) (lf 175926223028272) (lf 175926223028272)) (lf 7181459491) (lf 3244351)) (node (node (lf 11208532131) (lf 12885491776) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 7453223280784909303834) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458690218) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 14630469704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 891813892027105312) (lf 113813212455107) (lf 113813212455107)) (lf 69826438324271)) (node (node (lf 112710479126669) (lf 1026920777309929512) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 8486529214475047567450) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 7674755369545411149892) (lf 16040714439) (lf 16040714439)) (lf 893021)) (node (node (lf 10537312389) (lf 119858310889516) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 7010429355525432049672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321755) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 983092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 7453250294686092181516) (lf 5033730115) (lf 5033730115)) (lf 7449927751) (lf 3244363))) (node (node (node (lf 4630585349) (lf 94567329103916) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1053954470104957004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 7453367401470543560740) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782)) (node (node (lf 1187979) (lf 125351037239336) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (lf 1728595) (lf 141304358953183)) (node (node (lf 10805764233) (lf 1144008871808794668) (lf 10805764233) (lf 10805764233)) (node (lf 104465551409306) (lf 7305649318299359805448) (lf 104465551409306) (lf 104465551409306)) (lf 53332690034719) (lf 3244321)) (node (node (lf 10805829783) (lf 918834387595395126) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128323) (lf 891813891221798932) (lf 46734412128323) (lf 46734412128323)) (lf 9076870067985174806694) (lf 3539285))) (node (node (node (lf 73735) (lf 983051) (lf 73735) (lf 73735)) (node (lf 10994736874783114616842) (lf 128656551526476) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121509793849485) (lf 7674737338654227218470) (lf 121509793849485) (lf 121509793849485)) (lf 2007267)) (node (node (lf 10805715085) (lf 11543150636) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430824) (lf 666609718919331852) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1728711) (lf 3187075)) (node (node (lf 828750302433935496) (lf 6443040820) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575583) (lf 7453340364479616499720) (lf 12953575583) (lf 12953575583)) (lf 1585320401457348688) (lf 3178801)) (node (node (lf 10805829789) (lf 1026920777310273590) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 7453232285785140805654) (lf 1630279) (lf 1630279)) (lf 61030076801099) (lf 3424613))) (node (node (node (lf 221195) (lf 10469769244) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 139646433230932) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 7674737344151785357360) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 5570256915) (lf 918828888426643500) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460461703188) (lf 122058139721822) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 50033349713947) (lf 3326217)) (node (node (lf 15944730714125) (lf 119853210615860) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 6493920523659648335884) (lf 106115691421873) (lf 106115691421873)) (lf 15369789603) (lf 3375425)) (node (node (lf 11476983971) (lf 8634103152771341254720) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 7453277323980437848090) (lf 5436416071) (lf 5436416071)) (lf 7315742821) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p27554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c623f80bc9c5f1c4c05e4dbd80c636f2716c0ef1c57124406d4e2981de389e24980da8e8b1d1404a4de580be02f402f87110ffa1c846f281249c4b10042564e2386ea0762710c0811aa9387e3c786f49c3b10e425b4e1b855e349a70cc0ef1c2d1e463c8879d901a1e7270bc0890576036a219c08b0865385602f80bd0e1a202c37a8075000a088a3c9c0bd0e1a1c4440587fd0dea1e4c039800707cd10de04584369c2701ac15e80da9c23101c2554e0b836601fc7054e0f89420b2c3204e0d860e1d32705c0fb1c130c1c6aa4e07887212b2702c261001e058a701c5df0de5380601c80949bff031c1754dfd9af21d526efc4831bbd37e623d805f074637e26fdc05f1bf310041f44df39be602f26fbc7a9095937d616686409be71c446bc80749be3035c06184ba8e2f1c5c05e4def8eaa1ff46f6c721024d37ae35a83589bd309c4174412780be049a6f3c0c301aa0ba26f2c3050471378e2ae8cd29bc335e43d64ddf84aa100c372c05f0dc9377638680bc9bb709c416d4223844608ba3fcc8130ff219726ecc4631baf0e9c1ec4dd580be091401e80709ba735e43b14d439a861bd26e8c24905521d326e7c05f007e10240394dcd86ea0b7a6e5c55d096134c60d380c301aa1ad41ab837305d51d3602f8d630fa21d34116800f000a34c26b1c05f0dfa1c946b14dc980be04a23bcc7ef0ef134e605e8d3903b9371e06180d505d537161b98dc384e20b926e0c38d1b7f0a441764dbd81f606c4040830702c636ac6ddcd590e5934ee00a80bd1a761b826dcc7d10eb11e663be87989b6f0e0417547458e8a02f26dac053051636ce0fc821a9b631c3c05e4cd3817a12c4669870c9af735ec0ec4d4983ee35226d7c05f012201cc6d6cd790e0936ae07d81249a3b01ac68e425b8102096a6d4c2d706f5369e16b8a009b4b017c0d581d9024a368e6ac873e9b431fbc3ab4d9f81d60baa6cec7b30efa1c2a6cdc7590fa21c226ccc0e105220b926cbc27105b9365604280e1052235c26c9c8030f051ba637487b29b230a441744d8f857a08e26c6c6a11002204c4084d1d857a34726c5c25d1a6734cc3aa47c390261f0a6c4cd590ea9200e40288028e2b1c5405e47b790261eda376c6ed0d41361e06f8d209b0b125406d4d8381ba1baa6c0c0c70c8135fe12e80bd1a761d4a3a8c80b0ea135f63fe87489af71cfc6bcc7fd0df135de0bd81d89a4b018c1248d249aeb01840934d5580c235526afc7531abe0b6a692c03b00e11c0e4068702996f349416d46f38cba1a8465b87f68d771bcc35d4d738ce21bcc68a4d7180a602aa6b7c7471adb20343a94d5380c6359a3a2c70d10161c02375c085009602aa374c0bd0dd61c5a36fc7450e9a1b7c37486f50f2e354a6b5c71101791b9605e870d0e221b7c37286f50f26354e6a980749ad31ff43c94d6783ea08ba6b2c3a307dd358e0388003024935860268cd69abf20343b04d5d8116356e24780da9aaf355c05e4d598ffa1c826abc7210ffa1c426aac0bd0e2204ae372872102551d9637487649aa7001c1f44d5180a6086a690c085032234826a7c80b0e39353610988de9a6f018469b4d4b80c200f4691c071017a348c37a4d49859201ac18782389a8f1fbc3974d2d9a5a1d126a2c1b10249350e36f871d024d350640587449a7f2034395478f90161e3a69ec0bd0e221b943c983e69a7720343874d399a461cea69bc0fb1a6b02f43888d338dca1c8409347238e461fbc3a54d31824a01c4697c71d1a5b202c37a471b901a1c6a695c6e90e9934a641087e790261f9a111c74d017a1ba438a421d843a00741114d2783ea08b2692c0bd0ebe348e405870c9a4301440554d1f80d60b2468ec1f70471346e00f8033043520760278cc6901f1a0c35c86f3903a1bcc3b9c80f0d411bc637887729a330804101866e99ff0d2429a8cfe9a2f027c23b4d158cfa1daa689c8010ed3204c3b44d0d859e0dda2b1c6a10ac634344084d1199c200d2687c6850d75343640987d68ed71a5435d46ef8ed60de437787829a170bfc671c6a119c61daa349c6710d251fee3fd865c8f7320143dc47b58f6a1f0640f87c09a1319743e288050ff5341e19c833b05f209ba682c7351a0720143b54d01840e0b1c1374cff83d2027c0d044bd858609ba259c4b3018e12f2184c68506a20c2267ec01b00620f6267dc1fb03f20cf267cc339067a02240fc82c504dd33de1b0833899eb13cc277810e999f0ebc6674cf38116125c1d7843699e30d0c19e477590161dd2677c6d9068e1ac2676c06d0d1a0fda675c79519d31fbc3914ce7819a034c01a4ce58d421f7c671c805102933860fd81fd0cdd337e25080da99bb11ec25747cb90161f2a66dc4930975336606a81ec99af019c03d4cd5871a0baa669c80b0f5133461608642999f022c24b842e9987022c1d48cc2999b1244665c06d074e0fda664c4910975331e03380e900f533160e184930ab1330e229848f085d328e35083771022204c3c046ed902a1bbc3b588110dda20046514cc18a6a0d2c3584cbf8a6a1ac265ec5230d3210543008cbb8a0232e635087c1196f207c40747dd90261f7265ac2830d421d6c3fa881699671a6429184150a0d32c62d88ca0995f147c2814cad8ffe32ae40f881c995304340bb4ca78ce21a043494ca58ce2328e349865105f932860ff82c30481) (q (ReplayFast.packedGroup 6 0x316c63e8075184a30143868b5f0e1e2f0c09d8c808e1f06a469286f510161ca438e470d828a320203ac1371786301409f8b5f18fa31a403a81b509ce326a03ac03b049203dc0fa807f0552018c27584e7192a01d464d43e18c221ac205ecd7b00e101d624480bd04461c34387880b101a1bd4370807507c2005237cc7550ffa1be46924759964a05fc587425f81022e745db827501ee05fc12f8da102c50676095819d17fe312c632807f03660ad40fa82610eb21f443988c750282307438e813b17791c7603f80f702f6058a0cec19d02561c745fe8c47169a06cc3b08c1906ea359c5dd813b18cd388e2c380349acf05ec6bd8d248ec30504633475b8db61ac23a9c6f90ffa1d8c16f47498fea1d6a38ec19d02561c74711874916662fd46b38baf027630023a4c1f501020aac034874904c21d4c40687611c6204ec61083991b9938c61558e309c470aac5fd8c1503660dd47118bb70276314a6b3c2490556349437c87fd0ec637323a4c2ab010207d41308753101a1c3c3aa87fd0e921be437181b300c603dc395817b1672092401d80bd1ace005403a84790b3a0e6c1f083f7185138c65928bb104923732711c17b1b171bac0ec471d81020aac0ce812b0e3a07d40a081371b161ff43aa82609b171be45ab8d2517811c76095814118a50676095819d028a31d20cec12b0e3a362c711419b833a1abc0cd4e23828a319a702c6150539362e09f8d8a9bdf37bc0be817b171137be5cc817f176136ae04082610eb21f44384872b000602426b8c2ab1ae1362e6c58da3828a30026c5c1f50556362c39580f71b2f051409c8bc09b17051409c8c2102f62f026b8c37505b11cae04081b31cb2058a38ec14518a51bae04087410e7a1fbc40687570e563812095c12b0dd6316c63e8c0518d22fa4154807f03ea1c44612871d174a09d40be825d0eb21f44384809100822f0c699c15119011c7660280fb036201fc38e80dd04e6358461e471d83ea0aa40318d8a8e23055c64046eb8dd62ffc6258c6517ca01fc0d980fb00c60ad40fa83071cb51bae37587110e3a2ff45f18b9f1b5630641ba817d036634846d181d88e3b0aac04081f50e3a2f4c5c881b304ea09843ac87d10e121cc45f3815717ae05f4048800302c51c760fa8081055606dc183871d172a09d412e8d710ea91c863aa87fd0e42348238ec307036e07d4040806305563972388c2ab188e2fec5ef8b9d010206cc07d827504be1d643e8873102c605f40bf8c1502962eda375c7111a662ff45f181b301ba0aac690871d10161cec3af8dab18320dd40ec81791b2e1baa6d5c15718cd34ce6998bd3060e06dc0fa82ab1aa22fd41ba8dab1ae31ff46b88c009b57020406e873f0eaa076412e817904e21baa6b8c0630e4238fc6b7c151175d35460ab8c009a6707d404082ab04c21d543a987fd101a1c8439e81b31a422f9c0ab8bd706ea07640bd8151175934860d98063060e36aa388c71117f5326607d872f80c234ca388cbdf01f601840d98c4701ba0aac38881791aa11c465ef80fb00c206cc04081630e5a1cac3fe880d0e421cf46d58e4502ae388c60a412b82561cbc62d8c7d180a31a45af8be901f606c40fa807f04920aa40318d711786326469087111849348606f8d2104e2362a64ccd71178601440d881f500fe0924154806302f206446128ded00f235bc071840b193137b607d81b10dea202c38e81269adf01e46b7825d0ea62034387873d017a076c23c84a7097632626b7c071007e324c03c808504e202bc21c84631932349c2008d6f193535c607d8d438362018c6a18d248e2339341548063010a09c41398c3d00a602ac05880e3087232646938c9b1bda1ff438880bd08fa35be2718c949a4f38c423f855d0e1a202c3d484ae8e5f04ac6938c4b188e2d1c5fd8bdf010206cc07d872f02c635bc60a817b176e37bc02880810556098412f81ef03e609c410d8c349adf05e402f82ab01be35466998081010a098412f81f304e235c461a472f81020aac39787ef0eae098412f81ef03e609c46a88c349a4f0ad46938e45060e2f4c5f28b2d17c601fc12481f504c21d543a987fd101a1be43b08d6f1b9a2f5a6b7c14d1a4a2eb2693c2b51a4e2ccc5ff8bd3049206dc3a6412b9c9e04ac7228d6f1896311c5a38bfb173a0aac040803904ea097c3ac87d10e1202440be817f182a05345db4d6f860e39445e9412b9c9e35bc727807f0366349c6258c47168e2f7c5ce82ab00be03ec13a812b04bd349e0d9807f00c60ad46938c6517ca07d472ec0fb1cb70984095c12b0ea9349e15a8063036601fc72d81f504c21d543fe87210e92349c1248dab1659396e15a81b317c62d34124874c9c9f316c63e8c0518d22d7c5d282a900fe393a6b7cbfb16662ffc5ca8bfd00c60ad4124807d1add39666d082609caf0d0c19d4e558ab2394e26385189adf349c13a8d6f04bd36866d0872e9ca301fc15a830717ca2cb45f18b911c9f09240fa82751c9b357c1304e4b81da12da724cd630ef71f443bd4e47856a018c0d983551a4e1d243fe8776873331d41248b5687270e6435483929c8b314c721c30717cd1e863be87a09c83202c3944e3f81ea049271ec2a11c7703841754e39864e0baa71bc087039238a271ac1bf01b538ce0fb82208e2702f438987ef0f9e150a27fc2c70c8913ee27f84fb0de5) (ReplayFast.packedGroup 6 0x2c9416b8d769d3f3a4c0ae8e9f166639ec0aa8bae9d3f3a647498e6f1d3e014402986f89d3f05540fa819504e202ac0bc81f503520a9c74f8dd11d4305245d64e9f83ea06a41538e9d81f6368274dc70f179d3a660c9815b17e939ee0fa82a71cf53a5e03b800707cd3a560fa82a71cf13a4e12f8bfa9d231f6c6fb4e8f859a190a746ccfb04353a2e0bc81209cdf097c1cc81551cdd39a623c847f08fa12045b78b6516e2073c0368e689cdf06a40fa82a702ba39ba744cd751b760592743c7d10c5139be5928e6b82f6374607b8da08733097c0fa82a7032609241cc8e6b049207d46e882a71cde2e8c5e0827502fe01046cd4e6f854e3a1c12e8db90e12055c7374e8784ea055c587439984920e6459c8e8581ba3a121ccc15b01be0e64742c04b19ad3a0e012821a9cfb01c401c8ba29cef07d473b421d8d62184410e41939cfa064c0aa8c209b43058c6d08260832739f40c9825f03ea0a9c73d8bb09cfb064c73e825e9d0335e403b4e7d829e056c0fa82a71cf939fe6928071007e2f1a73ece7b17812ece15382731cb51be60fa82a70df209cc5d98e7b9a4a39e637a8e778ea2098237cc1f5054e396c12e86f9176539d61ce83e89cc3183c14e419384be07d415381931cc239ae5cc8b3904ea09746dc87091cd6359e5cc8def1ace2ec2730c1f5054e3984587827504ba1d546dc8d590e1239bc09b8b2d1ce706c4738c0fb1ae939be58787591ace2c92730c14b02ae04fc5d1827503ea0a9c7304e6d893e036a730c25d0eaa35647304d67808202420c9c1931ace2ce4735c1511841359e0a5814d16ad064e12f81f503262ce406e819504e635846074d5f843607f42fd41938326056c5ab4bdf8d9a0b341b84af983ea06561538d5e832701d412f8bdf02ae09c46c181e7027e012c06f80af032606540e08be71ace0c1457c8e6b0c1a2332735c6b11bca17e44664e69859a036a5efc25f03ea0a9c12e87551ab2055c5e080f7027e2f7c5f34e6197822f9c07b8bdf836235d212fc0751bf6305412f8bdf168d38b61c1832897bf314c7308e6918a603dc0a48bdf1cbe314c0d4873b03b20dcc1948e2d0e3e34fc38e4e6998a605ec730425f84be314a726c091000a097212fce4d02a20a9c0d4825e9ccf1f0429d85009c9b03747264e659af201c2731c1a902f600ec05e4e6182aa2eda72fcd4f024d39761d383da9cb707cc01e825d1bfa01c272cc4a703b53946307829e9c9f010c0f98d9b8122366c12e4e4d835205145ef80fb1c9a358461a4e4d854e09cc0f9872f04b938fe3828e319ab235d2716c305062232a45ef4d5f9abe097270dc6a10f0e0de21d6c3ad075619ba705c1b50fb538060388d2f195137ee0ad8c529bcb0b3436283709bbf00ec07b81b100e2377637a8d4f1ae937460a5814d073135ce0bf8d729b9b20443ec855e9b971bd472081629b5f1d2c67481249b571a441924d8f9ab204926bdccb10e8f1d1c6b682609ae703dc3954d6799621d2c6748ca89acb05346294d4b80d637926a2c1b51a6d343e1588daa8e8b01f43a2422380c6088a35dc6950d7532be0418dde8dbf019436f481f8356352a395c2b10e55206e23f8dca90330aac6e64817856a382a40ac4851ac9204e34a8d72901b01f46d7480b835638fa03dc06d00f520160368e2c824f06ac09347fd835637423fdc47d1bf51fde03e8e008feb015c10d47f38d2a343a038c05f00e101de02f807680e7017c039407980be01e22f4c6970bd1179e34b85e68bcb1a5c2f245058d321412280c6990a01163e339858e82c701fc0b1422d80c608b204ac07d01290976040825c82cb01fc0b2416980fe05a21f5c06507d50fa603283e8812301f4048441b8106106a1f3c06507cd0fbe03283ee87db01941f6416780fe059a118c063046108be031822e82530184094412580c2049220cc0830831024e03e8092812f01f404b43018cee0c0217fc67705fd0c0e33b830289b719d426d44d98cea136226bc67509ad0bf633b82fc84c30204130441d8106107235bc6950d6d141e34c85068a071a6428147f18d3232ba26ac67509a91ae634a86b88d7b1a5435e47ef900a1fea3efc8050fbd1fb640987f68dc71ff437147db9016377236ec80b0db91e6e40587ec8f13202c3cd47878f121e1a3b7c7890edd1d763c4875c8e731e2439c47d98fb61f623e4c7db0f911ef63ed87bc8f4f1f6c3d347378fb61cda1d2c7f507491fae3fa87ea8f4b1fd43d247e18fea1f8232ec81f0cb91f9640f87e48efb1df43f947d38efa1f4a3d9c77d0f651f463e887f08fc71f443f147cf8fde1f3a3a0c7ef0e811b8640686e08f1b20343c646a190361a82408c8190d411fde40886a08f17205c35046e7902a1a8232ec7f70cb90e963c583a4802b1b9c00a46e38dc60052370c6e100291b7636e8014817b017c05e4d0183660ac41aa4cb180c6386a654c0fb00c2351238ec1a90e3932860358d8e98fb022468044bd811212f2217c08b085d02c604280b0815f021405745958cf216523b0c06b196108e603582388863022c2184435811610d2120c06b048108f6035823c847701ac11d423f80d608fa137c08904dd0fde03683f6815b021405640ab810a02aa2c9c6790b25166e33c859a8b2f19e42cb45998cf21662394c087195105de0438176833b03a46b0412b80d6328203ac12b033a))) (q (q (ReplayFast.packedGroup 6 0x2fa238cc179070a01d438c82958e422c3c14a880c8e430abc0fa8af30e422e92579c179052a360a56bc1b303523092390cdef027209843908b90901b05e46c180ab167201440bd8b248e3301d406a81ed05c20e345d18d8316ad0e1603a8af317f62bd46238c07168e31c45ce80390e320afc6478385182a06a456b82eb01de31842058073101a1bd437b86fb04f23904381874102c6059c04981db01fe148c2ae8cba95af0e04629438580ea1c641c282bf1b3d1c666038b4718e22e7401c8c4717f601d462d82b119be31b438086f50122024c03982710872102c630871901de305456b837305ca036425a4719980e2d1c6238c5b056231c45ce8cdf168230d401c8bfb18da1bd40398701012602441388719176e102c63084390366017c03f807501d6317406c847905ca38bc3bc8c7498bb03ac25b471998da1c6407b8d73023607bc1e1821b00b6317266fcbfb18e22e74647c17d02fe30546b28bb698eb0dcc1c68d01026e3912638c07501c231c415f8db718a531c663a8c4717f6316c6388bfb188e37ec60a8c5b056231d46038b4715ae0dcc0d486eb03b631b437a807501c201fc0398c8f1b7e30d2647c05f03e609846b68db108f2129c25d8c6099130afc642c38505d531d603a80e118a6307403a80e102f22fec6fd8c1502f62edc02880ab052b0a5419d4c7398da1bd40388c71800600143954c6d856239043a88c65001e0982635c385057e3662632c1b302c5312e179833c983b0e0415f82ea980f05746294bff86be036a0fec2930bf607f42bd822097d70afc0e78e2897cb073c1cc4ba18c86190457cc5810bf52b5e0d48d8a83270e741f3407580ea064c63a473d8e061cf20c9c0750326319a397c3ad07b51c3e01c817d0179119e250846687330b3466f425f8af617ea0cac5810b75064e03a8c0104be07d4154819304ea09746dc87090eae1d04040806300ea0e640d4817d03b61c54581809708f210e42528b57191a03a425a419380ea300403a8ba30732097c03a8e8516ae06a4387872f04922f9c0c980e3191a3a5403c840109d632220c9c24900a207d4154806315ae32340ca80af08c6321401f8192832b07d4138819495af0144040819504e202bc21c8d2709ce323a397c2490e5e038c74f8c8c8e5f0924091870f00a206a43978beb04e202bc2318ded1aee3212397c249035202041548063191a2be413880af087237b46938079191e10042718c888e1f1c3c5e044678d9a3a3a03ac07515ae312c5ff8c651742056c60e8467055e07d40be872e968309dc7274b038072366a0cbc039032d2b5e03a825f05522b5c5a08bfd172a07d413a825d0eaa35e45818b3304922ece01c807096070aa45fe8b9503ea35bc0c0804116052d065d98b41173e00e40be8249035201c437a8e410e3a2eec09d8be301f6058a5a0c2a903ea2f9401c8b4097cb1c3c0aa8b8897a3111c0494bb3976605745a64bbd82762e225d9c1f5035201fc1548063176600dc5de8be517a209d40be804104ba1d5c6b68db90e8236c438481db012e12940a88cc7179d2f965878b2d008204ec5924bd1828a2e425dec1f50552057407d81a9161e05f46d04bb3968205745874b4182fa2c0e13a8d9a95af097c03a8ad717fa2e545fa81f504ea055c599824903292b5e12f807507322e7c60c8157169a092456b814117c52b5e01c8bd084bf2fec12f8c4680eb01d46258bff18ca07d4157815b183a06a456b8be5027639ac5de4ad7835203ec0aa8bbd02f636823fac2fd0ed21e041bb46f99cf201c2233c15517790a6e24884b4832f0abc0c9ce6900e101d60ae8075188e2ff45a68063055209240c98bbb02762f8c0d880fb032e31c409d8be30492377402880791b9e100c6358dd918d90a666ee8dd4832f04ec5f18bfd036201fc0cb847d08fe31b42718c72832f1f6c37a840b00f1064e5fe81930e1e30620c9cbfd01ee05046a18be280eb057403a82a71d2607d40c980e30df2090c1248b4115ae2ccc029839916062ecc0cb829904b9065e0298bb301c609c405580af032e119c6af86b10706369a14ccb3302762cb40298ad70eaa356465483051c5a0a6405587f5032e33ea14cc29b05321ac25d9c0e3033211940564b03854e2ccc592817b0e5f06a46e846f98326038c749815d1d321be45998e7b175e014409d8bd303562fac13880af08c6301c01f8e9500e11be60c98e991d2601d473786f9027601440d480e317662fac13880ab015e065c0cc846308ce2c0c3978bda96071ff41828d45160638b43584beb81c607d403182a7010209743aa8d6d1af235646d8807108f2000c01f84b708c6049c5f54d77807e01c25e5c1f51d391cbe6af88cc8df31be402980e303ea0a9c57c8271015e118c73c8e7e83273a4c0fa815d1aee037c0c9824916662ce40d48bcb164a04ec59680fb0e5d302e1c186b08e5f04ec59682a70e5e09825e5c1a9054e39aa0c9ce9302ba064c5998e9f1815064e6bb80df03263a4c73781551795351601f8bd19bda01c25e5ce7b1d362f2c0918ea097970a9c0408bad01f62f2c23f8d4497972f445e58e5f9cbe1bd25e5c0790802138c5e54e978fb61c5c37a87991d2d3a7e153840b00f239a673b86f48327064c5fa4d779d2607d403182a70102057404280751d3e09245998b6d073206a473487db0e2a1cec6dc815504ba) (ReplayFast.packedGroup 6 0x36645ed8141181d04e61268138871b2c0c13882e6832311fc3ed4139832204e21c5c2af1cee1bd473e4191855e39a40c8429580d2072c06d419181c20afc6ea8e3b0702364461d413798d630ea05ec0bd180a04dc0d681b717ea2f4c0a08c00826f03fc05e8075070a04dc1268139855e07d409c4137980a038409b81ad17ea06441228bf71b8230020c8c1ad17ea0a5437a8dd500e22fdc01d8d9503222eba14ac2af1ced04de0708ae5180a0a541228bf7026e300214acc01055e38345e981f51cf201c401d813b175d05461c586b0817b03fc1c28075017a038407580ef02a22e940cbc24d032d09e601c8407088e08760398dad0125054656b82af03ea020403182610eaa1d5c6b68d791ab2351c3a08db11a420514632800301ee01cc0a8821d0276308472c8c8c843b2f5c72c8bee82a32ec472c8bce828b37bc0a28b9102fa2f5a05ec0ff070a093405e4145827605445d1413f829a2f9a09bcd950522014c0578535026e2edc10e4137871e0bb205ec0ff070a0abc0fa8075017a06cc09b8ba500721be209bc1b315ae0abc0fa81371b0e2f0c01d86f8817b0e1407f82af03ea02f409cc261055e020403187551ada35e46be8db100e201e46a98479007e00e41f1859d174e332c5d440bd80ea0e1407f80bd0272320409c82af026e04fc612814502762f0a0fec60d0bf5066615781f51cf237520a2c2af03ea39aa09fc08500d20abc0fa808100c606fc6c38bc301ee00ec03886f51a821f6c36e8d5308f20f9406d8c9505823274279848d193504e615781f50102018c639826102f21d546b68d951af235f46d88dd500e201e46a98479007e0f8c2ce8c3f1996310205ec2af03ea02f45f48c7304c205e43aa8d791baa01c45ed8039027102f615787210e9a0c1c07d8299187a02f46df8197174902f61b982af03ea02f45f48c731c8e09840bc8e430eaa0e346bc8bd71baa1c3c5ed81399b2a2e4205ec373055e1d341838c81071a0e3c1c58c251cc62f0c3878ba5017a04de13882911cb630f205ecb0100a202ac0578179033202f4358803f08d6324a07fc38500ea03fc09b8b3301ce0afc1758381180104de15781f5026e039c07080eb161e2ce40be81a902722cb45ab813b1ba22c9209cc1a9074904de09b8c1d16ad04de15f8137011a322409f81cb028a09e409c819b03fa06a461041fd855e2d0403381f50102018c61d804d18420a5439d81d906e60b9413881fd04ba20bc6b680db08f236c214ac751052909e60a28150827f322403181f5055e052c09f857302a305f4610413f811a0afc040838102a20b946f7827104ba1d5c6b68db90e8236c43848d670122025c0ed8041008a12945e3881d179d04de15781f5027e09e409b8b99035204e46f78dd1171104de0e58067057e0abc0fa808100c602140a280db08f230840d481370e2a38bc0bc8db90e8207646e2825c84f30abc0fa814b04f22e445d180fb02a237bc6d042798296307413c857397ce0e961578bca852b37a412e4279983a052c15781f5101a09c412e87551ab239c45f3414b835206c45eb413f827e052a0b3c371068a312a0a5c14b02f2059c0ab8be682cf0abc0fa81b11d39052e0e082bf02ae2f9c15781f500c606c45d1813780ce02040428d8301b609c423c8d7e81ff0e1415781f50102018c03a80ff01ce038407580ef16662d7c59c8b0f15ae2db40be86eb1b42098463681db000635b43808db1094a024a07fc38501fe3014599829502962e546a88bf5035a2b9c57182af03ea02040318307026e2ebc0208181101603d438f872519d20054381871b1ada34ac7178e4d0126046c11882790a560efc261857307ca0e943c5414b852a35445fa814b1ac22fda0a5c30702ce05e40a582af03ea018c405804701ea1c7c392871b1ada34ac08c825d041e32c20b3c2af03ea360c138825d0eaa35640b382959b462f4a0b3c063060e202c0a5cbaf026f054460040ff870a0abc0fa808100c60a5409b8ad702961c3456a8ad916be2ce43958d0f18da1bac130800301fe09e438081db0eae35b404985271a8e36c43b98e6702cd1c36388870d0e311d6628f86e68e330abc56b81f51d3a2fa2388c1f51ae636f45a3414b811a0abc0fa817d1bde2ce461282610eaa3564690813917ad04de0fa813702962d7c6b98dbd15e9052e38881f51ae636f40a54137811a0abc0fa817f0e322d7c3ac82610eaa3564690813716591c6638882af03ea09843aa8d591a42052e09f814b17590a561c282af03ea02040318075052a1c6456b8af316be2c3c59c8dbd010a1bac1308b2d03b61d5c6b680691a8e36c40b384790a762dbc0e684f301b62d94160848b16e12bce1c281f515e60e1403a8b9d0e1a2e746998b9d17d20abc0fa8c8115ae012c64c825d04e2360c0578535033e2ede1c582ec973b07d43958dbd01ee2d1e6cb8bad02a22f9a38cc295070a07d438c8b5f0e5636f407b8af5965a04dc5924719852a0e140fa871915e72e943958dbd01ee2e4409c8b888e330a541c2815715e6064464081f50e5603dc5e0429580ea0e1414a871902f20e1415781f50102018c5798b5f161e06cc04282610eaa35b46ac8db11a4211e459680691c692bce1c282af03ea2bcc5d282610eaa3564690813f17212bce15781f51b0609c412e87551ab204fc0ab8c811a422f9a390c1b30362)) (q (ReplayFast.packedGroup 6 0x6b43904e5b9a5e04a272cc2a904451b7e36f822e9c9f0bcc726c3430671391e2558e810f59391667383f69c87127c1fb4e35818e031436686449c631174716c3a9085d389e07b817f02c9388e34586d09bfb0ab46b54cbf868a32fa6fdc4fd02d137ae0dd82b91bd537be26483b50cdd37b615782309bbf06dc0924ddd8a6210842b94dd9836203ec0bd8e889ba3126c2f683b508611f1e3f587c69b971f943b34c05868230126e2c3410d613706304844a9b7f1a443374d878c9e19446c34dbd97f613da2c7c1c118c1134632b84d10b1d36b60d0819f00a202ba6d3c5950b26016c5fa44518f161e9422845018a3e14f42804da386961854054829e816301540584af98116022457c4da19686313c1fe8c509b371b9c68182fc8333066403b4d998222135a6cbcc650ac1364e29a84729b23364417f4ba782222e9a6c8c76f10121a4a69dc2f105fd104e08881a2881f103c2098d3a974f149433888110dce1ef45d34d8b882a17926c4c4c109ad361e26b8d7f85fe35ee3b787be9aef1fac2f3482f890620ba6b9c5790cdd2dbe5b785e69adf201c6534d67897611ca6b2c53d0a05357e04580871ca5355e5d786e69aa32fac26a4d45858607fc11d4d439b9e34d669781249a670af46954d2d80aa02ba140c6770ed21fb41408302901f1a543018619101d1a8e3518205840a081c337471581020a9c38a4d2b83ee08ea3c8c48307460fbc3c8841c8dbb018c0f886dc9a4f121c1d185a507dd34862d283ec9a1f020c24287da99f70ad40dd8d6a99bf1a0c35c4c9d81d6070406d4c9b81d632660e180da992b0aec1744c938ad6163a647cc6101b6021c19e4c89887e10ec5c24c858ce232066c68ca68df31be41f34c7581da037c5c54c7388fa1004638c80d07d931b601c843f012531ae2d8824098d337842564c67898232f2632c7d91021318604482c501b531766798ccf18b718342fb4c4b99862e22623c0f501f62dd2620c0611a6930fe6fe825a987b09d461dc1f504b530de0d88e310e5a058a61ac05b006930c62c1868f0cdd30be06380c50d9a1902616c2e3068e1854050829e984b0a9c0f9827304b93086245859f07d1307600e8cd697f7125c5fd4c198356355c0944c158bce303e1a68257066d301e32686b685db0cc40b342e785da031417347839a061e0a602c35b05e60cda600c535015206924c9c99f113217344c94bfd858a0dc25fdc3af07ed0f7633b878a87af0f5c00f83dc97ef015422e8bf587520f625f7c2f10ede0bf25f5c7bd10212eb64008bac966717fc5994be982662f9e34884f686170bc41a8830a97c71e2c3f585e8875719a42ca859300b60eac1ec4bdb8d2204cc1904bd784ce33c25e9c57b0be92f2e1a68338978f14c42148512978714cc5de4bc18e6e20425dec1710a292eee2bf8034976f14f42824bb18f7a201c3494baf8f72135a5d6c67d0d252ea64008692974f200c26b864f0d252e962bf857d00692e8e251855e973f135c26a81110772069423b81d3094615925cec1711733131c28a4b9586861ac2580c52116012e466c9837896e304540c24b6f8fd61e2a5b2c2670bed2d7e0aa819e96af1a843258692969b15343694b4784ce0cda5a0c7a50f8d2ce60fc826e9667020c0408b02965b36343494b0f8f8a200c3494b038ad617a2580c4c10a0d2bd634486d695e7018c3cb8d691a5635ac005822e95cf021406f80da95cb006c10d4ae38a62146256cc05501592b5e02b822095ab03b40f6482f8746100c40ac3e9101b387c03b480b838603b4713475780c2205467581248e7b353c380472b83020242390c2ab06ea0d5238cc03f04aa102403b47118b0217d2387c2ab06ea1c543bd83548e1b110402287448e1300fc1fe83e90df3387c03946eb809602b22b9c54b098e144a286c61508e91296286872888d7167c31343e58d121b421f1c0910e7a076a1d2c04f19ad0e660db830702490e3602284470129097e305825e87170abc0fa83071af50e162c48e228533169c2d6866e833334b4117419788c612ca0a6c2bf070204fa0a0c3ad07b104de24883f681ff1fbc3e28500817b36241304075870a01d405e80ff026e0504633414b898214020a0c24d17fa05045dd813b17c606c407d814d173e00e403886f51c82052c0b1414d977604ec5f180fb03620e0415f8d99053230da0a0c03b00e21bd47208bfd1bbe2f8c0a0871d183104de05e8c67017a0e1407f824d026d052e0be814d183104e607b8162826f31a415a8bfd036638345f18139026d05160f88dd51a5a08b209cc2b5036638345f1813901ee00ec6e580708273050460c817b026f04ec5dd40ff817a2d340ae8c66817b0e1403a80ff017a04dc09c8197172904fe07782ea827304dc15f8139048a2fdc60083811b3104e609b8c0101c20afc1c08d9917ee0afc1578dc31cb504de15f8139035204dc61080eb190904de09c81a9036204dc122814b057e0abc0fa8381027e2e640a2838c827f0e0409c81a9036204dc122814b057e03ac1728271028207d41578b91027e2c0c0bf8bac82970e9461d8c6b184104de09b83e3071504de1f18139033204dc0708085036a06a405c81a7057e0abc0a58c2f00d20a541cc8beb093a30c46168c290b4a100436f8d5287c704e40d881a9055e39dc37a8dd500e200e401d83a5177a2e421d2c381057e) (ReplayFast.packedGroup 6 0x119602e840308c911a629a81a488cb019c00b80691cd22cbc25388528237060408d445b831602b21fdc521098213521ddccad0d250e3e0f88e9e802f01741c78b6b0776005c1ff83fa88b331942b243fb9cd2056c07a806b00ce2db45a48b3b09060e8c0d58d750e4e1e642d183ee802f0fec013801707b20fec74e8b6b08b2116c0a883fb08ba11a41dd8b6b02b6019c232807d16222c1c253882a88cb0fec23483bb16d6056c03384651d122cea232c3fb08ba10e423483bb071e03d402e806b00ce1c945888b09161611f423248298a1e05da392c1ab071e03d4392446988a611a2392c1811c7e2c4a232c1ab08c91b860d58c408dbb1dec39043fb877639a41fd446981a6030425a4465855231021dec43907b10eee201805c8733114c25a42e583560a5e07a8d74852306e46ba405d961a01b402e80d30182102c5c9411b84f6024202ec15b161a0e3c036806b1636307c609811b1836017473882970522303412280c100da034c41984b5106a12a461542979ce20a5c0368aeb02a21194234839880bb01b40348bd501ea01ac609803b00ba009c00b8b9700fa0b941de87050122024c1388439164e30346ea81f10dee1b841dd83d9184d0ef6036806b182600ec1de4399984e101c61542e580da01a45ea80f500d6304c01d80d101822da44148c23036e0ad418383991c1a1c94122877b181a0d541b982e504e20a1c36e8c1690530344060806d07020ccc60b8dc30dbb01ac0368c1303ea0abc12d8755077b35e4126807082370e3c036806916362f5407a806b18262c3469282a90dea1d446a783991846046c1de8b9716d20ccc61e8c16877b0e3c5868b1b00da046c0bc806b1826349437e87650552092406080171bb602aa08dc06d00d22f5407a806b1826349437a86f70e361c0c01d805d0236102c6158b37184e0f0c1de809316422e5c60b8db5181a1b74041882908ae30a259bc06d004e005c1ec843908c6024c5cb4b2b868a067a58dce6916362c341c7806d00d601a459f8c5f17da31fc07a8b3696372cfc5958e69161a0e3c036806b00d2322c62f8bed01ea39e41b9838116363692595ce69161a0e3c060806d00d601a400b8179030205ec59f8c5f17da2eac60481ab015609c45958d950512310c6378dd503e20abc61f4b2b80d201b45f6806b18be31fc5958d250492383437a8c970ea20ccc61d8c6e967f102c5864b379cbe3492595c06d05520ad41578c7b0666318a593c0171d052c36033806d00d22cac1c78b5502b62cdc0d580f51aea356439f8e6916ce129c0ed817903022c9c58644a78aba129a593c06700da01a459581ab01ea35d439287650182005c0558271167e2c9c5a54b3f80ce01b40348b2b035603d46ba871f1ada01ac5a282af18752c9e0608017015609c4035806d00ce2d145938289167e2d4412182a905b52d4e0c08092964f030400b828b01552c8604081f50dc12c4e0208092871f034c06084bb16260e3c036806716422d545a983f916b10fee036806707f62d842028b6696432c4c1c7815516410fee1ff83fa9643019c5908b26962b0c140944b139cd22c542038b1300da322c0aa8bcc964b0c1c3fe4b238d1a13da58bc27b01292c56589838f00da320c0aa8bc4962710041c780d3018201b458984bb190d2c4e1c783fd080205547348bc88b7b150c3e98726871f009c00b83d916d605542de8b2308062c4a0a8ce79071e0542589c0671d3516f62de8b2309122dac03384011626157458a4b1380ce2c9458b8069162606e421c805d0dd12c560ad8b148dd31ba42574b2580fa020c582845d16492c8e0368e691d5a2f34036806708162c8a757c7d30a853ab60aa8b6a9d5701b403486690cc613da754c34502ed3a9e3b7830296d739a40338b6b1d4e100c5ac4ea787fe2dae0368c8b00ce01b45b54d139a260bfa752c24905523a8e3ed8c410dea000c0384ea183ea088a6a9c2af1aa5051612281449d3f090c72c4e9d804e005c33c83da9ce3034406082e89b1305c4179833897e714846c44b1f8d2239c22dec5bd10a52c6e1838c96962f019c0358b1701a2030415a82a9163e36dc58d45bd80ce129c2de8bf31d3739a45934b638f2a35a46748d6b001235d21fdc3fb16c52fce2de80d3018212ec5f94e998af216525f9c067094e05545ac45bd97e605542de4dd9856a38322dec403094e034c060806d1bb116e62de86630b71376625d8bcc990f322c1fe8c8697e7129c20180d3018201b45c9c4bb1915129e036806707fe129c5b5c40b16a92da65b48bf302fe2e5a5b4c18102f62e4a5aecd4f0249129e20584a6966310a42fa482d860e0ad460c44a787fe019c0368b69105a129c0aa815b16462cdc033806d00d22cac0d580f500d62d1406980cf18820adc15782b516d62d2c5ae86cd0ab213e41998dd916613a5630a80a908ed34de0d88d369d2720043b482fc902b004c00288149d1301b403383ff166d0f3e01f8073079e1e3437b4b2180da2c84200840717892c86036806716460fe45904e818a3e1aea73fc6f50f1e0f9a73ec6130d611fd617887f48e130e743844e7b9ba60b6a6d7cdaf046130061a58c009cf3034406082ea9cef0d841a083969ce30bcc1924c398492091461c4e6f80da01ac735c5790b7539a606980c10975399e37d879508020f9c00380729cc717c42f985b48e43)))) (q (q (q (ReplayFast.packedGroup 6 0x24da5f7cbef0c9619546c84eff8f9218144084efd9276181c5614efb8cee1cd439c8d030d42195417f4c3b8a5230ea445c2150426222a77cc9211d76276a77bcef70a46147c52a4ef79536149c5264ef5842a29b2777c6851ddd224610988909de712f419b4ef18ce226044ca89571316252c29e867d1ddf0d4435d4eed867a0ce4162826e97df19c45f74eeb8ce232044f44ee985e23642773c67116593b96254855e9dc70cec5f1c25717c53b861a6833a98d719ac19b48878b9a221a5f7ce890dce19446354a5d8cfa19fc52e4b9185e60d9c19b455b86a2329c5c887ff0ab632ac3f948238a7a1f144118bb7179734540b08bca94db19dc5f74a3d94da148c51e4eb78c323adc6948cde9907320c13749c39386147c4e24edf9216147c4864edd85e60cfa76dceb71a523b423fac2d70fe93b6630387ec9a2f14d468b4ed78a4214ac4b34c838afe320a759c08b081a200440487c30f0e2c041bb81611d651bb676b86751552267449d8ad10d32181c10a86ec9daf14842928a969dab016c1ed4ed38c062042768c6190d061ada767c4c11aa12ea617887f91751134626886f2948f14842958525148d2a76290852515391bbe0eb86ee9d9b058419d4b93805e09ba458c52d1d611ab610788b08ccb1aac3568b9309361992765c361169135fe6bf84da9d93196c1804ec78bfe180c46d4bbb8b3616541ea8bba9a1b0d346864ec58d2a3b0e33e8e8896c3173445c458f868a14c4210817116c21454334866d19f20ce42cc82c508ba09bc0d08ebf004a163a760c5110cdd35ce3488d729aa319d46a84e9393c63aec4954e5f9cbe329a3eec21505e23a4c34944d38d2620043ee8769179a134c1814eb5868a05c475a4ebf813e07940d04ebd83a60dea4cbc9a30c32265a75dc2151d730bc417e47df8792180433a88110dce309c3d387df089e09dc5854b618a660d145b04ea79d4e1a82480c5ff12013ade2b886190bc9234e301860111a53ad628a86618cc21ac2759c34d1a0d2fbe5f786a094af0d04179835b0671240e52b86070c0a240a52bc92f0c12295a480c6030c022402758c11518553ab603484f690ef14ac292852d10ed3a7e02980ac9b0f075c70d4c2b9b0e30aa377c3510ddd296630085ff14b1372e6e585e89d3b082c17e4bab8cce2eaa74dc76d0ede1ef4350865309b13a561b5868b0da530a661484d89d1319dc5964cd38c02334a44bc9910b9a225a741c3af092e10c25a4cb490da539e61798369066d39c66788e69866e071c0bb4e5f85e23a4a71fc0a7053d38962bc868d0cdd383624784ba9bfb10dc24784769bf71a243374b9186a22e426f6c2f10601376e65389ec9b87132401a4b038bfe2c0a563c677184e2b1a6ddc68506a21ae26dac1df01b536960b581a08c930dac3244b9f8a6a200440387b70fb22e7a5b4c68d0b7d192634586d68c8f2da432386490bd21f1c2834b698ee62f8c3e08b689b2b081c0fc85949ae319f45878cac9adb0714084817698571a4c40087690f6e30aa692c20b07721662690c0ed09751bbe3778d3a8dab0d8436a4cf78d2a33da689c11519f7075c0c34beb97d6136267bccb919591fbe0b0834d0fde0bbc7264a858c322a12669c57117c532b62608500991704546454c9d806a0bec64bc4cb0cdd1ed628087b509a9324e265810e9917075c69d878306f51f563e087d4990f340c3e246d58db21b52641c1f90b3131fe02d847698fb344c6534b919722329a63dc3d504321662637c885022a2a3a635cd0305fd3196338867512f9318e0de80da98bf0f5423b4c1980c230625f1c69717c5310e15d82ea987f045426d8d7b060530f63398c269877075c0c146d58daa1b4c3438814986f075c5024c278d2e17fc6134c2b89ae30a632d82fe984f15ac5f14c238d2a307e33e8b2c92a7329c4a94c1b8d2a1a5c4ce4c1780fa37f2609c06319f51d5e0dc875688d7122c2354b1789023892585c5ff16151c9630787248087010c58b4c0d836a37ea604c48b1a412f7e15f8c9c97b303ec61b472b80821caa5dbc51f176d2f56158825a96cf14cc5b3439f88f60e7a415c1c9105520a60e4882896a701045a94bd38a6a3a525e6c5ff19252f261658c6a978b0d443f94bbd839e2f7a5cec53317392b560e18ad480f7039c03d4bab868233da5ccc60b17a512960e484a4972f17bc63e4b6d96a22db40574b93886610c41d98bbc96db007400f826f01b210c2332c6ab0d4a1b3c36a8665066614525b5c5a50dbd2da632b850696cf05c428b46ad8d5a1aac5b0c17116ab1454336833c96a30314063826f006610c25a5c2c701b52d263338336968b08541424b3f83ee08e218fc2f3063d2cee1b086d0966f0af411f47938f26000400686f8965f07dc11e4b29801a0f9a593c57b0c161652590c2731ae1205624d82c70be218fa36fc8150dbd2c6e25081cf0d9a1562589c1f51bd92c462a68b98961b015c0904b0b8792324a584ca370c12242a583c68f0af216d2575c0e705d5214e19e828719f11bae06e86ea843f07e410f48358b0a00d21cfc39f08761062419c37106820cf225ec1ff097920ae24c850f0ab118f634685b48c7718ec06c863c8e4b099c14e44a79b7605a2232c2ab19a5034e6b483e680bb0bc4379401780d2019c00b8b6b00ba1194069815b1651034e06980c109761004034815b17b1) (ReplayFast.packedGroup 6 0x22cc1dc858f0cee0bcc1c48345142210f4522890914ea286c53f8917151a204425484151b8110f633b8a1318462c2429e867d0d261ffc403880319561f6441186b70abe176421e8a3e942722f47624a1185e60e2433c83ab140e17146b98a3c940f281c2938a1091670e244598a470b1e19dc48286a10ede166c1058a1305f9294620a8d708b1f1a5c2c74a1d96ae1dbc17e865514271944596491f948e19f476288c314962c3c47fc4c11ac9230e46186010c0623fa461ca510c12249a459c5930af2229645288b2917b28e43008a78914b17142e388a48f7f29241e18a1c877715345ce43898a6a0e241dd8b111e9a0d147a18611118519761e985988777184429a83891ace2aa40b88f4d07760f4c32e8689068a19a4335857f0af2391479886c7066d19761a2838902e20eec4e483b90cba1efc7888f1f1e8222f47678986917b3d0433a86e71a063544767865b117a3b8449047bf82e20d141c486111e9a0eec4e4865d07721a2433c85950416086c67084bf1e5e3d1c26a87bf0f7a1dbc4038ca48feb0fec26a852513a519767a68aa907121b6434483450c2219e42ca820b04363d240fb8ce1069a1b1425f85b70cba1fd44be465d94de19c448f8f2f150a0bf43b3865d151215c4459ca130ba222ca537c6990d2e29ba542c2f1139927260998324923f1a0433f89c8877705c47a686110b26166c2bf821a87133d141dd8cff068a3d0c29a86111552247c2638ddd0a3212ec21289eb1d1a3cfc2cc838917ee06824f5c5350c22029462f491f8c220eec1a28f431e9a230e746859487770eec45ccf2f133d0eee3088f4502e23d3475580870b260f4c6ca8c050b2a0d147a48d1f06ba22e41a683b907763c4478f8a8f1e82203c2608f4a877718447a281711e9a3aac043859307a636546028595068a3d2468f835d11720d341dc88c3077522e634685bb0b6e33cc45c48c38cee27ac20985250d2620043db83fb09aa247c3298b2c8827230c2e88a228777104c1dd868d0b7616dc45cc3f517410eee4f588b907762a1245cc8b90b8e2a1a542ca89150a1ae27a6c5350c22007c05283d51bf93d2e7a08d509e9336cc10d82f9066d203e33b8aad154e24844078aa29e8f1494793c5211531104e41584129d5705b40b58171010e15fc2be8ce71d563c9a5b4c3f516d13d1636d8aa89e8719ac2bf8eec9e8314942908a9a9e7f0d1419c833b00420be479848b785ae0dda3fac9cf13fa22dc3fa89149e7b2a6c2608a7c9d5b2a6c53e852109b139160b6808714be39147568f269e77032467b4d67810a022c05f80cd1acd008604380211e553ce629284da9b2b36547984f379e4a0cda79ac025041209a406d4f319e623c9a799c08700563bb268bc0ed1a2d27ae33e86810cfe27aa3eac41509521f524c2c6990d2e26123eac51f0abe1f542824eab8ab23aaa798c0d104dd3cbe44c85d112c125ae304896a9e5b149c28f89669e570ce419d80891e493ca60438089067537063d38dc09e4f0d14792803502da3bb2792c2f905f600d2791c087010a068a790c57f04113c5e19d83390112199c78b4d0b8cee342a5d5cbab19bd3c6633b82ff1e421dbc681864b10121b9c77b8ca71e313c8633b82ff1b22340c77b86e71e3f1a6434b8aa69e3b1a6434b89d696af20245ab4f1b8caa19447444f198a4e147c4db4dfd9bfa11d278bc6d906c2341c19d8f15858e1b42192c2f306d61a2c77983249e270cdc5cb866e99bf1b641b086d2982b0ea42184a63882a17a252fc67905f215fc337490994be1804301890894bf24ec3048a62920b297c300860312092a962b88619182a337a48fcaa50c06247a788cacd0c0624f2787cf0f0c02180c4834f0f927218245304ecd84ae3b32525ca5f0c02292a786c1e9072d3c2e0b083389dc3083c17e4eb3892a12ea6edc16104ae191a67bc0d5039e341a209cb9d12262a442098a7b0c060d1433b840d0bd229c2554c6790c2232fa2f4c51f0d2e1dcc3e0878b0fd614f45db850102c2195c32785e90d76280612b8ee0926f3a742cc474982c2141a209c4131401199633b8eb28b1f1a5434c8aa88827163c3328ab315122e7449b42858cee1b9c3c58d030e920c04142808d082524de20683450a4a24da55fc11103a6067a49bcf010cee2afc49b8aa5042a1a6437387731a061f0475c8b0113da0584564c2f306d60ce23dac2f306d60cda332c40d0b1e3c045598b9d19ed163e500866507521ed4559858f15912e7e1078eb88b1f0d141d4861108ba163c21b8f07093619245448aa5159a376c2608b9e9e0b1a0474447b58cca0ea41dc840d159218442c78ab31e0e2a245678aa509821ed2767c6991d9d3ace3f68eb18f020dea564cb9d086919963328a0194022aca0c3c1d71df6061a500ca890a4a220c7588acc8ccb0d147828a010a6605c428a86690cda33e42cc86110cc928065598a0114be2b22500c3450c223c2c5448acd154a280421b83b50b25280636a8a01126e036424d864913da376c4008eb30ed209f475c4f0b95662b267838677159a2a9434c8b2d0dce194433f8d0305fa2b241058f098af2165a782cb9d1e0a2b3267bc6771e0e2a245528cf7159d3c167828ab29e0f149428f8a6e9e0b10345448aa51ae22b3a765c27b0605297e52f8609126d1b561a086d50db23b2a781c67d0d0227c2780cabf0c0e)) (q (ReplayFast.packedGroup 6 0x1fb441086b68caf074c5d3819e8b2f0d8478b45778a56294a2a4c67702c605c429983bf0a922c441c48163173a281454785250a723c3c2bb85968c970dc4683461f8d2a1a5c568459795a63bbc4f94577868a05c41798eed098e1a4452f45678fda208435e4549877e2ada27dc49908610efe0b181710a662c441df44c38d26364440481110f0e3af40cf43bf82c60d140b88f430a660e2426184fb120a149433b8f1b18562d5c088876f1456068c02a83be89f7130c4618a530a563b1455c44c58a722d9a261c7d514f611647628a9088b3149c52044519846262221ecc81129d10461788d0a85fb24e41798339069a1dac32882fd041e233a1e5c64f16590efe27d82fc84d319dc7828c2313c9066e523882282c70e240b188d304d20f2c796819b12de258c4be8987077e266a0cdc163071209a41e588d3130a3194208819b087a251a226c68919bd10f67968c8083373cb4469898518ca10f40cd8c811281066e26083c303360fec20a87bd1ade253221ec8d31902250a208c163071209a41e58f2d11a626146328d8d194e25121e5c96912be25244c7897508a225fa0b1c2690712058a1dfc4c1082a066e1e184a909aa112c3d287ba82c705e421e819b089a291c359867707963c3c78f87ed10221a843eb87a70f7a1dbc0b18a2113b62a9c4278851124229341e184a91aa2136c22c855f0896130c2628117035e10442a485670f99058e78786770d421dbc40887c90f7a05e453284c10cee135c7678113022e0f0c1df89b1109a212c47d8a2f197a32cc29f81630e5a159e371820d1d7113ee10585968797291c33b84fb0796292c3df8801194e19dc78e89a910220f0c3de87f50c9e3a221e5c4fb0d32159c26086990cee1efc76788110d423c1440083cb07860efc3de87c90ede210c42089ad11c6135c6598cbd022614fc0b1872d194a083437144fb89f6292c52489b70aeb1a5c78244fb8d3213ec2b3c5fd101e1a042b344fb8d323c144de44518786113e3408574889b2adc45288c31179066e22787d508a2286448a8a43095229cc411867714de20445218a8b082a1e9c226808d139e0bc4350876f08b2074c75c8f1904ee04443238161033511463ea882314de3c144e6444f8faa208c537867714fa32044e2443d868a192c523844f0b1e19dc1a285771e1e204435087730f4e1ef43ec876f0fca10f451089db154e213c4288921149a2ab41e184a905e2354426d84510abe112c32b84c3098a045c242854105fa083413b86e30bce187c6b5443d8cee1dcc65588110f92284c27d843d146a257451744fb8cee298453389bf0bd21a1429e82f109f6177c35b45778b1e15dc2fe8909149619f42b3880f901e182430088ee8acf130433b82f10d2620043b487b70ff20bf41fd85671a49203e4dd860311c915de2c786771e0a15dc61189dc8aef19dc40887d91e0a3b3c2bb83c3136629444d645779382269c29e84050abd113e1a2864b02f2230c227457597620fea227ca470b1e19dc40887a70f7a1f2446e89e314aa289455d885710aa3cf454d8ab5101e0bc41e18685197a1bcc20a844f1d5a06d42bb85750082044c47ec1631a8e005246ec58f117b291c33b88110f7a3c144dc89ab13a60f0c1fd464b8b1e19dc411864b0faa22f453a8c1f14e522f63ea8677117a2a2c5218a63152522f62c78677117a3c144e58a6313a122f633b8c2314891f563ea86090c0224423eaca3f0c0623f2325c8230b1e19dc53e89c5117a3202134c38904d2234c4c28c6505e60d1448f8ac90f6a058432585390faa284446e8ed711a626144adccb914351f564b2895b12e625e43ea8974923f09a41c4897b1422319448f495d882a32b248fced711a6261417988110f7a1f2448f88dd91ba261a48fc8d3068a13044b88ecf09ae05841dc81111e8633e47768599003a1aac51548dd9dae259c4ae83c30b8a354448f898291a7234c4b588dc92e323fc5808971082a2672508ced712d2257c4bf88c3087b0f0c7674269871210f45088f1f1dee3c3c33b834504d22b243da816110221f243ec880f0c9614e450d8a4d1dca288250dc4c10fe1192e74a86490d4a0b1c325480f94aa3cf454d8cb3156909a65088f1f1dee3c3c33b82f3068a20443de8ab7101e12f450d8eed003a00cc13483d919061aac55584c11b3228ae0cf81a301be02ba50dc2f3066604ce0998daa901f3c3c33b8f1f10221f24179833d066e05841a68a13149a288440783c3100612fc6a84a1391fe2c04533841515a1284678f8ef71e1e19dc1a28a7314fa2a2c52184150bd22a4c5648ddb0f6922ce2608cb28c97320c13785d9803a00cc1ec443d87120d1421e836b0f6a24142ec8a470cee2d5c3b787bf10021a4c325864f0ca2354445982fc8f7f1edc3f686990ca61a5c3df84d491670ee4105859b0b2e1a945cb8e22914b1a6434b8a968bb30d1419287b506d61a2c25e85d90d4a3a5471184f3172e128416385bb0c7d176617983ab1006229221ec2f307120d142ec85fd116610f248fc4bf100522ce2c78677148e1a843b788b3165a193c328867f1aa20bf41dc820b0b2e15e452e83c3145522ce5238c22887b2a4421e88239046149c28f8a36904728e42918a688bb30e2445983b90bb2291c2c7867705e60d144118161123e2424596864f1aa1208e7a18cf90b29200e33c8d728bb3) (ReplayFast.packedGroup 6 0xe864b787df12050d3e2b586730a4a1dcc3f28345067a095c2f386170fda208419c834d040e2a9429a8ebf069e0da479a83cb0a7a1aec33d8651123e0e844cb43cb96d22a8a1d0c3f50b7d0d3e1a2833d04ae0ce433985250d421d7432b896f0382130429e81a1129a02345a28950864b2a3c2928673068a05c4299801f067a0c9412b8939184e1034729401f8a6605c408b83450cda0bcc5e185191abe152c2a7864b01a203144808431003e28ac057814f03410c9608b861f0ce60a1454785250d421d740b88345067a095c192899b14062574467432582e20d1419e8eed040e007425e825706720b141a68f33050a19cc08b861f151e149437387b90a66058c192834f173a28ac29c8f3b02221af432586170c320e841e486bb0c9e13621d0ca5b0d2216da1a7c117068a3ccc0b88339067a3bb410384bd19f214cc75f834f06d2377479a434f868a3ccc29981710cae23ec67b86db1d690c960b889a3042a2b1c425840d14ce131c57142858c0e17fc49c41d58a6605c434282f1068a0a1435d82570a722d5208bc3cb02c6045c4488a7713160d141dd8a9503aa27244ef41d582c62abc34b8671124a180c29088be822f22441e58163068a045c2cb816102e223140ea85771262238c338868919be14e4192868112b62752192c8e3113a3a244c041d582c60f2c1a281170b2e05c447188c5112219c4540890f0c0625dc3738d030aee1ab44e3411791220f2c0b18345114a149408b88db126224bc34b8f05139223b208bc89102c60f2c452834511b20eec46283251322216442d8aa1022e27244f34117898214946158113022e19c43408ca705e232044ba8801101221343b487b70f861e1c29a8eb907f609f410683a106f60ddc26186e303aa0d3c0b08d6b0a76286a192c8c50a4a19c430187730fca227c1b5868b15920c943da831f02c20c5412b8b2d0c9a193c33f85e71086185c54f8af509e616e244fc6710a4a180c640894b143a083c44f48d98a4a0d144ab89ff0d2e180c78289c91349229645283bb11c522961a28977114a27244e348a58ce22a0434b890f0c061b9c68186ad8d5a3ae2448c3cb087b058c56243cb912210f41dd83cb114a19cc1a2892b124e236448c85ff0ad6148426089c911d61a0402e492b8796224421e83bb1e4e2634474c6730c0e239a469cd9d095522461e58a7a887b0eec1e588a50d1229f454d8f3d1e8210f455a8345131e24ac2b585ff0ce61b9c6818e9315921ed40b082571087210c3b987c90fca140c4be85e6887b0f2c55a85ff14fa0eec7a088a50ce60dac4c78ce31d250f2e1dd8163068a0f2c448843d0a4a237c46989310b19234e4e488d28b1b14943398a1d0b1a3b3a469c8d3123a23a42ff8f0491ab13044ba443d8796224429286730c0e10f447383bb068a26144b88ac90f6a058412b88d5133125c6303852512e110f630383cb112214941dd867306d6238447386730d32181c292843c92e319cc21e463d8cd618f2470c6070ce6239c4c28c81128d22461e58525077619cc1a28f1f12e2238449c85ff0dce340c4e4889111e525c61dd8f1f0796149433983450c0e1b9c68189c912e122464488eb892f3266c75d89ee92e3267c75d89f292df181c339898719c63be2481c96f1d7626fa46ac6070a4a19cc34b884319021dcc3e487e51206185c57a8539143627244ec489d961e286a1e5c3bb068a0f2c5474577868a27221e5c8d5122615dc53789710ce6227456487b502c2095c3b987e50796185c481897911cf085450e43cb8ce620443e48af50a720f2c538489d92e2227246aca6f12e20dac4bd8edf11aa3c14473497b8aee22764bd85cd113925ee33986e71a063aec4bd43cb87961fc24bec5390c2e1b5a4bac681175125ce28f8d9a92e3181c2ff891092d73c3406d496987920f1c50648bf85e21b9c6818ee1117d1f7e34b87de863f0bcc779831e92cf2a7453f4469814a11a2480c53302e20d1421289011e4925363f688210d0a1fcc379834d1299259610a82f10509258e292851f14e91af64818d290d79257e60385e692bb085416b8282929b0bbc19c47df882a1f7a4a4c53d0a3e0cdc19e834d02c21aec4a2c64f0fe1250e29e86750fda250c4108c06928714f428f87ed0ee620843e087e50d7a23fc2f3834d1d9924c678086030bfe24c248fc2150509245629289c29213149476f49038ad6179a480c11f014a068a47dc53302e20d14799865703be33dc28b846103412396292857691c7149428f8a6a91bb149428f897291a71a6434b891c918b1a6434b8aa091871e2c2b58d76917b2c043e385e490af01b47364855842a366a428c20f1189213e20a844a909b2404481484b8d2e19d46728b0a908f164c02d821a90871a5c7694841899237ea00bc017108d208e3388c22901f132433747f58f82140a3e2c7c50f720fea3eac05503451efe26b8abf1b2d1eee1778e9c8caf0cf45fe83388aef147c538454982b62d7a1dfc2d31c5d0e262bb8a7a82c70efc4cf816302e214cc5888549068a058c0b88389077e31942998b9d0a72306c482897b0cae306c4bd85251b2d15264c683bf8712058c0b883450a92295c2cb8b9d0a720efc55b861f0cee24141a281711e8614cc54785250fda20845668ad313e61fcc7688685069a2b2c35b833b0672185c25e866d0cce16fc74185188f4f))) (q (q (ReplayFast.packedGroup 6 0x3c144c042698d2e24cc3018eea803f07540d98163022e0a0c179801f0ce21a5c47182690c063b1c48788ed1266246c17ec4c11ae217744ba4283822e0a0c0d98163064a238a141c11703aa06cc0b18345064a0a0c301890f1266246c260867d050b14f420c42838d2e19c460f8671132a24cc50e820f119109a677886711e0a308c4f441b383662acc0ea811703660a0c179828505fa15ac34b8673079608541348e5f138a14844e943cb921a23ac46a891885fb0a140ea811703660a0c179866d02e214cc5e185190a7210341a282fd042a397c4f042fd91d6130c49642698bfe1a5c1344285931a06ce14182f303aa0a1408b8f030ce605e417e84d3098a163c1e5891d127620f441c891111de130429e89750d2615b42b788010ffe1edc3e18cab07f6135c47f8d15079a044c0d943cb8b1e181c77a89f10796275a262c28305e60a140ea81171e060bf426981630a66357c49884c489a714944e587dd122113163368bc30a7205c4299851905e63c0c1a284c5127620ec34987ff100e32ac3ec8d150ac20d340e9833b034213464808b6c898b19cc10a8e5f184627c20d9c1b311f90bf614281d502c6225a142c4c5050a075414182f305de134448482fd110d13462ff86970ce6085472f89151b35131608b828503aa0a0c177856b0d2e19cc262867d0b9a225444984c10ff22eb2262c5cd11350a1629982831abe0a140ea84c502e214cc2ff869705e60bbc1a281e7033e04442688c7d110d13460b885330cda146417982ef0ce6085472f83010ede1a842928527108a24044da44c38986329a262c1631325130e40087ff0fce32ac5818a011a290bf62ff8574850b0a0c00f81d50bfe1a5c1798117050a130c17e851f1d86163448b42fd85fa248a261c285022e0a0c00f81d50bfe1a5c17982ef0ce608544b982fd12c62382142c283003e237408b81d505e617fc34b8673183e1a5c14244518bca1f1c282443d8d1a19bc1d0c58310690d3e1a68f0b0a050a0e141834f03aa1734460434f874207541a78283087a19f42e688af0bfe1a5c3398b2d0a42130a21ec3a103aa045c1a7828308790e8610383a0887b24b44b388e887430a0c1a781d5022e17fc1d084510879130e5348919042a134a228c5ff0cfa173444588af09a63b1221ec673125a259c47343a1822e0c961e08324869f2634141c34f03aa0e8414183cb0b9a22321e5c51f0ce60f2a20cc69310021ffc3e18cab1796140a1d0c5ff069e075433982830a3e308a1a7c1d5069e0a0c103867307423c1c48e83cb8c0e308a1d0c1d5069e0a0c10386730bfe10621a7c34f03aa045c14183c107960e8430386730833308c29285cd11590f2e33988d711ba181c22843c1868a05c42638b9d0a660ce477685190a9e152c1b38025006610c475f8c8e869f075414186b3069e0c9417ec2fd0743247448585ff0a4a3b1217ec8e10a4a0bf21a7c2830d6607541928955128e156c1a74325868a05c41928b9c869f238446b43258a9e195a17ec51f122a156c4fd4207868a3ccc103428383aa045c141896316c21bb42ff82fd0b1a268217ec92311d22622142c6710bfe1fb440089531e0a23a447a428383aa19c408b816315221494141893b1dfa239c4ce428383aa045c5488525068a05c419e82570a6619c434b85ff0dce309c3dc840d0a322d9c25f85390f7d075621e8ab703aa24f2103c171067a33e477684bd068a05c419e820700660ce41af8533173a131c2a585191e6a33fc21841d5951e045c0ea82ef0a4a0a14339861f10aa267a0eac2fd151e14941428673022e187c1a281d505060c94553853d0fda1dcc41087c111fe058452b833913de0d343f94325850a0a0c30f834502f20d3c6028257133e0f2c192434f8ad60a1414185250ce6187c1a28179133e085435087730f160f2c3b787c10fc20c9412b894913b60bc434284d106010c9610a86730a4a1e2c3f08bcd079a0f041e387730fca1f04350876f0eba15ac61385e7168a187404987010e1639043c487b3083212b429e88ff0ac61c7418142838a4a19cc30f89a3042a1a843ae876f03ce3ae44fa8c0506b60c9c12b8393059e0a0a0eac525050a19cc30f834502e214cc52b8339067a0d3412b8325069e266c4f7821503a90d3e1a28171067a095c19c834d0a6614941428673133e1fb448f8c271042194420684c50ed50c964d1896513e90bf65478525050a19cc08b861f068a0c9417e893f127220fc47b89210a7a298c3f687731286241c41087c10c2e186429a8bc511fe24d434688f302c20bcc19c833d19f23bb41b484bd040e3afc2df83f51e690bf61928117151e149414286730c3e1a843b782fd05de0bcc1a789790a4a25bc33987730f8223fc0b084c10d421dbc1a2856b07421bcc29a85e912861a142f0891f12a10d3e4d18ebb13e90bf61428673022e187c54785250ee61f04350876f0fda20841928345069e2b444cd8aa71d7614f447f89ef02c20bf21a7c673022e187c1428a8f0a4a1dcc3f287c10d421dbc3f68821064a0d145698aa507960d3c1d08a4d14b6250c47f89490d1e185c0b084bd0b6e081c776434f951e0a1408b832515a619cc30f85250ee61e2c3f087c1069e058447f8987042a2f341e38a20869f045c547832515a60d1479982850c3e0cf467c8eed097a0d3a1e5c5250ce6298c4258215130d) (ReplayFast.packedGroup 6 0x241a48bc34b122d24962bd803104ce0bec41a825f19e2126c0ba842e92470224045825e9243099c1a1872505420384056491f866a19ba48ec5290fd9246e16685f69233126c74749178fbe25aa48ace1f10a112de22b80e3091e12da488c6f500e1243e2318ad8921b03ac15148819102045453e44518c02105429184509217160431685f6921314b46854907917e16fa481c3b30a1610da102c20504dd10d62eb8415086a327a480c26519e123f6309859482cf059c01a436589420d9247dc42916cd23de34485570da519360e4864c8b6f1a1c31685b691eb017c1538e2e804b00cc0158025003a0d1479b42d99192093c16c48f383020104048860916a523be760833c9053183c133833b066e19ac08588290bf523b6308859a91d7040c083851491d3022416387c691cf122c5b545c38a7a32ac3e089450d6d0d8e36c83630da5065632081950c8517062e085c311a1170647388c70b82232a473c5c70b9a2af22e1cac50b862b2a2e7c5cf1589232601e88c891c3095403c47e784921f9a46ec0390121236e6708ad691b303ec0b248d78692068246ac4990a1e38b2467c4f902ed0b666e982d8919b0aac69c48c9849e01c2462c03900e5230e2478c1487172e0c5b98b7b07162df2460c04d0442086c3098592917f07fc1618238915f00340098222915b0b046ff8cd0914b180c313489f875213ea422c60b108922762148ae291370b2c11f48979cf601da2ddc58307e616ea44ac499085d224e21685129123016c2f3488d8ce6230a445c2a90dbd221e3028a6084d709ac131801e90b706f404380ed1ab5216602f8df281ef00ec07b817b02ca1d74039485583720a5a428c48307460f9a426c0f703520592425c1091051211e0dc8124908b15ec2fb48438b0220d20c1cd3b1a0a060a41fc5f1086120f608a8d3a89b714b426d483b86862d1a41cc83504ce31aa41ac60f16c915be2d8856e8237010408d482d88fa399a407c2ad05bd10660548418850714cc14148098c2a31ea392c3430e490f2e29983ca8ddb184c376405d8cee0172207c083081d1ffe15c8d308ff3018c416470f835a1c3a238c06116c511be23886ab08dd1fd6203803f00e51f9e3a586fb00e2001411746f99cce100467481270022000c37c46e780fe34da140c6e704ff1a6c13f82811d611b9e3f686e70f02340c765837a8fc319cc76c47df85c60b8406d47dd80b20f623e3c0ed1b091f1636882c7022e0cec085817686cb0b0464d436386ca0d8c06d47bf8ba223323dccacd0c0229923c9c53d0fe51dae0628d8082cf13b42bb4021868a021c04480c90196059c01046ad9e4a00d408e816d09961ab23aecd3f0ded1c762d7866e8de7281c292852b14151bb62bf82170b291af620a8cd28d7700d40b68f2a8d5b04b408746918d22203a32bc1c10cad1a4e3e28cac8cff1a3464b467d810e022419e467b8d5206922f3c08b0bcd19360e783388acb14942b243cb82de0f2a325c4c71b7d191672a85168ac715ec2ca856300b6164a022c04517a1187e33581fb108d17a60178ae48bcf0ea401a45e580121f6a2f1c3b3085d177e33b8c648bbb0b3432245cb893a0fda185c6850615163634784ed0cdd14162828b3d187230ca2bbc691192d158e2bd85fb1b661652276c2f50aed138627684e10cdd14162b185048aef0bdc01a4575892612d22b7c2cb047515b60318ea48ac7093c1218b428ac31a4426582f70cdd156e09881d08a7702a46c94505989230e45a744d380ca1e4a268c105020e19ba262c1e51b69130e1e08c49049a2d3a22cc14f0345106629a850c876f13241db43898712149422c43cd813a06821e5c4cf0a290f0612582551685009e1a5857b0c1e099c2fb8027078205c42998b5506760b3436681cf02cd0f062bd860f04ce17dc2fd849b0796009c2bd860f04ce17ec04585f7069602a429a8c7b1b46109c15082c1042e0bac06080eb006a05b40d043258d9619ba013c57b0c1e099c2fb85fb0936022c17e80270cce0c941e082670af6183c2fd85f709360f2e21783a90b250f0633c82670af6183c2fd85f709360bf40138667011614d463d8da3084e33bc7928e6f19a10c9617e834b02e214cc5aa833b17ca39bc233431f86ba2ffa013c08b069633c419b816b02e20d7406d8027085e2aa41c38da285fb0d2c04e82e3053d0756260852103a90a1634685b6850705c428c4269818a030c1b842078b96173445341d58fea1dca0d9c79d0f55058e1a2836f02d60ce208bc36d1e2a0cda00fc1b3003e058c558401f8366058c00f81170a4a2a0208bc1630366007c5608345022e2a04561867d03aa279c179820715421304142420785e60f020eac1630366007c560892f1322214472f401f803e14940d981631505007e0b1801f12620bcc17781d50366045c13482fd0d2e0a0c192853d0982081a17ec1630366075408b801f05e609a45ce85390a66357c33e86930cda14cc0b88519068a1ffc4038cab0fb21dac2b0834d03a60cec68381a101a21342103c67d0ce21a5c3498d7110021ffc3f387f91956178c2ef895e803f007c0d9816305fa081c47142fd803e0d1417e835b0d220c9c18f42fd803e081c08b81d50366058c13486710d2e0a0c1e586031d8e243c17e88ec879714f433e8697068a0c942608418864b25dc78289c685071a5c48d860313aa)) (q (ReplayFast.packedGroup 6 0x17c56e8763060a34745bc803d113608e445f80710b3a16bc2d881ef16fa1bd46bc8d19170e0ac44c98751105e12245c48b8d1206175c1304763960a069c3b18b79007a26b4038476381f62e3c5828b8303a22e1c201812300f22e3437a81c90dbb353c2f2cca916e90b6607d8b8f160a2e0c0d380d516fe095413983050dba358a139cb0504aa2e0c1ba82ab167e2de401e82d904e209cc5be81ff0ec204ac1378b870b3a17c44178b8881f72c145c181a701aa270407d8b7503922e3435a85e516fe09544d38819060a1d8c59f8d7911922de22f2cb0501f62dd40e48b8d091a27045c181a701aa033c064805f15ba1ffc1298b79170207dc59f81231a660c1418b830d170e16ac337810d131e2e146e78d430bca1bd23ffcb8d091a1ffc1828d1d16f2207c4e2c8bf01022df23ffcb83171a069c6b1877b0ffd269e1ba82551c920d5a0e8c0d50b6234aa091c1a701860354201848909a60aac1588b7f16fa0a1c17440fb9382069c582807f01f62e1c2cf848b08061b944e1825303ee2de207dc1d3024605840e88add12e203ec4e080d5160a270c240848717162e244d383af034e03540678837160a2b7459f83051a862e1402d8ccd0bce13b42d58576938703ec03f81a701aa352a4e0c0d5160a0acc15c82ad16fa2e0c5bf81ff0396071c5b98b750446269e5bc803d04a63804488c3050471088e1b48d1c800b088c3ed8005122118ae15b824d08f2127424884970c562e345c58b89081611942a084b092ab07040e78b7712aa2e32121c2b3171e0a9c5bf8243134d262e4c5859d1135262e4e08b7f1a3a262c5bc49c1854e26e24c0c83713762e0c4e0898116f926ee15582b91375270615382b313772dfc5c780ef092a384a4dcc8bf16f926de07382bd1c722e024dac40913670fdc1d38b8493632e3c240859d054a13ac5b98061036e08c45bd82c316fa1c543e8862b0d6a1e5a118c1b700c20c1c4d58d6b1aaa35f40078230935700240058dae93530b244bd8b7a8ba702040fa838f1cb22de412485d288d72e3c0628481091a2e2c18dccdb171909465b9831b1705090e04085b1170e019406380c3018a02fc2358b0501d203944cb8b8b16ee2dfc23e82a704e609441218cb688d716c45c3803d0806094c03b86f50dfa11ac3b28b7f054e09cc16d446b81de2e2c235847d09022e1c2d88b8e88d703bc5c5803d0b3a11ac6398b8688d703ac5bb805f010216c45c782b3103e1f6c5b981af08d5269e0738b0501d62ddc0778b8b018a269c5bd89ab135208ea4d6cd2f1b9126ae0738b0501de2e2c0758b77134e2dec06289ad170e26ac11d49ad81d62ddc0738b0501de1be45c549ab81ce2c140778b8b01d62ddc4d3820316f526a656e847d08fe2e1c4b88b8c934f02040d582af048a051440f8dd9060a11fc2408b8117062e345c7838117792696153827304b5268e1648add005e042c4d1866f0aee1a3412049a3805e0b242d4897f0481268623f8de2933b2e046a48b789337003c117499780ce039c06d4995835a0aac3ed499381020ac46b5499185520abc5bf8e1916f9263e1d68c34848706bc0d582431719263601e80769317094c01e882e84072b74101820112e5262620081591609261e18a8b80930b122c1f64983967e2de24c0c8bf12ff0c3c5c0497d81023a82121c4e716e50676121824916f22c144bd819d171525ee45288c3960a05760ae8b80914b0adc124840111cd204e5c2845311851f8e2878cf28fc3122c2468b870f2f138c5c645d5810201fc5be833316e9174e6b08b0489e72dcc235c4f317190666000800b03311196041847b1c290d4e4bc8b7285bb093c5bc4157855a11f403283ff12f60d4c4078255049609445828b8116f62de40ab8d4916ee2e0c0d682dd18420e6c00683a30e2e11947488b890efa157421c846b171a175c27d42dd92f60d4c407825116f209545828b8102ae2ddc1258b7b1a922e0c0d682ad05ba09c423e80650f2e35a43e88d6b08d602042eb84bd16f90d4e1a98255049609445828b8116f62de40ab8d4916ee0dd45c1435392f6167c1ff82ad08fa019456d8adf05b6204c1f487971ad21f8c3e887ad0ba61754235862b114a12b425885270fc21dcc41087e5166635ac1a985411a29204e156897b05b6167c1ff847d00ca00341f687971ad21f8c3e887ad1ad6175431588a5095a12c41a985410a4e204a4bdc59f07fe11f43b18d6907d925e60a48b8092ef2dd40da84e717190e762d2839d09160fba4bac34b013a06923c1c8b70f063b824b9c4e909be19ba4b8c4ef09e23462430c34310c125664fe886d022a25624b7c53508d925ae4b58bcf08822e2a4b5c44708762e224b3c70512cb356417249638cf238ca4afc0510241257602c812092b71ad450749579b3a12b24aac48d103d254e620847112a300441f3424792a209341238b3c92a330cc1298b4290c333c40e38336909319bc19785fa8c8b156432280da906f212441b88609213045448448378ba220da322c0cd0192022c0438644929b0d0433e494b8c1e2be24a4c6151981251e2948d86928b2e842fc49438e0a35a4428493f8c22359a49dc2f30cf924e6044808705e633c249ac089010e0dac76e493382fa076a498c089010e24b2497c089010e395a496c341067524ae3088bba826f2fec09b8472924f18442c949078af2) (ReplayFast.packedGroup 6 0x3cc0fa83071b1e1d543bb825b06aa0b5c658874b19d2377a05ec12d16e606dc1a6825701e6043c0b484f905ee2dec05e8b8919e6175c125838a817b03cc0968b73036e043c0b480b3010213e417b8b7b060e07d46aa8ca9082e02f22b7c49d092e2e3427e8b8885ef0204059812d16e606dc030825702c20bdc7178ce90e2a1f44017856f171e16cc2ce85ab18ba2e242f086268b6704b45b981b7016603cc0178d55060a08f22b7c2cb0b6216ca17bc12d005e15bc5e482f7192515be5c7848d090e2e345c48c5d0cd633d2087c12d16e606dc040806101661cb46a38d591c5e15bc5bd810f059611aa087c479025a2dcc0798023005200bc03180db0b6616c45c78481171631d40878b77024e2c122d9c241060a32a22b7c7310ef636e43968d7d03ea0c1c5ea822d05ae34020a6c14d1701146e031824b049a2dfc4cb8b0489eb16ac2d9866e883b00bc11d410f804600a40748e2a816702cc152802f047202cc0878b8f0572088a195c401118507c63ab8b72821f00a41528023016600c400d802f15ba3c94265823b016b16a438e40b3854a03cc018801b004600a40318b7b056e0ad415482af171e2e0c5bf8b7d0a362e2c0598bdf01b6265c5bb8b051e4a0ccc1958b75016a214c5bc8c2f0c8218fc01e8245171a1b2c2ae810f099e10dc5c48dd50eba3032087c59d01762b743378299170e10044178e47171210e46e840b596f60abc5be82b517060ccc01880290046006c79282b7171e00bc56e85ef016a2e342658c9d09ea043a05acb7b055e2df415b8b8f0be22e2415a8b8306662dd41548b7f005202cc0118bdf16ee146c5c580bb016e03cc2ae84fd181a3abc39940b396f60adc5c7849b1712127c5c383a309422e3401182af16fa0aa45bf82b5170602ec05a80b301e600c400d80291e4a0ccc1958b7509fa303439687330f4210742eb885316f207c4371803d1185146e15b8b8f00c612544c84471835e2682117c5a1056e0934117874f0f661df431543e98902122c2438b8b170e2e24045880487631acc5bb81ab060a02fc5bf806300de03c45c0830f170626ec4d3422b836e35e4030899316fa1bd43c7800900221f6c15a82ab16f62dfc1158b051a8a16742d887fb170d08ae4db88be844f06dc0e689ad03a3102c03941cd836e01840008007000600f40928b790e4e356469987990b3a1fec5c385b1171e120415c8d6a8397092403b41bf895610e40d38cce80f7127c03182c1132e006403d41a789f2150a098c2c11b09033e23883e680c7230c0318df108162e2a031cdf11716033c23f8b8d00c603ee2718b86819f37c45c581a702622ddc0678b830396071c0e78b73188e2e346ba87270f66206a067c0fb00c62e1c09a80cf16f60ad41184131819e2dec0d381bf037a07045b98b75188e2e0c03f82b51c1103ee2ce80fb160a05645bb8063170e37c45c580cf16f6035c1fb8bfb074e0ec45c4846f010632240988b730ff22e0c0e381cf16ea146c5c684fd141103ee2ce8063170e033c5bd81a701ae03ec1fb8bfb074e2e245c28083007e093442c40fb819e2dec15a822b044e2e0c0e880fa80c7033c5bd83e916e6072c5c182b5034e07145ba807f1be22e2c0df8b77039a2e340318775160a100423e8e2f0f9e35ac6b4855d01ae03542b785468eeb0fa40a38b728bcb0fe40c9456f87da3024359859d0c862e3a1f4cdf117160fa45bb847d0df2230a1f4cdf1171611f40678b7b037a07045ba881717050d5e674812683a334bc03c413589d62dca097c399170904a65fd8b8881f7072c0e385e516e5033e07d80cf160a261c40f40cf819e03ec0df8b7703962e0c09780c301aa01c437a86fd0ea21d940948239117e07bc0fb8b7d16f22c845ea8de916fd04a64c380fa819f03ec06a80cf01922b7401e803f16f22e140fb823b04721a3c18c8135131d03ee07d812903a22e1a094c81f02520354101823b136e1a3c2d58b7f17022e3c156815916ee0c1409781a715ba0c3c1868b830cde0dd440c875f0eea0d5c35a84ef1719074640f830502b22ddc0948b8f16e60744111c97f170503ee5b98b0501f60fa2094c12f0252057411180fb16e50fa65bb81c11706070c5c681bd16ea04bc1118129171e123415c89c284472ddc0e081bd040207fc19f40fb960a04bc1118b8f025207dc5bc803d00e21bd46a780fb034e15ba111cb05025e069c3f083e911360004001803d1aaa2de415680fb04462dfa44dc12f07d2069c44d8071001234d244dc05f025e069c1f48e011a462dd415c81c71705207e06a823901863072097c15d025d15be6ba81c7188d04be58280c301aa094c12a8b7917022dfc59f8315061e2dcc07d8cd516ed04a62b78b8701aa08e40978b73060a08ec2ce81a702521c9c67487990df60574582840300ee001c1f547ff84a62de23b1c4eb170d0fa618280c301aa08e445f81f716fa2de404082b307d2255460e8b0487d30c1406a8239003a030c66b80fa85b312ec5c541d1834e0ae4245847118320204091c00d16fa0fbc2ce8d4481f72c145c181a701aa033c0648add01f62e3c16c876304a62de45c081f7167e34cc0e88317061a0c142ce85a9170e19bc2018123171a07245ba8c471952350c3938ce9170a1e6437d898f00e6133c00387fb07d22e2c2418c4a8ec70b6407d8b8f160a2e0c0d380d701aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e245c6808307460cac69e81af16ee056458288510f321bfc03c4157835e2dda0a8c1b9037609420a6c0631c262cdc0778b8b028b2e041828315061e2dcc1138b82826315ec2cc412d81da3aca05ec2bd0179048e101823a821f1e3c42840b588063082059c1af1a1d01ee077813080532ddc582802900f62dfc0a6806d170e120c5c480bb00d62dec5c080d1018211e456e8307028a2de4174829302a2115425c4029906e018c01482c11c5101ee035806d16f62e1c592848317062e24366882b016500a65bb8b0516fe00a423c806301b601ec5bd810f02460ec41828b77160a00a405c847900c6156405a84f9188e2dd42538dc882472c140148272816b2b7405a410f96ee2c1403d8b7b00522b7436680b3016b20ac5c48483170e16c44b8823a80f700a43fe8b2517020c145c18bbd070601ec059cc4716ea02e458d84f9094e049a03dc6cd08f2018c06d8add066220ac5c48483170e2c6c27784f10a120a643378dc50bd638d2014c2cb059a2dec5928b8280472b74018807b170e043c5ba810b021a008c23c848b0912120c5c78b8d1712143c21b85ed0cde1b244154023825a2dcc05980f3004600a40318123171a055c0ce8b8f06aa128406d80b518ea1b845bb40b5816a088c5bb40b580f62e1c05a8b7b131200a4011819d171e048c5c6836516fe08f40ac8b05111616740968b73016601841aa8e97036e119c5c1423d833a2e3c05a8b7b02462e34011802904462ddc0ac8365160a09245bf4223833a2e3c1aa812d16e602cc07986e0833b048c5c68157021e2dd403d8b87025a2dcc05980f3004600a4031819d16fe38dc5c5822316ee06ac37c8b05132e12640b78b888447055c0ce8b7f025a2dcc05a8b7b016601ec5c385a5082d067603d8b87016a2dec2d28123171a055c0968b730166008c014819d049606ac5bb815910162c144528b8a82af02d45bd807b170e04b45b980b302ae088c5c785a504622e0c15f82c516fe2df40ce89a91aa62e2c3a787991a4e0e745c48cc31709088e05a8b7b025a2dcc05980f3059a0b1c5c18b7d036e0c1c7104157816a2dec0918b8d021e2dd40968b73016603cc2878b890106055c5c782cd170606dc7044157821e2dd40918b8d0a1e2e2427c80b516f601ec5c3812d16e602cc2d282310f222e0c2f082c516f902d605a82c316fa0204059812d16e60b245c181b705ed02d60878b75021a042c0968b73016603cc0178add02ae2e3c05a835504820c146aa81b713462e0a0abc23d00f62e1c0968b7301e600bc0ab8b05080210742ce83ed0f2a33a411c83051bbe088a0abc07b170e00bc11c89b702ae2dfa11ec123171a04b45b980230052018c5c5880b09262ddc06d81ab01d22c140918b8d021e2dd403d8b87025a2dcc05980f31882134c04183fd17122e142878cc2824700bc1c58b7b02460b244888123025a2dcc0dc810f16ea02cc0798d550102096a091cb8300f62e1c079812d16e608f442387270f3235641c58b7b037201840598d551326048a11ec38b16f60c14096807b0a72043c5ba810d005e2c8c11e438b825a2dcc1c5830708d62e0a1c5c07b170e0e2c5c785a5025a2dcc0dc80b301e626ac6aa446b821e2dd40968b73016603cc1998b7d010206e4620414d829a2e0a20bc23117062e041c08d9e871704b45b981b9016603cc6208355821e2dd4018835486b316940ce824a86ab02040418b7d1712126c2f88175086d0bde0798c4084972bcc45783ee821f00a4011812d02c200c400d8f25192502f64bf823880f704b45b9810f00f62dec0ae8b05049a00c40148023003604b45b980bd060e2e0c059824b0b3a0bdc792897d16fa0ccc649407b817a0c1401788bf04722df4164807b17050bde12580310036008c014802f15ba1f845c785ad0b4e327215dc5b10fc22e3a125c03104960fda12dc33316f9092e0968b73016603cc23c849d092e2e345c481b902df020c62040bd825a2dcc05980f3017a11e424e8497171a2e240dc80831aa902f600d816f171602f46638b04817b02f45bf803109960fdc0968b7301e6138c5c681b9024a33a42ce812d16e602cc56e87e716f613d42d8810b171e2dd424686e6817b05bc5c580230052018c05e80ef100a04c4235416f8f2e00c41fb859d099604b45b980b301e62b740dc847f1aaa01fc4d58b7516f6042c27a410f83721e5a05ec12d16e603cc01880bd057a0afc15d8b7b17062df41fb859d1bbe1c8c58940bd825a2dcc05980f3004600a403180db100a265c0758b8b160a2ddc0d581251aaa33a400086fb03a101ee040812d16e602cc079802f00c606dc05e8b7f00f62dec15e810f1aaa0fa45c785b10475043e15e802f122101ee0968b73036e020403080b3060e01ec23c849d093e38bc5c68b8f0ef237aa03dc12d16e60c1c0fa80bd16fe06dc0408061016603cc0148d8f0eaa1ddc6b5826106b218745c782c100f62c1428d874c817b04b45b981b70102018405980f3017a2dd40878b8904962dec1838d8f0eee35ac1aa83590e4211ec24283730d662ddc5c58b8d15aa05bc662424b817a2dd4086810b025a2dcc0db8061005e2b7427a824b01b211e424e849f04821c545c68b8f060a1dec6f5424b95ba02f45ba810b021a13d401883f6821f02f45ba810d021600c456e8497021e2dec27a83f6821f04b45b981b70166) (q (ReplayFast.packedGroup 6 0x89458f406d850e0b9a003c55d0a8d00160028007170e04bc0ab4005800a2e2c0a88007170e01ec0688b7b05520574582824900da2e1401f840710b20664041859d025101b60878b7d011200145c58151000e2e1c036807b01a22dec154815d160a017c03183a7029a35ac0418b89092e318406d8b83058e26c40038b8701062e2424b8cca829b043c5be8089000a2e2c0038b8700da01ec031814d07ee318406d8b83058e26c20a6cd7d02ba2c1402f807b02a203445bd82a9000e2e1c24b8b89010636c469f8249093a2e34687875f05be0dcc06c810f16fa018c0a68b83033a1acc1b88305066608b45ba800f0ade05a20cec07b01a22dec154815d160a017c0a88007170e125c5c480830e2e1df4124849f171e32dc13880d9021e2df456e86290bae137c2748204829b01ec0688b7b05520574582805f000e2e1c24b8b89049212745c68d0f0ebe20640a6410f800a2e2c0a88007170e01ec0688b7b05520574582824900be02040fa897d0e2a35ac2ce8db91af204d45c283a717f6390c5c4810f171d04d601f840700ed00160a88007170e01b403d80d116f60aa40ae8b050492017c0318491000a20dc06d82c716fa020409a8d6b12fa35e42ce8719199a2e1209ac005000e2e1c036849100c620dc06d82cd033900160038b8702ba2c1403d80d116f609240e5859d199a2e1401f80051cca1e7a002c007170e12440e5859d07ee0e6c09a8b89171e018c0368005033a31845be85e102a2387420d41cb826a2e245c78007170e1244031806d000a06746308b7d0bc203445bd81f500f60aa40ae8b0504921d1c6a94005826a2e24041800500f603445bd82a9026a2e24041815d160a017c0a88007170e09242ce8ccd170a00fc691400582a201ec0688b7b05520574582824900be00120cecb83036e06ec2794135800e2e1c5fd859d01a2001c5c3807b033a2e0c0a88b7b055208c409a419d800e2e1c248815100da01ec0688b7b00c631845be8bfb0b3a174c0adc4eb02af138c5b981b91719054623c8151171a11fc16c4151800e03ea097c763000f001c0978b7309ce050c0ab8b8c825f001c0d5814c80d3123c1cc400782b601a4097848309122e240038b8c825f01ec0688b7b0552057458282490b46092a003c1511716124c0ae8b0500c6357400383fd025d001e03d80d116f60aa40ae8b050492239c5c782c70b462df46a9874f1a821e6437a83eb000e072a0adc151171601ec0688b7b05520574582824916e62e040ce859d04062e3c0f88489171a056c014420380f603445bd82a90405067603d80d116f60aa40ce8b8f0407122c1ac419d82a22e2c03d80d116f60aa40ae8b05049212542d18caf171220545be8d531a821bd438c812e82a30f7c03d80d116f60aa40ae8b050492018c452819d080211f45c786df0b3a05445be8089058e036c0348b730446209c1014223836e089c5c1415181a22dec0ae8b0500f60924154847d08021b7c2ce88a5171e0f7c0ce815117060b34111822716e60a540438976844f06e42338b8c844703445bd808108fa0574582840100f60aa4124820380be3a5a0a8c0d116f6020423e815d160a100403d82a90492017c74b81b706a5034603d80d11716057458282550816229a068c0d101b212ea0a6cb770247056c5c040d180d6018c0918b8b1aba2e240a680d1170d05360918b8b00d6018c248883701b503460918b8b0636048c5c5806b00f605745828063106e036c24a8b8f0b3e0ab465780d11701048e0ae8b05081601ec12a88a680f701ec5bf410f8bc20982068c14903722dca05ac40100ed01ee0ae8b05106e01ec2ce8227016a2dec0a68d3316f200f40688b870b3e100c5c7807709361bd40878b8881a30af409140b580f620dc03185a10b462e3c5c382c110ad01ee5c0807b016a03446db40b582ba2c140358b7b049a01a45b98b83036e376203dc83702ba2c14011806315ba01ec05a824d04a62dec5bc8b811c2634740fb83171a9211e4186898f170a10240a88709170d05465c28b83171e127424b8491171a1b5c237896b12b502d603d8b8f106e018c11780b516f616e41118e1701b62df415f80811aa62e0c6be84e30fc2304c5c640b5845e01ec5c7883702ba2c140318e1308f20fd45c3863d0806080c5c5848f092626045c48b8d074602d43cc86ff02a234744c68b7882a30574582808308060544372420382ba2c14201883700462b7411e8b791a3a07dc347898f170a080c01f880c845f20dc0ae8b05045e2dec0a682bd1a662de411e8123170d094668c823a847b05745828403007a11e4638422f80f62e3c0ae8b0500c60adc1118e1716fa354c6a086f5045e2e1c24581f0845f057458289b502ba2c1403b803f1365088e15b883702ba2c1403180d908f207c45c38805093a125c5c58b8d1712102c232822f036a06ec0fa8b7504b62e0a0f8c4030dbd01ee41b815d160a018c03d82c11716036c205849f09362e1c5c48df90f321bfc0f88227105e00f45bc8d3304462dea113c15d160a09341298b7b1a662de20f8c063106e01ec5c5815d160a126c5c4849f170e37e43cc86ff09422e34205822316f616bc039815d160a008c56e8003007e00f45c28b791a3a07dc4c78305063207c2111c15d160a093403c420388fa0fe473a419d970e2dec154806508f225ec5c7849b0942) (ReplayFast.packedGroup 6 0x15e47358e0f0b69082611a8208845b18545ca422b8cf239f2113c11509b5089656586191599088e2fd85f5058e190a102c32106460b241284203859209020ffc6751aad07d63068cbe83e70d6c1798bda8263182c09841f18a9a07562638bc683a311f425641cd92d2285c1e28a40839711f437c4033805e00cc2ec892b07b506f62968c3e80a30684028819e833b015c02981a2820f041c6e141998686099c49280271ce105a627f85dd066d0576081817682b7040c0de817682af17ec150849b1c6105463068b30829b183c1338343054105162ff888c825f19dc65141258b060fcc2da4123861a08d42bb898e821f3aa419b40fb8116126464c406b80d6043a078c6130b3103466718b9e8183047460040bd8c1e099c2fd40bb885207f203dc0c11a2e03b4448847280f3183430a801e80db1a6433a81d480c7185429d403788fe06ec3ed402986920e5a011c6a70cf5003e31d8643093617ea005c0e105123252004c4230c1a1c42002c45d1a59000e0058305001e2dec4bc8b73000600140048d1d16f2090c4dc400980160c140078b7b02ba2c140918003017600145bf80f1055a0a9c0048b8f16fa2e1c095898b0b3a16bc5c487091cc6204a005c97916e60574582800300162dfc15382ab00122df45c18b870806238419986dd0de9002e0078b7b000625e45b9800500462e0c0058b7d04862de40fb80bc8017008c5c1800f16f6002c4bc8b7302ba2c140ff833316ea380401b803d16f20a1c10d4023800a03bc5c5800f16f6002c4bc8b7302ba2c1400180bb016e0ae40e68b8f00e21bd41158b5c801f2e0400182a916fe0ad45c18381065225e45b9815d160a003c5bc8dd50dea353c00180b71629003e00182b517060aa45bf8381055e01b45be400b80060574582800b16f60aa415a82af048a2dfc5c18b7d16f22e041c0806c8017000c05d8005017e0574582806300f62e0c15589bb16fe2e2c0a2800e8013000c1558b83054e2df41568b8f05522dec4bf8760800700140048079170e002c001812518e9002e0978b7f02ba2c14124800b16f5000e004815d025e0014078802317122ddc03c8b8712f22dcc58280d116f6000c37a8d4f1a822fec2ce899b024d008e4bc8b7302ba121c242802880072ddc0688b7b12f22dcc0ae8b05025e00140788b7f001201e45c380710046000c5c28ccd0b3a0d5c3f340d181a20014062898302ba2c140978b7f11921bd43a8814d01f62df20a6c6fd0eca1bd43cd812f16fe03440048079170e001409587610b3a2e3c40782db10320dcc1388b8304d212f435985d70c49002e0978b7f00120574582800b05b904be004800501de04bc5c540d180120c140688b7b025e25e45b9800502ba2c145c58c7501de2ddc3fe8b7e81a30c1405c897916e600140ae8b0501a22de40978b8b01de2dfc72d88c8825f01e45c3812588fe1e5a068c005018a01e45c381f7057608ea03cc97916e600140ae847d091612245c58c7500532e3c0148b8c801707dc00280c502ba2c1411d800b04aa2dfa005c005018a018c07783e917162e3c23e85b1170d0026004800b16f601e403dc97f02ba2c1468f87fe80f3034403c86f50ea225e45b981b116ea00240058b7b0baa01ec5bf833316fa267407dc1f313490346004800b16f617544bc8b7302ba2c1402f8d23000600f46aa8b79060a04ba005c00b01a22dfc07d83730ea6002c0ae8b0500e201e4000812481f703445bf800b001225e45b9800502ba2c142ea8125036206e40d58b75171a2ddc63a80790dea35040ad8b87114a2e3c5de83051962096a03cc00512f22dcc0d58b7718ea06e45c6815d160a01e44c480fa824b03445bf897916e605742b68b0481a3002c00485d500f725e45b9800501d62ddc0d5815d160a017c751400b800a031c06280bf0a3500264bc8b7302ba2c145c181b700122dec1268dd88013002c5bf80091706003e0ae8b051a3a2de401e800512f22dcc0778b8b036e017c45f8b7d132635e40e8400b80120574582800b049e09240688b7903ee2dea005c15d160a017c4bc8b73170606dc0058d6b1afa356403d8b7b060e04940078dde80f700240ae8b0500f600f45bc812f83ee0014094c0c5047101ee4bc8b73170606dc0ae8b0500be002c691402382ba2c1401f807a801700245c1897916e6001406280810002002c5be802316f207e4068807b0dea35040928b3f16f50496183822c81a30014062815d160a092411c8b7a80f705740388b04804700244bc8b7317060574582824f00462dec183883080472714004c97916e62e0c0db8005018205745828023060a01ec5bd81290102020c0048b7d171207fc0978b8511222de40688b8b01de04945bf40d1804602045be81ff01062e2400280c111222de40048001060a25e45b980d116fe053437a8d4f1bbd05360ae8b05049e102c03b4125824a34bc464412f82520024000830512f22dcc0db800502ba2c140978b7f01de2e2c2038d3500e504be094800912f22dcc0db830512f22dcc5ae815d160a1bd438c4129860a25e45b981b702ba2c1402f87db0dea04bc068812916fe1c645c2412f800a0574582805f171631d40778b770e1e2dfa094c97916e606dc0ae8b05000a030405f802315ba03445bf8b81061a0c5c0878b79007a093c2058858821f07dc4c740d182ba0514582407b92f2))) (q (q (ReplayFast.packedGroup 6 0x15e42b0868b0ce213b41498613068623f410c83ab041616cc1ec82ef074e049415d8be90c7218dc0918319009a1534361822b0a6e13140af811106021db43b787bd0d423ce4186429389da08dc4828ee70c9e354414988b5041e244a276c6970f7e07c2035c837019e12fc33c85790ac218441ea83d30c3e13b403544bf819e15e4784820b097d164e1798aa48b1f1a5434b8ace83ef07dc2b942bd84760af414e45738ae6229c2e38a288ae717442e288ca83ef033c2bc81f711fa184c2c982f300d50df61be8c0a897f164c49385fd052608de37985d1045f187445a41f7845e07dc0678579019e18447978679041617f4179864b03360a4a117c0cf03ee184478482370772182c35585fd0d1e0fd4583822f09362fa42b984bf0336163c6a88823152108de06781f70c1617a46fa8641046e0bcc09945e9819e15e433c8b0705e625ca0fbc0cf1d3215e42c981f71a36016c1ec41f7819e3a642f48837019e19e42bc85931d32016c1e984ed0d1e00d40fb89731cd518a674f829e8b2b19ac2ca461f906e166c1e9853a8b2b187c2ca4627818e035c0f6406b8af21a3c33c88370ac225cc0358e6a83ff04540ff423185e608c409946258a5629da30ec5250a5622a230cc0c3018e15621b3c36706d2036a1c5c29d07160a7a232c36b08c916be25085ae8bf718e431b80da8bcf149c2928a3a8bcb0aac01b44c9868620e221ec4c9087917861a585dd815214d40d045d58a7a3a0220cc5350831174e317863101b5173e3448b4c8a5f173c29785291415173e438852710dd16f60628cd88b771a1c31686d68b7305ac2cb45b78aaa036a25ec34b0979059e71e829c802f005c0b343e9802e0fa2126c0170499094e00b8252846b005c11a40fb802e03ea019c0170065048e00b8122820f005c08343a1802e0e8221ec017087916d600b8d5c8b67005c4c745b1802e22422d7c017122d163600b858c8b57005c5d245a9802e19122d1c01719390d8e00b83628b43005c474459f802e3cda2cbc0170fbd160e00b87c68aef005c42d4295802e0a522b7c0170d59131600b84c48adb005c2f3431f802e0c7a276c01709d9151e00b8f248a77005c495451b802e385a285c0171935142600b8c8e89ff005c57344f5802e202a279c01717c913c600b8e3681b7005c06d4035802e00d2277c1610635134e6a8864f1dcd10661a580a90832068c2068748897b185405482a0895b099c63580bc87770eec199889c88cf128472a43bb8c1a10a405d85f90b02119a1c1cbc70cd20e0a0f8c69503e228ca1c1c531085202ec199851683e312b40f88697142a0eec4398999022a134a0f8c4ad03e2153425e41f189de15ec30584ad098e1a242a681f107061b4c35384f0870712b42a68689098e13bc2bd860b0cf20e0c42481491b7913c66d3851289df12b42a685c1097b1a1c31684bd0dad0f7e00b83df112600d226dc66f070b005c1c244d38d3a1a5c34d899917de28ba25ec4bd06d60ca41c1c961095a0eec269834d097a195426d811105fe1da43c0838306f1136e25683bb15c2285c08a887489a712f44fb44cb8c5a210a25ec699093a287a256c699143d12762a6844c8927183c35844818d3232ea23cc0eb188511be3008d8a88d72cd45ad855d16b111961a28d8888b711f41f3442f89f210ba22ac34b01520f3630a82a2878b06bc0ed43b183d20f3216ec26d06790a1e02c87d4844f0a1c17f86550cb62faa0fbc57f03ee1652103c43f0fed059e0438c62819f033c094c207144e174446340cf9462173c468406787b60f643088e98809b019c02681f712c6335c09480bf018a34ac06785ab078a0e9c0b34141844e045416e40cf809a07dc4b1812919ae031469583c50d1e033c1798140819f019c02681f712c604a466b80bf018a34ac06785a904420f141e98166819f013466b80c51a5607dc1d88128801b254c00680ce883b142c24c85e2882f0d0c19b43ed85ae24f21f5c47b087e12ac6ce809487d31a440b343df899e133401a43c5809a08842bc88c0876307dc5838220873b12042584399961a25742cc4397817a126c41a438b80a608821c1c9f710ea075c511437f8686099c728433f8cee14b408a8ea6821f043c19f4365893620fa1adc07f1c150d661a08336825304a466b435789023a421aac58112e501c601d807086a70b9c63b432b81020a9c6b54323844a2b4a014c6d906c200a2190c26710890c6e61d852917810c5e05486151bf90c566bd8bf2861f18b4388430d9512180452043078af203c2182cd4f05c90bde1058e9885d333f44ae42b5887e11ec3a242058cd60812158c2b50562311216fcab7186e221216ecd7b06010b6e0d48932847b07d411e40f7835203da16cc1ab1b910b2e1a18828858f020447a42c58a5a2dc2161c47d0bc904963468124857f16042db4077807201da15dc68d0b7500b60bd884c804300b4010415b8312056a15bc0e3121d0abe1b687c485531a643234295868a1aea149c67714390a1e33a8e9a8043006401042738682165a134c52111fd09862488e4a84b716f414b42538bea17ec24f8b4a84a3037c56c424f81be116a126c0571a21092e0f183928367121421d855d073e06cc708424984ea2372122c37f070e1ac2121c2c70be22ce211fc2c9047d08f64a4801e846b185419a8e3f1e4908c66a28336845f) (ReplayFast.packedGroup 6 0xf820f8c9611462013406780b103e22c9a269c34506d62b243da846502da1714269826d04ca007a2e2c3d502623d32269c6110b56197414a43838af6202433c83430706099c41a80bd0b8a10642a3891917ae19c443086310e5216120abc6130af604c4013815709a519560138654859b198416646ad981e32d22adc219042e00d2001c00300e5078e0f1855a88e719bc670810b0b610dc60328083090635aa042c085011611ca192c3430db20d84234865486432f5c33580bc80d7044403542cd868619e41c1857b0642099c40481fd0832151c1668bd710c20dc4394832488f711ec21d8e1083a30fe40e844899a9e1e3c24489510521036606c8dfe8caf195c72645d998a2122462b420984ca082223cc2a108f20a8a060c1a501821aa22bfc5d90afd1aa63768035043213b22bfc6130afe085c2cc41578706055a34ec57109a91a6e02d803484a7125c12943e18a6a0f82349c3431591149655b8525151d08565e980630772103434942118422353444742118422085444c45e98bd212ca348c2f3107515ce55b857314611986179836b107519160448085053d19067428d6101d211da314c535014a31fa213c6290be90a0e213803482a319041a282830cd20542320c60d0a6a0d143208661050519060b88640877714cc1e583ba8b7305b408e819e8b5f1834211849512dd045e36c834906c2058c08b8cdf0b5e1b42234c5b906fd119e08f8468850710a414142398c1a316c2fa826b0c89054629a842902a223ec0b8823908cd0bf617e831e8cf719ec14a4681899617020e3c20b0c1a0d0c133814d014e02840fe80850a8e10640e383190c6a108c2fc458d85de082c2c6437184ce0dc233dc26d08310e0e21480bd095a19a41c1467184ce20ec1cb8c2d063d19362c580ce8c63099c421863106e1187e01881768b1b20ec68687248b0b16042c643df8b16187a104c585041107f62c381fc81ff1a6407f406b9e4601aa03dc53500f50cb621c832c84ff1a7c13f43bb8c9a0f7a1c1c3bb070508d604382348cab099c1658b488b73099c256892d0992126c2dc46538c1e099c41a88610ba6003a326c0870116145a27bc3450f6908ce1798802824b08cc09242938f6e0a4a193c36b04610816334820485eb13441cc41f3864e07ca104c2f5041110f621e80350cda0fcc27b4029925e1b6422688f703ce15542cb802882af0d0c133815689a7134c02a814c85270a4c3f642339a8a08cc0b3464b964e02c212dc1b904b5191e494852512250fb61f688d0828b185c0a24149829213da1f6c3ed1409191621180da8c870f4c47646358c6a18cc06d46058c0a231a320c4290a62227428b86690d86054231fc6690be9181630288aa816b02d449e463d94fa0f2452a43178a6a0c5a31ccacd0bfe2b1231bc8850a522ada055cdef08e9007600e80aa8c57105415440b58c12299201ec03d016918a625082228c4b239454c852114f5187e52c888686e30cdc1b881c7866e071c19e461d814e00d22e3c5c7127915f62c4857c8bd3383423a457d870a17a4044857c8c07180c56245eb818a031c32145e98c760e142f785eb019617a2303c6950f4d180e3028a648bd3161c2be8ce70c8507f621381fc8bcf12642fc43918d4e0e4446b45c78c0e2b122e2c42704bd167e57c859e8b6f04f427b459f8b0210f633f843d006910065a18c5108023152007c00f0bed15f62fb85f901160e1213bcc33173609dc6224003807600e40014573895229922b6c2c10c7d159622a8da317a6018c0fc808900b60ea414a430d97e60fec088830c8ac7022404282a08ac33a145a1453b87aa00d21d5c3ab11c6148454a453789ce1b4a0e9c1d30ac912f622a8479097914be5e9856d00c514262ab85b687630d1c1d84033805600ca003c47f000d13b60d2853a895b0d0c25641a58afa0692140c6770501135634b8b6e82af055c2fb443580be348a03dc09f00f50cb627c8434846b0cb411a4357855a0d5a157c0d5055d051634b8144806700740194191835e0642003c1af000d134e3078920897f182c2b144199e52167a209c3ad0fb90eae4718a7686330dbc1b68508861b0ee420c42f78d4a1aa414e42e985d221f42948a7a85d31494296887e857b0bc40a042bb838e379211cc1730472145c336864c847305cc28c42378bce189452741ff80ae00d2058c0b10ae507de314829c828314b408a8d7e8253036411c40b1825215e40588f2f028201342bc88fd03e3082c186414191fa082c02685d11cbe2282058c0b1142e02c42e888b4816304a40588319003e01340f88141128207dc432414183fe14b429788690c220bdc72f40b18252013400f82370af205041058f091d3217f4308887701620ba41d582ba83ff07c40ff820b09a60ee478442bb91e221ac15d89bc846f26644a7886711be1a5c11b41419cbe0af40a0869713d90eae3408f051dd21a5c08a8882863328b430188f8861b397c4d741ff83e219c4350876f1cbe21a408a8ec903fd0af61dc83c3124e26f472f896c8283050472f865b13da23c443586030a5a07fa0a0ce5f028221aa15dc08f022a000a149c65309a908de30181f78a5a32120d2c3d3124d04966a282bc8247014c02b81a480d713140d2404d9e5e15cc067857903ee01ac026860b1b4e0c3a026c83703ee033c0358237097e176420983b90cf2)) (q (ReplayFast.packedGroup 6 0x2144629409780ce315406285f1034e010c6198b3904e20ccc14c8096834f10e422383650752313a0d2c1af00ce315423f80ed018e06443d687cd095610e421f844718a6313c0d38e2c832303b40b4cd79118904d662c8135189203ac608806501da019c62a816910361eb43d481910f96188c003419181da35a44c24169982201f40338c5501da11c209ac07d00ca019c62a80ed055a0e7423887ad182235e407283aa807b00046288c57026a314c0708c4901ba2d0c0338c5518ae03b40b4803d189d05a623f803f08760f04723403d98a60e8c06f8c11035e0384624806500ce315423f80ed007a3114069832a807b015462980e101ba019c62a80c502d200f41458b39097e087a01ecb430a0a00f461941698746019c62a847f01da39fa09ac0df182206bc0708c4900ca019c62a847f01da04d437a86ff1af21e3c3d9832b02d212ac1ce8c45073610e41b28c58826b019c62a847f01da04d4258416981da019c62a847f07cd04d606f8c1100ca019c62a847f01da1eb43d48d69026a2ca40c8413581c2312406e8b4300ce31540638aef05560ab41538c4d18b231142f8813508622d441cd8def051a1fec365859d02d104d60708c49054e31141568c5901ba2d0c033813518a900060338c5518ae11fc00081a518a60ebc0df8b9b01ba03845a18c49055a0a9c0cd8c59188a1eb41b28d79026b028422e8243189e141409a41bf98ae019c62a847f037e1c2c3d9819a837f315c00081a518a60ebc05f81bf1686039c0728c4918220ab41538c59188a0d942f8843919e6010c5a9853118662ed447581f903fd06fe0d28c53016e019c62a847f01da08bc37a86ff0f961ecc0df429982fa2fe2117c0ed118906960338c5508fe03b40cd87ad0f5635e43ce8703034a312407080e707562e6a0d2c0ed00ce315457782ab055a0a9c6268c59188a08bc5cd843f008630cc0fc82bf189e016c1248b4301ca0a640d28c10857f0e7c27e82be8533031c05f83a7006a0fdc67685a709a1092612a8076845f03b406e88e1168500060338c5518ae11fc08d8b9b01ba037c0cd8b431822019c62a80ed00be1eb43d48d7903220004039419b81da019c2588c548237019c62a8c5708fe03b403e84eb17ba01840dc811a806f2d0c01c805f189201f40338c5508fe03b421f83eb095609d43d48c4506b600dc5fc83331899046e3ed87130f5213e42558439087e046a076c06718aa031c57780ed081610145a18c4f01ce037407283a709c631245cd8c1107ee13ac26f8c570aba06bc5ee806103360aac15682a7189a3164622832f0531066e0338c5508fe01f43748713087210fc27c811b999e314a076c06718aa0ffc62840e9828e2f72071c439087e2fd4629406781de038c0748c4917362d0c03382551765019e0cd8c5901d22d0c0768c1101c62e6c0778c49094602fc57781f1045e046c5da824900ce10246274067999a0e9c02c85ad0b4e019c26f8388849309245a142bf86662fe2124c40318a108de1218c4482371bec3a086f70e061bd402f8aed15e2060408d872b16a623cc0ed81d9049230cc138852705a631141218dcd0166314a0cdc0e91686038c5cd80390336121c6d08073090e3144245823718ae03bc62482ad01d22d0c02f80e3173601f40768c110dea0afc3ed81a917f1121e11b843589c6315a11bc0ef18920ab40748b4300be038c5cd803900fa03b4608848d035e36c43ed87030e7610d411b8bb503021cac16b81d8846f03b460881af01c62e6c03e80e9168612340778c49055a066c627805f182e35e41d58da1046e02fc577805709d62f7426f84e90dc233840798035075e314c38682711a350eae4628b42857f1bdc38186f50336313c0778c49055a03a45a1805f01c62e6c01c807d01da304415f89950fb631340d58bdd090e1104629884b02f209241d54487812a09d41d5c33318890afe245848718a2314c3f1850f0c320afc5fd438989a2093211bc07d168600e42828434833703b4608819b045f06bc0d58c5703cb139c5ee419b8336314424580ef18920ab40748b4301c62e6c01c807d086a03a45a180ef04aa31220d2cb531769066e0778c49055a03a45a180e3173600e403e80ed1822031c05f8aef074e33b427184eb09be315c5ee848d035e10d4370850501e6338434d40fb8712066c3128271034a0ba2031c0fb09ea018a0cdc6470a4a0ba40f2819b010a19341d541e581620ba40f2822f004e08da117c1e50b9a08ba0f2c0b102a20ba20d2c151003d04765478a05133e27cc4428c8b156d0306637899e810b0214600834b0bba040c04384ed010a30041a585dd0206021c0d2855a810b030405485350696184c0f28bd3010a0f4c08e81a3097a05b42ad411d8c2607945e983d30a6a021408e84ac83cb079429a893f01520d2c354811d02da068a0f2c1e5015214d430983d30bd112b6060855b09790e0e13280348183030404580bf019a12ec03140c183ce03021b1c02707050b2e35386a5069602744868974844f19d41134235868e20ec13384c9095a0b2c0fe8667067630b424d836319a208d2222c3470c1e099c26484ad05961b5424d85eb19a207da221c6770d2e135432c8d0a8427084c19f43bf8a1e225212cc7070886111424280830e5638bc0ec820d04b20efc65a41e983d2036a10dc12304350f861a486790db2) (ReplayFast.packedGroup 6 0xf62758400806f06e421a401389d63142000c013173603745a180e11892025c62b80371822019c62a80ed007a0004622403d80be020415384708003004c5cd80dd1686017c0708c49012e315c01b8c11035e019c62a855d08fe000433586670cda2bbc48f832f17f2313403f83751199004e04b8c57006e30440d7806718aa157423f80ed00ee12ac3d7874103b602445da80371822004c061817902fa00f203bc06718aa111c03b8c4e8123019c62a809718ae00dc608855d08fe03b402081810336313c03b88d3012501de009806718aa031c21c843f1c5a314a01bc09718ae031c06180c509fe03ac5cd8c49006e2ed403b872d0122038c5fc81b502fe04e2048c0770e0a030c06280c709fe2e6c0728b430072004c0338c55071a081c04a8c4f18a610e471640778186031406384ff173603940c88b42806f03940758013012e315c0ad8bf9036a130c00080c3018a031c27f8b9b00fa03945a1803901d631240338c55012e315c23f80ed10b20aac1538c4d065e3112009c097000219b40338c5509f2004c01b8bf90a2a1aac357853100ee2e6c0be817f18222ed407280eb1892024402b80590a0a30cc1518c4f04f6111c4444091800213e4009803717f201dc5cd817f176a04147454077800213e401b8bf9002605e406f8c1102f62ed4082895e806f019c62a809718ae11fc0008331189a0cd40dd8c45006e2e6c06e80e101be2d0c6248c11058e15741ba874103b900de0008331189a0cd4622809718ae06ec0338c5508fe00dc62480e71686017c0c88992806f000419a8c4501020cc462682b1012e315c0dd806718aa0b3c13a803716860394608855d032a0dd40ee403780ce315404b8c5708fe000433586670cda03b4577806f00be00e442c82b50e8a1414629844708e6313a009c06718aa025c62b847f01da05a45cd807d02ba304407280eb1686312402f8039006e004c62880d309d62f7403b88d917f2038c08d8091189a179438040778072017c03e872d1a8e35e43838e2f00ee0b44048411b86620002069c0970026314462b81b9016f13ac5ee403782ba304407580e502d22e6c04b8c57034e02dc08d803718a2034c62941a780ce3154076809718ae11fc2a187cf0f5e12c20aec06718aa025c62b847f02b9066e22388d30089065604b8c57035e019c62a855d00fa11fc076873b0e861f2c3d9854509561acc35a843f18b21dac62985f10562046c3ed806518a105a60338c55012e315c23f80df182205762ae81af0a861f4c3a181da81c7000433586670cda2bbc13a80e2812f019c62a809708fa04d62718c5081c7247c62240978002019c62a809709c6139c6288bdd01c62d0c4168ce91ce60cc45fc40e398a2000433380ed018e031407380e5189230440d5800d055a31643668194812f313405f80c7018a025c608850b18920aac07684e309ce31445ee81b70019025e62680ed035a025c5a180e718920aac27184e718a200345ee409780ce3154271816918a100f60ae8bf88003019c62a803d18a2066c5cd8001189e111c0e8404383de12aa000c09703362e6c0338c55009e038c04b80e71892066c5cd806718aa00f4628847d01da000461989570085000604b800115de013c27284dd0cde1644397409783362e6c0338c55007a314423e8001018e031405f8b43034e30442858c49012e04d20dfc1bf0e0907460e881ef8f5a06fe6b482c2812f02fc0638001018a00f4628819b034e30442858c4916862e6c0768097087200040cd8b9b00ce315421f8c53088e313c1d483bf17f2227c20e80bf018e031401e8c51034e30442858c4908fa019457784e509ce19bc5ee85ed0362305c62c41a79686019c0b48c54834b2fe446a8c528337019c62a8001007a314406e8b4301be30440b4c4e703962f7201ec4e30003019c62a80c70186031462b847f0002157460880e509fe03ac5a18b9b189200f409ac0ed00ce31546348248807b00040098c5101860314063806718aa315c2ae8c1109fe2e6c5778439087e314c741835517f5004e06180c5018e019c62a8c570aba304427f8b9b01ca2d0c01c80eb189203b401e8c53026a10e42238013189e31641d48e2d055a10c40b48255112d05a662a8447189e312413d8275011e30cc622805b03f20eec2618862826b00f462980c3018a031c0338c550aba304427f8b9b00fa03945a1805f01d6312423f80ed026a09c413d8275186631141218b3918b2175c1568357162e150474387b0826b030c06280c700ce31542ae8c1109fe2e6c0728b4301d6312407687f70e0a025e6bc8248807b019c62a855d182203ac62480c3018a031c27f8b9b01ca2d0c23f80ed074600f44a18206807b019c62a843f01da0314138827b04ea30cc6228b390bae106c3c48df68003019c62a8c5708fe03b40008c51007a2e6c04b8c1101ca03ac5a18c490072034c629843f006e0fac1688e4681a703945a1803901d6312409a806718aa11fc07680130956391c3d585050e061fdc1388275046d004e0758c4901ca2d0c0338c5508fe03b40638439088e069c6278c45075210c42eb801302d21d52009c275054e019412e8c2503de004c61985b101a60cac0da81b917f204245ee409780fa01940338c5501da11c409a806718aa11fc07681a51686039c62482ab054e3134622819b0f5a1eac6b48703012e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f740198bb501ea000c6298485035e05ba009c02d103a004c5a14045887212ca009c4030025010e16a813f189100b60168bf9010e010c0e28045028e2d0a022c00318a6001c0198bb50002017c01d80730dea1e3c05982a501b6124403b404380662ed45ee8043168600ec03983050de9010e0018c5300c2065c5cd402d800e000c6298033176a13f407b802d16861cb46ac814701c500f60198bb502f2060415b8b9a800f315c2718007007a00340088400807b315c00ec00119b500467428b9a800f001c62b400d80662ed40c0803c800f138c628800318a600cc5da84e710a2024c5ee40038006003421a4003800e2e6c0018c1100662ed40c0803d0022313c02480dd0872037c5a18da1043900360018c11000e2e6c0198bb5030200f4247800100721c7c38180d30969001e0018c110086315c0d7806908ae31540018c110086315c2ae804f001a3144230845f0022313c577801d02f207741b9804500721bd439387f50fa62d0c0038d830d660d0c3ad4043801a04d200ec0031822315c027855d03b500360018c1100d2115c62a84390022313c0068bf900fe06a403280e5008602e40458001054a036c0e78c4d05720ac41558c59189217c4144801d04dd03960198003001a01a422f8b2a80cb0fe423e80651d21003602180b900d2115c62a8011189e0fe423e80031822022c00081c901b60a942738bdd03560032021c06908ae31540088c4f07f211f40018c110872315c2ae8042817301a422b8c550022313c1fc847d0006304421c8033176a12642108c57009e06bc2ae81db095605e40bd87a917f212246b68bdc80d3037462a8003182200446278033176a01a427184e718a22f7423e83f90326024e67582e480d3000c60880dd18aa00446278c57035e157402781db02f21bac5a187f5008a1bd2027c0450e75000e00080031736013c24784570971013e0278c5480b313e421b404f8022313c02286f50fea05645a140458022313c3c78d4f05860114628400382b202340088c4f1686000c2718c57008300e467486fb1b9d000e5a18011189e00cc5da8c511b42000c37a878f1a9e064c05c85d9052e0792008cbf700222e6a01fc91500e500f662a8033176a010401e8b43007e314c21f8c6d043a1c142008d59008b138c01c8c56807f004401f403d807e31540198bb502b230440a38bdd007a0104027403f98aa313c13c8b43008a00fc6284045837e0112027c43f05ca1cf4049403f80662ed402084e318ae00e438f8703008a024c6278439009e375a01ec01118a500e60198bb509d6025a008c3a900662ed4008803d09c613ac62b8bdd03720a5c38f8ce90e061bec4628b43009e056460883bd16a500460088c5508a60372008c01100b22d0a008c03f18a211f40198bb500820ea403986f50dfe1e3c3d983e7002201a45ee84e718ae00e40728c10807300cc5da81810aba00e2072c3a918a200fc0198bb5008201cc37f87b308fa1bd43c783e7002201a40a18bdc80d320b4674847d1ce60a445fc8c571c0e0efa02ccbf7173600fc1d48c5108fa013c1ec843900662ed40ac814718222f745a981ab00b21c0201fc3a9094600cc5da8401009e2fdc0ac83d9173630440a3843916a6259c5ee403d89c6000462b803d074a00fa01ec497000200f466784f901ca01a462a40e580662ed4000847f09d62f7412d855d095201f46088b9b03162b6201ec497000210e4229845d18aa2e6c23f807d17ba0e9401e407d80fa00cc5da800101ea06e46208297054a1c7c00b870316a6304201fcb4300662ed401d8bf901ca10e4229845d007a2e6c5ee817f007e024a072c3a900020a6c1ec83d718aa016c325857280c32f7400ac1ab00662ed407a806103020104041800115da2bc4172871f1ab233a4381871b0e7e2d4c08c84390882313c02783d90aea0e6c62b82590029037e0198bb508ae034c5cd87050e0601f46ac80e517f2037c27580e281cb39cc07440df80662ed406f84e701c70b945ee40df98a201940198bb50002315c2ec81af1b620a5c1528bdd038a16d206ec48f000212d2069c033176a10e422b8b531735025e42a8bdc812b13f47134091887210fc1ec8055173502063fa8de108f500e646280390df6315c3a083c480cf128406d40598f1e353c1f380111ae900e601c88c50dee1bec3818741012631b416d8439034900fe39e8e72806700cc6278153168600fc0a78c11027a2f7407d811100b201cc37a86f71a9e1e3416c8127002203f4067858b079e0f4421c84d709661ef462a8807194e15ca02cc033189e00040408da119923152019c03318a2054c5a18059029e04f46088bdd039612cc62a4059806631445a1805918aa2d0c2318b9b08a6314c201806680b300cc628814f1822072c09e8bdc806701645778e5d01222fe4019895d01e604140808bdd012a15e433f409583620e9c5fd85cb18a6315c73984fd094d00ce02c83a707b2397429a893f0066016472e83a707b2021404a857b003d025657784e909a100ce02c8e5d074e00d42d58aef006607ec4b9409180b239741d383d90c2200045778087020600d42d580911822138c0a98c57168606bc09081790a6a06340c78b9b026e1ac401c84df09d20fd4351824d04ee12ec1f1855d18a902460818189073102062038153168501de4288c5080cf0e8c2418e7f1189) (ReplayFast.packedGroup 6 0x2460958090835704ac26d41a98256104a0d3c12b1bdd0696095859e833704ac270419982560df20cbc12b07d10656095823c832704ac1164191825609120c7c12b0b45063609588ee831704ac46d4189825625220c0c12b09a105fe0958f1282fb04ac420417b825632fa0bbc12b172905c60958c3082df04ac1d64169825633ba0b2c12b0d610576095866e80e30ca41f68070820304ac179801f172a02a436d868b08ca040202fc60f12721a44133805f09e6179a00ec2f30039056e298815082b305c40a8405d8d2a19dc02e4153841e0b5c33b86ad19450546555814f83e21744026414b86520d4a07cc34503c2369205dc3c703e1017602e80f8805f1624017826d05f2043c05d8e68828f101c0f8414394da228a095c679019d004629e8010820302ac18b40f98fda1a84410810080bb19cc350876f0fda20843b886830ad201746dd8d3b06a20c2c70d80f90c461884095403b8a5a00ea099c36b026504f629a809f1a2e0682087c2f905b9029605285350c1a05ac0b68171010e0d1402d8629024611d468b85770c6a09ac1b682390cd6043a09bc5350c1a05b40438345016e09b419a80ab0069019e305857b0cf213dc1368345159205b41798163126a0dac344853509a616cc08280db013e345c0558467026d00fe01f86d906c2173c0f581e70d120d8449883410db2337c36882af00cd02e605c8bf081bb3b5406e40ab875a02aa00bc3430b7a189c00b81ed0cae0da419c41019b762f14246835105e21e1c3b786f106ee0de475c8309035e040209cc6990eb104de1a2867a826b085c10440ef8db21a241a0844d04e60d8424e801f055e155c0bb8b9301dd04b633c82f4820304041c7412b82021b8206fcb2f01bd049e120812b040220ca090cde70495046e0478d1280cb0d8408d84cb00c904761d783b50b7d03be0bb801b01dd046e1b083490db20c941338b490992027419d81c90c690466484858d067d004600882150fae2e8a082c60d084616bc2fa401d803a0662080c04d10be17440f8407d80fa02f207ec60f04ce0bf2074c5350c1a25bc23b80a501d100ae044808b019603344a24019803200aa07bc68906861b6422683610a9a155c2aa8f29055e165c28481eb007d03be20c861f067500ae015892301dd03d618188b881e700d42a3890081df1aac110856281db142c0d040e981160a0a073ca05156e33ec44240e58c721ee40428f1080cf070c03340e3863e0ce206fc8bf166e0a7206ec3d707b601541e640d3847e2cdc1ca40d18632105a05ccbe10b4a2fb205bc16d03fa07d41c2860d08320aec2fb40b38696124a027c36300c2013a058c51f0a7a159a041c6a508f2008a026c899116a03ec468804d114202c46538e5f1002082c05988ab0c96231c30283c9010502ce45088991162218c3268151118e22ec09883b9089d013602688d0812f0c5469d40618db2018200ec923003900361a5800c812b0d142dc40818cc6020203fc52300fd024e290814a801318bc00440918d1a10f2041c6750525020632f820480ff1804427407d8b0215f203bc3c303e101ce294827b04fa061a038c2e718f101be17c838a80d315c42374065846a1112030c34706c2195202fc3670d2100463db87c30021013e04282cc809318b43438002808b129448f401d803a055a021c63705be010c5028665133d010e34a869715a62b34330811c808303646e380ef027e146c5c8403f8db239da01ec3430b2500ee08a8226807319e4712403786860a8c17b80a7070500ce2e98842805b1444394401d8af602f410b8219124a10b401a40158682098c1ae833a802705841a68e4e800308a4000401189820c32006c0a3053d001e33b80d080071b6459d40018006315c0008c4f00222d0c020800c8007138c0064001801a001c608800318a600cc5da800100263154248801517ba00745cd84e304c2315c21c8485037200e403e871f17f234fc04a401d88c60a6a00ac4eb0019004e00680b700222d0c2058033176a00ec03986f51a9e003401b8296801b001c6088143002231440018c5300662ed45a1803b007e00cc5da800d17ba03d40018c5318a20e8c24180071822020c200812d18b2007462b81b905221c7c393879d0f32106c1f7861b188100460038159182100365ee800d008a3152006c4390006314c0038c11000210fc21d8b9b189e01541288d2d049e05e45fc81b100662ed407a8c51000e30440018c53001a1c7c6ac8d3f06e2059415284fd18ae070c27f84a118b20ab41598c4905123112006c1b100660a5c5da400780662ed40008007035e004462a800d0aba2e6c0098c4f002a10e456c817903b61cfc6ac802d007a025a016c01118aa004c62780150006314c1d38090802b00545ee802d09d600f60088c51007a051c200403d8006314c1d18d690022116c62a402d8022001c62a855d0006314c3d68cdc802b00cc5da8007002231542ae800318a6121425789650f59004e008800d1736001c62a855d0006314c0408560802300cc5da8013189e01240018c5300222f7400a8b4309d631446d0803e802b03a4008c00318a600cc5da82e5005a2d0c00a8010805b33a437d8033176a004c6278049000201bc0398cc91b41004e00381af00662ed401e801317ba0b946ac8ce90e7e1bec01682a503b20dcc40e8b43008601c2016c0070026)) (q (ReplayFast.packedGroup 6 0x7bc11c8617016101fe005824903b215ac008823d03f600340f6867303de07fc20a807f03aa0bcc5f18cf080ff07fc20a853d001609242b58673068a1a14049865b05de140419c87c9069a20943c94011801a065403f86da801b07bc00582490ce607b40b0800d117200440ec856b0a7a1a540ea81e50d0a0bc42608d091435024e0ff841501fe009e26081e4802322e428f81ed02c21a540058027047200442648617014500460058027047207b40b082490ce60d340da400d80160924008800d03da1a5428f86731dfd0036008816103da2edc049840d03b2183c0f9800c802307b40ff81e50a3e0042062c06d040d028e2e181b0812710545db88b314f5005600a83b1049a0216041815080ff079c2f040698a6a02a407c81590bc200541d8806301b609e413e402784ce183c0548535032a368c36d81910441002e0138085001601a40f681ff03b2079420a823f00fe14f40f74087868a0cf419d81cf05d901a60058069068a093c36d822a80d3002c0348159049e0a6400a83b10107096412d85a880ff01dc0498b4100fd01a6034868d05060912034c0850afe01a46028a57010a009c0ec80e5010607fa034c085047e01a4122800b004e076405183b9010d028e11f84b303b207fc0f2841500ee327c051812904fd01a6013800b0b3a08b445c867703b2021407281ff03da105403481c51db5028e20a832d193e09fc24d811c810f07fc20a807f0f461f040f681ef195a0792041c25702c20802005c613001605a412786890222337a005c3451172021401380e501e20444043813300161a2c1798e9509ee19240b182570106091418385fb02de1f7416540838c2e07ec33b869d03b1002e1948133068a03c408880870c2602140fd88b90cee009c0ec800b018e035c06c829d0546095c0518083048a1af40ff4083810a1a1c18385fb1bae241a005c133068a184c041800b0545020e30980f1022204cc0628027010a09fc1a28087013a12e406d816b047e0a34646400b868a184c09980f1022203140b38027010a22e40ec80e5059e002c0688143069a020c33188fc828707ec34b812f0411020e04286d30dae020c2b681a9060d0346099866b11f903161a280c504d60db414e80d10582199c36b413381e20d14042802703b222e4072813304d62e440a141338432085c1a280f10222021c45c802703b2021407281330af2050c17981968287082c0fd869714da0752099c217041603c404281fb004e076434b88b901ca08ec0998261028504ce179813284c30ca4122800103a9021e3098087017e032c3228bab05d5044629c88b90cee009c0ec811118ce0792088c08503fd03c645c802703b20214072834502b2093c349822b0532097413086c70d861afc497833b0672095c131866d05de19ac06d827b013a1034741889f0346241c0788111048a082c18085711b950a661278159068a09f40e48151011619a41d9861301e6156c143859884fb0564127827c84a7035c06380cd04a50a5e2ad88fc852710540ff421f843e10420f8cb1d03e22efa148c45103fd0a3664884fd18050a0e141804c83f7147c29181fa851709340f5815083e30ff40f842838b9207c2140c4f90ab109fe27c843282a314540a8427d8a2e054213dc51902a109e6210815084ef10a40a84275885605420b9c17302a109ce216815084df10940a842618aa6054212ec55102a1096e2a5815084b3153c0a8417582ea054212ac4cd02a109462678150849f14cc0a8424d898e054209ac6771239049e164812681c70d0407140d186860342092c135024900661a380188067252c01940918742024211ac3430cad08864988468822f253408b40698ae21a0c34a8069082a13043f488bd0fde3ada100c5230c55052e259823f046a052a009c31b0026251a0ebc1d7040107e6208820483af07ec0fc84ef05e61a4c7278bd70b1e0d340eb41eb8a9a05420c2c5df01f60d34179833d0d42328c0b0873903d608840c241d7840207ec4a381f880df0d0c037418783ae061a125c4c10a422eba0a7c14f110109260a78ac480e3053c0384143829e050a073c14f01cd010e0a780428183053c0604245829e2b2a121c14f18dd09060a7863c847f053c2b9423d829e0f7a05ac14f016908e60a78602846f053c2e34235829e0fb2117c14f05bd08b60a78322844b053c1124221829e256210fc14f1e2108760a78638842b053c42e4209829e2812103c14f148508160a789be8403053c4fc41ff829e29920fdc14f14a907e60a7887a83eb053c44241ef829e2ada0f6c14f15a507ae0a7886c83cb053c54741dd829e1ee20edc7c119560d3c3f940e5829e03920ecc14f159907560a789f283a3053c49e41cb87e2107c1db41c9879605420aec2f302b9071629e8a7a8387045443c418d82ba0e5c05e85e3068602f4133818c809f248c02741ad83aa05420b8c171035906fe08f852e8377144c0a841b9893e2f9a0dbc6950902380c303418780e60a040c340738d3e09fc67d87350e6e340c3c2830300e60dea0dac6950a3e14f42ea87730c9e1f043f8400d82da099c03e80bd0bf200342c088ac836319dc3b941af82c2095c15440b7814a02da095c3431722059a092c61306860bcc10b82651e42301409240ab825602aa09bc12b026d01160958044816f04ac05b40b3825602ca0d6c12b0b09) (ReplayFast.packedGroup 6 0xc006802705020d7c2a48120804f000c005801f00460d140128011033e01440878027020e000c005801f00462514197834500a2009404a81ab070a1a341114027868a002c0018025003e008c00881a1033e014401380e1021e0ce41c9866b05f604ec0488222804f002c0018025003e008c06d831f03c50096015801e801b000c127800d011602fc06480cb019a16a413e400d868a093c0b280030016007c011800d04ea09f413d84a10c7d008e1a2826b067a0cec335891a801b093c005801f001a0d140878023033e01442a38035067a0724128827b0be613940c040238db600460f081e88007000c014400d84aa09cc13d40038d120034005801f000620dc11b80b502f6004436286c7108a2e64199802280230f841a2801f0af600440b18339066e09ac1368025020a166406d80a5013e04da008c2f9002200961e983d50529004617c82fb07c20d1400f857b0b3203a40088335016d00461a2801f0af6041409e84ba8007000c00885c100161652001c003007e002c1a2801f004a103434c80fb0bbe0034350876f004e0ce41a68049177a1b140bd81d503de01c429f81d1042a08240f288b903fe34ec75c812f008e044c10682d3081d012634c8058804f0d1400585df01f6009c0248689003e09b4199869910221f240b085030a721b5c36986a70bde19f40b186350c6609ac1a2800d0bbe075407d86a10ede19f40be8295013222e40358d3a80930094206800b0d3203ec006801f04be0122001c00b05ce0d14344800b06c2000c66f84dd02fd0096012800b004e1a64008834501f6177c006801f0bae1a84408876f0f92141c0b0810f06760cf410182ef0cd601d42fb86330d8a05ec21788b900920ea449b402580161a6407d85df003e00942c380cf1a361e2c3d286430b3208fc1dc844b03fd00962ef800b004e0d1407d84810a721a6440887c90a0e0584011868904d6022400f80250cd60cbc2a385f50da618cc35384c500a101665cc80498492075445c821114d900961a280fb0016009c34c85df10221f24283816106720d3424085390d12337c34c81d10412177c07d87ed0f0222dc02640238d1200440058345003e09b41358089102a17cc36b86cf06de0cbc35381a7004a10bc011819d050e04c406740258846036c04f84c50341008e673818114550046067800b003e242c136862d061e0124344800d120e052c1d7801f0b02094c57c83450a6a063c1ea89eb0262348410d400d80160dac006801f0b760d14193400d868a002c564815909ee09ac0b0801f0a72004403382370019004605a800d80da0792005c00b049200340108011068a2b240b0815909ee095c01180690c2e192429c85ff00f5008e006801109ee09941318257068a0bcc345811706d600842eb800b0c2a02a429a81010156008c06e40118042175c006801106c20db40128615015214d40c486c100ba056419983311b4602ac06c813f00b1017601283450a6a02a422c85e080b301646c94025801a002c010802500530564127828a804b092407d86970ce617fc40887bd039a0fec0f24011801a00a40058249004217fc012825704c6099400882890046018c02e853900de05840ac807b80da0804103406f868a00340128011125e095c131828904ca008c031805d01f6002c12480210ad617fc339806f05263b8a037c24f04ba03b2031c68900190176012825704c60994008828900460034369805d0dad008e006892f00160924010868901f6008c0a286d68047062403185e1004605b427881be80c703ac0314011804a0994131892f0042175c006806f0c2a02a422a80110d12021c03f855500f61422043c53501521854132892f068a1784091833501560a5203dc4f500f6364c018805880ff1594131892f00fe05ac2d08af480ff0d1419c86670dae077c2c140118a6a18541328263125e0d140ac83390bc2067417d807b00c60042037c02504c6095c4978021001a22e40058249068a01bc2ff869715ea0f9407d850903d61a9404e82a3041629b461e8415040901be01282570016092401086170ad617fc33980fb09a901760058249004217fc2b5802504ae185c0068673068a1a9c3618069067219b402e815080d3002c12480210bfe15ac339815900bb07ec26a402580160924010856b0bfe00341a2833b066e05840ac8667004a368c02e86a500dd017636986d10a72185c22880c4804b0d1419b8667067605640b0800b049200842b5800d004a1a9430a86d30da214e430b8290804b0094650800d068a0cdc33586670cda002c02e83291c76059c5758d9f0316008c29b815e80bb0b0414285c080430034005868103b1005602e88b8802307240a8825501e500361a2800d02b2004430a80a9032a1b6c1c8864500d10046006824f02b20054006824f02b20d1401086db02ee004419d833904c60a3c33681a104f6054424c84c48023002c1248011047a0034127815903da0d141a6807f04ca0a3c19781a1034608d40e0809304fa09ec72a825504a2021a049c1d9081a3adc122868f034e13ec21881c9010f047c673407f869a07641278159068a0cf433686670cd60bcc13d8151081a3a0c0438bbd1d6e0b242df8244802300341278159068a099c19080b30676022c13a80fd0db500360f68695001609243398345001a004403f826717ae0cec335834d106a))) (q (q (ReplayFast.packedGroup 6 0x60c0ea8233064d000600f800d01ee013c0f981d903da07bc00680c1117207d40f288370bfa07541788685000215e4346812d107a050404b87670eda0ee40ad801319561f642cd8641002e0934346869f0032052429c86b70abe185c2ed8147120e2c6200cc24d07e6138c2ad810b02a1005e0f88b1d09d6051c0e9815e800307b41a1800d018217f431d8225048a075402680df045200040aa8bb8801b17f40024003803e000c006800b01ed003600581d9002e006406083430f6a095c1b5800b1172003417486890886185c0f586d68033002c45c800d05d2076434b80270016030200bc8b90cee002c0ec8697001a006420a802903ae005a00cc00b001a0ba400c83430d2606bc3da4019801622e434b8014802f0ba4006802903f1000e00b8699001a183c00188b9003219dc17486a10f0e07d4104811903c9005e00b86808033183c032801902d1005e491857b002d003641b823903ba02d42bd800d002f02f44928273052d003605a800b001a1db43de873703ca13040ff80b503ba08e434f80c109b2112403080e6801b1a2405a81dd0472003445c400f8012003c0b980d70186038c33680d5010a0024007835f068605cc19d8a5704ce163c45c800b02b6077400a400f8012002c1a1800f05c2098c3928c051c0a163c0ee80151171003e007866b0012005c2cb83970046006c0ee4017801e006c392858f03ba005a011c00f0b1e005a00dc00f0cda00240ad801b04de09ec0dd8335185a020a00dc15b0326185417d866d0686151c01b80a70b2e0a8413c833504f5005e17988b90016005617481d501821042007c0091172002c174834303da1a5400781d903ea07bc00a8249002e07741ee81350fd6208455280130489005e309834302b6190c11580170322165c1ac8e4d04f2099414481750a76143200bc15b06860a8c01b80a102ea094406d827904f5005645c800b03ea076434a85ff03ca084c0264013849a00e2007c00b0686183c0f98267107639840a682e3070206441c3803302b6034c3758247009900260058013004a0bcc5eb8009029a003c08180570045003e009800906fe099c1a1802517221a441798bd71cf2183c01a800b002a0c4c06c8945005a003c0ae4015802600241bf8267068600945c88aeb002a367c0af4015802600240a6837f004a0bcc5eb834304ce39e4348860f006a002c084831d119e008c02d8041008e0634007c5810b810026009802505e62f5c1338343172239e4348860f005600d4124800b011a005445c800f0036012c05380550136233c11c836700be194c0fb82750cd20b3c2fc81bb092a002400b818508d62bfc57b8ae915fa06cc57d400f8016004c012801505e62f5c13383431722183c0158023021a04240b88081001d008e1798bd704ce0d0c5c88e790c1e00ac1c2807d001e00b40b84015802600941798bd704ce0d0c5c8860f0056002c00a801b006205d401780ad018e008a017c0130c1e00ac012801505e62f5c08686910622099c050836700be108c0dc85f8802b099c0058343002a00bc0fe861c802b0bcc13386910626183c0c6838500a604aa009c035043a163c1248673001607d410480151172090c00981ee802b00d410e800b05d2092410481ed002a075201ac8b9001619dc174803503b2163c01281e5007e1fb43b988210fca002c0fa81ed067e00ec01e820b07720c1c122403f804a00d40ee803f024a0d0c49d82f3008a15e411840459012065a01fc0350412002c12181e505d20d3401f822f06f100fe0f687810efe1da43db8cab01ea0bfc614820b0ca20ee435c8307045900d6027801d004b07b445c800b03ea090c10481d50dde07ba00fc035004a007a01ac04911720ba412181e503a207d40ea82f1006a082469d876d0e6e07bc11786ef030e046c03981ed0d3207fc0ad8044806b07bc02481d503ca22e412182e91a76340c0288059007e025c01a403f917201240ea824303ca025c01f40598cee104409c8695006a07b2028c04903aa22e412182e901de163c10f404983e622e406081d1009a082410783030ed21e041178da8808f056c13b846c808b079408a82e912123bec34c8697049a07ac14581bb03b2058413b82c5011e07fa01fc5fd046e02d42bd81ad04ee056c12c825b1caa097c213868d008900d60f5844c8053070c103402788220752012c0cf0c160012004c0090a3a29ec0a78241044d00362bd818d0f76055a004c6ab000b22e401280270a6a00140b0800d03ca0024001801103da01340ea81ef173e321c134400783aa001c0264027809a002c05a800d00120794290869900220754003c0071171009610488b90022009400681d506a20bc43c1804c804b000c0f6400d83ca0044012800d117100960f98208804710bc4a2401180160742006c2f3068a00241b985210d3200340a9804c801b000c30481ff0db605ea004c15900190016001800b003e0d140878025000a031c0f380511b5a002404a856f070a072c1e985c0800b000c52b800b003e008c1a2810f001a00940bc80110342014401384b7000a030c04f842f0b0e0ebc0148339067a06642f881a503360914093823f01722f646014029868a002c0018025003e008c00881a100a2009c25b8005001a027c21783af0766030c140819f0cce16da002c345021e001405780e305f603a2013c3450016) (ReplayFast.packedGroup 3 0x52003c1e503fe14ac000800303da1a5400481d103e6001a004c8b9003e002c0fa820905d200041218efb001207bc02180e718760b3c046816106fe1a4c0ec8697004d001603c80048017002c00f4001800202d400081dd0472007400085fd03fe07940ea807711720bc40a080168003004c00082490bfe079411b80bb1172008400681f5057a0752009c001049217fc0ec85fd1172079411b80bb0026005e00281f48027071c0de400d83e60022000c8b903ca004c00f8001001a090c10481f5001207bc00b81610d26025c0ea40179876092c39a4013803e0d0c000800d048607d434f815b049a0024117828b02c2)) (q (ReplayFast.packedGroup 2 0x1400081ed01ee007a000c69503ca19d407d800103de1dcc3e086b300120d0400f800d03aa1a14003853d098232b413481db081a05841778321036e0762003c6b3003e00340ea80fb03ca19d400086950d421dbc0018005106e003c10588b9018237b2001c00704e2000c0f68695002222e4004800103e6) (ReplayFast.packedGroup 0 0x90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27554 : (runProg 6 (evenMask 217) (s27554,get4 s27554 0) p27554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h8 h28 h30 h52 h56 h64 h76 h84 h90 h93 h107 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27554 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5647 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z7356 u28 28),Z1825,Z1825⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5040 u112 112) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R Z5775 u106 106),Z1095,Z1095⟩,⟨(R u7 Z1987 7),(R Z7735 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z415 65),Z5262,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),Z6578,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2316,Z3372⟩,⟨⟨Z663,(R Z5391 u90 90),Z663,Z663⟩,⟨Z1637,(R Z6891 u28 28),Z1637,Z1637⟩,(R u121 Z2544 121),Z3615⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5685 u100 100) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,(R Z7447 u28 28),Z1899,Z1899⟩,Z2842⟩,⟨⟨Z289,(R (R (R Z5099 u56 56) u84 84) u120 120),Z289,Z289⟩,⟨Z1127,Z5824,Z1127,Z1127⟩,(R u71 Z2023 71),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5290 u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1390,Z6740,Z1390,Z1390⟩,(R u62 Z2354 62),Z3425⟩,⟨⟨Z702,(R (R (R Z5416 u56 56) u90 90) u120 120),Z702,Z702⟩,⟨(R u1 Z1669 1),Z6986,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u52 Z2620 52),Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4321 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R (R Z5714 u56 56) u106 106) u120 120),Z969,Z969⟩,⟨Z1931,Z7546,Z1931,Z1931⟩,(R Z2875 u120 120)⟩,⟨⟨(R u71 Z319 71),(R (R Z5174 u84 84) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5858 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2089 57),Z3244⟩,⟨⟨(R u76 Z578 76),(R (R Z5315 u90 90) u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6800,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2411,Z3472⟩,⟨⟨(R u71 Z739 71),Z5463,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,(R Z7131 u28 28),Z1720,Z1720⟩,(R u52 Z2668 52),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4724 u56 56) u120 120) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5748 u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1960,Z7618,Z1960,Z1960⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5206 u90 90) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R Z6131 u28 28),Z1210,Z1210⟩,(R u108 (R u107 Z2219 107) 108),Z3319⟩,⟨⟨Z599,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z599,Z599⟩,⟨(R u93 Z1583 93),Z6856,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2477 u44 44) u64 64),Z3546⟩,⟨⟨Z787,(R (R (R Z5491 u56 56) u112 112) u120 120),Z787,Z787⟩,⟨Z1768,Z7222,Z1768,Z1768⟩,Z2735,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z5655 u100 100),Z859,Z859⟩,⟨(R u52 Z1834 52),Z7378,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5062 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z7748 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u65 Z424 65),Z5267,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z6718,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2325,Z3378⟩,⟨⟨Z679,(R Z5396 u90 90),Z679,Z679⟩,⟨Z1642,Z6895,Z1642,Z1642⟩,(R u121 Z2551 121),Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3931,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R (R Z5699 u56 56) u100 100) u120 120),Z926,Z926⟩,⟨Z1905,Z7468,Z1905,Z1905⟩,(R Z2849 u56 56)⟩,⟨⟨Z293,(R (R Z5141 u84 84) u112 112),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5834,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2041,(R u126 Z3203 126)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6749,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u62 Z2364 62),Z3441⟩,⟨⟨(R u7 Z707 7),(R Z5446 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z7016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2652,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z5728,Z976,Z976⟩,⟨Z1943,(R Z7578 u28 28),Z1943,Z1943⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z324 71),(R Z5182 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5863 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3254⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5320 u90 90) u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 Z1542 126),Z6813,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2427 u43 43),Z3501⟩,⟨⟨(R u71 Z746 71),(R Z5468 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z7147,Z1729,Z1729⟩,(R u52 Z2676 52),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5761 u106 106) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1968,Z7654,Z1968,Z1968⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),Z5214,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6311 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u108 (R u107 Z2223 107) 108),Z3326⟩,⟨⟨(R Z625 u29 29),(R (R Z5366 u90 90) u112 112),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),Z6866,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u57 Z2509 57),Z3564⟩,⟨⟨Z798,Z5498,Z798,Z798⟩,⟨Z1788,Z7259,Z1788,Z1788⟩,Z2744,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R (R Z5665 u100 100) u106 106) u112 112),Z877,Z877⟩,⟨Z1874,(R Z7413 u28 28),Z1874,Z1874⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z268 u8 8),(R (R Z5071 u84 84) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1114,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z7760 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z440,(R Z5273 u106 106),Z440,Z440⟩,⟨Z1373,Z6726,Z1373,Z1373⟩,Z2339,Z3385⟩,⟨⟨Z689,(R Z5404 u90 90),Z689,Z689⟩,⟨Z1652,Z6911,Z1652,Z1652⟩,Z2596,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z943,Z943⟩,⟨Z1920,Z7478,Z1920,Z1920⟩,Z2864⟩,⟨⟨Z298,(R (R Z5151 u84 84) u106 106),Z298,Z298⟩,⟨(R u7 Z1143 7),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2055 u8 8) u56 56),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5300 u56 56) u120 120),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u93 Z1485 93),Z6772,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u126 Z2382 126),Z3447⟩,⟨⟨(R u7 Z716 7),(R (R Z5452 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z7076,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4643 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 Z983 52),(R Z5734 u112 112),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1950,(R Z7590 u28 28),Z1950,Z1950⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1183,(R Z5871 u124 124),Z1183,Z1183⟩,Z2145,(R Z3259 u125 125)⟩,⟨⟨(R u76 Z586 76),(R (R Z5325 u90 90) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1560,Z6832,Z1560,Z1560⟩,Z2441,Z3517⟩,⟨⟨Z754,(R Z5472 u106 106),Z754,Z754⟩,⟨Z1736,Z7160,Z1736,Z1736⟩,(R u52 Z2686 52),Z3756⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4995 u100 100) u112 112),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1076,(R (R (R Z5765 u56 56) u106 106) u120 120),Z1076,Z1076⟩,⟨Z1973,Z7673,Z1973,Z1973⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z386,(R (R Z5219 u56 56) u120 120),Z386,Z386⟩,⟨(R u57 Z1239 57),(R Z6411 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2232 107),Z3339⟩,⟨⟨(R u93 Z635 93),(R Z5372 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1604,Z6873,Z1604,Z1604⟩,(R u57 Z2518 57),Z3574⟩,⟨⟨(R u1 Z814 1),Z5505,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1802 107),Z7286,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2761,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R (R Z5670 u100 100) u106 106) u124 124),Z909,Z909⟩,⟨Z1893,Z7428,Z1893,Z1893⟩,Z2836⟩,⟨⟨Z284,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z284,Z284⟩,⟨Z1119,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z7782,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z461 u12 12),(R Z5285 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1381,Z6736,Z1381,Z1381⟩,(R Z2346 u125 125),Z3412⟩,⟨⟨Z696,(R (R (R Z5412 u56 56) u90 90) u120 120),Z696,Z696⟩,⟨Z1657,Z6940,Z1657,Z1657⟩,Z2611,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4237,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z5710 u106 106) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z7512 u28 28),Z1924,Z1924⟩,Z2869⟩,⟨⟨(R u7 Z315 7),(R (R Z5156 u84 84) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5851 u56 56) u112 112) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2080 u112 112) u120 120),(R Z3233 u64 64)⟩,⟨⟨(R u76 Z574 76),(R Z5308 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6787,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2401,Z3458⟩,⟨⟨(R u7 Z723 7),(R Z5457 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z7106,Z1712,Z1712⟩,(R Z2662 u116 116),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,(R Z5741 u124 124),Z1024,Z1024⟩,⟨Z1955,(R Z7596 u28 28),Z1955,Z1955⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5201 u90 90) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u8 8),Z6007,(R Z1203 u8 8),(R Z1203 u8 8)⟩,Z2161,(R u126 Z3294 126)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5350 u90 90) u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1579 u29 29),(R Z6843 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2451 u112 112),Z3524⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5485 u56 56) u120 120),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7197,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z2722,Z3762⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5009 u56 56) u120 120),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1086,(R (R Z5770 u106 106) u112 112),Z1086,Z1086⟩,⟨Z1977,(R Z7694 u28 28),Z1977,Z1977⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6546 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2295,Z3353⟩,⟨⟨Z652,(R (R Z5378 u90 90) u106 106),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6887,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3610⟩,⟨⟨(R u65 Z843 65),(R Z5606 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z7322 u28 28),Z1819,Z1819⟩,(R Z2769 u125 125),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5648 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1828 52),(R Z7357 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5051 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5776 u56 56) u106 106) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z7741 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z418 65),Z5264,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6606,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2318,Z3373⟩,⟨⟨(R Z675 u30 30),(R Z5392 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1639,Z6892,Z1639,Z1639⟩,(R u121 Z2547 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1900,Z7454,Z1900,Z1900⟩,Z2843⟩,⟨⟨Z290,(R (R Z5100 u84 84) u124 124),Z290,Z290⟩,⟨Z1128,(R Z5830 u124 124),Z1128,Z1128⟩,Z2030,(R u126 Z3200 126)⟩,⟨⟨Z493,Z5291,Z493,Z493⟩,⟨Z1391,Z6741,Z1391,Z1391⟩,(R u62 Z2356 62),Z3427⟩,⟨⟨Z703,(R (R Z5417 u90 90) u124 124),Z703,Z703⟩,⟨(R u1 Z1672 1),(R Z6995 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2623 52),Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4323 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R (R Z5715 u106 106) u124 124),Z971,Z971⟩,⟨Z1933,Z7547,Z1933,Z1933⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5859,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2091 57),Z3245⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5316 u90 90),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6808 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2423 u43 43),Z3475⟩,⟨⟨(R u71 Z740 71),(R Z5465 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z7139,Z1723,Z1723⟩,(R u52 Z2670 52),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),Z5749,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1963,Z7636,Z1963,Z1963⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),(R Z5210 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z6269,Z1222,Z1222⟩,(R u108 (R u107 Z2220 107) 108),Z3321⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5361 u90 90) u100 100) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1588,Z6858,Z1588,Z1588⟩,(R Z2478 u64 64),Z3547⟩,⟨⟨(R u76 Z790 76),(R (R Z5492 u112 112) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1771,Z7232,Z1771,Z1771⟩,Z2738,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5656 u100 100) u112 112),Z864,Z864⟩,⟨(R u52 Z1837 52),Z7383,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5066 u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5784 u106 106) u124 124),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z7749 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z430 65),(R Z5269 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z6720,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2332,Z3380⟩,⟨⟨Z680,(R (R Z5397 u90 90) u112 112),Z680,Z680⟩,⟨Z1643,Z6896,Z1643,Z1643⟩,Z2560,Z3627⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3947 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z5701 u100 100),Z935,Z935⟩,⟨Z1911,Z7469,Z1911,Z1911⟩,(R Z2850 u56 56)⟩,⟨⟨Z294,(R (R (R Z5145 u56 56) u84 84) u120 120),Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2052 u8 8),(R u126 Z3207 126)⟩,⟨⟨(R Z519 u43 43),(R (R Z5296 u112 112) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1475 93),Z6757,(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R u62 Z2365 62),Z3443⟩,⟨⟨(R u7 Z710 7),(R (R Z5447 u100 100) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z7017,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2655,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4505 u100 100) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z977 52),(R (R Z5729 u56 56) u120 120),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1945,Z7582,Z1945,Z1945⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3255⟩,⟨⟨(R u76 Z583 76),(R Z5321 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1546 126),Z6822,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u107 Z2438 107),Z3503⟩,⟨⟨(R u71 Z748 71),(R Z5469 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1730,Z7152,Z1730,Z1730⟩,(R u52 Z2680 52),Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4963 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5762 u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1969,Z7661,Z1969,Z1969⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R Z5215 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6322,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u108 (R u107 Z2224 107) 108),Z3328⟩,⟨⟨(R u93 Z628 93),(R Z5369 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1592 93),Z6868,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u57 Z2512 57),Z3566⟩,⟨⟨(R u76 Z801 76),Z5502,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1789 u43 43),Z7266,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2746,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R (R Z5667 u100 100) u106 106),Z879,Z879⟩,⟨Z1876,Z7416,Z1876,Z1876⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1115,(R (R Z5788 u106 106) u124 124),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z7770,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z450,(R (R (R Z5274 u56 56) u106 106) u120 120),Z450,Z450⟩,⟨Z1374,Z6731,Z1374,Z1374⟩,(R Z2342 u125 125),Z3386⟩,⟨⟨Z692,(R (R (R Z5405 u56 56) u90 90) u120 120),Z692,Z692⟩,⟨Z1653,Z6925,Z1653,Z1653⟩,(R Z2607 u116 116),Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4146 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R (R (R Z5706 u56 56) u100 100) u120 120),Z954,Z954⟩,⟨Z1921,(R Z7491 u28 28),Z1921,Z1921⟩,Z2865⟩,⟨⟨(R u7 Z309 7),(R (R Z5152 u84 84) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3211⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5302,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u93 Z1487 93),Z6773,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 Z2384 126),Z3449⟩,⟨⟨(R u7 Z719 7),(R Z5453 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z7089,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z986 52),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1951,(R Z7591 u28 28),Z1951,Z1951⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z329 71),(R Z5197 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R (R (R Z5872 u56 56) u120 120) u124 124),Z1184,Z1184⟩,Z2154,(R Z3260 u125 125)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5326 u90 90),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1563,(R Z6840 u28 28),Z1563,Z1563⟩,Z2443,Z3519⟩,⟨⟨Z758,(R Z5481 u112 112),Z758,Z758⟩,⟨Z1744,Z7182,Z1744,Z1744⟩,(R (R u52 Z2689 52) u56 56),Z3757⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4998 u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1077,(R (R Z5766 u106 106) u124 124),Z1077,Z1077⟩,⟨Z1974,Z7675,Z1974,Z1974⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z387,(R Z5220 u124 124),Z387,Z387⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6425,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u107 Z2233 107),Z3341⟩,⟨⟨(R u93 Z641 93),(R (R Z5374 u90 90) u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,Z6884,Z1606,Z1606⟩,(R u57 Z2521 57),Z3579⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z7300,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2764,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5671 u100 100) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,Z7437,Z1894,Z1894⟩,Z2838⟩,⟨⟨Z285,(R (R Z5087 u84 84) u90 90),Z285,Z285⟩,⟨Z1121,(R (R Z5821 u112 112) u124 124),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z7784,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z462 u12 12),Z5286,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,Z6737,Z1384,Z1384⟩,(R Z2347 u125 125),Z3413⟩,⟨⟨Z699,(R (R Z5413 u90 90) u124 124),Z699,Z699⟩,⟨Z1659,(R Z6961 u28 28),Z1659,Z1659⟩,(R Z2612 u116 116),Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4238,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5711 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,(R Z7525 u28 28),Z1925,Z1925⟩,(R Z2872 u120 120)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5852 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z3234 u64 64)⟩,⟨⟨(R u76 Z575 76),Z5309,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6788,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2403,Z3469⟩,⟨⟨(R u7 Z725 7),Z5460,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z7112,Z1713,Z1713⟩,(R Z2663 u116 116),Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4679,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),(R Z5745 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1956,Z7599,Z1956,Z1956⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z333 71),(R Z5202 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1205 u8 8) u56 56),Z6029,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,(R Z2162 u44 44),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u93 Z1580 93),(R Z6845 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2458,Z3531⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5486 u124 124),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7209,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2723,Z3763⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5010 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1088,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z7698,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R (R Z5256 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6547 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2304,Z3355⟩,⟨⟨Z653,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6888,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2538 121),Z3611⟩,⟨⟨(R u65 Z845 65),(R Z5609 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1821 52),Z7326,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2770 u125 125),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5650 u56 56) u120 120) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1830 52),Z7364,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5780 u56 56) u106 106) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R Z7742 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5265 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6713,Z1341,Z1341⟩,Z2319,Z3375⟩,⟨⟨(R Z677 u30 30),(R Z5393 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1640,Z6893,Z1640,Z1640⟩,(R u121 Z2548 121),Z3618⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z5691 u100 100) u112 112) u124 124),Z917,Z917⟩,⟨Z1902,Z7455,Z1902,Z1902⟩,(R Z2847 u56 56)⟩,⟨⟨Z291,(R (R (R Z5128 u84 84) u100 100) u106 106),Z291,Z291⟩,⟨Z1129,(R (R Z5832 u56 56) u120 120),Z1129,Z1129⟩,Z2032,(R u126 Z3201 126)⟩,⟨⟨(R Z514 u12 12),(R Z5292 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z6742,Z1393,Z1393⟩,(R u62 Z2360 62),Z3428⟩,⟨⟨Z704,Z5437,Z704,Z704⟩,⟨Z1680,Z7003,Z1680,Z1680⟩,Z2632,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4330 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5716 u106 106),Z973,Z973⟩,⟨Z1934,(R Z7568 u28 28),Z1934,Z1934⟩,Z2877⟩,⟨⟨(R u71 Z321 71),(R Z5179 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2093 57),Z3246⟩,⟨⟨(R u76 Z580 76),(R (R Z5317 u90 90) u106 106),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6811,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2425,Z3498⟩,⟨⟨(R u71 Z742 71),(R (R Z5466 u106 106) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z7145,Z1724,Z1724⟩,(R u52 Z2674 52),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4940 u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1965,Z7637,Z1965,Z1965⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),Z5211,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),Z6270,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u108 (R u107 Z2221 107) 108),Z3322⟩,⟨⟨Z621,(R (R Z5363 u90 90) u106 106),Z621,Z621⟩,⟨Z1589,Z6863,Z1589,Z1589⟩,(R (R Z2480 u44 44) u64 64),Z3550⟩,⟨⟨(R u76 Z795 76),(R Z5493 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1777,Z7242,Z1777,Z1777⟩,Z2740,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,(R (R (R Z5660 u56 56) u100 100) u120 120),Z869,Z869⟩,⟨Z1871,Z7404,Z1871,Z1871⟩,(R u126 Z2806 126)⟩,⟨⟨Z247,(R Z5069 u84 84),Z247,Z247⟩,⟨Z1110,(R Z5785 u106 106),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z7754 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5270 u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z6724,Z1369,Z1369⟩,Z2334,Z3382⟩,⟨⟨Z683,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z683,Z683⟩,⟨Z1649,Z6898,Z1649,Z1649⟩,(R u52 Z2576 52),Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3963 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R (R Z5702 u56 56) u100 100) u120 120),Z938,Z938⟩,⟨Z1914,Z7474,Z1914,Z1914⟩,Z2862⟩,⟨⟨Z295,(R (R Z5149 u84 84) u106 106),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5837 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2053 u8 8) u56 56),(R u126 Z3208 126)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5297 u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u93 Z1479 93),Z6758,(R u93 Z1479 93),(R u93 Z1479 93)⟩,(R u62 Z2367 62),Z3445⟩,⟨⟨(R u7 Z713 7),(R Z5450 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z7047,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2656,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4507 u100 100) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z980 52),(R Z5730 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1948,(R Z7588 u28 28),Z1948,Z1948⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2126 121),Z3257⟩,⟨⟨(R u76 Z584 76),(R Z5323 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1553,Z6823,Z1553,Z1553⟩,(R u107 Z2439 107),Z3505⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5470 u56 56) u106 106) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z7153,Z1732,Z1732⟩,(R u52 Z2681 52),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5763 u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1971,Z7667,Z1971,Z1971⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),Z5216,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6409 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u108 (R u107 Z2225 107) 108),Z3331⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1594 93),Z6869,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u57 Z2515 57),Z3569⟩,⟨⟨(R Z808 u112 112),(R (R Z5503 u56 56) u120 120),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1790 u43 43),Z7273,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2757,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R Z5668 u100 100) u106 106),Z882,Z882⟩,⟨Z1879,Z7417,Z1879,Z1879⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z270 u8 8),(R (R Z5080 u84 84) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1116,(R Z5817 u112 112),Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z7776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z459,(R (R Z5275 u106 106) u124 124),Z459,Z459⟩,⟨Z1375,Z6733,Z1375,Z1375⟩,(R Z2344 u125 125),Z3388⟩,⟨⟨Z693,(R Z5407 u90 90),Z693,Z693⟩,⟨Z1654,Z6926,Z1654,Z1654⟩,(R Z2608 u116 116),Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4162 u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R Z5707 u100 100) u124 124),Z958,Z958⟩,⟨Z1922,Z7495,Z1922,Z1922⟩,Z2866⟩,⟨⟨(R u7 Z312 7),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z5848 u112 112) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2078 u100 100) u112 112),Z3231⟩,⟨⟨Z531,(R Z5305 u124 124),Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z6783 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u126 Z2394 126),Z3454⟩,⟨⟨(R u7 Z720 7),(R Z5454 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z7097 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2660 u116 116),Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4665 u112 112) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 Z989 52),(R (R Z5736 u112 112) u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1952,(R Z7592 u28 28),Z1952,Z1952⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z5198 u90 90) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,Z6005,Z1187,Z1187⟩,(R Z2157 u44 44),(R Z3261 u125 125)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5344 u90 90),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1574 u29 29),(R Z6841 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u107 Z2444 107),Z3521⟩,⟨⟨Z768,Z5482,Z768,Z768⟩,⟨Z1757,Z7195,Z1757,Z1757⟩,(R (R u52 Z2691 52) u56 56),Z3758⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1079,(R Z5767 u106 106),Z1079,Z1079⟩,⟨Z1975,(R Z7691 u28 28),Z1975,Z1975⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z389 1),Z5221,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6427,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2234 107),Z3351⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,Z6885,Z1614,Z1614⟩,(R u57 Z2524 57),Z3606⟩,⟨⟨(R u1 Z823 1),(R Z5508 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z7301,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2766 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5683 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,Z7438,Z1897,Z1897⟩,Z2839⟩,⟨⟨Z287,(R (R Z5092 u84 84) u106 106),Z287,Z287⟩,⟨Z1124,(R Z5822 u112 112),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z7786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z467 76),Z5288,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1386,(R Z6738 u28 28),Z1386,Z1386⟩,Z2348,Z3422⟩,⟨⟨Z700,(R Z5414 u90 90),Z700,Z700⟩,⟨(R u1 Z1663 1),Z6965,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4239,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5712 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,Z7533,Z1927,Z1927⟩,(R Z2873 u120 120)⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5170 u84 84) u124 124),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1161 71),(R (R Z5854 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z3235 u64 64)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6796 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2404,Z3470⟩,⟨⟨(R u71 Z733 71),(R (R Z5461 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,Z7122,Z1714,Z1714⟩,(R Z2664 u116 116),Z3713⟩⟩,⟨⟨⟨Z88,(R (R (R Z4721 u56 56) u120 120) u124 124),Z88,Z88⟩,⟨Z1046,Z5746,Z1046,Z1046⟩,⟨Z1957,Z7606,Z1957,Z1957⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z361 71),(R Z5204 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1206 u8 8) u56 56),Z6030,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,(R u108 (R u107 Z2216 107) 108),Z3317⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5355 u90 90) u100 100),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u93 Z1581 93),Z6849,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2463,Z3534⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5487,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7217 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z2725,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1089,Z1089⟩,⟨(R u7 Z1984 7),Z7699,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z402 1),(R Z5258 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6551 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2310,Z3357⟩,⟨⟨Z654,(R (R (R Z5380 u90 90) u106 106) u124 124),Z654,Z654⟩,⟨Z1633,Z6889,Z1633,Z1633⟩,(R u121 Z2541 121),Z3613⟩,⟨⟨(R u65 Z847 65),(R (R Z5615 u106 106) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z7337,Z1822,Z1822⟩,Z2772,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5653 u100 100) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z7371,Z1831,Z1831⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5782 u106 106),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z7743 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z422 65),(R Z5266 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6716,Z1358,Z1358⟩,Z2320,Z3376⟩,⟨⟨(R Z678 u30 30),(R (R Z5395 u90 90) u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1641,Z6894,Z1641,Z1641⟩,(R u121 Z2550 121),Z3619⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R (R Z5695 u56 56) u100 100) u120 120),Z924,Z924⟩,⟨Z1903,Z7461,Z1903,Z1903⟩,(R Z2848 u56 56)⟩,⟨⟨Z292,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5833 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2035,(R u126 Z3202 126)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5294 u112 112),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u76 Z1426 76),Z6743,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u62 Z2362 62),Z3430⟩,⟨⟨Z705,(R Z5443 u100 100),Z705,Z705⟩,⟨(R u65 Z1689 65),Z7010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2651,Z3677⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z974 52),(R Z5725 u112 112),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1937,Z7572,Z1937,Z1937⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5862 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3247⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5319 u90 90),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1541 126),Z6812,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2426 u43 43),Z3500⟩,⟨⟨(R u71 Z745 71),(R Z5467 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z7146,Z1726,Z1726⟩,(R u52 Z2675 52),Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5752 u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1966,(R Z7646 u28 28),Z1966,Z1966⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R Z5212 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6271,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u108 (R u107 Z2222 107) 108),Z3323⟩,⟨⟨(R Z623 u29 29),(R Z5365 u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1590 93),Z6864,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2507,Z3563⟩,⟨⟨(R u76 Z796 76),Z5495,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1787 u43 43),(R Z7251 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2741,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z5662 u100 100),Z875,Z875⟩,⟨Z1873,Z7405,Z1873,Z1873⟩,(R u126 Z2807 126)⟩,⟨⟨Z267,(R (R (R Z5070 u56 56) u84 84) u120 120),Z267,Z267⟩,⟨Z1112,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z7756 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z436,(R Z5271 u106 106),Z436,Z436⟩,⟨Z1372,Z6725,Z1372,Z1372⟩,Z2336,Z3384⟩,⟨⟨Z684,(R (R (R Z5401 u90 90) u112 112) u124 124),Z684,Z684⟩,⟨Z1650,Z6900,Z1650,Z1650⟩,Z2585,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5703 u100 100) u124 124),Z940,Z940⟩,⟨Z1919,Z7476,Z1919,Z1919⟩,Z2863⟩,⟨⟨Z296,(R (R (R Z5150 u84 84) u106 106) u112 112),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5839 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2054 u8 8) u56 56),(R u126 Z3209 126)⟩,⟨⟨(R u76 Z525 76),Z5299,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1484 93),Z6759,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u62 Z2368 62),Z3446⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z7062,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2657,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4641 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z5732 u112 112),Z982,Z982⟩,⟨Z1949,(R Z7589 u28 28),Z1949,Z1949⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z5188 u84 84) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5870 u56 56) u120 120),Z1182,Z1182⟩,(R u121 Z2128 121),(R Z3258 u125 125)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1558,(R Z6829 u28 28),Z1558,Z1558⟩,(R u107 Z2440 107),Z3506⟩,⟨⟨(R u71 Z751 71),(R (R Z5471 u106 106) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z7158,Z1735,Z1735⟩,(R u52 Z2682 52),Z3754⟩⟩,⟨⟨⟨Z141,(R Z4991 u100 100),Z141,Z141⟩,⟨Z1072,(R Z5764 u106 106),Z1072,Z1072⟩,⟨Z1972,Z7668,Z1972,Z1972⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z370 71),Z5218,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z6410 u28 28),Z1235,Z1235⟩,(R u107 Z2226 107),Z3333⟩,⟨⟨Z632,(R (R Z5371 u90 90) u124 124),Z632,Z632⟩,⟨(R u93 Z1595 93),Z6871,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u57 Z2516 57),Z3570⟩,⟨⟨Z811,(R Z5504 u124 124),Z811,Z811⟩,⟨(R Z1791 u43 43),Z7278,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2758,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z897,Z897⟩,⟨Z1885,Z7427,Z1885,Z1885⟩,Z2825⟩,⟨⟨(R Z271 u8 8),(R (R Z5084 u84 84) u90 90),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1118,(R Z5819 u112 112),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z7777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z460,(R Z5276 u106 106),Z460,Z460⟩,⟨Z1376,Z6735,Z1376,Z1376⟩,(R Z2345 u125 125),Z3390⟩,⟨⟨Z695,(R (R Z5410 u90 90) u124 124),Z695,Z695⟩,⟨Z1656,Z6939,Z1656,Z1656⟩,(R Z2610 u116 116),Z3649⟩⟩,⟨⟨⟨Z35,(R (R (R Z4180 u56 56) u84 84) u120 120),Z35,Z35⟩,⟨Z961,(R Z5709 u106 106),Z961,Z961⟩,⟨Z1923,Z7506,Z1923,Z1923⟩,Z2868⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2079 u100 100) u120 120),(R Z3232 u64 64)⟩,⟨⟨(R u76 Z573 76),(R (R Z5307 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6786,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R (R Z2396 u106 106) u112 112),Z3456⟩,⟨⟨(R u7 Z722 7),Z5456,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z7101,Z1706,Z1706⟩,(R Z2661 u116 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4667 u112 112) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5739,Z1023,Z1023⟩,⟨Z1954,(R Z7594 u28 28),Z1954,Z1954⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z331 71),(R Z5200 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,Z6006,Z1193,Z1193⟩,(R Z2159 u44 44),(R Z3263 u125 125)⟩,⟨⟨(R u76 Z589 76),(R Z5346 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1578,(R Z6842 u28 28),Z1578,Z1578⟩,(R u107 Z2446 107),Z3522⟩,⟨⟨Z774,Z5484,Z774,Z774⟩,⟨(R (R Z1759 u100 100) u106 106),Z7196,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z2719,Z3759⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5005 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1082,(R (R Z5768 u106 106) u112 112),Z1082,Z1082⟩,⟨Z1976,(R Z7692 u28 28),Z1976,Z1976⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z392 1),(R Z5245 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z6539 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2241 107),Z3352⟩,⟨⟨Z647,(R (R Z5376 u90 90) u106 106),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6886,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2525 57),Z3609⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),Z7314,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2767 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5684 u56 56) u100 100) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,(R Z7446 u28 28),Z1898,Z1898⟩,Z2840⟩,⟨⟨Z288,(R Z5096 u84 84),Z288,Z288⟩,⟨Z1126,Z5823,Z1126,Z1126⟩,⟨(R u71 Z2022 71),Z7803,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z477 76),(R (R Z5289 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1389,Z6739,Z1389,Z1389⟩,(R u62 Z2351 62),Z3424⟩,⟨⟨Z701,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z701,Z701⟩,⟨(R u1 Z1666 1),Z6976,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2619 52),Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4248 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5713 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z7540,Z1928,Z1928⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z318 71),(R (R Z5172 u84 84) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5857 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2083,Z3243⟩,⟨⟨(R u76 Z577 76),(R Z5312 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6799,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2405,Z3471⟩,⟨⟨(R u71 Z736 71),(R Z5462 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1717,(R Z7130 u28 28),Z1717,Z1717⟩,Z2665,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z5747 u56 56) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1959,Z7613,Z1959,Z1959⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u8 8) u56 56),Z6031,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,(R u108 (R u107 Z2217 107) 108),Z3318⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1582 93),Z6850,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2475 u44 44) u64 64),Z3545⟩,⟨⟨(R u76 Z785 76),(R Z5488 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,Z7221,Z1765,Z1765⟩,Z2731,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R (R Z5773 u106 106) u112 112),Z1092,Z1092⟩,⟨(R u7 Z1986 7),Z7713,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z405 1),(R Z5261 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6559 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2313,Z3359⟩,⟨⟨Z657,(R (R Z5390 u90 90) u112 112),Z657,Z657⟩,⟨Z1634,Z6890,Z1634,Z1634⟩,(R u121 Z2542 121),Z3614⟩,⟨⟨(R u65 Z849 65),Z5639,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1824 52),Z7347,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u62 Z2777 62),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27554 ok27554)
