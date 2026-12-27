import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s25816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026937269984591883) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 9371954912317672259668) (lf 97318390292645) (lf 97318390292645)) (lf 16040714443) (lf 2040053)) (node (node (lf 1302667) (lf 1144034160575987752) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 7231844329804901122060) (lf 105015777091763) (lf 105015777091763)) (lf 16711950489) (lf 3195139)) (node (node (lf 12416393365) (lf 119859653066816) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117023) (lf 828759099197227040) (lf 140200686117023) (lf 140200686117023)) (lf 53332690051105) (lf 3547567)) (node (node (lf 2617548835) (lf 9371954895824997842998) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 15973761194) (lf 3449251))) (node (node (node (lf 1597603) (lf 105563317338136) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 1103472079396962336) (lf 4228259887) (lf 4228259887)) (lf 123709085556881) (lf 2023655)) (node (node (lf 14026940557) (lf 8264961094718503436332) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 7453376395475658784780) (lf 136352328261814) (lf 136352328261814)) (lf 999920078253867162) (lf 3293455)) (node (node (lf 2214813709) (lf 123158993305676) (lf 2214813709) (lf 2214813709)) (node (lf 175926223028272) (lf 7674701308757696561188) (lf 175926223028272) (lf 175926223028272)) (lf 9445746397716005126304) (lf 3178833)) (node (node (lf 55528357437477) (lf 1026926274868215872) (lf 55528357437477) (lf 55528357437477)) (lf 13893214411) (lf 1958095) (lf 3441023))) (node (node (node (lf 188423) (lf 8412634115505134338072) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 104465953677374) (lf 16040452263) (lf 16040452263)) (lf 14698569923) (lf 1711434936395595868)) (node (node (lf 14161240211) (lf 9371864818334892130348) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 7010501419716539875348) (lf 105015911211163) (lf 105015911211163)) (lf 14832853205) (lf 3260711)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 936849889374634032) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13134604257418382426148) (lf 3277151)) (node (node (lf 126456052375714) (lf 954875276826345544) (lf 126456052375714) (lf 126456052375714)) (lf 100344827939109294114947084) (lf 2105553) (lf 12886040640))) (node (node (node (lf 1663115) (lf 15301640232) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 7305577262904345001996) (lf 1466419) (lf 1466419)) (lf 2023647) (lf 140203773386943)) (node (node (lf 12282175639) (lf 126456051843126) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956087) (lf 936849887629803542) (lf 69823350956087) (lf 69823350956087)) (lf 15101321435) (lf 3408183)) (node (node (lf 6509830169) (lf 8412580088802280210486) (lf 6509830169) (lf 6509830169)) (lf 55531042054213) (lf 16040911015) (lf 3359079)) (node (node (lf 11745452195) (lf 1117018059967332424) (lf 11745452195) (lf 11745452195)) (lf 990906280989720716) (lf 679987) (lf 15301959780)))) (node (node (node (node (lf 548875) (lf 1144039658134208523) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 8486511200076538052698) (lf 95119232770189) (lf 95119232770189)) (lf 1712209) (lf 8523817079)) (node (node (lf 1695903) (lf 11543314476) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 828752500785184780) (lf 105015777091735) (lf 105015777091735)) (lf 104576584825608357357961290) (lf 3449251)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 909828290536620064) (lf 140200551866543) (lf 140200551866543)) (lf 12986944728738600452128) (lf 3211591)) (node (node (lf 11208532131) (lf 8265006138411358617658) (lf 11208532131) (lf 11208532131)) (lf 12027736546106338197510) (lf 7315693645) (lf 3187075))) (node (node (node (lf 4630618117) (lf 119856968712216) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 1103473179177041956) (lf 7449468971) (lf 7449468971)) (lf 1728595) (lf 206716307161204)) (node (node (lf 11879587985) (lf 7527136367765052981292) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261784) (lf 5903651739295679725588) (lf 136352328261784) (lf 136352328261784)) (lf 1810525) (lf 3227927)) (node (node (lf 1279072873855795220) (lf 139651667968076) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 106115691421873) (lf 828755801064947750) (lf 106115691421873) (lf 106115691421873)) (lf 1876195) (lf 3375445)) (node (node (lf 125355869642914) (lf 7822338327135587500096) (lf 125355869642914) (lf 125355869642914)) (lf 14698537163) (lf 17114718383) (lf 10201686040))) (node (node (node (lf 10201727108) (lf 9371954879332323426328) (lf 10201727108) (lf 10201727108)) (node (lf 35737416605737) (lf 134705074077790) (lf 35737416605737) (lf 35737416605737)) (lf 12544308438262509879364) (lf 2007261)) (node (node (lf 83572884127876) (lf 8265123224305089069100) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 828753600833699860) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832804045) (lf 3457321)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 936853188446388286) (lf 13356277955) (lf 13356277955)) (lf 15369789605) (lf 3375457)) (node (node (lf 1333091880732508196) (lf 1117004865827602504) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 121510062301387) (lf 140753461969072) (lf 13690830859))) (node (node (node (lf 112709673787525) (lf 1026920777309929512) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388643) (lf 8781316788803793485836) (lf 12282388643) (lf 12282388643)) (lf 14161600663) (lf 1153061708313116862)) (node (node (lf 1253401) (lf 12482838586) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 7305631313796454940698) (lf 69823216705583) (lf 69823216705583)) (lf 17114603743) (lf 3391803)) (node (node (lf 53330676293657) (lf 981884780365283382) (lf 53330676293657) (lf 53330676293657)) (lf 117111747289283) (lf 127008828350631) (lf 3309933)) (node (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (lf 7449747535) (lf 2007251) (lf 16644137080)))) (node (node (node (node (lf 1138821) (lf 94568200896536) (lf 1138821) (lf 1138821)) (node (lf 846773498580123812) (lf 1103463281961631756) (lf 846773498580123812) (lf 846773498580123812)) (lf 101553310987325458780586000) (lf 8523800631)) (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 7453232280287582666764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610379350219) (lf 3178765)) (node (node (lf 120407194820755) (lf 14630469704) (lf 120407194820755) (lf 120407194820755)) (node (lf 7084410014100092207262) (lf 7674593222366639472676) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101321425) (lf 3342663)) (node (node (lf 11476983971) (lf 8265096210403906191418) (lf 11476983971) (lf 11476983971)) (lf 1477224663142154308) (lf 1957999) (lf 3416479))) (node (node (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (node (lf 11879702699) (lf 1103496268921569316) (lf 11879702699) (lf 11879702699)) (lf 6107586627) (lf 2040055)) (node (node (lf 1812127763) (lf 9371810775139363586092) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 7305604288900155785236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 761947) (lf 3244315)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 891813892429758502) (lf 106115557105825) (lf 106115557105825)) (lf 15504007363) (lf 3490133)) (node (node (lf 1368103) (lf 8043735284817523802176) (lf 1368103) (lf 1368103)) (lf 44535388921925) (lf 17114718415) (lf 11543085063))) (node (node (node (lf 1138699) (lf 12214255656) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 5903624713299868942348) (lf 106114751783085) (lf 106114751783085)) (lf 14832804037) (lf 2089087)) (node (node (lf 116558434312324) (lf 102266795671606) (lf 116558434312324) (lf 116558434312324)) (node (lf 12685107373) (lf 936849887495585812) (lf 12685107373) (lf 12685107373)) (lf 69825498701915) (lf 3244331)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 13624729795) (lf 1892455) (lf 3514795)) (node (node (lf 1400875) (lf 1117009263874179144) (lf 1400875) (lf 1400875)) (lf 121509793849485) (lf 974947) (lf 14228217940))) (node (node (node (lf 918813498284261508) (lf 1008911876090232872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837769598262853778) (lf 7010456379322219577356) (lf 837769598262853778) (lf 837769598262853778)) (lf 2040021) (lf 17249067233)) (node (node (lf 153933775577108) (lf 123157785346106) (lf 153933775577108) (lf 153933775577108)) (node (lf 106115691405495) (lf 828753601236353050) (lf 106115691405495) (lf 106115691405495)) (lf 14967070927) (lf 3309887)) (node (node (lf 106113677861009) (lf 1144014369366540342) (lf 106113677861009) (lf 106113677861009)) (lf 117111747289221) (lf 2040039) (lf 3482023)) (node (node (lf 24741897609229) (lf 9371972922318135263308) (lf 24741897609229) (lf 24741897609229)) (lf 7449731143) (lf 2023603) (lf 1026920777309929483)))) (node (node (node (node (lf 1204363) (lf 8412490000317058220056) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 1103472078591655956) (lf 846773498580074636) (lf 846773498580074636)) (lf 123709085573325) (lf 16712130743)) (node (node (lf 5436219409) (lf 139649520484396) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 855785093665898508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245066955) (lf 3162383)) (node (node (lf 981871590588432522) (lf 16643981384) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9371810785588483047582) (lf 882806693040783396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709890896033) (lf 3244363)) (node (node (lf 15235113123) (lf 9372062984415078187066) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 1648386740299874350) (lf 3539325))) (node (node (node (lf 13221601413) (lf 8412580072309605793816) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 101166881873968) (lf 11745452199) (lf 11745452199)) (lf 14295916739) (lf 1007675)) (node (node (lf 14161191059) (lf 1026915279751938092) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 7231844334202947633172) (lf 103916399648923) (lf 103916399648923)) (lf 6241820749) (lf 3490077)) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 1071957877524906022) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1876069) (lf 3440987)) (node (node (lf 88859811120685952352403462) (lf 8486484164185122619456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551710733) (lf 2105583) (lf 1026915279751708683))) (node (node (node (lf 614411) (lf 13690830888) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 6493920523659648335884) (lf 12953460909) (lf 12953460909)) (lf 1827027) (lf 14093884496544902529086)) (node (node (lf 10256632915856673923078) (lf 116560447045686) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356244535) (lf 828750302432985110) (lf 35738356244535) (lf 35738356244535)) (lf 69825364451359) (lf 3522861)) (node (node (lf 1318945) (lf 8412553067204515938358) (lf 1318945) (lf 1318945)) (lf 8338874188302428700867) (lf 13208400242012120989734) (lf 3424613)) (node (node (lf 11745468587) (lf 1117012562409111624) (lf 11745468587) (lf 11745468587)) (lf 990906280989769924) (lf 1007699) (lf 15033171979))) (node (node (node (lf 1187979) (lf 1026932871938015272) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 7674539165976971395084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2039961) (lf 17249018049)) (node (node (lf 1253527) (lf 139650460008506) (lf 1253527) (lf 1253527)) (node (lf 106115691372719) (lf 7010501426313609642016) (lf 106115691372719) (lf 106115691372719)) (lf 17114587343) (lf 3408193)) (node (node (lf 1008894837821472912) (lf 8265096208204882935862) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 954875284410613892) (lf 16040878251) (lf 3252619)) (node (node (lf 11068532859376786292772) (lf 8486484175180238897236) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14966989007) (lf 1108019663920054450) (lf 1144016568389681163))))) (node (node (node (node (node (lf 548871) (lf 1008926169741606923) (lf 548871) (lf 548871)) (node (lf 103915728511147) (lf 9150611997831264501844) (lf 103915728511147) (lf 103915728511147)) (lf 16040714439) (lf 2007269)) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 7305631306099873546252) (lf 101717107957927) (lf 101717107957927)) (lf 136354475966616) (lf 3227907)) (node (node (lf 1319065) (lf 123158187999296) (lf 1319065) (lf 1319065)) (node (lf 105015911309487) (lf 855785095008075808) (lf 105015911309487) (lf 105015911309487)) (lf 53332689952801) (lf 3178821)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (lf 12027628456416746422278) (lf 15973564586) (lf 3473785))) (node (node (node (lf 873787397950750852) (lf 10201137176) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449485359) (lf 134702523744288) (lf 7449485359) (lf 7449485359)) (lf 14027432081) (lf 16577781943)) (node (node (lf 1319057) (lf 8412535047308448284716) (lf 1319057) (lf 1319057)) (node (lf 1116998273120780440) (lf 8781559983183671934988) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 999920078253801626) (lf 3326223)) (node (node (lf 1812111373) (lf 125358016593996) (lf 1812111373) (lf 1812111373)) (node (lf 175926223028256) (lf 8191210142822503530532) (lf 175926223028256) (lf 175926223028256)) (lf 1859683) (lf 3211601)) (node (node (lf 125905692565667) (lf 1035933474257174592) (lf 125905692565667) (lf 125905692565667)) (lf 120410282221763) (lf 1958063) (lf 3506559))) (node (node (node (lf 319495) (lf 8412697165899917639704) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 134703329247300) (lf 16040583343) (lf 16040583343)) (lf 14698569875) (lf 2105589)) (node (node (lf 7748434236364146507923) (lf 8265096202707324796972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 7231862348601457147924) (lf 102816351084699) (lf 102816351084699)) (lf 14832853197) (lf 3309863)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 999900284157935664) (lf 4765294659) (lf 4765294659)) (lf 13134604253569890156580) (lf 3293535)) (node (node (lf 126456052433063) (lf 981896874993221704) (lf 126456052433063) (lf 126456052433063)) (lf 100344827939107644646129676) (lf 2105521) (lf 589831))) (node (node (node (lf 1155085) (lf 16643981352) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 7453151215494289850380) (lf 3959873587) (lf 3959873587)) (lf 1826967) (lf 1153061708850118878)) (node (node (lf 12282159251) (lf 136351656640566) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956079) (lf 828750302701420570) (lf 69823350956079) (lf 69823350956079)) (lf 123710025195727) (lf 3424567)) (node (node (lf 4362346513) (lf 9150449851752004452406) (lf 4362346513) (lf 4362346513)) (lf 55531042086981) (lf 16577781959) (lf 3424615)) (node (node (lf 12550791339) (lf 8265096220299510841420) (lf 12550791339) (lf 12550791339)) (lf 5436465227) (lf 111830139851395718072385586) (lf 15435874315)))) (node (node (node (node (lf 286739) (lf 10200875032) (lf 286739) (lf 286739)) (node (lf 103915460059277) (lf 9150593986731289870426) (lf 103915460059277) (lf 103915460059277)) (lf 53331750412361) (lf 8121147495)) (node (node (lf 1695919) (lf 112161729380396) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 7231862344203410636812) (lf 135802505339063) (lf 135802505339063)) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 3959644179) (lf 139650862661696) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866527) (lf 936849888300892192) (lf 140200551866527) (lf 140200551866527)) (lf 1585320401323032608) (lf 3227975)) (node (node (lf 11476967587) (lf 9150449853951027707962) (lf 11476967587) (lf 11476967587)) (lf 15503843527) (lf 7315693613) (lf 3219847))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 1103478676735262756) (lf 4228243495) (lf 4228243495)) (lf 6107603027) (lf 206716307161204)) (node (node (lf 14027071633) (lf 7822284272944942678060) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 828747003763834900) (lf 1531963) (lf 1531963)) (lf 6510321755) (lf 3277079)) (node (node (lf 1279072873855795212) (lf 119860995244116) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115691389105) (lf 828759099599880230) (lf 106115691389105) (lf 106115691389105)) (lf 15369789635) (lf 3391829)) (node (node (lf 125355399856260) (lf 8412634137495366893632) (lf 125355399856260) (lf 125355399856260)) (lf 14698504387) (lf 17114718439) (lf 954846689523597323))) (node (node (node (lf 1179780) (lf 11543085096) (lf 1179780) (lf 1179780)) (node (lf 35737416572945) (lf 134706147819630) (lf 35737416572945) (lf 35737416572945)) (lf 12544308438262509879316) (lf 2007229)) (node (node (lf 116558434312338) (lf 9150593961442522431532) (lf 116558434312338) (lf 116558434312338)) (node (lf 846779546229620890) (lf 855785094202769428) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008927827197329612) (lf 3522857)) (node (node (lf 14966595743) (lf 136354743648356) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 909834889216999492) (lf 13624713411) (lf 13624713411)) (lf 125909316706469) (lf 3408225)) (node (node (lf 162730472685604) (lf 981901273039798344) (lf 162730472685604) (lf 162730472685604)) (lf 114912724082829) (lf 974965) (lf 13691347020))) (node (node (node (lf 112711552868493) (lf 1035927976698888232) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 6125012663782550487052) (lf 12282388627) (lf 12282388627)) (lf 14966907031) (lf 1148553160883421374)) (node (node (lf 18143619768341) (lf 112162668904506) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672815) (lf 7674566195271317061658) (lf 69823216672815) (lf 69823216672815)) (lf 15101321375) (lf 3522875)) (node (node (lf 87046201075363972919787536) (lf 1008906378532159542) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 125907840311491) (lf 135805189808295) (lf 3285391)) (node (node (lf 26941055131685) (lf 8412724216084984234060) (lf 26941055131685) (lf 26941055131685)) (lf 5302214727) (lf 2007219) (lf 17046683659)))) (node (node (node (node (lf 1204357) (lf 7084324427007554584600) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 720652914045222924) (lf 792728653582860428) (lf 792728653582860428)) (lf 12396576851988690042896) (lf 7986798647)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 828755799320117260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610379350171) (lf 3195149)) (node (node (lf 120409073901723) (lf 15033172040) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751548590) (lf 828755800930730020) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123710025113761) (lf 3457353)) (node (node (lf 12013854883) (lf 8265123232001670463546) (lf 12013854883) (lf 12013854883)) (lf 180324806475844) (lf 69826438291535) (lf 3441021))) (node (node (node (lf 1613957) (lf 139648178307096) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 1103503965503078436) (lf 11879702695) (lf 11879702695)) (lf 6107586579) (lf 2039993)) (node (node (lf 10134659219) (lf 918828887084433452) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 7674539170375017906196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321749) (lf 3375389)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 909828290939273254) (lf 106115288670369) (lf 106115288670369)) (lf 15504007331) (lf 3539285)) (node (node (lf 56628003282983) (lf 8265096213702441074752) (lf 56628003282983) (lf 56628003282983)) (lf 44535388921869) (lf 17114718383) (lf 11543085067))) (node (node (node (lf 106507) (lf 12482723880) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 6051198665889813790732) (lf 11879702701) (lf 11879702701)) (lf 14832803989) (lf 69826975227999)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 999900282278887444) (lf 12953559213) (lf 12953559213)) (lf 69825498701903) (lf 3326251)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 15235342531) (lf 61029808136231) (lf 3539297)) (node (node (lf 10994466657705893576714) (lf 1008926169741606984) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 114912724033677) (lf 974931) (lf 14630469643))) (node (node (node (lf 918828891648401546) (lf 119852807815208) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 7231817308207136849932) (lf 1499191) (lf 1499191)) (lf 1745049) (lf 17249067201)) (node (node (lf 10805780631) (lf 125356808634426) (lf 10805780631) (lf 10805780631)) (node (lf 106115691405487) (lf 828755800259641370) (lf 106115691405487) (lf 106115691405487)) (lf 17114587355) (lf 3326271)) (node (node (lf 123708011454617) (lf 7822338321638029361206) (lf 123708011454617) (lf 123708011454617)) (lf 125907840311429) (lf 2040037) (lf 3391859)) (node (node (lf 26941055082509) (lf 9372062994310682837068) (lf 26941055082509) (lf 26941055082509)) (lf 7449862223) (lf 1859795) (lf 918836583665713163)))) (node (node (node (node (lf 1335435) (lf 9371720692151699734552) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 134702523645972) (lf 1433647) (lf 1433647)) (lf 14027448525) (lf 17114783975)) (node (node (lf 1187981) (lf 819749695013699628) (lf 1187981) (lf 1187981)) (node (lf 106115288719513) (lf 882806691430170636) (lf 106115288719513) (lf 106115288719513)) (lf 122610245001371) (lf 3211535)) (node (node (lf 981886983952621706) (lf 17046683720) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9371806279240076607646) (lf 891813892295540772) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17248821457) (lf 3391821)) (node (node (lf 1351717) (lf 918839882200711232) (lf 1351717) (lf 1351717)) (lf 99739700883462732043010058) (lf 13503584176538181550126) (lf 3359103))) (node (node (node (lf 11074183301) (lf 9150449835259330035736) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 134702523875376) (lf 12819226795) (lf 12819226795)) (lf 1794259) (lf 1007725)) (node (node (lf 10403111059) (lf 1144008871808401452) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 7305631310497920057364) (lf 103916399583387) (lf 103916399583387)) (lf 761941) (lf 3522845)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 828759099868315690) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 59930162520133) (lf 3490139)) (node (node (lf 127005875364007) (lf 8412724209487914467392) (lf 127005875364007) (lf 127005875364007)) (lf 44535388872717) (lf 1958097) (lf 12214255627))) (node (node (node (lf 1155211) (lf 14227767336) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 828743704692031500) (lf 11879686289) (lf 11879686289)) (lf 1728711) (lf 14093884496544902398014)) (node (node (lf 10256632915856606773254) (lf 119858981978166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244527) (lf 8191093041535610290198) (lf 35738356244527) (lf 35738356244527)) (lf 12913153249393756454942) (lf 3178801)) (node (node (lf 4362346527) (lf 9150422830154240180278) (lf 4362346527) (lf 4362346527)) (lf 1613893) (lf 15504007367) (lf 3457381)) (node (node (lf 102815948431523) (lf 1026943867054456904) (lf 102815948431523) (lf 102815948431523)) (lf 936861435992506508) (lf 1007667) (lf 15033524320))) (node (node (node (lf 1302673) (lf 981901273039798312) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 8781343810401557757964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16711950549) (lf 2105569)) (node (node (lf 12416393367) (lf 12885491776) (lf 12416393367) (lf 12416393367)) (node (lf 106115691372703) (lf 8781388857392947822624) (lf 106115691372703) (lf 106115691372703)) (lf 17114587295) (lf 3440961)) (node (node (lf 1008911880453079192) (lf 8412697182392592056374) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1026932878448541828) (lf 16040681643) (lf 3375481)) (node (node (lf 11068532859376786292748) (lf 9371927890719907987540) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 16040730831) (lf 991349) (lf 1144019866924613643))))) (node (node (node (node (node (lf 155659) (lf 1026940568519524363) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 9372062998708729348180) (lf 97318390292621) (lf 97318390292621)) (lf 16040845519) (lf 2007253)) (node (node (lf 1695883) (lf 102266124582956) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 7674566187574735667212) (lf 101717107957911) (lf 101717107957911)) (lf 1794139) (lf 3252619)) (node (node (lf 12416458905) (lf 125357211287616) (lf 12416458905) (lf 12416458905)) (node (lf 105015911309471) (lf 882806692772347936) (lf 105015911309471) (lf 105015911309471)) (lf 1585320401457348688) (lf 3227973)) (node (node (lf 2886000675) (lf 9371981917422762115126) (lf 2886000675) (lf 2886000675)) (lf 98531217785703672605851654) (lf 15168258218) (lf 3506553))) (node (node (node (lf 1409392645) (lf 112160387203096) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 101165808181280) (lf 3154468903) (lf 3154468903)) (lf 15101206673) (lf 2023607)) (node (node (lf 1450129) (lf 837764093523214380) (lf 1450129) (lf 1450129)) (node (lf 136351858475160) (lf 5682272796012252938260) (lf 136351858475160) (lf 136351858475160)) (lf 990912328639266970) (lf 3162391)) (node (node (lf 2214764557) (lf 126457528238156) (lf 2214764557) (lf 2214764557)) (node (lf 1441187619047604256) (lf 8191246171619522560036) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6913040483) (lf 3244369)) (node (node (lf 125905692565637) (lf 1116998268757803072) (lf 125905692565637) (lf 125905692565637)) (lf 13758980291) (lf 17114718439) (lf 3539327))) (node (node (node (lf 581639) (lf 8412724187497681911832) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 134703463465030) (lf 1450033) (lf 1450033)) (lf 1744981) (lf 2105565)) (node (node (lf 1220629) (lf 8412670155297269645356) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 8191093040436098662420) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101305045) (lf 3326247)) (node (node (lf 10805829787) (lf 136354475212896) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 882809992917844030) (lf 5033730115) (lf 5033730115)) (lf 107598678076771388835266596) (lf 3318163)) (node (node (lf 1035927981531652258) (lf 1008918473160097864) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 100344827939109294114897932) (lf 1712305) (lf 589835))) (node (node (node (lf 5167751181) (lf 17046683688) (lf 5167751181) (lf 5167751181)) (node (lf 3959840803) (lf 7674512144379207122956) (lf 3959840803) (lf 3959840803)) (lf 2023623) (lf 1153061708850118846)) (node (node (lf 12282224791) (lf 139650191573046) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 7010483408616565243930) (lf 69823350956063) (lf 69823350956063)) (lf 140202833862875) (lf 3522871)) (node (node (lf 6509830161) (lf 918834384642572342) (lf 6509830161) (lf 6509830161)) (lf 97926090784102505085681668) (lf 15503777959) (lf 3457383)) (node (node (lf 12550758563) (lf 8412670172889455689804) (lf 12550758563) (lf 12550758563)) (lf 5436465223) (lf 2023669) (lf 16643981319)))) (node (node (node (node (lf 548883) (lf 864774695634141208) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 9150621008329054142554) (lf 103915728511117) (lf 103915728511117)) (lf 53331750395977) (lf 8121147447)) (node (node (lf 927837191354318986) (lf 116559775957036) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015642841255) (lf 8781388846397831544844) (lf 105015642841255) (lf 105015642841255)) (lf 104576584825608357357895706) (lf 3547567)) (node (node (lf 6107389979) (lf 13690830920) (lf 6107389979) (lf 6107389979)) (node (lf 140200551833775) (lf 999900283084193824) (lf 140200551833775) (lf 140200551833775)) (lf 15101321437) (lf 3260743)) (node (node (lf 12013838499) (lf 1008908577555415098) (lf 12013838499) (lf 12013838499)) (lf 126457663250626) (lf 7315497005) (lf 3375485))) (node (node (node (lf 1155205) (lf 125354526933016) (lf 1155205) (lf 1155205)) (node (lf 7449468967) (lf 134702523777060) (lf 7449468967) (lf 7449468967)) (lf 5704933443) (lf 206716307161204)) (node (node (lf 14027202705) (lf 8043645201829859950636) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 7010456383720266088468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6241869909) (lf 3490073)) (node (node (lf 1279072873453092876) (lf 123159530176596) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691323553) (lf 855785095410728998) (lf 106115691323553) (lf 106115691323553)) (lf 15369789603) (lf 3424597)) (node (node (lf 1026915284114751620) (lf 9150503900445091135552) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8043708269824413548682) (lf 16040911055) (lf 327691))) (node (node (node (lf 1245316) (lf 918828887084204072) (lf 1245316) (lf 1245316)) (node (lf 11215841098488869093392) (lf 5534689831825006821388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 102762974726246480931749908) (lf 1810621)) (node (node (lf 954846693886673028) (lf 9150611975841031946284) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 882806691967041556) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826911) (lf 3162411)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 999906881764573252) (lf 14161584323) (lf 14161584323)) (lf 15369543845) (lf 3440993)) (node (node (lf 162730942472230) (lf 1008922871206674504) (lf 162730942472230) (lf 162730942472230)) (lf 121509793849541) (lf 958515) (lf 14227767303))) (node (node (node (lf 112711552835717) (lf 1144016568389681192) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 6272586616372495335436) (lf 12550824099) (lf 12550824099)) (lf 1108007568218308758) (lf 17249067257)) (node (node (lf 1261025489527685140) (lf 116560715481146) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 96111964126363120197550110) (lf 8191075029336124031002) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 140202833862863) (lf 3244351)) (node (node (lf 106113677910169) (lf 1026920777310076982) (lf 106113677910169) (lf 106113677910169)) (lf 125908377182403) (lf 9076870067985174806694) (lf 3309935)) (node (node (lf 26941055131661) (lf 9150593979034708475980) (lf 26941055131661) (lf 26941055131661)) (lf 6375989323) (lf 2023651) (lf 17046790270)))) (node (node (node (node (lf 1335429) (lf 7527046284777389129752) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 134702523580428) (lf 846773498580123788) (lf 846773498580123788)) (lf 12396644407632502292496) (lf 17114800375)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 7453250294686092181516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 121510733439179) (lf 3244301)) (node (node (lf 120409073868947) (lf 15301640264) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751548574) (lf 828759099465662500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101305041) (lf 3162443)) (node (node (lf 15235080355) (lf 8486484160886587736122) (lf 15235080355) (lf 15235080355)) (lf 180325276262470) (lf 69826438291503) (lf 3473789))) (node (node (node (lf 10000375941) (lf 819738699897421848) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 1103512761596231716) (lf 12819243183) (lf 12819243183)) (lf 1745107) (lf 1040507)) (node (node (lf 10403094675) (lf 981879282807144492) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 828750302298767380) (lf 105016045559979) (lf 105016045559979)) (lf 6510321741) (lf 3391773)) (node (node (lf 4228128799) (lf 139652204838996) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 936849888703545382) (lf 141300197630113) (lf 141300197630113)) (lf 1859779) (lf 3359067)) (node (node (lf 56628540153895) (lf 8412670166292385923136) (lf 56628540153895) (lf 56628540153895)) (lf 59928551710789) (lf 140203773452495) (lf 11543863340))) (node (node (node (lf 221195) (lf 12885426216) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 6124985642184786214924) (lf 12953460911) (lf 12953460911)) (lf 14295802005) (lf 69826438225983)) (node (node (lf 10256524826167014998022) (lf 12214403126) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565801365676) (lf 1071957876316946452) (lf 105565801365676) (lf 105565801365676)) (lf 69825498701855) (lf 3391789)) (node (node (lf 14966579351) (lf 837769591081353270) (lf 14966579351) (lf 14966579351)) (lf 14161633475) (lf 13208400242012121219110) (lf 3375461)) (node (node (lf 10994520702000933650442) (lf 1026940568519524424) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 121510062301325) (lf 974899) (lf 14630871130))) (node (node (node (lf 918828891447050372) (lf 954875276826345512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638307581975) (lf 7305604284502109274124) (lf 34638307581975) (lf 34638307581975)) (lf 2040033) (lf 2105593)) (node (node (lf 10805780631) (lf 126456320278586) (lf 10805780631) (lf 10805780631)) (node (lf 106115691405471) (lf 882806692369694746) (lf 106115691405471) (lf 106115691405471)) (lf 14967070879) (lf 3350935)) (node (node (lf 123708011454609) (lf 8412634131997808754742) (lf 123708011454609) (lf 123708011454609)) (lf 125908377182341) (lf 16644882660) (lf 3424627)) (node (node (lf 59926672416805) (lf 8265123246295321624660) (lf 59926672416805) (lf 59926672416805)) (lf 14027448523) (lf 1859763) (lf 981886979388424203)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 101165002874900) (lf 3288719403) (lf 3288719403)) (lf 15101206735) (lf 2089207)) (node (node (lf 10805715085) (lf 7822239236948668891180) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 909828289194442764) (lf 136902151184567) (lf 136902151184567)) (lf 120410684874907) (lf 3244303)) (node (node (lf 981886983751221386) (lf 116561923440716) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1581121) (lf 936849888569327652) (lf 1581121) (lf 1581121)) (lf 15101206689) (lf 3457357)) (node (node (lf 24741763391523) (lf 981890277923422272) (lf 24741763391523) (lf 24741763391523)) (lf 12175202411205714526218) (lf 1958119) (lf 3383707))) (node (node (node (lf 13221666949) (lf 9371810764144247308312) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 104465953628222) (lf 16040452267) (lf 16040452267)) (lf 1728707) (lf 1007709)) (node (node (lf 12013723795) (lf 7822338316140471222316) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 7674566191972782178324) (lf 105015911276715) (lf 105015911276715)) (lf 761933) (lf 3326241)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 936849888971980842) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 59930162274341) (lf 3539291)) (node (node (lf 100067236438178) (lf 9150593972437638709312) (lf 100067236438178) (lf 100067236438178)) (lf 100344827939109294114947140) (lf 1958065) (lf 12482723851))) (node (node (node (lf 1269899) (lf 14630469672) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 7010429357724455305228) (lf 12953460881) (lf 12953460881)) (lf 1728663) (lf 14093884496544365527102)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823350956091) (lf 828753600967917590) (lf 69823350956091) (lf 69823350956091)) (lf 12913288357932668928030) (lf 3244337)) (node (node (lf 6509830175) (lf 864791188845625398) (lf 6509830175) (lf 6509830175)) (lf 46734412161093) (lf 15504007335) (lf 3506533)) (node (node (lf 11611234467) (lf 1035951066443415624) (lf 11611234467) (lf 11611234467)) (lf 990906280989769868) (lf 811091) (lf 15301640199))) (node (node (node (lf 1433745) (lf 1008922871206674472) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 828750301761896460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101239449) (lf 2105537)) (node (node (lf 12416393365) (lf 112163071557696) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117047) (lf 828753601639006240) (lf 140200686117047) (lf 140200686117047)) (lf 9371954918371161129118) (lf 3506497)) (node (node (lf 1008911880453030032) (lf 8486484158687564480566) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1026937276495052932) (lf 15235375275) (lf 3408249)) (node (node (lf 11068532857727317475340) (lf 8412724220483030745172) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 13893198023) (lf 958565) (lf 119856096297032))))) (node (node (node (node (node (lf 286731) (lf 1117015860944044043) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 8412724223781565628506) (lf 103915460059301) (lf 103915460059301)) (lf 8781650092566125297862) (lf 2023543)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 6125057699778824273932) (lf 105015777091751) (lf 105015777091751)) (lf 52232909840411) (lf 3318163)) (node (node (lf 1515673) (lf 126456722931776) (lf 1515673) (lf 1515673)) (node (lf 140200551866551) (lf 891813892027105312) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401457348640) (lf 3162439)) (node (node (lf 3422904355) (lf 864793387868880954) (lf 3422904355) (lf 3422904355)) (lf 12027736546106405347334) (lf 130857051963562) (lf 3539321))) (node (node (node (lf 2483134469) (lf 116558433779736) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 855771897982861344) (lf 4228243499) (lf 4228243499)) (lf 1008921229322190992) (lf 2039929)) (node (node (lf 1712273) (lf 864785691287486508) (lf 1712273) (lf 1712273)) (node (lf 1116998273120780440) (lf 5903633724897170210836) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 999919527894007962) (lf 3211543)) (node (node (lf 10478164982626674442252) (lf 136353133035596) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 175926222913568) (lf 8191291207615796346916) (lf 175926222913568) (lf 175926222913568)) (lf 15504023779) (lf 3342673)) (node (node (lf 94569074278532) (lf 1144019866924679232) (lf 94569074278532) (lf 94569074278532)) (lf 14698520779) (lf 17114718415) (lf 10200743943))) (node (node (node (lf 10201727108) (lf 9150593950447406153752) (lf 10201727108) (lf 10201727108)) (node (lf 35737416622121) (lf 134704134553680) (lf 35737416622121) (lf 35737416622121)) (lf 46734814781461) (lf 2105533)) (node (node (lf 5704458261) (lf 9371900847131911159852) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844221082) (lf 8781388850795878055956) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101305037) (lf 3408169)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 891817192172601406) (lf 5033746499) (lf 5033746499)) (lf 13134604257418382180388) (lf 3342687)) (node (node (lf 26940786663461) (lf 1026932871938015304) (lf 26940786663461) (lf 26940786663461)) (lf 114912724082885) (lf 17248690353) (lf 13690830855))) (node (node (node (lf 81000834017446539126980612) (lf 954863182198259752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 8191020978444014092300) (lf 12550856883) (lf 12550856883)) (lf 1630359) (lf 1153061708849987774)) (node (node (lf 819742003801809042) (lf 105565599039546) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 69823216705591) (lf 7231844337501482516506) (lf 69823216705591) (lf 69823216705591)) (lf 123710025195679) (lf 3359035)) (node (node (lf 6510092321) (lf 954863182198407222) (lf 6510092321) (lf 6510092321)) (lf 97926681115943859833552900) (lf 131407143526599) (lf 3539303)) (node (node (lf 6862972516324592599178) (lf 9150539935839179931724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6376005711) (lf 2007267) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857480728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 9150621011627589025888) (lf 103915460010125) (lf 103915460010125)) (lf 53331750363153) (lf 8523800679)) (node (node (lf 1187857) (lf 119858310889516) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 828753600296828940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584816600607743361050) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 14227767368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 828753601907441700) (lf 140200551833759) (lf 140200551833759)) (lf 123710025212113) (lf 3293511)) (node (node (lf 15235063971) (lf 1144016568389795898) (lf 15235063971) (lf 15235063971)) (lf 44535120453701) (lf 1639370194458083372) (lf 3391869))) (node (node (node (lf 1220741) (lf 126454038577176) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 1103486373316771876) (lf 7449600047) (lf 7449600047)) (lf 5704933395) (lf 25233924212)) (node (node (lf 1543675923) (lf 8265006130714777223212) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 7231817312605183361044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6241869901) (lf 3522841)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 882806693175001126) (lf 141300197744817) (lf 141300197744817)) (lf 1892579) (lf 3473749)) (node (node (lf 125355869642884) (lf 9371864829330008408128) (lf 125355869642884) (lf 125355869642884)) (lf 1679437) (lf 16040911023) (lf 4832165899))) (node (node (node (lf 1245328) (lf 1026915279751708712) (lf 1245328) (lf 1245328)) (node (lf 11215908654132681310224) (lf 5682263784414951669772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 12544308438262509764628) (lf 140753864720572)) (node (node (lf 116558232961156) (lf 9371972904725949218860) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559227) (lf 891813891221798932) (lf 12953559227) (lf 12953559227)) (lf 53332690034767) (lf 3195179)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 999913478834339920) (lf 15235326147) (lf 15235326147)) (lf 1099004218327990436) (lf 3490145)) (node (node (lf 162730942472228) (lf 1026937269984591944) (lf 162730942472228) (lf 162730942472228)) (lf 112713566560397) (lf 1007735) (lf 14227767307))) (node (node (node (lf 774698310208405636) (lf 954868679756480552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 828747003226963980) (lf 12550824083) (lf 12550824083)) (lf 1843413) (lf 2105599)) (node (node (lf 153933775577110) (lf 119859250413626) (lf 153933775577110) (lf 153933775577110)) (node (lf 96114251522628260181950494) (lf 828752501724708890) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862815) (lf 3277119)) (node (node (lf 123708011454623) (lf 1035927976699035702) (lf 123708011454623) (lf 123708011454623)) (lf 125908377247941) (lf 1892581) (lf 3342703)) (node (node (lf 59926672416811) (lf 9150611993433217990732) (lf 59926672416811) (lf 59926672416811)) (lf 6375989319) (lf 2023635) (lf 918834384642424843)))) (node (node (node (node (lf 1597573) (lf 8264916047727113371672) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 720657312494387220) (lf 846771849111306380) (lf 846771849111306380)) (lf 12396644407632502259728) (lf 2040055)) (node (node (lf 5436088337) (lf 136350985551916) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 828759097855049740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 121510733373595) (lf 3326221)) (node (node (lf 837756402512576650) (lf 15435874376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371810785588751483038) (lf 855785095276511268) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101304993) (lf 3195211)) (node (node (lf 12013887651) (lf 9371954898024021098554) (lf 12013887651) (lf 12013887651)) (lf 180325276262468) (lf 1648378493358686254) (lf 3506557))) (node (node (node (lf 11074117765) (lf 837753098406936600) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 134702523793446) (lf 16040468655) (lf 16040468655)) (lf 14698586323) (lf 1007707)) (node (node (lf 12013707411) (lf 1008900880974020652) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 7010483405318030360596) (lf 103916399648939) (lf 103916399648939)) (lf 794717) (lf 3440925)) (node (node (lf 6375612447) (lf 123159932829786) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 999900283486847014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1859747) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 9371900858127027437632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 42336231399437) (lf 140203773452463) (lf 94562832187399))) (node (node (node (lf 352267) (lf 589864) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 6272559594774731063308) (lf 106114751766673) (lf 106114751766673)) (lf 9003002017000365523092) (lf 14093884496544902529118)) (node (node (lf 10256632912558071889926) (lf 112162400469046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 828747003898052630) (lf 1564735) (lf 1564735)) (lf 69825364451407) (lf 3457325)) (node (node (lf 14966841503) (lf 8264979114614571089974) (lf 14966841503) (lf 14966841503)) (lf 15235375299) (lf 13208400238163494748198) (lf 3391845)) (node (node (lf 102816082665643) (lf 1035947767908483144) (lf 102816082665643) (lf 102816082665643)) (lf 121509793800333) (lf 1007715) (lf 15033171975))) (node (node (node (lf 81605370723245044590002182) (lf 1008918473160097832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 7453178237092054122508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1843353) (lf 17249018081)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117051) (lf 828752502127362080) (lf 140200686117051) (lf 140200686117051)) (lf 140202699612367) (lf 3375425)) (node (node (lf 864779649745617040) (lf 8043735279319965663286) (lf 864779649745617040) (lf 864779649745617040)) (lf 1026937276964839618) (lf 16040878283) (lf 3473779)) (node (node (lf 11068262641749675245580) (lf 8412697198885266473044) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14027448519) (lf 1728691) (lf 1026922976333217803)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1103472078725873686) (lf 3288719399) (lf 3288719399)) (lf 15101206733) (lf 17114783927)) (node (node (lf 11879456909) (lf 8043600165833586163756) (lf 11879456909) (lf 11879456909)) (node (lf 105565532897432) (lf 936849886958714892) (lf 105565532897432) (lf 105565532897432)) (lf 999920078253867210) (lf 3260687)) (node (node (lf 2214813717) (lf 119860458373196) (lf 2214813717) (lf 2214813717)) (node (lf 35738356162593) (lf 1071957877390688292) (lf 35738356162593) (lf 35738356162593)) (lf 141302345375905) (lf 3490125)) (node (node (lf 24741763391493) (lf 1008911876090298432) (lf 24741763391493) (lf 24741763391493)) (lf 120410416455883) (lf 2089199) (lf 3408255))) (node (node (node (lf 13221798021) (lf 1143997876692123672) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 134702926594110) (lf 12819226791) (lf 12819226791)) (lf 1728659) (lf 893021)) (node (node (lf 12013756563) (lf 9150503889449974857772) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 828752501322055700) (lf 105015911276699) (lf 105015911276699)) (lf 15101305051) (lf 3227943)) (node (node (lf 4228112407) (lf 139652607492186) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 891813893100847152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13134604257418382426180) (lf 3162463)) (node (node (lf 126455515504802) (lf 9371954901322555981888) (lf 126455515504802) (lf 126455515504802)) (lf 100344237589254090412032012) (lf 17248936145) (lf 12885426187))) (node (node (node (lf 1400971) (lf 15033172008) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 7231790286609372577804) (lf 864788446912544912) (lf 864788446912544912)) (lf 1827015) (lf 140204310388927)) (node (node (lf 10671562903) (lf 125356540198966) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211759) (lf 855785094336987158) (lf 35738356211759) (lf 35738356211759)) (lf 12913288357382577569822) (lf 3359031)) (node (node (lf 4362346521) (lf 8265006136212335362102) (lf 4362346521) (lf 4362346521)) (lf 55530505183301) (lf 16040911047) (lf 3539301)) (node (node (lf 12550774955) (lf 1144037459110920264) (lf 12550774955) (lf 12550774955)) (lf 990904631520952460) (lf 811059) (lf 15301640203))) (node (node (node (lf 1695889) (lf 1144030862041055272) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503480342) (lf 7010483400919983849484) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16711852185) (lf 17248821441)) (node (node (lf 1253525) (lf 116561118134336) (lf 1253525) (lf 1253525)) (node (lf 140200686117039) (lf 828755800662294560) (lf 140200686117039) (lf 140200686117039)) (lf 1843297) (lf 3522881)) (node (node (lf 1335331) (lf 8412724203990356328502) (lf 1335331) (lf 1335331)) (lf 1026937276964839556) (lf 15973761226) (lf 3424633)) (node (node (lf 11068532859376786243596) (lf 9150593983432754987092) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14966972619) (lf 958549) (lf 1026932871938015243))))))
set_option maxRecDepth 524288 in
private def p25816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7602c839c870701141c14389808a0e221c3c045070d06e602181b8836f010c0db40db8082036a06bc04101ad036602080d8873701641cd444f8bfe113a226c5ff0899112e2ff844a83ab015c0ea46578c6a195a156c6390559123e31b848e891718dc24547658c6e2d7a159c63905650ac631c82b0855f18e415744498bfe112232cc6350cb1197631a865c8a8f17f42a3453f8bfa14fa2a0c5fd0a811d8e3c087628dc71e0437147598f021d623a8c7910eed1c6e3c8871a8dab1e4436a46b58f221ad2007c779001d1c563c48c248e031e2438a46ff8e021bfa375c7010dd51b6638086d88d971c0436546bb8e021aea357c7010d5d1d3e3a8874e8e771d4439d47318ea21cc238fc7510e3d1ae63a886b88ec31dc43b2471d8ee21c72389c7710e251d6e3b8875a8e8f1e743b046f58dea1dba3a2c6f50e8d1c9e37a87268b1f1d142c7476b8e8a1db23a0c76b0e8119063cc86408f1f1e5c32047778f1e19023b4c7950c811a0e3c986408bc71ddc2f1458f8ed2163a007c683001d315604d802d008d2e7e02f8b9e9727017c5c943ad80c20eb203ac05b00e9079e02f81e696cf017c5b3407180b601c2037c05b00dd01ce02d80728a9f180c2a744578c0a115a5abc05d16ad046602e8118822f017408b411d80ba04725b8c03116e1314e0538bec98a300cc39f4c4f8ce2193a626c5350045312e1698210849b071c1264c498e421052623c4fd188b10ec2524c438b3e310633786688de31d14378433f8c8a193419c4337867e191c19b4c3f8ac206fa61ec14701191a7e0c481aa80ef01dc34f876b0e82136a5b5c03316d530ee04e817698730fe42e44c378d3e01da618c01500952fbe1fc808c8f172fbc033469980ee30c434c47098e121c5e3c58716986b017c118808c9867096c0464b7784660232350c4ff16ed166e03b86a10e8a1db42cd4c318f121c842094c2f88460232616c0a104311a8e35180769857195426f4c298caa0bba613c56f03552dbe2818b6e984b1a6403b4c238ade06a23b9c7910ee6178a610c03b0202032260fc31f049d2f8e28184168ddf1dac3774681801e01dc5f186808e0b1de43824c1d83160852388c6f50e212fbe5f78076983700dc1048c198316069a34dc69b00ed2dbe03b841716de1a6260bc259042907260e48c02982b301c3c14c038bf6300a0e4c1c90f05304e12483268d930b7419041c98ee21b240e44c118f3e1ba63c886e8981f1c9c37a8696981b00ec0644c0b8efe1bea604c233037918ae31586410efa1e443c74c078ee21b225fbc05d17ed18b62fd862c8d171a2c3984c059732141a601c6090c551cde3c8873698031aa4368477f8f021dfa5ffc6a100ed2ff62fd86090c5b18b421584ad0efa112c395c7910e552fee20f85c897f3053c18d4bf7816a04725fac26305ce0aba3cdc79d0f362f221fdc3fb01192f9604d8be48513054c14480e68d9f074c03b8be30d9d1b363c486cc97e700c40264bdf814e013a35fc7790d7d035602080d48d0b010434246e78f3a1b9a349c78b0d251a3e5ef824c8cb71a3c32d4bf18f161b3a5f7c6990f121a425f2c05b17c91a7634e80768e171de43854bed8062012a5f5c06117d30fd40464be797ce01da354c7790d512f9e35487790d391a1603b869d0d0a1aa406d4bdd80b62f72352c7890d492f96016806e8d87010436147078f121c1a5f1c78b0d352f8603d825e8d8702c4343c0770d3a1a1435480d4835f1a1c36141a9835200540d7411b80ba046a5efc0770db61e2434c4bdd806a01ba5edc07b00fa0c6a5ecc60917a219625ebc0170042069a5b6c03316d92d7632c868f8f361a3c3c6c78d0c810c563048b5c86270c54043831297ab022418b46e58cde1694332468d8d1a1b925e9c193032a17e2345c68b0f092f463cd868f0ef618a25dac4b717692f3e0708294979b182c3144bcb821a04a25e4c609176d2e9e5d386e68d131dfc34486fb06412f1e1228320978b1d3c34586fd06452f0e5bf80229783184432d4bbf864609ec5dec6f70dbf1e7436f4bbb8e561e443a54bb982ce0c8a5dbc6350cb52ed60b08506976706d413c4bb1884617225d7c6b70e5b1e0439647358e6a1e743594bad8c2a1992356c68b0d592eae3948ba98f3a1cd25d3c79d0ef52e96054825e8eeb122c2f187390f021dd25d1c25d174309540464b9f8476079a5cec4c3074e0f625cdc50517331dfc3c0874c972f18441708278972b004c00f8378831b06340c582ca9727062c10381e697230bdc163451f86a2147a5c7c2d105952e363398b8b85a6193a5c4c07f011205e2355c76b0d552e1e1fe8b85871a156c2b185f8970717f42a38b818c821d643c0879296ff06340c785f896fb18cc082848296f710140464b79898e0f725bbc3e308292dd6268850896e703cc0bc473f8146040c024417d8f121cfa0bdc17d00f605ea5b8c0a500952dbe3c487208a3f01841fe83ac8a33147c28c864e878f01841a583c696db029c0254b6b814e01221e3c3c707ea0eb25b4c64106421e3c3c886f896cf06440f34b658bf618ac2a0877d0eaf1e443ab4b6383f21b5e32086d70ee21e525b0c4c70c9d2d7e255848a96bb18ac32c8b5b8ef62d663ce879a96af030408c462f8bf618ba5aac5fb0c1a18b25a9c63904c60b6415641c5832208e40e24b51836a0722314c5fb0c51) (q (ReplayFast.packedGroup 6 0x36fe345862e9b7b17c4236479b8f36300a6a1c267058d2aee2568d4295632ac455d812114c11aae386870b0d561a7400280d49b77149429f4ae98cfa362a541cdbb15d2048c5414dbb824a047c53a4ce3886a13246714db98c12195a6dbc3a70afd36d625b85069b670b745e44db1868e0e6a6d7c473055135862c58d608d831b040dc4dad8dfe1e926d5c2cf0679323624b83ac977f04d4646413b827204ec5df4da984ce0b4416341b7845a06da6d3c0330099100e201838c8b0f14bc2c34da58cde31c26d1c3cf1b430d2c1d64d9f8c3e1992614c143045e30a26cec04102822ffa6cdc43d06ae17e26ccc4c3073e32226cbc09b0095352e6a585969b2b0dd401d854e9b2705a46c8ccaf0c5d34161678d049b1f20b4063892e9b1b1df43ab853e8eeb12c431b8263021a1dd239ac7350255362e167864e9b1316946c3c61b0cc5361621a8d838c4a17e26bcc5891af1360633f8b8a9aff00bc0264d7d81c218946bd4d418c3e0bf46a04d7b8876127c1bf846c9af30d7c29f4d77829234426bac36119d9111e2ee84470a8935ce1d383de9ae314a40ec85809adf16340328d6d8ed21c741e244898956134424441ff8b16068412481fe9ad70b841914d69807201d26b3c4cd0a1135962fd84b70c551b9630d86e49ac707cc5494d618342151a6afcd130a0d35162638d449abb1cc42244d5b8b2219626acc7511aaf1df43174d5580c2017c62b4d53956a2aac0908a5a9aa318346a7c5fb0c55353602d801100be006c0d58216982f0b4c60b4d4b8ed62ffa6a4c0790022012a18ac5fb05ce0c526a3c6030c9d3516030805b083e0f726a1c42b08952a9e030805d0982350a3e8c7a9018e1f42552caa5149a04845534d43886e12926a0c6730ccd34fe3b4875b0a7d34f629385f89a77085c008801b0355305e02d805f182d34de31c875094ff018402f8c6e94e329fc5384d298c1a34da53fcd29156e048c53f4ae58dd21b82538ca7115c934e669a827a9a6f09ec3148d358d1a1e1a699c4d1091534c6030805d188929e6092811f14f134be16982590681331666286829a5b33c42244d2b8b3e1722556c5fb0c521df43ab87510bae1502538caad024a29c2694c11f02422972693c239032206fa692c2331a3d348e0cb81990bf1348639b874b0a0d347e0c481be9a3b183c32c4d1b8292023268cc0a90297052c0464d178462080468ac18b03cd1e6e3cd877a84ff0ecc1d88a5e84ef09dc2ea827e8acf117c1a986630ace0e32689c74f0f1d344602f823b0119343e37c83228d0f01043434d0d8ce2198a685c5310c4617e2684c25705a601ac10a4c31843a060c0f581d297cf022c03f8c31037d0dfe1fe837e81b304cc5f380d89a0f053c160823b0621341617882670589340e1738b5516b62eda680c5250a8133fe3a3875499fb1d3c3d14cfb8e5a1e8267cc6790c9d33de262864e81a302d408b40cb81a2004c065437f86a20e321bbc377002e0dfa67ac6750c9d33ce01c83cf06960de2678c7310f1d33be26884ab0a0d33b639587570a7e33ae2ee844899d312e41b183c299cf10dc22b4ce585ba0ac266dc4c30c1214a41d3849f19b615fa671c36f08ad33860708cdf8c4a11b266ec6250525336e2c884cd0cad33661b7854e98fb0e9c63e4cd78c4a03841494cd583be2e3a669c5290afd334616b82c6999f130c1d3849e999b2e643144ccb89a21232664c7310f0a18a2663c05500b232642158739198b1cb42254cc38efa18a2660c74b0e9a1cac3bf844b197f174c3144cbd82d2142a65dc35b0a7d32e6296852b004532de2ea8628996b10ec2504c3384a630ca659c2d10c9d32662568c98996316a40464caf98160c8a656c61d0ccd32ae16b832299531b9c3594ca783be1602652c1df0589328e2cf8664994312dc02a8053193f059c0954c9d8efe18a264dc3f9084a023264cc42b091d2fe611d82c117f1325e02d809d0119325600981a69927130c25245e38aaa1d842f14c91807201c2647c14b01562fba646c221063e0bb2551c52f0afd2a8655185531541322e0168070991313c4643c43b093d32160a680bb022d320e30e86649903029463fc033009531f621d84bf09c2127a63dc145022d31e604980290776019a626c53718990cd626383d886630cd4198864e98ef19f419d4c7587ce1c52639c61d0ce213a43334bbd977a0c82638c5b10cc531be2cf858298db12ac34145c78b8e193a635c08b084d31a6339866498cf055c1884c658992193a631c31904ce0b2a630c2f50119317e0ab8b7a98bb0d0c1c14c5b8b42023262cc34d06f92dee1218b7a98af14a42c243f787ee109a615c5c10c9d3096010837a983f09bc0644bd997b20c4214bc13901620a5a0d6cb7f03592fd62018be386920e325ecc2430cc52f061a18384970f18743314b5f827202c406a479d8cc2090c18c4799970215123cbc6410f2b1bfc191434d869e0d342fc47938ce218742748662808f00bc02347918156109a360c6c10d56036a361c62505310a5e35480da851f0a3c2f88296827b04f4361478b80a61e2a32dc6350cb51e261a88b868f030f9c5f147798442307a3bbc3f318550c5631a83148ee318e45fa476f8c6a2f623b6c6351781123631b848c891318dc24445438bfa150a2a2c5fd0a89019e029806683a7015c0e9410f80aa043a1c2c0450709) (ReplayFast.packedGroup 6 0x174c3b24f498a062d227a3c6d90ebd3d160d0880a9e870d846f24f4186c23cf279fc1b50aa93cf639c8f1e9e7702242134b5184922d4279cc591099a3ad2634c23d18d13cde21e8e769e6b17ec7104f33887a17e2798cba909151ce639c872d1bc93cbe3a8879f0cad3cb63a8879f0cb93cae14d8cd69e5313343334f2782d20c9a792c61d1e050ef61ae840d08920ef438e872e9e47133470e4f2186ba37925cdcb9b0c513c7e21587649e3b03843614f1b802a00841bc4f198ba634b269ec6031a793c5e4e084b5139934ce2158d329e2b074403181fc9e2709241904f118966113a787cf0705892616304860d0c162612786c4b50956247a785c2c70592017c7834f0980ba017c1644f0784da09bc0114b9197223c0a782c5790bf13c0e33982f70ccd3c063018dd49dff2dfc0d34efd82c2357a75ac66d1d693bee31a86090b12353a77cc1610251389e25b8e269417162c6c649e993d212bc25589ec93d3282c25a89e89def248425789369ab317ec6ac4ef582ce357a779c4b7096224da778c60509922ba2777c40d0a093bb62fa82c49dd7099c6c24ee9807a0dea773c4b712893b9625e84b713d93b8e25b84bd13d53b860b38d6a9dbf12dc25e89209dbb12f44914edb898210dc76cc03f0076115a668c4d10e721e846658bc90212334276bc60104ce18642fc4ed5811204624fac4b1096e27d2344c2450d1218a2769c591048a1722768cb9b18053b3e2c587509abb35743ae4ecd8c9a04641654ecb837a15b2764c36108913b1e1b18cec9d8b031c4194e679806399a631c11918c60b22604c01518113b0e30c829d05211d1e3a3877a9d8314943058b649d7f1d443be8bcc9d7b182c4704bc785ae2f1a69ec6251a7934b62ff8d2c8d5f107c29040f18e661abc0784ebb8c022ba275cc16702be20aa75bc4bb0bfe388275ac6150cc53ace30985fd0c553a9e25d8ea69d6310242c885c89d5f00dc03a43578042005c1ab43c380ca0f0a756c3631bd53aae34187591bd53aa60ac8e409d4f12f448e4ea5859e099c17882c69d47097c74946d78dae07f26eec0650f1e1c7c1e1435786ae0d2c6ee4ea186f2153a74fc4bb096e12f44f14e9d806e01c274dc1670f2d3a6612282109d2f1aec37f816705a22e3c162810905ae327c1928063048a085274ac10919693a4e1fa84010b912e462f88b909d230c1c747c61f0ccd3a363198ab499e333c42274c638232318a4bbc97705c227ea745cb8f058a053c08c4e8997021502743c06d042929ae02a80530fc6349c2a98a6a9d0b149c741c6210bf11fee18f86550ff521160b3815f10893a062e182189cff080c2e44e7d8c6a344a73dc089063139e666685069cef18742fc4e7582be39aa739c473019133e61698cf89ce317ec2fe894a9cdf0b6471c4e238cda388a736c1671cd70b8471c4e69803e005c0664e67979a254233bc6010cee193a732c61105c2196272ec3071cb9398e61985c89cc319cc3314e5f8c4215b272ec61f0cd5396e30d856c9c6b38d43d04e59823e0c8a72bc14d0176046272ac77f0c5d394e47d82e111a92d0e5a08b010a062d0a728c42b0911393e21f85f89c9b17cc07180c29c97026434c4e4989a21e6a723c1671c7b38f41934e4597521d2267ac60119e918b6063862c9c87005c0d54e418cf6148271fccc9089d33e63008cf897332e6431747958f2a1cca71ecc9d0df538ee0b38e39995e2d5271bc37315ab06942a74ad395962b5432a8ad29c6b1dfc6014e338bf617fc4994e31828a0232717c2591c0538b62b7894281b3010406c4e2b82c220e2714cad1156a140c5694e2782ce04a2712c087022d388e30a86669823304432c4e218c6a18243154dc58c1218344724d6f897a35ba2b3c4650acd340e3088d02849f02641274b7b80b62dea013c0271b8935ce2618d729b0b18146c24ccb8956332a3c0c0970f011de604a87788eef050c3bb4b7589562dd2141c193050538061f18e009c3f040c6fe4dfb82a237ea6f0c1511bc134be33e8d2e9c2f0b843b6479d82ae1e72663c4ad198d2e461678b909be719cc70b455d8aba37ca6efc23b1bbd38763378d889b2f00b46cb4bad8cda2eb25b3c23916cd386e31a87689c3306843d64e1785fa367a70ac1a10b163402709c23303851b1e0d0858b039634043ab86c69c23007400981aa98d31874634428385060702707c1890381198620281570cc213f2706c2d902ce2ada705c4f31969382601d80ce96f7026c5bd4c8b8136322a703c437094103460a880d0979712c45e54e058a66008a5e8c60917a1380e33e85c89c030d141d8839a9bff157c2014dfd8146013a6fdc3ff093613f26fcc535074a15fa6fbc017019137d60ef82109be717b42f385f317a608cc0df4df1807201ba6f7c34307ca31e434a870b0705012601980489bdb02940274deb8b1214fa6c6c60b0a4a363431443bf896a0efa6f4c58916c906de2a981b69bcf132422b4de5895a10ac2244bd197a2195a6f1c6890c5d344e689850a9bc3126c08c4ddf856a2e4a6ebc1331bad37760d3854e9bb719bc3314dd9896e142a6ebc0950d0d3756337864e9ba717bc2fb82989ba31c5c1ce4dcf815e03526e6c14101a9372e26183dc8a370f5461545158a2a146a6e4c4831b8f132421a84568a37146c3274dc583e6019a6e1c7830c5d370635187270829))) (q (q (ReplayFast.packedGroup 6 0x417e25b89b2840b0b4410282350596053c0464993896212dc4c94f0b80460454785426f8a52007c0ef826f194e315c5c78401022a0eb256ac37515a941760ef82d11bea085c04f8070a0b713cc5c34f6785ba3d9c7cc5059896e1d4282bc60b105d28c64e4893281af02bc06b4a2b9462171451550559296218c0d088968ecf217c4a081a111211a363468766a0a7365c10a505185ae3472827c1df1a0941360ab8d10a09701ac10c47038e0e1c0a1e9c3d31921412609f8dce9ed3180c3028f69125d411e27c8da4a08b188c14c5043880611b2820c6110c6a0b9c5ae4f3f8a5e160274cc6131e7d33b629785ab0b01330e16c8b530642074474c40d19926034424f4c2599da330a0dec5f90ada2f4c0de428d802a30920dec23f051a06f281fc03500e9393e2d58df29a33393c0114405880a346281ec61d09f6199a69ac2e70c1a3fc469a8c02a07710141ff8aa2858f0544163503988760d527f8c1b51fe140de80282fd1b3e0cdc0b885a6a06b1814260864e9b7313446dc5033897e0462818c64d042940be0168074a0570b9c13182aca05317fc4134fb78a5e3eda7a5cf4b205240aa19ac41f066940b62ce8aa29e9704948154dad8c2606d47f54ae789a22d645d48f4b0cad2ae66d68d6a950317fc25d875094e729cc091811f150129ce539812515cd2abe5578121157140ae53e811f14dd40a60918ae2a04f237c0d088829dff00c477f41e18b5e07842c050259a46079a61fc3ff1b4106460c88c3ea0470d3c1bd50219a462e7a424c0131091407e13182aea03b054408b501b80ae01545364849803e0dea11cc191047206f2066c02f019920f642489bf02c220f2424c16702be212280cc55d1a4a153a13ec041008609f280bc3a71925405625f84e50941090612081c2a02712ec6a750118982382a807c4b71abd403625d80c7089d2ab62fe8aad0ba2173c74440f181e2113a805c61d0cc613cc804c3ff0759401e74985a10afd40160b682fb066d400e2c88e2e9c4317ec25e8e209ec70b4c12c8f62a00300fc7d14be9828a01740558be89fff05046e74bef814e055c5f74de187d60d1c1c1419983ce06642bf40bb81763782288c0a70a220fe27fec5290b013fee2cf85809c0f13047034f2985ae3ca27fcc52f194d3fde37486f91f313fd625a87509fe70e642bf47438de21d0a7f8c26304f13fbe0848770980b30145e64fed896639e22abccff0aad3fae13182d904f13fa62cf8cd2994b0b446524fe7994e077c776424f8446093a7f2c66f1ec927d625d89f496f7055c5bd4df585a237d2013c091004d3efe25f8fbe827704c409d413d80aa04f2355c0410d553f8e0188bc29d9f17f47674fe18a0a33f45db4cf18bfe33c2128c25704a202327efc67109d214827eec4af0d053f6e0af8bae8b6f186c2db86649fb304342454fd789de1482658ccaf0c51169e2d38cb09fab13b46d24baf896210ac063844b175e2f2a68cc2371a313f4e18082ff011936d60b38db49fa313443b64fcf8b022d9c2b64fcd80ba01842524e4f9f16393a786c28b0bf11ac62fb8cdc852f0a5c3584ef79e1a3bda78bcf17096612e44e24fcb87ea109a7cfc1bf051d14b62968f9e9f930b844684fc78a52153a7e2c2010b913cce3128f329f8724b46f289368e731ce47284fc18b4608c42e44fbf89c232d27dec477055122b66f288ac9f7718e447c4fb986da10e422b4fb78b3a16026b1c5d5176d2cee02e805f05952c4e59d8d6316253e8e0308fa2858f055c1634fb585ba0aba7d9c4b30a15020e03c808304bd3ec61488f1d05513ebe16c88e49f5b3e2c6c1c43b1b053eae62384a29f4b022c7d24231846208dc2c04fa98462079a79dc07b1e752f860438be09f4f16f46694fa580fe097a0a6c14d0176039a64ac01d19293e8e1a580229f430d2c74983ac9f3f00540108ea08b33166437a86f29f3b096410c435586aa0eb27cdc23f037d3e6616e83229f2f14a4669858503163e321d1c3a307b13d261d58cd296872d0c18f8f489a73182469c8c0292c7188c7c585f892b7256c4b14f9585ba25527c9cf8d19a53e462c68928910321fc6f28880862f01f403d83169f1f11642308b7e9c9f18947274f8d8b0a168c0f348c99bca2322315c5fb130a18aa7c5c2691f15117622e85f89f1709ac01143f987f2109a7c4c241037d262e25a8f8892c7262c17389629f13103428540f581ea35dc1474a0f8c4a10fc13585f8941b13345e8465d8cba347450684d1141d2f3e3128bce9f0f18942fb82909f0b33842414c1185ba30441584f8385ba0ab24adc2e105ba256a7c0c0e519bd3dfe37187a0817302dc05c85f89efb09ac148443d887a0d627bdc263172f06d45cb4f7989d603942364c618cbe17e2179c2f318c13dde03e807b06313dd64c286289ee708d418c4f71860e1b927b7c2e1064127261b189c89edb13a470e4f6b981e10527b4c91d06be243a798cf310f193d9e6d686589e8f38547a381fe9d53133475449c986c227226b0c35f1ac13d9618485a90cc9108627686688833108420c808c9ec719f419e4e058cfa2e8c1a045318a6238127b0c36908ad3d7e2f0848a8d7b1c9c35e4f5d812e1a626e1cdc30a813d6e36a86f89eb302642094f578e021a427aac66f0cc9370e3ad8dc29ea713e43314f518cde367a7a7c4cd0cb53d3612481f89e97) (ReplayFast.packedGroup 6 0x1b924fcc1df05a2085a4dcd033189d26562648cf492fb19ec5b047af8cf633da3bcc93910ba223c70a893a8e1f057c71c470d8b3a3fe236ec5a318b51b5e1b88de68d8b175c5b246bf8c8a0f822b2c9370d7e15943c946c18ba6173c25d8cc48acb159435fc609127d15962d285648ad7173c6ac45658c162824305860d12fa13a46a089b90ce23a444ca8c7305ae11bc4fc85d50ba612ec317877d0f0e1ba439586ff055e3964225455d803e37da26ec0c7125511ae2b2837e829701841ff814a88bb0b3c19d43859f1216021c1c25906710d4e30086190cf23b0c14983390aba11721a2ccd3204615fa148c58d1bb90a262c68065097a1b5a143c1df0b090a0e011853703ca09fe1d3858484eb01bc0508b9c849f12ec25b89fe838f17d42f68290836f0f9c0a18714835f090c68d4193816a04620c8c09718e9060601c8fa281ef0f2c03940e787422a8a05dc50309b9002e6118d24800f2f4c0df4005800a29a40038a611bfe005c84e4007800a29a48398a5903220d1453282751c3e294405d8a4d026601041f2800701d2369c5f98a5f14a60e3c073869d0e160a1c1c28a55038e002a073c0570f5e295c0e381b6800f387c52880bb149a0d14532827520e629640c883e50266001c84f8686800f41cc52c8191017629341a28a6507ca387c528813304ea002484f86aa800b41cc52c800514c20d14532824f14aa424c0c04005868a29941f4859120e629640c882751c3e294405d8a4d0266296c0738a5501ee015c02c805514ae298c527837f0aa200140038a5d08be09cc36240f7a14e0d14532827507d202ec526804120e629640c88e1f14a204cc351874514b6140c6e083af01ee06bc53140f7868a299413f81071b4d039e508856517ce0a0c0c983531e66070205dc0bb14ca029c84340bb9c3e2944073813714ce11ac530906d0176298a073c56b0d7e41c4508828914c2296c07b86c101ce013403f8469050a005c5c242898512297c0198a5b01ee0132144c343071e0f940c8827514b6011470f8a510d7e41c407b80e7051209cc52e83830e1a1c2c377869d177e0154850424fa11a093a1c2c3e5071e2f02127c3e51bda013c026828714b201f400a870f044606fc3b585510b2d0606530824f211e0604529424f849e1b74385908d050f0f940278da7009a01f452f8015071e0d0c0df85510709093e70f8a51049e1de418e8a5d14b60a1c84b4711869237fa11bc0ad046d1b166838bf90ce6361a35fc013213915ae8448a588ad315a42b585f887f7197c78243898cc617b42bf422d826e2dba0dbca550ac2349a0d7c51f090a136a005c2750086387c5288da714be002c1c78a670f5e2dba0c0ca55030229840db86c50d7e06bc38883f1045a154c0218e1f14a242141c48a5f001200cc1fd8a67068a299413a909517fd0fee70f8a51026e1a74047804a846f08dc1fd400b9c3e29448368a6307fe0184838800b14b202945bb85bd14aa154c534400b8aa242448478a53038e296c52a8107009e013403e800aa123387c5289095212206442a88e1f14a241b453183e504ea01148558a570af629a42a98d2714a942ae02b81eb0d1d1aae3558382a15308ac0034275812e09d262ec38f18b941e603d804ea0e301ec8388a5a8d8303dc0274345a0f2296a13ace1f14a106e61f183450739002e00a81be800f04fc0208275000a1a7434286bf001606e2002c005000e1b02853c45f14cd064e0c98195142226225b7c3e716dd2f9e2b28be707194296052808ca14704d41108714a143293c1558116a0db427c836509582664252836c097008a0f8c02c907314b20644836869d026e04cc84a8a66a0e741cc52d41918436087410f822314ae29540c88a68a13f0e3c52f8033213b4234026509b80261cfa84cc099082d09360f5824c870f0fc41c34c099812012a84bc107053d42562318a4ca127071c848ca53211f369452d508d820e296a845c76b0b2d02ee0998131149e02ec5265089814a421e02780f714b542162a9834307e20e226d2c10717e530e6337808d0b4e30e46d24aff8a062bfa32ec6590c12197240cc8191083163442048c18b16162446048158b122052821c4352085354e7a58d5292b30b8416e89589313119422d85f892bf257c173898892af0b444ab50839022031c44650818cde40f2066c2592102033470f8a228d3f180c34f50818c024202066c2590c02365c0669081820e0aa2607c017071903366078605142a049450d80ff019941fe7db8574819f00f4067507d806a033a69dc25b186630d402d8d3a99bb18041548a1a981f004c12d804a8827303c2094b8f85523372343c6870d560036006838292af2e3c0a782c4901f02841ea83f8901b203c40648ad8b160d84456487185ba0b844ab480f82c2057c438480d901e059c406507b89fa02040465079820e2f7a83bc0bf022d3e561708f94a0eb16340fe48b38b1222ca67dccfb1bc941ce0529071820e013a837c3cd092230fa741c4351d053eae21580c708952ae655c8e1681030214040806100ba3eaa59dc2cf1675161e030805f0b0d0f1603283c49d3712dc74d506d8e163782835c26716752ac602f805d04ce2e3a541ca83156141a6238837ca0cf018402f8584a0cb11541be506380be017416782c89cff191c2cf8e7f1ff54186010801f04e1264625b84bb1321)) (q (ReplayFast.packedGroup 6 0x337c31282d30c8e35ec2ce8fb70ad2080c83b85c9055211dc79d4fef9282059c48245698c9615a414c4e0d956e10ec168864d196a321466f849f0c96053c3c4d0770f11382e21d864d0c96191c279905b212615dc24f4ab785a20b4c3268647156e13cc84b8e0a956f2adc16982d10456427c1898e0d11ca0b747f788dd02ce3fdc23c906511c53fde46c80cb103a05ec8504fef91b211d423b80cb0546429c40e4e0d956e0b4c168822b213e0b647068e391fde057c0b3883308ee251a706cab705a60b44115909f06263fdc49a895308f211d40658ec502f638344a34ff7956e0b4c168822b213e098c32690ab08f211dc4a281671572133465a81091fee3ed2855cab705a60b44115909f05b20c4c06590ad08ea20c48558932a15b08ac0658ab705a60b4484f82d9062605ec856882b125a057c85050ad956e059c16982d10456427c16c8313053e2c0a55bc2d305a208ac84f83131216234c47f82e7215a242423c8475019620840bd8903018e058455b50ad85a6234c48582d10456427c7f7c61105ce19343cd8629099a1df465a86e91fdd42ae15190a7818e2b2a84fc8e70626427c47c88f111da234417081671c7223dc23c80cb02f6207c850c0c7156d427e23a847711a223e447b8e75103d3a562668e94a13b15a414a50978c3a199c0a78a6695bf2b2c58180eb15bd2a66581812515313dee4248456907314bc2ba422b88e620e2113c22b044e2ca241ccda70c9a10ec41c84568f9b19343e6843b1ef6115c7f0c4731b4d3dee3e6883988e635fa3e6c8390ae61f326bec28106251f3641c863f05a20b4c3e6890910c6191c325864d0a52424c4a988f705ba24642b7894f0c1e35f426684e1128a10347f04d7d929e23dc16e843b196a127c0848c8506fe337c471901f15ca3dea3e6c6470c96193416888390a52424c24282d31afa23fc49a88ed0f9e1f342b782dd12621dbc3cd8d9107e616540b3813702c601da84ac2dd0f35424e21d84f31c1618743338e77210f053c83b4d7d90720b44169864d0c8e421c317877d0f061dec3c286e90e262d643a78d7c9ddf42446bd4d7d8ade42247778cb51afa042423b9093212a23c44a3877111b942561ae840d072d424e474891b0ee22352777c63f099a13848468eef0a0e059c47d508d91e2240c6d98946a10f0b441d788390a5210ec3268bf30a9e2e5478d8bc11c7f00cc7d149b59f7e138463d85209073162431f8647210e20e423a84771b1e24bc846894b122a0d743048e3e9073421c2c482d105a61934323883911e6422448a85890c7e25344a0892f120a252c0b3840d06ba0b74304850b1fc21d2c26686e90e5632d422481090bc23ed241cc589210e0b4c23c863302f642540bd83af06ee26d44dd8839134205848495095875e0ddc4a0892f122a059c849c35d160942462318c851969423e31086170ae9421e16882d30c8e1624843908d929a42262cf905aa10f11c4239846f0b12252c4a088f3120a3b244164bc1978212927d5c0bf02393d86173876c9d8f16247634f59895a3eaa764c16920c912ce2598ec89d0718147414db187d23d6264fc4b7193d328e1f58db083730ec40dc4a5f8cfa297a62ec3e518b930263378ca2901f0294604404781fe011a287c50f101d14ce2648f6083c314cc0f04c4b84b2312a802c29b2009411e30e9046a037014c80d43d381420f4a5a1c159168503d608280f49bdf0e3c6f74c6985fe31a21dec4b307793b3625f8ecc8747130c1d14f9d85a63e727bcc6251ef134ce2568d32a10b06a40d5818b206141ce04e8c90978717ec49e432f80762f0a194c329065e193a2cdc1430caa166a11fc23f0385309625a8363184941c65cc8bb4a0db17ec3418d4f0eb217446bc50659f32302e6058c02a0470b5c6c84ff19e32353a62dcc5b0ea533f667e8db4867719cc19d4e878c263fc2161c2c31d0e3c1a7afc58b1a9d308e12c8c231f392ae60b38ab89eab349c1624f31818e03c20edc1db05953c16258810d1e613b1e25c8ec69da3149474c4ead8c6634ba745c5fd0a4a16245c08d788f5f18143d746af8cf6131c35741ad9db606b21c1c2d30cfa0e0a734c37706fa00e45bc4e5984ce02fc63d4e4b8bfa17fc4e74df78b1a41625dfc455177d1b3e02b86ce807b00f48324de787d2392a6eec45501950a4e1498295047e001a6e0c14f063132a6086815f05b22f2c654901e9b47043480f4d878a4a3ab2692c4d117690cee19d86669a430bdc19d8f028ee718e413187729a3713cc67bc43b199d31d629185d11ab61602639c27f0be6405a077c04101dd316e37f8f98984706a460e81aa97cf31342c24bd9896a3bba068c437074e034422b440b8816134c76842758a5209fc7e38d73006e082413a45b59fa642042d345618ac20902202c5b50cc50cee339833b067210143324bd397921e7c37487371ebe0aba5e0c117023a054424f4bbf807a39a41be41ed80c607b45894b77921a0d8c4874b6f9262031c4174b65813a01ca534c59f1be5299e5ec866694cb0b6417389a687eb0fd41d64a638d06175c29f4a6185a2077c1378e8a8d1b3fc43468e9894bf0b4c81a4a5d8cf6193a52dc59f14b318747aa4a578ada16445e84a5589561344690848a94a7161410b84011b45294601081e7047a37e2527c3a718dd293629b827e942318e46a74a0982ae) (ReplayFast.packedGroup 6 0x407c3b882d714b6242a605c59f1cfe0f1c2bf4a4185b238e416c8a410dd2047c80f4bd3925a13444954a418efa2d5251ec4010759289e1cc8582932315cc49c495b821a24f241ecc0b06451f4676289348f4f07642c147958bea39323c5c1d11f6d1b0608684b117a5093e23b824e8b972e5406744e989ba20a2235c90110422ebc47f43e387660f8c3c542658ab62f8a127c4e908d611d4237822b05a207a41278829104e207c41884ad05ba04345e984d909ae182416e87a720ca18a43b781630efa1ba47da82b104ca08a4367424f82be172c36088f7049e23ba360c15f175e419449e45cb9266419447644e988d611bc23a822b05a20b4c32686470b9624d449988270c3a13a4333815f2045172e25d85cb0c423b1406387d10c3a13a433186671052207c411824305ae04343ca86c1061e207480f8ba716a91e5621584490e621e145e685ab16dd1b061ad835d104a10642908c3b07c1172e2e588f9103e23bc30e84e90cce057c7ac82d70f29172e27f862b0c3a13a433382d70b9624f47ed88308c5724fc7ed88328b9713c42b288290c52057c65744f19576043439487310dce1e1465b82ae88d711bc23a822b05a611ac323846f08ea240448588ff1212208430e84e90cc63d643988785179a16ac483446b85a6240447f89091042093e0638bfc84570b44169822b09e2093c235846f1c16242c2e584bb11fd172e79a890888d7093c23b82d108de382c115846b0c561b0406385cb126918ae235824f08ee13c4168846f1c66382c115846f0c561b064198eb7104d18ae23785cb11f224d431c86c12025172e0af863520ca182480988ec88d713c432682d1049e11bc23b8fbf190a13841698e0b0876254c235862519be35ec15485ca8c4320c406389328b973214691907920ed11ae06583130546256c4188c8515be426c63d424f85a60b44278822b049e1894235862b0b9626442e582d305a208ac278824f0c4a11ac3158621128623c446e8d3510bd172e1688e0b128e0b4c1688e0b12160b4c168822b09e2382c127862508d618ac2e5868f9f5e23e22e5c5fb0626242c74d85cb148118ae7058953128a256c31a8e0b062618ac74d89088c5728f42e5c473054511ae12786250c4213c416982d1045611ac2e5460791ce1dc4469446b9c1611ac31a8e330c0e3a6c4c8895a8c0f264448445cb85a60b4411584f11c16093c30386210c4a11ac31a8e3303d22514481892d128623c43eb87d911ba21c425d8d350cb641043cb8b6907e6088c09b81630d1d11ae4a389531f7612dc315424f89e20b4c168822b0876193412784a1099a11ac2e58e331c16251c48588f9096e059c51345cb88d6193421d824f094213c416982d10456172c2398e0b107a17ec266894711f212dc513c6391abd172e705895288d7093c27882d308d62424326843b0942133427882d1045623dc16e85cb144e13c477345cb8b962edc67e8944944f18d477a894488d711ac115899088d711ac169890288d7193421d824f0942133416982d11c16316c326843b049e1284266822b0bf618d425b8ef4849f08ac12784cd08d6289c79a84b705a60b447058c5b9c6a4232513c2d11c16289c25b8946944f0b4470588f905a20b4c705890b045611ac2fd82d11c1618e43a8874b049e13346da894688d70b442788e0b12a60b4412784cd09e20b4c23546f78dce17547da446b91ee24244a28db502ce316a1a8c2dd1ac63ed2127c6f70876193424f82d1190a11b41a883fd02120b4c705822b0c962e142358261049e18bc3be86e90bf6289c4a388f9096e34da513c99111e23ed4481424f85a60b44325843b170a382c6be8e5909e208ac12789451212254c47b816705ba18d45138796849f13c41698daf049d348e325909c88d70d441fe8c8508d62e14843828e8def10ec32682d1190a11b432586f7022235ec297898904e2348c7db4fcd85b2407a4c8c4b71e691e2625b8d588def10ec326849f05a23214236864b0f1113c616884751c160b44278847104560b4c37b899111d623e447688f10c6a3f3447446f78c9a11c476f86391fee1bdc54086f920be24a448d8fcd128d417e7cc815f02ce3a5623c882a8def18e449a892d05ba059c7cc87970df21bdc2e585cd0dd22d645db8e951f693fde47e890311fe23ec7e6ca810e9617fc1ae840d19e2142c0928d6c9c1b059c7cc4ab78bea0a4a278c4710c2e10ec3268fcd05a2192c6679017074e13d483b81170bf2004c2948c591ae6082c03586dd0b050fe625d905e84570fe47fb8e0d09ea0b4455b864b045611e427885748457193416883f91c1a424427a84e1156e1894115843b09060b4432586330ae20a4c83b90169f3f31546d387cd97be0f82278c43b0a5e405c83b8d8287f3424c706864d05a2424427a84f109c22adc70586250f9a10ec493857105a60b44326864b0c8e18cc14985f504d23e7c83d83f91f813e7e03e83171f3d424e8498ff7212f189c2ba50939c1a193416884cd156e382c3e6843b05a6192c2978a0f17820e9c47e88eb212a24a27fbce0d0c9a0b4455b8e0b0f9a0b4c32585731fee10ec1d38529141e2f027fbc4cd11fa23ac4949095124d38367fb8ab708760b443268cb5190a127c66f8e0d08d60a3a7fbce0d156e0b443268cb5190a18947fb85711af53fde21d864d093e0e9c1688cb5190a)))) (q (q (ReplayFast.packedGroup 6 0x32c55484dd09a205a40bd80cb1552031c49a844d8b3e3ad21efc90311e224dc23c882b02be11c45d7892c864b018c127822b05a60c941ef890302be3a521f6cfcd15ca36b21efc57308e20f7c0b3890111f63d0447f43df928224e423889050ace24ba192c2d305a208ac12782db00c6185c19280c115da11e40bd40c1823a046c72b80c1003e02241c6846c864b191c326806305a208ac127847917be37b462a8bf3009a013c2e48213002601ec03f859f0af6047462342af88f2208a031c24f04563bcc16d806305a20b4c3238945121224f447b8167021a0abc49e894507be0ee437c874b0f3e0c942848245081217242c8859f0cba254a1efc2d705ba296c4a942af85a6093c266864700c608ac49e894509a2254c30e866705ae24240b38ef31a1e0b4447b810d0dd21cdc15782b10bc20744247839918dd0b6e031824f045615c44a2893d05b613342688e1d12a50b6e031857105a223dc115893d021a0b4c484824f128a059c16d8d0f07731ba439b82af0bc21d9216dc8f712120b5c16e86e512a50a162158639198903ee410816108d503661cc902c816b0aa455a40b39f2a263a031c285049e08ac16882d30c8e3bcc360806311e2239c47780b308e623b2059c167157633046da8cef0e66133447c86ff0c3a30ea031c24f04560a142b489370fda24b403187291575018e32682d10456093c14282d30d8215a448187ed016624dc496842b021a3bcc2fd8ba91932122c1cc84cd016a1df435a8d37025a018c1dc83df124102d65e68c03128638744a340b3926e24b4215810d0fb23bcc1ad844d0e521ccc3988ba90d761e1464c848b025204b41f68063016602d408e810d1556058c0ac80e901f62d5427880d9154902d6009801f0c520df43058e2c8167058c08680e9019e02cc05a810116aa13c456b80d985b603622b4c22b05a61d4c4808167049e3bcc83285688ea71b04127822b1de60b4c1428647021a1d4c0b387c10fda23fc55d8bab1e3d1fb623986c08f83059c26684d11216187433382d709e21f023a9cbcb0d6e1acc35c877f0e5a2ea437e8abb0ea61f0623988fe8ea7043419182d705b21f0426687528f8311cc46c8e8f0fd91d4e65f848a8d83093c11582d3050a0b4432386c1103e20a44158821021a059c71386bb0d721d4c37e8e0d064620cc16b861d0cce1e562668db48d830b4c127822b05a2191c36088f111ce23bc0af87950df61d341918bb519de0b5c2668cad11f11e5616886c105a6239c3bf8b5511e91b06127822b1de60b4c14286470d82240c49b815f195204345e588dd0d661ae43128ba90dce1bf41918f9905ae251c33384cd091612342f083990566074463746c1849e08ac77982d3050a058436089011d9215a62b4893e8d8305845e58e550d6d1a3e2d58aa28acf3c7c7228db48a570b7436043b581462fb2142c285049e189c241824f050a1a3c312822b1de6264c169852b076a24b447f87950f8114ae7798901126e059c8328a67127d0ed6215824f0d1e08ac77989930c721934325810d0ace244c6ac862f0efa1cac39b8de51932122c1ad83b506c20e64266892112820f641ef820f0a9e17cc2fa852b08362e14670456793260434127822b1de60b4c31c864d0ace3564317877d0d6a1cac39b8de5193234cc1ad83b50732242c4948c9f00c60f7a2b3c68f0c4a264c323862f0efa1ba439b8c991e3e0e6426686670cc60b5c15881d10b6216142f9856719c11fb649a82dd17a61b023e0c92b11fe301449a479582ce299a347c68f050a236411588db05a6093c46988dd02ce264c086842b14aa239430e8ef314cd0a16127822b1de6264c34782d3050a237446d88d302ce301447285698c3a299a142c64d05a60b44115824f018a264c21a8457050a0da43ca86251f56046c72b808902a23e040a7856907191e5632684350dae115c1b487c11f1629c43ca8d848f83017c03087d518de1f6c3e08c050fd929c67c580230a6e3612142c64d05a60b44115824f0c4e0314347899315c611cc0bd843508ae0a141bd80130072047431382d305523d2a142c2d3132618e4127862704563bcc32680c505a21a3c571828511f623f45388904850b0314326843508ae0d2c1a7858504160b44115801f023a0d243258625069a0b4c127899308e605ec605828494e3162483642858c4a03147a58281050a29c423682dd099a20cc838894698170d3c6054ae3886a115c7dc8ce306ea2b8c6aa8cae95c711cc0bd88dd11aa236c46b82a311a6059c206810d15c62c2c79d811a995f10d47c58d851a7a32e43ca811b011205441c68f80990b36fc2594c0589a24252533c62f0f0a1d3c3238d911e52141a1f1c09307c5290616b8a5a93271a3c16882d311ce290423988f585a208ac127899311e22344477881f0c4a0b4453388f520e213342688e1d11f1299e16881670c8e30145338d92987732ac3334a4185a20b4c473824f11e2059c11588ef0d1e234431289930c8e2904479856f11ea182c73c8d9114cf133426882d70cce23e2520c2d111da08ac477842b049e23c416988e711d212cc398872b0f0a1d2c5e68c031b6a23d479188f88d1f0b4c1688a4111ce09cc127864711e2059c5aa8e391cd61e1416b868f0e9e40f430e8db5099a299a520c22b05a62904480810d1875316e26886c098771834314877d0dd2) (q (ReplayFast.packedGroup 6 0x167c1d38a4f1b6e06642f6823b181117be2c588b28bc738742b3c61d1ddd0abe4f082ae889b167c2728689177a310c2f7861f1ff6341c80a438989e6350216dc4b906c630942e885d31aba37aa157c90f11d20e241578a691c9624542b8891108ea0b6c42b842b0bb6159c48b42db92d60b6c23c8834855f243c1c4844d11d2244448982db055d159e29282630c2606d43ba8f390bc511361c486150c0233042638c4f1faa0b542268d45083e19bc2778c331a550e2648783890ace392c2ed879313ea26944ea89d9116a162c341877f179a275c2d28df316aa25a24d2c9191c96159c1c488e90f2627d4215891513b629a44d249db8c1a22242c58bae934b176c44d858b1d9e3c143be859f099a2f3469e4795982e09642cf8c2f1c062e34211841b07923f4c638857e8acf243c4748793071227d472585db0ace27544ec899d116a274c2c5905902ce1df46918d5e8acf392c2ed842b13b6159c4d288a7133e162c82c8f050efa133469045678cde1e542c58567116d1e5648c842b0bb61a0c3bf8bcd16aa34642ed878f0e9e167c3ca8d3d8cde3874331861f12dd34662ed89dd1e463c124edc66f1342276c2b3c10d0ace133430e859f0cc50e26660866f0b3e29fc6178d3d1a32172421183c918de15fc1c481d90bda30e40ab8c089a7b018c3274c2f94fe167c33785e50bce033460486631ff6401c2e48157047630ba691c4cd179a38744eb4d219c3a2f344d14d1fa05a15d268cc25b0aea3874372902d1f6e0ffc8264d0f8a5e3f3a3c9c59f0f251dce0e885808a771dcc29d8de4998333044864c9b8cde3f5464d8e62957b08ec0cc8abd20413306487869f122a12e42cf81bd11d2343c66089109a1f0d8c2c48dbb122d33062158eb5099a1d545d48fd8985b31bc6608ffa8d3f15d40dece1d0dca055c2d2861b0cde14bc8168fb72076147c55e83ad1a22396c7e781bd002e096c34f864b185a1722686c52f205a40ec28f83ad00423b2a638c5ed18112e467638d56957b17bc1aa849918e1274629486031b6e2af42f785b913a12af61d385290b0a079480b8cfd066a0aec1b9836b1e150da619a836906e22e423cec5f504ce1e742c04335a02e044c66783a709860cd45ce8423157a1b740f1858299fb405c08a8ccf074e0b045f3858318be108c0348dca99cf077c7768286998b0dd46ca8456996f01d46b480371f8d176e31a85db12352aae7348b9c93a33554294863d13a209d22edc5db13c319bc84449d184fe0dcc0f282b7155527264e889c913c12ef625f84e50be617b424f85770d112ece25f84e50b3e31047fd8689056a17946274b9186f6405c08a828290e731342fc47fd818e04a23a6c5ab1ff11a262728d0c8c7b130c32745db8c6e19bc2cf868913a62e444ce863d0bb61bec3a687fd048a1724204887305ae0c7c6b38c4290e7176c37d86370d12274c5c88bb91339176e31b859f196e176c2e7877f0dc618a44ec8bad0ae20b5c183887313ae2ecc4b447fd8c6e2e444ce8a4106411a2630e8671196e3d9434484ed18e11a2631b868913b219c45c8899d0ffa32dc2ed85cf0b3e30242b8887305ae0c1c18589d712d202340da8a5504f209145de46898ce218dc5c8899d0ffa32dc2e7859f18120b5c185808d0d122952660c53520112e4630e8cb705ee30224dccf030bca0b3c5c88115022626e265fc4f31c4532de31c88e8978b2f1428543658582046a11bc8f503be0a1c2c185f512ae08da1a1c34306c932be1528336995b12fc52e4ca98982339a64fc6450b9131de24283ac98cb13846bd45198c06146261dc6371fb9309e16b8c42984b16246124c0b8b1214947554b1f963e2c6a602cb1b161e2c7e2a98b1e97a712c469b4bcb9b6e17cc6674baf9de6093c6a74bab859e0bdc7848d2090d7182c306886a970b15fc2c2823d20492d6e13188dc957b106c211907a950b18cc58a4a59861e42022dac5b51fa62962091ca850246048455e4a85800a047c5424aed80ba38c2048c091153e026454b40918122024c5a041eb83d62a22571c06304311aae1888e6106351a1e018804b00fa347c0c48c2680131a1c00486aa94ef014c02c8a76893312641ff835495af3ccc68c4aab8bf22aa6221844100452a9670480cf0a9d2a8e1438401194d299e01b81aa94ab10942e449998c6a18e44cc4101820237724c9c185044a074a4c7c53703ba160247ac2d103be085215fc14f057e41da466c64d067e0d040b881ae8fdb181463247c196aa2d6c732476586fe160a3a9cf3512891cce432872983422262384c5ed0b011b0631a8e8a8c573e2c786415382a6051c63b8be08c2f328c3848de08ad3077c7fe450987ba37c41ec44f189e227bc2c688cc89e3162c2c488be89bb16f47fe446b8a4a35e21efc3a715450c9630784d1176d0b6e0b08bae849f18dc31c88ee845704347e640c185b22ef46d6406380c611c416982d10456030407d824f05b623c447788ed02ce23a4215857311e612cc399872b0dfe1d2c1918cef05ae296c47c42db80c611c411580c1021a24ac23c822b00c60304086824f126e20a4169817b05a203ec0b38445018e032c74640fb9202043447340c180c60b6c127822b05a20b4c19283df08e20304473847901f5030623c84cd08e20f7c060881f1052209c268844d0c55030630b84cd01820f7c0b4817b08e2) (ReplayFast.packedGroup 6 0x25aa643c30b2101181e3068ebc81f703ec3034877897a12dc43b4a6582de29922cdc3f30b3525ce25d84bd12e521d625d887498e3059c6094c5b813a08524efc5db20b2277a5d3cba72055313e0508e9c89eb10d4260849f094a255427a907698733fc4616c5d90891308e18d833c98030b445f0c9c504212ec67fe8c570b620eb25d7c06b07b92d76128817505a60cf25aac4bb096e24b2572c4f3098235ea186c30d0b523d4255ec4f3190d21d625e887494cf17d466b4a6589ce14824eec6030a52283a4d4c9a90b1a22aa4ebc8f105ba240a1c2cd27070927562d08da0837f06fc7c48d7081bb0a6c17d80dd051d273e0b3898a939b163444449c59d3a08524e0c375134f3e2c6c249a18846106c04644ef8c3e0c3c27786669327162c508498d8b123fd24b8c26712e1261e25f864e92e33d5478e496d82c2142a4b5c4bd13c91ac66478f62800f1ac400341998332160a4b4c5f3093d259e21d84f51f01259603d807f09f925761698c2292ab181421b85f886070c0c182808c907f130c6e5849f00d22aa241bc21114ce08523b2c41d01191d160668be08e13182425584d1173506b621b81ac8da718e4767445d85e211720d6c605035906de11081b68da318d45ae453b85f6023226dc2d11fcd11b67328ed31edd0ee625d84bd138103561738fd109a204341dc879e81a72464059c5fb0bb602cc46a827b01a60354474891508da297c4e584db153a1e3226dc58b111111b648882e70cfa17ec2ed8c5b138616242c589c5116e0fe616987ec81ab11bc069c27b11aa1834601877d0ef61ba436f88e905ce098c681876f1a5209e426687712056034c08583f908da035425d84b7139903560a085db1d9e264c36886a901aa03a4241446d8dd240ac0e887710b2225a421d8fb70e121d9423643f998061df4374902b0ee2043408482630ef61b7c30682e704f2340c3b783f31a52050426684ff122a0fe425f8cb487f3176c4b78ecf1326136c3a286d284fb34cc677811f157504f6215853a81670abc059813d04f611bc47d883d02ce244a13dc2af1235074e2c48e20827b0abc05989550c1a09ec314877d0ef61ba436f883f01d225744b282630ee240ac69c827d04f204e40c28225106e04f430686290efa176c1fc8ecf03a630045af4965930e39b44c6495d934e38ec4ef483f890609ee4aa82af08ee09ea41bcc030f0e1bfc3cd876f07e61df42ed89cf13422a0473583210e1f07bc0b186ce84f71834059870f18061e6c3b7877d0ef61e1c1f986e90dbe1bfc41b82630ee240ac13d827900aa02c4112883f1cd61b2473a8dd6907f04240868fbf133920de4c38e75106d1c3e4d3870f107d255615780b312e225b44aa895d12ce18243cd84bb20ca1334508815902ce16244b586af12c91f061d5857e827b098c5aa8d030f824194694877d0f0e0fcc37486ff20563ed4364821d0279272e1738b590dce1db4266901f0212381a09ec0950279270e08684b1133f1e34373877092df12ec25889ca865316b42d7808c816702cc4ae80b314ca261a059c0b305b23e544b8430198120bfc180859f0cde181426485e3065230e217ec66f0b3e2af460442af855e11c417e4797847630b217ec2fd1231178e12e8bb085fb0abc3cb85e305ee181457484a9059e0bf4372899f0bb635442fd85db1d7e25ba2f1c7970cde0abc48a85e30b1616244ea89c30bde1a2445a49c394be0b4c3f689c293ab24542f1858b111212143cb82af0cde0b4c3f6869e8bc7275415789110982178a4eac79713aa0bf617e89da93ab23a448a85fb0bb6043425888d50f1a1b9c80f82d70dca3acc48b49d395ca0ab24cfc66f055e1fb481a899f116617ba4cfc66f055e40d43f689c70b1a22e4459c61d11651e5e3cb8473055d25a608689d48f2f208c48c8baf153a1e5c5d7866f055e275c4d0899f02c225a42c589d300c6229a4ebc797175e19bc157860502be187448a89dd1966130426488b293a716243f6899a92d317ec2ed900f1a9e1334305860d12d122ce33788b28f2f24645d7866f055e1e5c25b84b11536274c70587ec8f2f2ebc157891511f619bc0af8c4f0c3a018c3cb87ed13ad313e0af89dd8c3a1e5c2c588b714b60b5c6c947978bf619bc2ed87510f2e1df416b8bcd0dca199c4ee84cd1abd1cd639a848e957b2af46164a9d896e244a061c0c30dae008a54dc4bd096e27122b3c4f30acd19ae30d85ab0cd505de03f808902ed13e627c808c87632a741d983b115352a765a583bb153930966a48fd2880b187427c8404975f11bc15749a59d82245a157c9a5055e0bdc5d7861518112ebe15789a505ee276e37285748843097433984208b6b411c2da44219746169c21049b989ca26e24d2c9a5121d276604f8072934b23ec4ec89a50cde422482382af0c2a392c48a8baf0b163f9433789da975f12ec2ed86830e5a244455d8479106927663c989a5055e1854300866f0b3e422460489d91d6a0ad461649d98cde4224265864e934b2464157861d1fca411c3c9866f1c96276448a84bb134a162c4edc59f14fe3024185808d0846172412d888893b30abc7258f17122a26944ebc589121922ce2cf81df116526962ed86830ea21dfc3a58b55179a25a42668db512d63dc44ee49698cde3874748896e916730b43314835818e208a3bac5351e6d178e27985e28d13))) (q (q (ReplayFast.packedGroup 6 0x21ae02f846f0ade21ac43b8e751e6a2844432885314a70bdc52d49779bee2162463c1750db922f633f8529200e35542cf85b714aa396c7e984e5188521b631c886c910337146a7487f821a0ac202fc05f10f73f1c43ac0631a4121be16881df14a5219e82e803913f10ad62ed8a9b1ab1017e2b785291aaa180c02f82b51b6e130c2cf85b90c9e274416a42b58c4e39e47e3805f056a0dbc4fa82a106b63dd43be877b0f0e1cac39b8b590dbe1bfc433886f10f6387c7e3836f090627d45f28c7f01fe3ddc4b28d53021221d42c88cd315a60e6454c8655091a25da43acb5910ea197243dc4491bca178449d88db172e240243ac97715ce22f2437c8c71bca24fa433c88110ea21bc433887b1c2d21d66f2885c856b14a43018ffb0b3e334c1e68dd505aa0ad452d45cb8b3e19bc731405f9f8e0d6c64e852d172a39b44c286290efa1e1c39586ff0b96017c43a887f1d3e30e479a88c690ff379c7e3487590ea30e443f405f8b963f1c64e852d172a39ec019805e9cf73f1c73689850c5239ec3c386ff0ef62d642dd85b91d123a342c688911112221c747c1671abd3a3647e846d11ad3a267c888989ceb39d442c4e7b8b963f1c64e852d172a379e6aa8603195a12fc16a80330f823e8c55482bb0949172e7e38c9d172a14a473c84cb00660d143138fc7172a172c2968d6905423e8c6f38cd30b72351c63f80a30576354a73ccfc708ee369a73ac58d109539b62cf866f20b6398a64ecfc706ea30b6239804c9403173c64e49b7985a1d421e1c4bd07850d1678d8344918f26dc4638c711401398e6698e5b0b923e946d04e5b8b760f1c6694e598cfe261a426c5890b16213243cc4bf094113767d484dc909f213c2c688789cab3ff466981e701163682726ca550119392e62a8bdf07b51f366d3864d18aa1f326b3c07500e6004c6b3440386fe100c2c14e4587420232634c1f91eb63c4a3cbc9570231184e2cf866f0c3a296c61f87970cc516de2cf8e028aaf184c0da85571c290bfe33982ff0b6d094e03e825304762f8410a83d50b91309e0d08e4a98170d8c6054195838208e40ca8ffa96f336d40b384cd184e0c8a213c66f0b3e14a47fe8cd316f20ea403e84271f812de668a852d03cd27fe6348d1493db27fc1b189ec883310645bc49e586e6153a4e4c9e5139136fe044811a8f3317f43cc4c3f8cde167c61f8c0886b30d6401145b38b0a15fc2d98d14955f10d47bd4a7394e62abc0024d6780f6045a696c5810b0614d41d646678236053c0a8866698cf417401a89f8987f319c33145b1875a30fc2d84cbb8a4632ea467c6dd0b010d6655483589183230446747c180460eac5f3405f9b7e017c62687c1004533c62918e3a993f14942aa49c7938e38ea5fac4bb1acd294615f866a940713042b342fd8cde167c30e89e105f9257e337859f05fb0bf4331412982be04a2438c5890c810b6616c887112bd233e4f8858d119d23163418c39118922a62c4858b115127ee64f83d893df13342c88bca936317cc6db42cb858a0c64162814f059525de4bb89b093cf0dfc5fa857e938f00745e049bf86fe39144d9c021136505360a684631c0d265e0458e7a888f1da46788d2d0eb6111a4c0c53514a238b216cc997137e0b644c049b38a6a38ea4bcc6351e5d231631a863713f522f64bc82e1136522e646285890b1622f22f7c5ef138e163445c435987560d624f2c9e713de280a462c8c50b1a27924f7c35d06c227ba4f3c35f06c2279a420c58b108126f60b0815f1379211e2928e4a9077211c0b3883a9c9717f47444e45871a100c1bf808b033138ee7c6857e868b3e8c7c683448b6316c43344e358c3a16c47a94e31a0ce2b5a716c3a50b0927f61ff858293d70ea464449e393fa0d744f5487d86be0d844f1487b90fa134443d4e2b8a9a15d2713c1570635388e23085f89313025c854455b8ab62622705c37f0806334a704c52f1d05343e2ce8d0e9be312f47674561847215847fe4deb898a36026f3cfc71f46315a6eecfb71baf3ff42ba4dbf8b02160c0308c4c9b5f0f247e5487f9e6a21fa142c5ff050936b67cd82949afb17fc3b4875b06c214fc2ee8d2c997332e44d347478e8e18a26bdc825095e20a26b3c4b113f532d625e8cb49ac712c449f4d0b897612c44954963897624d2298cd0b0a62258a6afcb99131534f63148a638efa1dfc3ab8a62827b1cac09e4d398c723542694c0631a52085e02f805b042d34a6031861d208e321c7f28c3320960232691cb551aa134866cb8c8104310e8e1b583a2915f05844574d07802a0132673c1b5120d275e42a81a1110d26ee4eb894689f719bc65944f989f613e2422c8451c5626ea5dec29b1a0d299625f8a648167189c0594bb3977a2eca52ac67b14a91b162e786c481770f9c05d400b84b2002a1b2c14f06c929de1688ce689df19c4277453380aa29da21cc4390a65294e529858086a70a741a94a638bfa298a346c6130d192d0e2668b42858712dc74b42b985720b0a148c4bd052134661118de6840b016c1024d078cfa40da362c63b0d8907b612281ec81a3130c0684d03812a428a0c8c137032102ee09b80ba849b08741264a6b94d6406a66bcf091e1d330633d8cb2996b12c448f4b8789f62e1a4c1c60d0c16260a647c113191e128c2fb82c6991f044c25249c585a62714625496b8976) (ReplayFast.packedGroup 6 0x3cd4601858b0f0e1bfc69f8deb84ce23f44458d69994a2f1c6fa4d3f8e52358447e847711d620940af906483ff01940ff4cb9860e2eca64dc59f0db70c3464d8662849b0934753846f1dbd09366f58d611ad2093446b860d0c521df43c386ff0db61f1c6fa82450b7a34fc19047c79116213c65c46db8dd21ca469c844d1a7909366b089290e52189c6b482a11bd635843048c031e6a1df43bd8787109e1ba45ac86df0dfe235c1708e171cca3dbc19187c90f8e0fcc122824b048e056c6fa871511d60c4c36d8b531fd6093458b4deb9ac21ca447e4de783a23e0a6b4c8591ac3017c25e85890b9e0d7c79a827a9a7f0b5c26d466b899a0b5c3354d3d91fa235c49081671c720b5c1708a5b1251173e2fd8d3d0ba2173c69f40c591fa24a448f84e51c0e32a408480c508fa04a44124d3991fa235c475822b123d348679a8733155925c6178897088a3181431b8639127e114447c4d0d9c2a2042334c4bd1249144e33f8669066e144c70149d19aaa274264ec6711fad155e292855694cb19fc53245e38cfa178a4e1c5351c5910e631c89c2818710e40614c018b3a34325aec07916b92b9603d8c00907f01e441f473589621cd2466c645119926d625f89b48b3708bc2cd422d812e08b24e2c25913891e7630e8ae4860329fc18042b9857a1e7202ec05d0571081604f8204990f05c419b4c67a106162c6c749db8ce638d2420cd3711d51ca6394859f0e5221047ce8c171c5e02842da441d883a16942ba441d982e09647178a55083a3f4c4ed48418e5229a4394805f18ce2eac76f8c871082214c69c8850990f319c3948edf190e2eac4278c9d197306845564c9d910618346a78aad0c7206844424c878e5229a463387291756017c77188931246237c479858d1a712eae31382f720c60b3c339861d208e16d46438bab1746324615281710679319e3948f6d00be425a513c1d1144d1e5e0ef905d10ce319c0098017195231942fa879719a931961438aa307592e266978383171202746bb4c39a0061dba3c4c6390f11117614d845c984736e4758870893c73f446dc82d70b22136a394c9e30e512e061698a02942318146f549e399163e7243ec5910bba3a62394c05f13c621f443287290d8a24a444c88c10bf612f45c08d61123521f64f1887d184611bc508487d9116162443e4a119422278e02f894d00be224c304863513c63b746a74c2398061df431a8edf1d9d2af649a892905b6251a54dc3630a8d28464278ea71e69280e33e864e93c71634491487d9e6a12f444546bd8d7a1e02427c58b0b12222a426c87d13c52106426884e9033017403084a2902b2064420881493cf3cd44a649d58b12163444949c189720d74462405f8ade017a4dbc0e3052515de2c88ff286db130450184f3157a3bac2bb8e5c868b35547e389dd06d9017e02f8529068a35544e08fc6935314a42c289d51ff923162fd88c50efa18a42e78f18918b1cac4db45cb8c4a12fc8488a9a884f113c6f284e8868b3f1c43a86271cf2120c73c8fc71422017c1a288c5060e109c2e548c5868a39e47e3835b0a52284402f89e705ae14a46aa86030c4a038446285f704ce337c810831718be3ff2462c6251b0617e42148e9f0bf618bc3be87870efe1cac37f88c5089239d44d48f131b22059c2d84bb38c3e30221a2cbb31f8e14a45ca834497cb099c78e4bd581162f525d9c52900be099c7e38f1b070a3c7255bc5f3156d0db61ba836d19712b4e22c852088d311a48224a9b897e3192508c05f1aaa3f1c2948a1113830db44e04a878c06360a508c05f150e15bc7e38b950a52180c5088ae906892a6633e879102e22a62508cfc71e362844294805f09962a6c2de84dd0afe125c7524a9b8c4e017c2948fc71e36279c54d8a11067e0bc471d906f092a3e1254dc05f0536189c508848295331b742e44a119f8e284402f852906ea35541b689a69423017c5088a878a523f1c3018f9d20e600e46978f631d420a04145834c94233f1c294805f0ade14b45ca838514220b3c1a2c03306892846301867f0a52396450884dd1f4238ea508c26712e70bc47528e570d85232613182b2917b07447fe45b19192230a15ac92d1242244c1ae8fc280bf0ad42d8805f11b107060da8a8680bf15bc15a85b10a5a070402f86271f8e22f46b4885b1262247444681b500ca2a3c470c107054916c62b78a1111c2182c46b82b512e614b402f8fc706b622f446a88830b1a18a479a877d11ca1c6c2d883c5081a2372508c2b500be183450886290efa1e0c39587611d4e15bc2968fc70a520d6c5ca88bd089239d454c85dd1d32164471f857e953322542c68924939b27344864a11856a3a9c30686290efa1cac7e3835b187122f633e82d304b2219c7ce8c4b03b232441e9907300f616dc611487788ee0a922d8c5290cfa167c17e88bd0afe09647d4835717660bdc2d8486b85ae3d8a1cbc0a504310ad602f82b51b2e3e7217ec59f1ff90ad617e846f056a11bc17e805f0c5e1df41cb8edf0bf634dc79a88eb14a624a21cbc5fb0c06017c23782fd0c5e1df43bf886b0f061c4c206839690d73b7c4908d37187623c449b845189822ba21cbcfc706b60e5a17ec62f0f0a1d3c435846f00be0bf444488911116262c0b0847310210bf67e386030b1a235c17e845115d10bf62b789250c0623ac69a82fd1251)) (q (ReplayFast.packedGroup 6 0x127c6498db702a2168c36e89a1175d02ce12682d3018a02cc33e8c170f2a258c6e288e5126a18a43be872b027a23e4358893f1e86246a09ec6e90bfa34dc131813d127e18f42f485e7202e09fc08481d1056510863ca8c1705a6131c20f8a5d1c5e17ac2f386690b460bcc7b18e270d5d0c06779889e849f132421b83a701a22f041ad801d19e214fa126c0c5049e0934210861d0601108605989471b8a226422884b71ebd09360628d490166093421088990b1611447788d4f1ac61e5c068859d06b6282c4a8424f8166093c2768b5514a618bc3be8d21113218ec76744ed818a3514059824d084222642c5893512c618a43be8d751235093e059824f1a9203145aa84ed0c1a16dc316c59f0bc616d22dbc8f913262262276c88311a223742c58788849f11dc0628c7d049d108620f84ed0b6e05bc1968420849f342c126824f1a9e162c408888d0c5a223a276c6af083e131c2cf85b7193a13b42f18ba0913f17f41278750913b268461c489398061df431a85fd16aa1d423cbc41f14ca351426385e31c0614241cf8ba2891336e42bb84888d630e9c1438a770be633f2179c1df194a2a8c68482f289d7228444e827d113d02ce33e84eb018a1ac4297859d1f6e40b42f18db70472256416982590e1a38bc3f684091b5e30ac2f2856d070214e40598c030ef62d643c1871311261e5c1c8836111d92566358852f018a16746db84eb18061df439586351de63b3c4448883111e3d0c3cb888d1de22212358c6b109d6031433e82d310d61fb412c8c030ef62d643c1876111262564611892d18061df43958f4304b219f43bd8b591846244a4acc539127621742928d351d3223bc2c881df118f263c41b489391ba308c46d486b8c7a17a42f387ca8d6313ac601877d0c6a03142fe86b10ea2300c3be87571de62d5421b87cb1de232ec06846b18b1619f42758c030f0a1d3c3c187610efa1cdc39580c51106224444a884b0d62149474c8ef10b222234435827d111d21ae4d884c318061df437490170f9604242f387711b162212420c4370f9736dc667859114191e5e601877d0dd20c5481585910ee513ae0628d45083e1b6c2ce902d1c060e845d1816f09d61aba36dc539212d1ac644a884b1a6a2212062c53901891a7e0b3883c8cd305bc4634175982e38bc1c18d2f0b4205d40d7441d83be0b0a062c0c50d3e107469e40c58d3e107447e88d70c1a02d4314877d0dd203147db81d116a623ac38681a8818b235c30686290efa1d5c05a819b124a19a4292863f109e150c1ad867b0efa1ba435a877b11ae24341b0891d1ed2131465988eb1a7212144e580c4883b1a7c20e8edf11ae183405a819b0d8a18a43be86e91d9e222c358867d1f6e40b42ce82590e1a07447498e2f11d6098c3c8886b05591ac634f841d1dbe02d40cd86c511ae1834314877d1d9e222c16987570ef62d6437487cb124a14942a182590db624a42db8c4f11ea085447581d103b2098c15682d70d62310a36dc2590cfa248448683611846247452f891e883b1e5c34f80b5083a1df436d890d1d4e35d448e441d8c4e300c494841d03511e5e34f88d70c1a02d40cd8627109e1e5c4928fb70e1a10740e888eb12522e9c3144797979a14944278a11123a1df43ab854306c22432334c0b503363b043348aac8db728440d4469f897a162405a819b155909363038f6d1b8902d605a805f049a248a309c66f1a550db61cc81d10b0902d63098969016a0934394805f1fde3b8c79a8a010db6253205ac24d0e52017c3098fef12d202d4313858d11261e5c479884112b21e5c1b6869e9083017c126879711e61ca47f78e6f11bd184e23780b580be1ca4126896912d6184c05a8a0113ce3fbc36dca410645184e02f8729049a25a430980b513aa25047f78d910c5e0b5c3c38a5b0dfe253436d8e0d11e51b6e1338d68816b11dc05a461392d20934394805f0b1a184c4a088df1fde18bc73587850f0e25343a786ff16f1184e126805f11be224c30680630c521df43c386e90dfe330c47984e39bea138c0668cac89c7138c82e85f5002e319205ac05f049a032c6c787290c4e184c0bd88450169184e309896900be09344b586db1e6a1e4c4a646db80be09342c68a51108223cc41686db02be2566832894c8c27017c126896b0196363c3948627054628744ac861302f6211455a49599aa2237a309c0cb00be09346c7872912d2163452880630c2637d427185f50b7a329a309c6270546286c4ac894d195a184a4acc65112b20c4c5654a5180be093444949698e52017c12689048f8f018c16a424d8f8e25a46b08abd049a3b7c79a8cb9125128062fd86f90df628043a847c78f8e25a43cb884e92d325a464d436d86da13cc8088a511c11326e3948d61157a093447e8d3f125125a655e8d610e5225a255ec46f0f8f326c3e38d61049a1ca447e8abd1a7f248430f81672046302264dc7c71d3e3584126872918063cd43c3858b0dfe37ac4b4cc030f0e1bfc47e88c19242383447547c79d4e1f1a420c26709c51f1e6b0824d00be34fc420826709c61f1c42c44e393f2417466a8ca51bea0814009814f023240cc55184e3075225a2420c8c10bf624a4420877d179a3db449248c19936230236dc67b0c3e13bc2cf8a7f0db5326e3e58c9b125123063c988c09937187c2778671193534fe6b0824d0e52) (ReplayFast.packedGroup 6 0x246215ac62f0efa1e14395874f0a3214ac15a450d8af6018c5f088930a1a25924f3c9e70af638ba2aec5f706fe33845f9452b97b236d447e45199222246c47d852b11d105de0308a0503ce06947c5857313f215bc1bf807f07fe146403f8e9d0bee33842ae82a902ee354a0f3ca0500c20d5c1d68529011601fc04488cf03ce27dc5058d1483cf28141ab9009075a02242b7837f03ce282c506ce5716ae337a0f3c357075a01fc502852900c20224467808b03ce09a46c2852c9417282c6a14a05940a28345eb83ad00fe2fb2506c57314820a84506851894a316f41008ffc9483281450383b517e6322c07f8d52943b0b440ef8c62941b0a9415081711ec5146633e89c504b20b4c7b1857b1d26380c28c8790941701fc0458647059e3a8a503c9f9140b3f1c6d0807f18fd27e62a489f713f2007c08c811d00f63a74500c2d10ad2077c2de821493f30eb46328dbe93ef2f5c64a8ed5075927ce0d281a3004510de25f849b086e39024f8c5f916fe02fc80049ef93de153c5b68c810b9127be6298b710b91279e7b182d311a1278e2b7837e93af275c48249df981e0132449c5b90c9d14c683585308f4f1e9c42b4843912639523feca0713ee210c0b087fc93ab33542fa828693970e6415981d118ad26de2ef8de718e9255e2e283e084170b4430186b10a5215a40ef8e371386335c783824319aa255c1058b5718c126c603e807b062126ae3be877b0e6e2d64244400d8d4a1c1c1f7800d1b9925d64f8897505c226aa4cbc3c90c9d264e1248c68931b366c1d6496f98aa0e5e1cb804e92d701f46354969847e09045d6422585ae0e0a0c2c185044a1b3a091ca7315060e3c0918aeb024629e455942c59a4e3e6c162496385a60cb44684959834a0dcc7e348ed8c4a3e2c4db802291a3316c5f048c7898633e2461ccef17762aea456c19b1f8d228664a8c0c913f130c1d38bc09137345446748938af215ec7c94559871e1562440c5291b050e162948db6831306241c2486d86d60dcc7c545ff8bfe24ba435c5fd13191e9e0d088888f2f21740d0888e8c3318d443644478bfa0d8422340078c321804003828e8f2b3d14408435384ce0bc416783528e070d8448e45d98bfa12e460542cb80c60b2c09e454584ce3292259c4b30a7d111e22385d70bb235742a244b38bb212cc3ae469f93e60d8c50245cf84ce0c1c65245c7919e1b740f18e450afd16de25d88268b633b6c05a837101a102b605687648a63099c2984329865216022b5c5c707b90d0e38183428a6b365c5f680a707c112ce39884b289d70c3c4d0446d9e7e16142d68354888319bc2cf8d2b1812198c0ab89a0886f02a457643a58652039a1b4c3a715550b661d280228593411c61242b98042390a11cc1a90e5108ae2c58c26841b043469942058cfa0b4c09e40c58ede27bc3cd40b3821a332a02dc2d103be37d44fc89c300b601b47838cd7132e081202ec6270a7208e402e870d0ae9017606280b300ba08e461780fb8cde167c0318a5b170e3754129831080bb08e405980c50a72083415c8dc50c521dec3c38b590dfe03ec16881df1a9a270c02e89471216059c16183271e0e091403688f480bb077c4e182d10dfe08ac16c869f02ce0b0c16b83270592091402e42d99202278c469422b86d2240a07dcdc50c521e1c37f877d0dd203ec16c8437127e23e411588e4886f38347e4869e85b324dc16c88dd1b4623c21b4c8dd1cca3dbc2c88245118d0ae610680c504720ae4165c3a70986020421d8d99188a333c0a882cb07ba01ac83d86dd0f4d0b2e2df87a713410ae610680c50472130c04080630279093603187ec841b031411c82030db503ee07d890a8407107c33d859d1f6e1724066820312f9082e0ef82ca8223351420f867b098e0e9c09e8b9d07ba00e4035820d041617246398be702221b7211cc0c50166189c29c82390cde09343f682d50aea093e3378d890dca0ae4704424d849e031411c8d1b0a720abc126862f0efa1cac4468f43111d09364fa858b0ad60932127c793047109362c586291a161df476785cf0c6e0d844954239818a371411c824d0882226426486290efa1d5c29c858b08da093c040843706d11106062824d0166371411c86290f0e1bfc3be84eb088113b62688db48883110444144eb8c6a13243ab858b1d9e3bcc0408437049e0cd480b87cb06e204546264441910e3b84448424d9b8a08e4314877d049a22642fe858b126a277c25d8d74849b02cc6e282390c521e1c37f87850e9e1df439b872b049a16dc79a844109d613b44558ee1118513b644484ed05c222b2276c361115a1a7c2d84441818a14e426183a709da2e741ee803906fa14d422087ca89db02cc27680c48f1313345e545b78c7e224a276c3a70b8216ec4358db70b060b542f982bb202d093631a858b049908e6276823888db18a43be8d6308d913b629c80c5016619ec3f682d50cf61fb484b8fb7056e3822236cecf08a318dc49f4239818a107c33d84c7016611b436d859d0a5e3edc2e48fc11b6e08e45d284510a42133422f846114ad11b6062841f0cf602cc29c85db0c521df43bd878716b21bfc276896f1d9e226c45d846d114d13b61d38b9d1cd214d422087cb04f511465fa86290efa22642c58d75126909365aa8880816702cc302824d018a13245c0413d89860e9c31e85e90bce))))) (q (q (q (ReplayFast.packedGroup 6 0x369a04fc19315e1009e04f80bb1662026c5478027165e030e0538b350776028c57e80a5165602e40618b391b621c8c34980fe818701140538b3507ca0eec0698b2d0172023c061866109fe04d60be841081a7028c57e80a51656014c05c80a7166a023c11081350d31030e0538b35077602e4242807915e2126c30b8b3280f3028c0908afc804f028c57e809b151e029c59a809f0066009c1d783b316660d2c163837915e2115408f8ac8804f0294595809b151e029c59a80bb16620f9405c808f00f22c3c209802680f3027c05c807f00f601e451b803308c2118c22c8f8f069a0a547f185f90a960abc62c837b007a11bc061847109fa0454069417d8e4a1c2c62e40bb88be027e04f80a7166a2cdc2818190813f2cdc04f8b3101362a3c0c88053008a029c59a80b9045a02ec0538b3507ce02e40528b2b043a2ca40dc87250e1615ec6f08b3281772ce420b8b2b01522bf402280b9014e2cd42ad87810e4a1c841c3817d0b2a02ea1c3c0b90e160e1a2adcafd00a6029c59a80b90459105e0298045014e2cd405c8223045a06460518afc819f15ec59c409f966e033c04f8b33014a2cac111821d0d862ce204fc0a7166a0f9c04f87230e2e06441d8c0a5165506460538b350442088c10e8b2d16722ca40c88e01090a121c1b28af0813f02e40538b35011e10441d98a8f013e426459540cf819e099604d8a8e837302e40538b35011e105a067c0a7166a2cdc1f380b9011e014c2338add0082050406741918e222cba067c71500ee1c842428411075e0ecc28f8b32817306440538b3501721c442af8b2f06fe029404d80a316660ec45958a8f15fa03fc3488701037102e60c8807f146e2ce42ff8697165e2f8c1a482650aa2156c2b1846715ba166c595809f01522a3c57e81251592115405c80ce8b37010459b8b39011e01ec03e8079048a1a845478039013a3c1c7c58afd0d560cdc5968c410ff6166a350c0a7166a2ce41118b3707d2023c029908b1b391a5e2ff8b37014e2cd41f4808f014a026c0518b2b151e2bf41dd80ff0a063daa2ffc45f0323029c59a808f1662029404d80a3008a0f941c78b2b151e2bf459780530e661a4434980f91672088c34d81910bfd03e60528b2b008a029c59a83e501462bf404d8a8f00a61ccc3488d03165a1a5c39387010d9a1a4c019808f0e861ddc59b80f91666328c24286a10cc103e60528b2b01462bf404d8a8f00a6023c2bd8b29043a1db434d8b0f02662fcc07c8adc8eef0294595809b151e00cc0538b3501462bf439986910d9a1d0c34b872707ca023c28184148edb1b346184743814e2cd41d783b316660d2c2bd837b165215346188b0e8e6700cc07f83af07662ccc1a5812506f2115456440ff804e04945878ac901fe2fca379c71116611b0e2bd8b288bff04cc59b846315b9173e0928ac88b8f26c46884599861a02322bec01f109232a41d64579906a243a2bbc1091b5115764d0851b0a57075c10a4519822a1f02286c1611185124e29484c3074e10ec4e889c688bb1344728857712f1106667d8fd0879315cc15743a98a9a0dda178ce5312350b1e24d9008856b17f42ff41e382c237620a2c17115d904fe75281091a0a078c0f282671676413c17882cf063a19f4534800b035205141cc857b07520b1c162825d17462bb4089845d056a1ca43f686af13ea04fc3b382f318061df43bf86b519a21e5c3fe413f819606a41e4813f15821f446338f34879328d457d8ac70c9e04941e88a8c856b19f41d48d0503c63a9416782f1028a15ec162825d15da11741338a69058e15f4827800b035207941a9831d20aa0ad409f8d850196188456342b58cfa28bc58b864f092e395c199841912fa0f2415a441986aa147c66f42c58cfa380c5f4833c827f0aac13982c5027d0b1e59d82cf058e37ec5d18e4c858b08bc1f98c290caa166209fc22f055609cc519864f092e395c56d813f05da1bcc37a82c507e20fa45928b270792147a162c22f04ce165c2a882c50d850ea60a28ea501120ff41ff83a914190ad657c8b231642140c4a24145859e34140f28267205a0b14827800b035219f475282f106a60aac13981450bce17b42bc81c70c9e0a6414d8e57090a40d431e849301961ca482a862115822b1c5628c290e861dda0a2c2cf1a0a099c827800b035219f40f18b3b1d4a0bc41a9857f0b42051408990351746023419e82b50156325c0658dcb0e5241543108a191b0505161678d0503ca099c81682c512e5002e33e82671d4a0bc416786030a52002c2bf85bd067a05145438a0f0231002e682857b209e0d5c33e82cf1a8e3a9424b850d04ce2cec178841902a2002a286c07f0bc60eb2005c67d059e351c7528497209e0d5c682857b04ce2cec178841901120eb41e683c90ade3f1c70585c91d4a125c72b82f10016374c7c044198a52171c0f342f38e66253215ac17108b90a3e6e5841912c909fe29481df1f8e21bc13f88668417184413c8f7f0ed9063e1738e86831b173c105417785ae151201bc2cf03be096462588f5106e384415c8037031e09b40c68be715460bcc646416d82da2a620aaca5d1c82081c2dd8ddc8247314c0f3817714a2018450281a51f1609ac52d857313f236a42a6856f06fe180c4f3855d099a14347fe8d710b92306c322867b12ca13f40a58155051e30847dc82b50246) (q (ReplayFast.packedGroup 6 0x297460d81791f7a145c6a941798cf619a419e828102e90556294812f0b7a168c2d087930cf615bc06b85cb13ba18942a781891aaa180c0aa90390af60eb47bc85f906ae02340918063062e258c140834082ab14a42a78d551f2e10f44f940d78a5204bc2a787930c06035c3e38313195a28147cb81a508ee013206bc529025e153c30181550b763ff466980d7140a377c28a40d78c0612fc6568fbf01ae2e4c64a8e2482ab14a4097854f0cf6055425f89b501ae32520aac5290cf63f04097854f0ae60554044816f08ee0a946978f9717ae0eb20aac529025e153c33d87931aaa0c6c5028cd31f2e16845ae86dc825f11bc09789a90a9a14b443a8842825f15342b9856f0c06172c2378cad1f7e14b45ca87c700c631ec08b84dd08ee053c657402b85ba00ac832879b02b21334357812e80573cd416e860909fe00ac3cd862920ca13341f9878702b204dc37f86af0d920254111815520ca056416e879b099a1abc30486290ef62d643be86e905ba26dc6e1816b833602d20aac9230fba1f7c2578076825f017c30182dd0c12189c31c82ab20ca1dbc3cd8d4f1d4e32d40ac8591099a12a42d88ffd02aa306208dc36f0ae904563128fb080d301a4097867b098619bc040843b066901a609786750b7201a41b983df0ae901a6034812f0b82046c33d84c30cde020432383a7191e142403f8c47022a0a0c097866f0cf6130c323811b0c860e9c64785c10a1201fc6238115087601f42dc867500420e8c1a4834f0aea423c2988eca80d3130c097867b0cde020432383a700d22f2c64781e50b7e20fc36e41518c063a12097c12f1a3627420a3c167115504be0978068826b409c42841338f2a20b2098c76702ce275a034c4c3074e34c46398a4d149e16142c18519022617cc2d186dd1342127c034828e825f0e9c261812f0c9e0aec622412f8c02347a08dc4c305a2046c6a38d4d0d61046e26182d1074e323c321866f0cf6020408d806d026204540998d991866084409789f318560e8a097c4c305a219ec33781330c860e9c040811b191e04bc6cc8c33042201b47c781aa82670e9c261866f0cf60204321811b05a2323c03581d719120232098c2d1192617dc0ed8aa8825f130c40c86b08237130c1688c8f1b9615ac29589a081ff14bc3b940f9818e2362079c2a50171035e3018d8081a73ecc092811f13960efa067c529050e068c0d2826f0756008a061c42b135502a625b882b08de16da004c7a90152002430f830d088102fe1868a59134102ee186866f0b9213ac6cf4009815202ec418805d105a15bc004882f103a202c15281b5001a070c11f824100fa021c19b851302f1002605d883100ba20b42b7882f103a0a8c2cf8df91c16158440581b5001102ee40e87a90ae220bc054880b12d206d4006829f0b3e380c5d685e308363f4a054c5bd0152207405d8571175a20bc4058969036a0034195829e817702a440e883100ba20b42b7880b1c260a9441780b9836a0032054c5bd048a19bc0548df31b3e20c441082d71bc502a6054882b048a1ea42de85731be62eb425b882d10420b5c183830f103e0c8431c86f91d9e204405bd047186502a6186861f0f52131c20f84ef1faa02340548fde813f11c4413409d85ae0b8416e881d0a8a207a04dce151015025e2b9882c811f182c3a385548093131c33b402b85ba1dba013c4c701690036006809f15f900260138b35001a2bf400480f30091009e0068afd0a3a003457e8009028e009c5b9400996620024599834707d6025c04e800916662cc456e8097068e0fac04d8ac9015e01140068afd00b2023c0138dcf01ae37345af9049025e09cc59b8af1165a2fb4587802b073a1c640078183165235dc5fc82c109ee046a04ecdd10d4d025e0048b33075e02fc59783b7013901e67ab839a801b026c56481251b2e2a3a004c09f15fa002405c8a8e8013322c1e58b35013e2bf40048b370a060f9c04b83af016e3122004c0bb013e2bf464583cb166a0ebc03c8b2f00122bc402a813101a6030c0068061004e086c0468157165a08bc067822681a70e3c1f280451eb90026061800d19160f2c59a8079165e0e3c1f2809f15fa025c030808f004e0544046821b08c62b7409980088187322c1e58b3500f22cbc1c783e5013e2bf404b83af166e140c09a400d99160f2c59a8079165e0e3c1f2809f15fa025c1d7809b1592023c1ff839f166e140c208811f0e422bc40068e5715b902de03c8b2f0e0e1a9462e80b71661027e013809e816f117c59b809b1592023c23380b680f33f846798a8f01362b246288078817f009c63f40b98136173a05bcfff15b9027e081804e813b322c547402998ba00a41dd83428137009c023408f81d2009c0274049804e0124597846717e637b45988c55161e2cac54781f31bdd009e132808f1592028c57e802700f6048404f408f814601e60928afc804f023c578802700f22a3a013c09b004e023c7038af1013a2bf408f8ac9016e41f2047c2650762009c05f807b022e0afc596809b166e050c0538b35011e028c57e850301720c7c092816b159203a40178c1e8173026c59b80a7166a02e435e409b813602ee22f8b30813702ec597809b01862a3a05dc0a7166a02ec1f483e50de62ce205dc45f08c62b7405d8b310172023c05280a316562bf40998009044603e459c40bb81d2) (ReplayFast.packedGroup 6 0x217c0cd89430c16002c46e81b50c521e0c60381ca82df15bc4a0805d0ade2504448885f0ece05bc2c58e4f0dca240c16b878b132505be2b7876710be22444a0858b0c4e251c601877d0daa3edc0b781d11e9a240a0c8c35b1122251c31a85fb0a520644490805f0336060a0c8c35b128e18241b7849319923f0a0c1c28906da0a420bec5fb1c422f4c69b8921126e21045aa416b94d2189c4a181750fb6399c3be872b02d6162c448867d05a608143f68937125a3d0c489416b8c4e05ac1ad817511e217ec5e98d37126e03445aa4175924216244a28a691c42251a0b7c9451c9e251c601877d128205540b7902d02ea06a439483a7060105d64a2815511e21f6c0ba8937040a297c4908ec7125905d62fd8bd282df1f6c2c585891122248433e8a6905a608144a389130fda24dc601892d0d163d0a0b5c9450fb6182c0b5858b0b1218a444889210efa19f416982050e561fb47e1416b9b1a25120a5cb9d014235ca060c0c111e104f62948f9706ae0eb4045807f0112226a097c529002e0dd456a8bb11f8e34542d9808b0759044e30e8605208603ce830877481a7033c13f40a98c662b4204fc2a91b59027622684e50ce2362425f89b90acd026e66c805e8013025c004802b904a026c4168097005620c42b8882f0306208a04dc825012e01c42b7882b105e12d42b988311046017c305840d1736133404e8d411c1e026a04ec071105615cc41888231abe3ae4410409b901603cc40e40979066044c413809b013a20b4038882b1046025c41886090c5214a4061882901520e1204bc097013b027c01584751061026e0898833104a034c2b9809d013620ba069c113104e209425c9029106618d43d48831005620b4038805f1056208c1ae840d1ade204431787090efa1e1441486e90e361cac3a780cf089e112440f85e101a5044e0978113104904be238814b1061044e089883310460ebc09e882d025e15cc418412f90460ebc09e882d0bf6189c304805f033633341d7813d105a18d45ec812f09a220444148289015222f20a5c02b105a14a41b784c90a6a3362097c9cf17b220842688a5f105102a62c88831005620b4038882b0c6a17ec21d859d105e2f343b78bd10efa1e1416b84cd0e9e333c4128df71316273c40881591ec6208204fc02b106204bc41588230c6a027c25484c3099220a441384d106c2109c79e880b0e721cbc084810d07321d6c40f89d51a19027e01588310cea180432780631022162c0548d7d013d04f641284b50a7218d40ba809d905a00ac2b88830813720b4411882709721b02015c6270056026c419809d14d2017204ec6270056026c41988110b1614e4004817d02662ab2015c09d00562784419409d905218dc0158833001220946bd88b30b1206f482b8d4e8057189c09e882102d6027440f879b107a052c26681591052134441586af00561624412414b827a189c410809d02961e6c2c884cd1796074c412413d80ba29a4419816f027a20a20b7c05d02aa29a4419881f0c72064402e853914d220cc60187850e9e1df4395816f05ae1e6c268882310563d0c508882682df38bc204898f04b20b4c3d48f6302b202ac5ba8837105607640b78764827b0b4c33e87a914be04f4413882509723bea0c8cc030ef62d643be87a90b221dbc16b8f630cd220ac4358db9104a081441441838b1211ac3ac85fd18762784414417d904a12d46bd844d105505e62638cb282eb3a2c417409b906205d44108c030efa1d5c4088179013620ba0bcc8110a720174601877d027e207c369852f0c4605e44128d7b0972209c0d6872882f316dc420817882eb0c744188c030f0e1bfc3bd8b590c1220442c588210c6a353c0ba881f1b663e640158501105505ae4188821013a05f441285890e1a20bc0b58ec082fb0b443d486b10ede1e6c414859109a2329c41585e712f905d6601877d0c6a20447678175104a01a40bcc4b1105105d66f8881082ab04fc02e414b9062208404e876e825f15c441741239da233fc6dd411388de20aa06bc3f10aa6352a038c0710cf6180c263864f08ee1f32056c4bd0b1a1a0a038c0711f4e14a4038823101ae355409184bf1f7e044c4f580ad086d048e03880d70a52048c5518cb703ce3e942378a07065a0cac0aa8aa51aa5048e29483ad1b420d5c528854e80e3035c294867b200e04bc091814b075a005c1ab80711401052e2948d550c0632b47df81130576233a091c14b0cf604bc2949007024615cc3c9842502f228141d68f7706ae21dc0ba4179897e1384290414b8cf604bc29490072072035c051867b0ade0dfc29490071aaa052c28e85c88297168c2bd81af15da052c61e8dbd059904be0978477009d04be30180d70a521614212812f0c9a0adc0bc83b50a5231442a741798cf639045698e22825f01ec30180d70a520a1c65b81230ae61ebc52e8517025e0a840aa8aa52066354a0aac013003e3254750412f8c0635542948573024619ec8038a5d0a2e01ec4708e048247180c06b85290cf604fc13386250bf23ccc6c18c65023a40e42c281e51c6200cc018854e823b3e9480340d78a52180c33d856f025e153c0c480d70c4a172c08e8ffd19a6345c1bf900714aa40e47bc85f91a22048a08ec5730ade035c2e589dd023a04bc2378529154a153c6aa86030b7616f40aa8e0b137e147c79980630b0a))) (q (q (ReplayFast.packedGroup 6 0x1724287903111ea08ec61f4265895613447964253818e216a126c35f0e05034e6aa80d280530e3c014424b94fe18b2123c0c70a19021604283a4840b305c10241d78bda075a121cda71c9508c683388ce83a712f40e9422d8b1a0f0a105c0690d1103de05080f681cf16b407341f98bfa302a0f2c24304a5076e256828483af179c55b41d38b1a0f120e7c4b71df106be16e89b6831b099c0678a6082eb09b441b41719c2204620b6c8ad039505ae09180bb05a605ac07481b882d720ac0c2894502d605b402e81ae82db06144a28123017609643ed8bbd200a0a6c4a3838302da0b5c17c889c82d720ac0b5885f128605b405d812311ba06d40c68105017605b4091894310be0964169905305ae237409181d103be23c45ad89d31d0d05b60c28945024602ec12c867d0fb605d414d8729128234bc2a4900702d905ae09180bb105605ac4a08603030a25144a1860b10be1f6c0b888dd036a18a40c687830ef61d8436f81cf020b04147b141cf836a096416982d704f23a1c2ef88f11d320bd42ae900282e3048c41580bb053625646978171009505ae0c28945024602ec169805d12e205aa0dccbf312dd06361c1823f0019061605d812302fb387c756413b818e24b2060c3030a8902ee05c894302461f6c060813b02fa16747db81d91c3a02ec12d84f882fb02e44a180c10ae22514297859d1b6e24dc7db81d102461c3447889471376300c3be810d0dd20ac209dc0b9128615bc4a0805d02f9030605c8943035e048c05c89430276251c490870d11e218e47db81d10bfa162406088dd030a40aa060c9210b12048c05c89430276251c0608ef70ae21d4a060c0b91286188c49085890bfa048c060813b128e1c3447886391f6e0744297890312aa09847c181858dd63b7c320413b8b3a1c34337905b0379030649080b912862d54496856f128216241b18571118a251205cc5511206048c0f487d70172251c30780c1128a399c3be877b0f0e1ba45ac86df0dfe04ec46e8e651c2e16442c9818d11e23e643648b531fd604dc04a8184831b048c2b4805d128104ee2a880c10172251473387870dfe1dec5ac877d0dd2251c3078903024606343b78bc919620c842c885930b2a02546eb81df11e204dc3eb87d903a20ac40868076818315cc4a080c1122602e4481818d02762d54496836108f2002475c8f30827711fc75c813a831b048c16b8545137504ee09183230df21d5c235892100c62652060c471125a240c05c894711ba0b84091860f0c6a15443eb87d90ae6250442f8525036a1764490818d11e203045ad83ed0d1a091c125820b027604342c98076831b016c7078633001902e605c818d0246018c3ed861519ea064e82380630cde167c6048b8704a630cc220418d8172185433781231242167c604857305ae244c4a085251af21d543738e3520b624dc69688b303a221fc47840b9928a182c0c9892d0c521df43ab86e9031a24846c389410172187c301866f0a52167c17e8cb91812334c33181d111e20b5c24c82ad032b09842fc40b98aa2065405c418d9206251430581230fb618a43c386ff03722504294818d0b3e0bf468d81911cfe15fc10383c71f8d06e602e861f061a070a0c9c9450c16240c3ed81931282149402e8bcd0c3e0c343c386ff038606e20e4c30f1865070e6048bc7088106e649080b5033637a20c9c123128a19bc5e6877d0dd2064c02f85290b3e0bf465381d1040e23c452d903505ae21fc49b4193824619bc126416f8b760f82060c0c11205048e0c9894302de251444885731282244c2c581cf037216142bf823d0b2216ec091847903860d4c6838e3a837305bc4a285731282064c4a1889110be38543af86cb03521d9c2fa8537037207240e581b1036a237414e83531d862e7c6cb81d28373073c0b789450ae625040c989431122217c70a875f0db2162c0d48767120609240fc81d10372160a0e7c16f128a15cc4a081931286224442f8e150ebe1b2c3b381d7120609240e741d7832605bc4a2857310be25044a188910d8e07240c9816f128a0dfc448857303521d9c42f8943036a237414e8479163e31542bd81d383da2a220e4c16f128a15cc4a081931286224442f8e150ebe1b2c3b381ce838705bc4a285731282064c4a1889110be38543af86d90b1606a43b38903049207e40e88581037316f454241af8ade25020c9c16f02fb15c44a2412391ba14e42a8889110be1d9c0d481c30aae048c0da838f162105be0be81931282017430f88910b1605bc4a1860b0fb619bc2cf8cb9061a3d440cc866311e20c3c1ff86391a9e36340468edf1de60d6c0a5419382fa1f6c0c982fd14a618b44ff805e832705f40b786270326250c17e8cb9038a02e646e885f054202e20c9c17d02de250c305889111e20b5431c819112423b7c2c68d4e8323180c337859f05fa3c046698997079a184c68b8fc682fb251c31a816f1286182c448817d1282162c6c68d4f06b62d5476f8ef300d203420bec16f112206440be8903128e250c30585291f8e066c42f8189049218a40e48787036a1bfc46e8f1318260b5c4dd8be51d7105f60c88603128e18d40b789430c1617ec44887db0a523f1c42f8c9517ae064c4788f971a6a0e6446e86290efa1dfc39b817d015a18fc4908275126e04342478c99085224b4312832f19c5064e0c8816f1f8e) (ReplayFast.packedGroup 6 0x4e05080130f661f9c2b987ad00a6028c3f18f470fbd004e3f38471017a01bc009805500b2014c3e987bf02d61f3c21581670e6902f603780bd01b712c43e940bd8fce11ec02a8059017a1acc5d480db19321f3a06dc06f0fa502f6050805500a602f4095802302be1eaa05ec4810fcd01be03787eb0fce004c04e87bf030a32840b386b90dfa32ac65f406f814201bc03186350fce015402b84b719421acc35d8b590dce339405e80db01ee03ec07987f681f715cc3f340f78bfa21c2079c6350c0219d4659870d206a1f8c30780f30bea099c65382b50b22190473285890fe103ce0ef80f281b718043f981df0cea32cc38687e30c1e036c2fa80f399aa329424b82d71ab6160a06dcca7050e164424a8e651dae1fba05ec0630fce130c67a406f802601bc05d40af80e205aa051c5710fcd028600987be80f3065c7d4407395fe2cf2009c01300df11d43f3402389760154029806f0259004e00987e708f21f4c0118cc700df031c004401380f21f9c009803988f20022009c01300aa014c011844516aa3aec261818502c2031c09386b70e5a40343e2835d0f91008e23887ce802702842b986790c0218cc2b886310fc626fc01183a7130201cc00985bb173a00e483440138bc636dc03785f30026227a039c05900a6015c54a8dcb16ce16ec5508a908047015402980a3004601cc0578a6f088617cc5fc849d18f615fc2de8336815f409412a896b053901ce02980571525008e5b289d9004601ca051c05500a6015c0518a931ace2bca051cb670146021c17d8f872049028e5b3805500a6028c7be81c71f0e045c5c2902514de03dc7e040a380aa014c8108b9f0886005408b807514dd02862b982d3118e18cc6978383042e05240508f9d08f22e22050c05500a63844104811714dd01e603c87e708f212dc02a805300ae00240b0812b0d661b9c05087bd0566098c1c487ba81430bdc65f4079830a201a033c16919dd011e337859f208e278452d8b871a5a22cc2e340418a7206a201fc58b007e06840cd8029016a356431b863910ba01a4429403f8b162ab4014c4b702d5009605380a30c26008e5ed833680431814241401f85f214ea00dc01b08de00fa00dc0350542007c01a846f08e6006a00fcc8b14fa007c008803503d200845858023160e37bc5828473177d008e585809300a6008c5828c790d2211cc023846708be37b47bb8ad9161a2c045818041036d008e1a48ee88043007c031860508a630aa00fcc8b002200d421a81e908de11cc0bd82a700362ad453e802500462c1c00f8b0907d60d1c0508021090a2a9c2608bc1005208dc585402981260ecc03c8066804300d4008846f08e60a9c0bd801b156a322c53e8023160e007c58480a1068e0fac01281e9088a00845828b6b1616024c1d980670d221c041ce402194fa00a45858f3b0041028600d82a702f611144248b05076e00a45858f3b12d60c64581897500ba249a00fc03508de11cc00d817b054e322c0118b0714fa111405780a1003e21241fa8b0500522c2a050c03508de11cc00d817b054e322c0118b0714fa10d422280a108ae2c140148b0b014e36ba057c4c119522abc050c28d1c7d008e237847302f6004401a843503d21814233846508be008c1fe851f06fe15f4704852f1952381c14689f110ce09c2011c023014e0fda011cb0915b22c340a08ab5015e010453e80251aa62c2c04983e30766086c03386950d52373c06d80231b822b7a011c2eb05be26ba010c1191aa500463028035029a004407d401b807a017442240118c0a00d40a680f308e2018c33989db0fda40d41d6868f002204bc2ba40118c0a00d40a680f313b6018c33990350fda0eb4637801b00c600442da86730fda40d401089db029a00d41d680230d1e028423784350c0a19841fd80bd0225028612b8cd30356086405086128037018c00885b50ce6276c238861d006a40f41288c9106750046008801a829b018c302814d099237520a6c74d006a22cc239814d0f39085e12c88d11a5d06064ad88f682a3066c3cc40c9983a0862010c02102a1006e00d8d550191054629b81dd057d040669782811ec503260d58216807f11cc0bd403588e60404135803f006a0322030c06105b100d601f803b006a018c10c86050b86114c327403f820209ac13482670bea18940318c2d007e13d465490351db60604740403f807e04042fa8435185a1b5c28f857f002e37fa01fc101185a17d456a84350dae005c2388151057e0aec100803f08ae191468f900707590aee61684350dae322c15d42bf8b0228f42c242bb88e6018c1cb41518202099c616801104d609a42fa862500c6130427a8967195227ac76d818118660862080c4711c1236142948574813f038c135801d0c4a027c5c7403d937a20ea00cc10104d6007400c801f087e004c01e860302a223b215bcb3f168e0c7c5834191832209e482389e11b423fa213cc1911aaa09e47e389e10a5232e47fd8613040204f2151c473099509e66aa80a704f1064665c8190853f116473b419194d21f1c0c8422b8a4a08aa14ec23d0b910a5650d864e85230e041c840f981f22072147c21900624212144c6011b02145c69742858b4e023433282350b910a0e141881302ce205a141c15f115d051e0a3892c84f3411c52c859884db411c30a866d0b3e296c3318b871866)) (q (ReplayFast.packedGroup 6 0xf4410a416f90f615342a4864d1726083c0b785808323064442a419784b6412a0a4c66f1b3e07242e4410590c606d447140ab8292041405582d300e2180c50180350995052612c81491c06065c684806b0af63e742a683da832f19f40828c1707f2065c038801f0365065e12c81490b42380a0a4c2590cfa16ec0cb81491d26334a0a4c0710f22052469741978b7619f41698603132e334a0a4c5bb020a02ac03886030f223d8c1458281131a334a082c573029204141c141498cfa180c169864f029238bc0cb81ab00e2077c6698bdb1b5d05262b988e10356065c2bd823d01560e0c69783650292275418d4105820a0a920cbc071015619f416986030ae6065c10b864f05460a920cbc2d304b2085433e86030c9e0f4462b40ab8cfa180c169864f036e079431e81ab182e02ac6258217138a06940d1854900f62aa40698c5706360eac31540ab8156065c33e860305a6193c52f857304b2305c03885a1119a120a0cbc603036e065c1408880832f02ac21d81ab036e2fe433e860305a6193c0f2863d032e15ec253419782ae034c18d40ab8cfa180c16980710c7a38bc79d80ab1a5e38bc33e860305a6193c0db81e50c7a06ac60b852901a63d24669831b032e12540d2862a815719f4169860300e238bc32780ab1b5e334a0dbc07114be06ce1c18b7d1ec506ae4f08c170b6a00440388603171a132c2cf85e2832f3e741e98fc6832b18dc636412781320f9c093419199ce234a0c6cfe906ae167c17e85290cde180c30e8a5b0322402c331823b049630fc15e829e8317279402f415d8c5e1df42fd87511e6a114206bc2ef0de2049a009c01301ad05360098d0280ef004c03b4145802634620a0c0131b3904be00986a2825b004c61b412b80261a6a093c01317fd046600986848227044c29c862710ae1e9c0d08119121e2e444868117840615d2089c127022614e415785db1236300c3be81191d9e045c81680b5074e12c4488412781d214e4157891b121e2e44486841f0af22ff44888111074e01a44d98368823300d444441178b162692089c6db0cf603a429c8fb7205a16740c582b9035206ac103820303b2080401d87af0b9229541fa8beb195a139c2f488790af2053c1628cdc81f7229c45d88b71c1a2292079c0710ae9036e141803f1089033e31a899e817b09345bb40b794123872051c47908ea24442b880a30a7211c44958b5506c2109c397875b0ef1028e30a8a7f0146167c60481571d69028e05190470c2a30cc2208c330cda1854300807d0b520a145d6823b00c6146c10a40a3814602dc31982888173365c14740b78022018c2658cf48147028c2dd85111d69028e32880b714b211c423a80a2816f29fc05b8612814724ac05185711275028e4888b55127e1f5405c80a31afa162c447806304da33d2051c3610bae18ec25940a1835202d2047c57b07b501be58981ed03e22c5202ccc5505a637b45f9821880af09746434051924e019444b400f8c5e1dec5ac877d0e6e1cac02b8051001d015e269859317a1015625b815d09aa141a029c0430399003e009869d00a624ac24484310866003a029c013089210bc216868080a318bc3bd8b590efa1cac0d98595011e36e42ee84491255008e304815d09aa3fb2009c0131aae014435a8023063a11bc65080ba80a3028402987370f9201bc02886b10dd2008c02a80570f7a33947e682b10fd61eec16b8bb280a7028c02c87b303361b54011805300ae07dc12487ac814702f405140598f9e0164009805f0e6e082c03740598fd60154374802300ae339402c80550e6e3264009805f0d6a008c03887bd00d2328440140a38e6e1ba4011805500b2015c40087ff193220141058069101233943fb40a18e361b5400985fb00b2014c02b83af01421f3c25c80cf0146017c3dc858d03f60f043a88245081218d4309880881471b540cd80a30f65033e1d780cf016a004a067c3af01b61cdc374802300a2015c3ef87bb00de2d4c06787bc81b70ebc39b86e90046014402a80570fbe01bc3018529034a068c0c68aa90f7a33943f582b30c3e0652051c05300ae41d2050c71b01b61f3a011c0a3002603cc01187bf0026300c3f58e4f0141028e01180a3002503ce02e80230fe218343148012814715bc050cbcd0fc5008e3df877d0142028c0118a5f0fbe02f636a805300ae1ecc2c58e1903f9008e3ef80bd00461f3a06dc05900a6162467440238026017437486b500aa015c3de802309761b4c158829b044a1eca05ec1550025028e3be80db0efa1cdc02a805901e604fc53487df017a1ebc05187f50ff2332c47840f3802601743ef40db8e6e01ba05ec01305a61ecc2c587eb01b63cd2050c0a10efa002c05e80f300d2034a079c77d0e6e180c33e8d8b095201c40b5805500b21f4c24684d1099a3c943f540bd8cfa0b3c39b80bd00d21fb403740bd8a52180c33e8d8b00aa014c02b8cb701e60d5c05e82bf092e29b205ec0f3196e02f4301867d1b1615ec2b789e301f62fe424b81e681f701540298a7514d629ea079c0130c4e32dc29480bd0afe315c29985a30b422fe433e82cf0b7a0ce46d58145054902f65d5801281431ef43be80a100e2028e3be86e902d61ad402a805300ae12dc09582b30562058413082d71e560022037c05500b201ba050c6e900aa015c3dd88c90f7901be3e78c990fa5) (ReplayFast.packedGroup 6 0x1744a64095814e0b8430686290ede1e6c3bd87870dbe1bfc190822307e60b846b58137012a165c37a876b025e05040218276814f189c2a8857481070d8c3cc40218042029c0278d97009600bc083864b0c92190c14a8a150206049451140218042020c32185c88043008408380cd0042020c301864b0c0218145f98c550432188405980de819b0084083864917e63e7c05a40b38c0a03f406540218166192430186010c0a012401085bb148e033452287110abe290c1bf845f07b2040c524884d0a06288a066ca47009203341c78a42819b1924301860500660ddc1be834b1b2e0f72059c5bb0c92190c0598a451bfe117c00b873f0a4102ce04180491476291c04c84ff0c92180c302804507ca0e3c521837718a200cc1be83af1c82288c1a5841507ba1c845bd814d147d020e04180e91bd9020e04180b30c92180c3008c8104b2365c82a8957047102ce059808300120a6c5b88a2c8167020c0728551048a180c2f38601019a095412e81a91a9216d42de80f306560ccc1528477101e397c1c5808d0166045c82a872900ba0bcc301860120aa300c3be878502261cac39b874f01f5045e5108a2b143e28bc51a8a2907d2262207dc6030c0a1d9c497827d01f5044e2f38db681f7180c49c40f381ca17142de8d490bce17945258a4701e6203c2b640f38106180c06681a90c0228b482a872904ba16d4179845f1492195451f832d14461abc281816a8107020c06687450c020a843018605035228b482a89d7026a068c7b982f305c228fa041c7450bca17ac3008083046a08cc7d84083819a020c7d290a481cb180c300857481bf415450c40b38c96180406f80e5054a054a03dcb4700920ea45a2838f18a62d22024c0490166245a024c0fb0092045c47d817d00f5012603d8573122a045c024816b02e624342c4831d0bfa045c08980f30bb607e474d890f006a0bc20b9c06300f619d4300863d08e224440b9890e809301ec08b8573122a03cc2ed806300921ebc48681f9121d05ce03d8145848e00e208bc07b0ae603cc2ed891510ae08ac4444113879201ea07dc07b0792246a079c07b097611c448740b38ae201ee03d89151232017403d8919016605cc0bb85fb0c5e1dfc2ed81130d0603ec48a8589121a107c44489190cf603cc101859d1f6e3f1405a40fb922a162448c86090c5e1e1c37f87850e9e1dec5ac82af022e1edc45b88a701f617bc5dc8e4702ce01a417288b51b7205145ba411782d6246431787870dfe045c47d8e0d11d1045e48c862f0ef62d643c382670e1a077c2a282c305ae266c4d18325018a2672089ca9d1232245408980091112045c23e83b882ef01ec13d4173923201ec05989150cfa05cc0bb81b7035609ea0dbc4a916aa18145c541ab923201ec48a80b302e605ac03d8915123217ec317877f0bb61a0c2c4817704b2246403d867d0c5e1dec5ac8c230aea1674297890d1b6e24420bbc91900f602cc44441738226002414d81731a5e2222059c62f0efa245401f858b022600242ed8a8108fa243a03dc91900f605dc038808f03d218bc3bd8b590efa1cdc39585290bf6176c48d816b153a37dc48681ab01663f1c04d835b121e11246f2842919b624420d5c90d00e205ac047891b0f8618bc3c386ff0f0a1d3c3bd8b59001601a447d891102ce36e441e832716ea0b940a240b380e205ac047891b1f2e23a41cc83a7016624420bbc91900f618bc3c386ff011e01c4444816b123602ac47d81671c1a20f40bb88e880f701ec009888880f72464047807b11aa183403885290bb615bc42b86291a4616340b5890f1236243448b80c31a6a244403488e880f707a404788d50a5201ec038856f10ae23ec48d8a9d122e3cd469a89cd1de223a203dc09b033623542b7885700f6245a0d2cc7d0595068e313808f034615d208ac2d70229068e04782af034606ac31787870dfe1e143a78793015e18740b581a50c5e1e1c37f877d0dd21d5c2d58587015e0d8464285dd0bc233b42a1830d181232e40e8819b05ae02d415681c311cd06ae31787870dfe1e143a78793015e05ac5bc8904834b2de447f41a3815e01743c9816b1fde237c49789050c1a38e43358fec82df17b42f88ca50cbe329a037cb1300de07ac54b40af82de02ac057416f831a02ba069cb990a0d02be84b816f01a6387417f861b015e3002069d0971a92169430d8673080a034a0b7ce4f212d034e33986650bc63f4a057c4f30c3a167c730402b8056031c48e408f8026063203dcb51182a2f32009c08f10f602ac00980d30ad2280413788b30b463a7403d8a1c8027023c43d854d015601c400982fd14b608040ec86131e7609e41884013811e01c42b980131dca02ac05789191212249c47b895302ce103416e8bc4802702ac2b980af0ade21ec0d181bf011e15342a481a51cce1e0c3bd87850f0e1c4c5ac874f0dfe05bc0d582a1130a00340c881b70026273c494401380860b743648f991b66135432c8095043e140c00983948357399c3c386ff0f0a1d3c3c187131aaa180c0d588fd11f6242c2068709120200d450788ff06b20d7414841ab835606de706891a8357273c706892882df23ac4738e8f11d1023e04782d102de168c6b8408f90f6153430181ab040208240478cd30366170435f41b3932e1722047c5bb011d06ae43d85490c06160462b85bd1126)))) (q (q (ReplayFast.packedGroup 6 0x141a097c789003d04ae1ae8048824301a400f411f8c6a3bf2048c4c7012104660318052822f2d345a5848715e903f607e8d7e8227094c405409d813a007a010c0210365043e0108a028217008465641038042375207fc02112bd03ee01084fa81e7008466040ed80420a4a072c02112f9038e0109020819b008477f40c980423cca058c0211b0502b60108fac814700845744095804232ca048c0211b0101ee0108d8a80ef00841984073804230aa036c02116fd014e010864e809700842fc404386062e7a018cab10a8a077c0608c5f13f90096261801e801f00dc00980370ade003c7e380950346066c03886070c521e0c6038123004a21944a888e5036a072a012c037004a003c13a801f0ade181c3148529018600dc2b7800f1f8e189c04a802504ea007c03886070c521dec5ac892d1b7216440568ddc801f00dc04a856f0346181c314877d0e560d6c021801f1bca24d401b809500e22d54294856f0c0e18a43c18c070f0a1d3c1ad80430efa1cac00f8de5125a24c42fd877f032a1cdc3bd8b590096223400780250062164466983cf073215342b08ccb19de01b409081c0801f007c0d181f5033a067c029893519de01540b2800e8097007c6f2885a808700dc01280950346124a018c01f034637944968db91269009601b809500be0ea401b805f0a52004c5eb80b1004200dc02f801308763bfc01b805f002602b401b809500e2189c2418485006e017c2308da5006200dc2b0800d008615bc02f80950346004c5eb8e0b1ffa16ec02485bd1d5e02441da859118ae10043038d55034e05fc02580251eee01ec1138191056e01cc5a7838f169901ce0a183ef025a04ac03b874117e201cc5a184df1ece0752012c021119a2ba40124095806e0254294809b192a028c0648d951ce503262a68bd70a5232a4058c2bf015b00c460c40a3806e0254294809b0a9a189c03884731142372204ac013006d01b63be852900e2068c0b585fb11b2239444180c30c6a37dc00f849311ad00de02e80368077167c6ed4037806e025446f40378092008402e88df006e02bc4a6886100da08e42638ae9007623ca036c0af00ba2534601877d0e560084169867d130e007c02e84211422248c790892e806f008433e80af129a300c3bd8b590efa1cac37487e102d601b416982591846007c52f864f125e130c4918d5f06ba3c4408f8771006e23ca036c0af129a2184601877d0e5605ac3c2874f0e6e08e401d88f300d23bc400f827d125d00ee69a894918061df4374831501ca40aa00fc03b00da007c240893c812f111c024409386c2012200fc03b012e024c685801f1202068c49f803b0c5e05743bd87870b1616245ac86ff111e247c33d841f098e01ac4778f991d5236ca036c06d0011025e038893880db01b4049c46f007501b605180e9007613fc00f84e9120224f4685815f0aca068c314893f0efa1e148328e6b0d6a1ab409480ed027202c414b810e8077025c00f890102d624f40b3806d11de024c01d88db011e39ac49f40938c5e32e43c3893f0dfe20f419382d70a8a223c124885c80db24f40b3862f0f0a1e1c832874f0dfe2de449f403b803e025402e897a803f00ec00f80cd014624f4317877d0eae02bc49f86350efe2f0c0b5888f015a247c03680210cfe01c420f87790c4614bc2ce8f3f1a1e3f0422d902480db04fc066406b804205e201dc021007619fc16980ab12722d84051893d015e32d448f858902b900ee00f816a8047355407d401f8042033409f84ff014624f4317877d015e24fc31a88ef0cfa03cc49c886b007e247c44782d3006a2e2c12c892b003e01b47ce82150076074401185e1190a0122011c0a3127a0334057893f1256008c12c84ff1de618bc3c2874f0d5a1df4374827305660ab408582d705d20cfc7b1829b02b200242748fb30a0e03b40498004803f0334051893d003e09a413580611a3d007e0108939007e223c12c867d17160b4c3ea86250c5e1e0c3b080af127e1824064852f189a24ec071895d0042096433e8b8b00d60f5c1e883d513f616442d08c9f003e06c414c40c98042283c56b81dd01920f445f340f38042028c49e84ff1de61f54066813f0c4a18bc3bd8b590efa1cac057893f0c6a1dfc5e189dd015615bc44780ad123e260407d892b01fe3e2c439842908961124274835b053603cc80c8bce81ff14a4018818a81f7277429484350992331453840f59b2e37f46a9409387ce024c08c40f38a5201c433e900700ae0b5c00f865d0b22178a02bd0050a5219f4803829b066e015c1188b6701e903962c880fe819b0084051893d00ba24e446d80cd125601c4057893f0c1a039429486290f061d84603877d0e563bcc33e885d0ade24ec69a81b511de362c0b6835b079a112443e857e81cb01c477980ab111e02bc072893e819b01c477980ab111e02bc49f80cd01cb247c06fc58d1e690336057893f1de215bc477893b1a6a2172051c475012f11e40c2847116aa012404b892b09d205842b9893906c203c204bc0a30ca2025a051c93f01462642059c58b1d35029e1828170802332e40d1809500ba258400880b51a52228c43482490f2625fc12789831c8d00460d1801103510256139805d120a183404a81a3014e132431487870dfe008430e8a7f1baa296c0e183090f8d029e04a81a30022028204ac09504e6) (q (ReplayFast.packedGroup 6 0x16344e089cf02ba019c49a80a712150086249801e8007000c2b78036800715bc01080a10042000c2b78fb70b3a40b433d8077010d0086001804304d2099c1018fb70b3a19ec7d48bfa80070174073852f20ce16740018021017e0522010c56f0c5e010c133805d0b3a0f7c00f800302d61dec5ac8011004209644a6890511e613446d9402180ba010c81680030b3a099c31787870dfe15bc0168063004100b633e8080800701742ce83df003e010c1358269205a01847db82670bee18bc3bd8b590c4615bc0b580e31f523d440018c230c8a191c0398033005a0f8202ec56f0142010c1338fb700ba01f40d18103098206f2043c0b5057208041fa85c880fb010c03e82670c5e1e1c37f856f010300444a6890511e63fbc7cc407da05a167433e82591c5e3a4c3c8810080ef042c02ec2070169010e04c8081040602042978e830162188c0258429015e05ac03b80e70a5e419c311804b00fa021c0f081bb00ba0ca4021846880ef131c2ce867b083e2fec5698077174902be297801f034618bc2b7801113562532040c081013314bc058801f1d06068c311804b085218bc3bd8b590efa1cdc2b780110271020629780b10192188c025808118ca11b405a8d17205a19ec7498354810314bc0588623009615bc2978239205a19ec08e835480bb14bc2d781bb1cbd0116237816a800700444a6400181020264294800103463bac007400190ca0204009863500ba17ec000862f0efa25dc42540018092300c3c2874f0ef62d643c187130efa1cdc39583af00ba12dc04c82ab0022102c02a800f00d209cc00f84d10e1239246dc8db5081e08bc17686ed0dde1c14096827d0002000c02283670725029e26080a28133020404c808f10c9026631787870dfe01744298e0d10aa0264053800f010202ac4c08022814f017425b808110b2029c432801301be212a053c08f01010266429801110c2068c432805d09fe2d540d1861910b63564601877d0f0e1cdc37f820d1c1a007c42a80ab109616342498858812333dc00f40818022218202ec16b002201c4430403f8996014a008c05d0102017400880af033600fc48e86c50c5e1df401f85fb0b12057a008c62f0efa1d5c057819b034600fc0a089290c5e1df404880af03361d5c04c814101761dec5ac86e9007e004447581af017a150a008c0110a720b44133854519aa042c05340bb807e23f204cc62f0efa1d5c057819b012200fc04c814111fa00fc057819b0c5e1df43ab80990282068c494803f015e066c317877d0eae02640a080110f0e02ec133841d02d502ee31787870dfe230204cc62f0efa02bc0cd8098815f00fc05a409981321b14435892c813300fc48e409180920044169862f0efa1cac3ab803f0e52066c08784a9049a150c67587570a8e162448e4081806a0042018cab10e1a077c06080311386100c1d085a10836101a020c4c30102069201fc04100ba004401f80911a360692048c091008201743178011003e00d40d180bb0f0a1d3c3be872b00923d0c49a84ed11fd02460208011098e039407987c680830044048816b05a618bc3bd8b5904b219f410287ed003e308c057862f0efa1cac0a68934807f004429c8ab10f8e3532013c62f0ef62d643b78bc91c9216440974011802202bc29c80270b1600fc11c846f18fa04d2013c011004e14e411c815501322234062801f008218bc3c2874f08e611bc3ca8d2502d5031631383a701a240b408d4099802214e402e82390082009c31a862f0efa1cac540853d00923d0c00f900d018a10ec09982d70f960a6c53340418a72189c41c801102aa221429c82390352009c04c88410082007c5fb810d01fa2bba04cc88d012618bc3be872b0eae151c2a1863f19d5010600881550f6a260402e8dc706e2269a013c011015e226401f80110c5e1df42c586d50eae02bc29c81a905e608e40138d010a8e107c4a8835b07c23c547db4029893e007a008c62f0f0e1bfc02084ff007e1df400882d50132031c31c886b0052132408188871c1a2262063c04109fe00fc00888848133010427f803f0022221402084ff007e068c44c804109fe00fc31787870dfe383444340678bf61d4479a8fba808305ac020801105aa0392020c62f0efa1d5c05a819b0052162409b85468053017405a819b0d8a18bc3be87570a72213c680888b124a3b3c3118cb5035a3a9a008c0c7005214e402080c700ba00fc09480990022007c2c48069016a048448e86250359004606d862f0f0e1bfc3c2874f0d5a09cc155801119de22c4033881a8133031c0914067997a364c793816900ce026411080d301de050c26780d68253031c317877d0a7200fc02085fb14c61d44556835b033618dc00f80db02f602d46b9814b17ba32a48418a16818f11bc063801f096218dc317877d00823b3c317877d210622343958aba818f0174133804101623efc291810908de01a4317877d0d6a1d5c29c80b50336150431f88b9115220540638128826f0d7c02441359a160572020c47702a611cc0d18041016a18bc3c2874f007e05ac0a38069003e04dc09a4153888a17ec317877d02a602d40cd86c5109e057e753875082a718bc3be872b00d2007c0a6cf430091048631787850e9e11140d1803f02d60b6c44588871b6a04dc09041418b122a6a09cc94d091205aa09bc03f02d6134444c413596aa) (ReplayFast.packedGroup 6 0x163402a803b0042162c000807102d6002c31f804b0a0e0564282856f0142183c024867d003e008c77882cf027e00b401980ad00ae16442de8657067a1e8416b87630ab2106202bc52913dd012e01d80210082014c008858b000215bc050860f0b1a0154038816b00161d2c3a4873716b2195c2c8838519a6007c01183991de2394401640418076008402180410022162c2c6800100aa01c40b5800b02ce36d43a786fd008b304c0074041808201542c4805a808300ec01080410cf6044403580228083010c01d802102d6002c55c8033008200c42a24041807600840208023803e00dc053804500a600442c5858d00020154038898102d6002c06a803300960834011802c809715bc050860f00a61cec39b87a30e962edc32b8d2505ae16440048ffd19a6178c02b8b670742037461a4045806e017c02182dd008a1cf439d86ff0dd61e8c6728fb506a217540c384d709b219641148f990e1e1b22022c63f006e010c16e87c700be019c0e88fb70142183c02285910cb21e7c3d286e90dfe3e643648fb502c6056c0f7821d0bc2061c02584d70d9d01162c183991932332c022802c80cf00dc16e863f0c6a0ac437587a500ce01a45db84d102d601c4072800101ee0152034c63f0ba6194c025406785ba18fc6088d1d0ba6028406c848e8097122c39e873b0dd61e8c1a8400b899a002a023c79f05ae0b7473280370a8a00ca01fc03f08de024201fc4bb005900ee4f0803b00ce15cc52d82d7003e18dc023803f00961e4c4a485fd030a225405989068077167c33780670c2a198c266857314b60b5c01f80470f2600ec3b389d7026212dc19186fd0e9e141a01dc66f00ce1854331845f00ce00fc2b981a9009600ec4b486331809019e52d804b008e00ec11f8068808f00ec5298066807700fc186861f0b3e29fc65c8a69181200ec0cc82d502ae0ffc081808d092203fc0528440807f19bc08c808514fe064c02387930cde278401f4047810a29fc03380fb14a6064c02340858c3e05bc033403f806a018c01f408380c606e2033c06708e2278433780670c2a199c3198479019603d2033c04b0cde019c120823f1905019e02580a10106014c0334083831a012c2ba406980960284033c2a10161012e025857100c1012e033804b0dca38743c9861312d62fba033c5a50cde416c8238a7f0ade15c4738800100961e4c03386e5003e18dc024824505ae02dc6198ba300ee026c5c1835f00d1012e372804b046a02dc041825b00c615bc6a680850119020e37285a50106178c16440838dca012c11a80a504bd012e37280b70b4a19bc2e4841b084634447db4031806200d40ef8fb70142014c150823f016100c60298031009609fc00080ab010e020c044805303be3edc050804b04fe0b4410882451c6600c45aa82d700d200047198b5503f202ba025c03100a6012c055c307008d02662068048809700c40ef808905ae004c04180010096021e2c48054810718d4010404b9f6e0284000852503362d5402580990f31012e7db80a1000214940cd8e3316aa014c043804b010623fa043cfb70142183c292819b16aa1e6432086d1010e164465385f5058501a65b4804a806300c402dc013000100c60248069003e077c0298fb701421494055802d0062066c2a1875d0e623d0a018c2d1032e34a4018805a815f02bc49640b1815a0032057ce9b11fd02260ef8089015e0b440798071042202c47088ecc81630b440ba40af811219ec03581df15c90226168810b003e1ebc33d806b00e2014c0578089060a053c0ab82a1016202041bb811681630b44085867b00d601c41d682b909c502be05882d10cf603cc0f28053015d02c603882d1061634ec30e8fd4815f0b44085867b00d601c450e8e1109c502ae1b0802c80a70b4c12c80ab0cfa014c16980b8800300044a540ad80020412028c00100a1029e0008180807b000401e40a18002253a04dc00120a90266000869e81230004773408f800228c2043c00113d9020600089c880fb00044cc4077800213c2039c0010c41019e00089e880c300043f4405f80021f9202ec001117d01560008926809700044d640438002242201bc00111ed00ce00088e2805b000449940278002232a010c00112a500460008896801f0004431400384ce012a000c0030c4e00042ba400b89a20242000c0130002000c84b40018002017c7e3852900060d6c04d808f1cce1df4395800b126a3794010400b8002003c6aa805f1f8e0dac294818b1f1601c4001808f1cce048c04785290926189400f804b085226aa000c08f0006189c0388e670f0a1d3c3bd8b59024635545eb800f0092382c00088990f620044443800b006e222c019813d17b2133421d8f848023182431a8d6500aa12dc00889cf02ce36d42c78cb11c7a142c1718126800301c4091800f0a52000c0c4808f0c4e399c3c386ff000200b4021813f04ce017408a802680bb31c44854043801e2f5c047800300e2399c3bd8b590efa1cdc0918f9707320e9c00f803711f204340118c99126900de7cb83a7003e000c29486271b721c242c884091ffa306c68a8e2b0d7e3f02016c00f0006012404780711cce1e143a7877d024614a476f802d006600dc00f86250876033201bc7850e9e030c2688bd9123900ce00785291aaa00cc775813c8067003c5eb85291aaa3b6c056402d9252))) (q (q (ReplayFast.packedGroup 6 0x1e7c0128047003200cc14d8009039e007c5da40199ec2133400d40058016014c0088b55000238cc01d80230026009c002807300420a6c01b8033001e34dc32082e704c61b843758e87003a0ab2002c00b00a6014481780048023000400884c7020e3e7a008c0710016014c0d4809b011e02041bb8ac3207e01445454001807e002c0298013003200440cd80290ade0002008c0190022028401d80210c6a00640cd8023108e0002008c02d0016014c008803b004238cc01180711f2e14a40b5839900d6386c02b871d00aa04ac1164019805e2d540188001003200a2018c00f0076008431a802f02d60184016800b00a600445aa8e33004615bc05080310f1e1a0c01b871f0e761b8c106818f0066011c312848301c2075c076854f06b621b402a809903a500660058053013600ec0108635005e05ac0168b551c66008c3c7873b006200dc1068019002200ec02a812b010d00c60058053002500be01d807100d2023c55f84770195007e266801e805300b401180968017008c01d8e33008600a45aa80210c6a1d4437c816b001600840098e0d006d00a602180291c6600bc01f803b004200dc16e806700e202742668044805f00c40094029808638cc0118031005205ac01d8021002218d482c816700c500a6016807101260002013c01300f900763c580a08037033c21c810900bd006629480470039004e01d80210c6a005401680231c6600fc3b4875b002615bc000809b0031004e050803b004218d400a802d004638cc04a8001002601c4294806b02d500660498546802b11cc5f98473002a006c204801908e200bc2ba805320fe38242ce80791c0500667788018802b11c400a82a708de05ec01e8af708e200bc01d8068803711c4013801b005200bc0008015083e11cc0bd82a7007a2894011805a804f11cc00d846f08e200bc004803f000200ec0298ef1002201f4767874b03c605aa00dc027003311c4017801b006a0004020803f0cfa00ec00080190c6e01f4025807a804f11c4017803b006a00042fe8015006600843088026805311cc2388015054a00a202dc03f001217f43c7874f12da05aa014c029163a014c238802f013500a6238801508de00a2020c13700a900d60178471003601da017c4731b4e11cc5f98fc680530a9c0bd803d1615009e01f8021008602447a780448033026c5c14015804e15cc00a80270c4a00d421a834500da069a00ac02706ea3f1c0138035002a006433e813f002e10d476c804b099214a471d8c7700823a4a00cc019005e009c239846f19c605ec01e802905522f7c5854019804e0064671846f08e600d401f817b007a01d401d8029002201540b580210b1a39f402d80428053015404c816a8033009c01a8e73003200a42938c950a9d00a67398473013d009e2388029099200d403b8e71000211cc0048035009618dc26484c509521e3c3a78065004e017404c81e280cb012c25484c9098a015431b806502d604dc0424029886a11bc2388473000239c400480a30b1600fc01d816b0042058408f86351a26133426880990052015c02a40a388e200d4008409d8002008c3b4875b0cb6174429f40958016003c1158010812300cc1708042811f11dc237847500e5023654f8b4103e62c72044cae101d62c2a00dc053003501a6005809a80b701440b38a12803b015c0128e3b00b600a400e901c802715cc038803b002601a4051804b004a14a471980891f8e066c010801100aa00b431a812b03050226719835b00aa0044043c03f0b1a00840b580510c6a021604c8d6c80d315cc03440038c4a000a035c6350f1a2ea422e8e510c1e0e6481680a080d3003c01d800b0022008431a802300860924034800100e214a42b7803f02d602840b38c130df21bec3a886e30b9a38cc5cb8033086a0d143128eeb00da11cc02082a9147101a601d800b0022010c12480210c6a008c2fe81a100d238540508fb703a200fc5b140698bfa008431a80230eb600fc3b4401f8212007a033c6350c6e027401040458062011402a8067002200fc01d80710042000431a80f70db207fc007404580ce00c4008803f007601c401080010c6a3b3c37c86af02b20112033c0670c6a00ec010405f804a015c02f4067806200440b5816700464164031c6f9008901261c78048803f128400f405f8946007a02dc4a5003d015e1d3801e8097130400f40478876007a020c01309b900c601d800b80161644020803109b5010601080131ce2014c0218037008205ac16e863500463a6a020c0530086008401b82dd001616440098e710c6a008c01f878d17521b9c031846f021600b400f80a708560ac4513848e8017014c02180131ce20084005804102d6011c01b82dd0c6a008c01f878d0da2029c37b40478cf6004c00080210c6a008c168870d012a01ac3d780a10952138c047852502a10106005801f0956014c02180131ce2008431a802304ca1e3416b82e105ba2b9c0198577006d002e0098e710042008c023804b02d6010402a800b007e25e2025c04700a6010c0098e710042008c08582d1007e00dc16e86d0808312d402380530086004c7388001004218d4011886b0081011e010802300c2174c308860f006602848168063034a00d402483990216015401683bd02d5010602386d0804700ec02080530022162c2c6800100aa124c02080530022) (ReplayFast.packedGroup 4 0x2ad2005cc55038a1a1c407806f0426420a003c00b17a900060038000803f002c406401d8cea000200dc479000100260008479001203a462a8a9f00362c2c6bf812515a1006e0748dfc8033002c0bd40178ae60002009cda717be013c0268acd15a201fc00b8049071a2b3a008c5710001003e23a80008017000423a816b0016026401c801516aa11e42b9800f123a248c049802b0031003e0078011002600940874013800200ec01c847502d600545aa8479002624d43e88093003305840784013800218dc005840908ea05ac00a8b55007219e40098d250e961d247678b59111a096471786330ae20ce42c890511261004e0008475028a05aa008c00108f21f32007c00108f200542b9803b007211d40b5892f129a091c0128f9e80170004005846308ea05ac319800108f2005462a8d7f1bda2fcc6fe8bdf00b238a404690828017000401c8633000211e400a80cb1c3e2f7c0008089015100163198001802a0004005800501960a6c029801116aa38cc01d8023004200b4019800f0c6a2a0432086e10dd6004c01b902b031e0072002c00b00a600445aa80011c6600ec0118005003601cc010829b0c6a00cc0168a810f3e0064009803680370014005805300222d540008e330076008c0098027006e0084016816b0f1e1d440ed86b90e9e)) (q (ReplayFast.packedGroup 2 0x2c6c58c8bdf00920022009c01b01050036006801b17be002400a8d7f002604ec04c8015003600aa006c01d003600545ef8c551bda35fc1218ae30b92004c2bd806f2105001e00d8da68003002c04580070001002e00a801b0022003c00c801f16de03e40da800b0019007e06580128033032c00c8113003e) (ReplayFast.packedGroup 1 0x50076003c008801b0016001c233845b03ae000c00089de800f006c5f98007002e006c00680130266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25816 : (runProg 6 (evenMask 217) (s25816,get4 s25816 0) p25816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h68 h78 h84 h90 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4567,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1103,Z5773,Z1103,Z1103⟩,(R u71 Z2019 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z324 71),(R Z5171 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,Z6938,Z1368,Z1368⟩,(R u108 Z2287 108),Z3319⟩,⟨⟨(R u108 Z588 108),(R (R Z5344 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1589,(R Z7434 u28 28),Z1589,Z1589⟩,Z2458,Z3620⟩,⟨⟨(R u1 Z814 1),Z5493,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4786 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z6294,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2071,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z364 71),Z5215,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7016,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2344 u125 125),Z3388⟩,⟨⟨(R u14 Z654 14),(R (R Z5366 u26 26) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7534,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2504,Z3689⟩,⟨⟨Z877,(R Z5592 u100 100),Z877,Z877⟩,(R u117 Z1900 117),(R u120 (R u117 Z2854 117) 120),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4853,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6535 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2126 121),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5267,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z7086,Z1487,Z1487⟩,(R u126 Z2380 126),Z3503⟩,⟨⟨(R u7 Z723 7),(R (R Z5397 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R Z7692 u28 28),Z1658,Z1658⟩,(R Z2582 u52 52),Z3754⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5653 u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1948,(R u120 (R u116 Z2921 116) 120),(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z6894,Z1235,Z1235⟩,(R u108 (R u107 Z2221 107) 108),Z3257⟩,⟨⟨(R u107 Z529 107),(R (R Z5322 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1560,(R Z7252 u28 28),Z1560,Z1560⟩,(R u107 Z2428 107),Z3574⟩,⟨⟨(R u14 Z771 14),Z5437,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1726,(R u116 Z2646 116),Z3784⟩,⟨⟨(R u117 Z1062 117),(R Z5696 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z1976 u118 118),(R u57 Z2947 57),(R (R Z4292 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z5818,Z1108,Z1108⟩,Z2030,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z6949 u28 28),Z1373,Z1373⟩,Z2316,Z3333⟩,⟨⟨Z599,(R (R Z5350 u26 26) u90 90),Z599,Z599⟩,⟨Z1594,(R Z7447 u28 28),Z1594,Z1594⟩,(R Z2478 u64 64),Z3644⟩,⟨⟨(R u65 Z840 65),Z5514,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1791 u43 43),(R u62 Z2789 62),Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4791 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z6350,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2083,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z368 71),Z5236,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z7053,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2348,Z3425⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5372 u26 26) u90 90),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1634,(R Z7568 u28 28),Z1634,Z1634⟩,(R u121 (R u117 Z2538 117) 121),Z3707⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5598,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u117 Z1911 117),(R u120 Z2860 120),(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z4888,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨Z1193,(R Z6558 u28 28),Z1193,Z1193⟩,(R Z2157 u44 44),(R u126 Z3205 126)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5285,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1497 u125 125),(R Z7097 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2391 126),Z3512⟩,⟨⟨(R u71 Z739 71),(R (R Z5403 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z7736 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2590 116),Z3758⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5661 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z1952,(R u120 (R Z2928 u118 118) 120),(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨Z286,(R Z5096 u84 84),Z286,Z286⟩,⟨(R u121 Z1276 121),Z6900,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2230 107),(R Z3261 u125 125)⟩,⟨⟨Z546,(R (R (R Z5328 u26 26) u90 90) u100 100),Z546,Z546⟩,⟨Z1568,Z7300,Z1568,Z1568⟩,(R u107 Z2433 107),Z3591⟩,⟨⟨Z777,(R Z5446 u100 100),Z777,Z777⟩,Z1743,Z2655,Z3816⟩,⟨⟨Z1076,Z5730,Z1076,Z1076⟩,(R u7 Z1987 7),(R u121 Z2952 121),(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4768 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),Z6030,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2052,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5201 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z6965,Z1389,Z1389⟩,Z2323,Z3372⟩,⟨⟨Z638,(R (R (R Z5355 u26 26) u90 90) u100 100),Z638,Z638⟩,⟨Z1600,Z7496,Z1600,Z1600⟩,(R u108 Z2485 108),Z3651⟩,⟨⟨(R u65 Z849 65),Z5544,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1839 u44 44) u52 52),Z2825,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4797 u26 26) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1158 71),Z6382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2100 57),(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u1 Z398 1),Z5246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),Z7061,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 (R u14 Z2358 14) 62),Z3445⟩,⟨⟨(R u7 Z707 7),(R (R Z5377 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,(R Z7590 u28 28),Z1646,Z1646⟩,(R u121 Z2547 121),Z3713⟩,⟨⟨Z917,Z5609,Z917,Z917⟩,Z1925,(R u117 Z2865 117),(R (R Z4189 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5073 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨Z1210,Z6886,Z1210,Z1210⟩,(R u108 Z2173 108),Z3211⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5313 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z7132 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2404,Z3521⟩,⟨⟨(R u71 Z746 71),(R (R Z5411 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u65 Z1698 65),Z2613,Z3763⟩,⟨⟨Z1023,(R Z5670 u100 100),Z1023,Z1023⟩,Z1959,(R u57 Z2939 57),(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z5120 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1282 u90 90),Z6923,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u108 (R u107 Z2271 107) 108),(R u126 Z3293 126)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z5333 u26 26) u90 90),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1580,(R Z7322 u28 28),Z1580,Z1580⟩,(R u107 Z2438 107),Z3611⟩,⟨⟨Z801,(R Z5453 u100 100),Z801,Z801⟩,Z1756,(R u120 (R u116 Z2697 116) 120),Z3830⟩,⟨⟨Z1082,Z5742,Z1082,Z1082⟩,(R u7 Z1996 7),(R u121 Z2957 121),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u118 118),Z6114,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2058,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5207 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z6992 u28 28),Z1393,Z1393⟩,Z2332,Z3382⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1604,(R Z7523 u28 28),Z1604,Z1604⟩,Z2495,Z3665⟩,⟨⟨(R u65 Z856 65),Z5586,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,(R (R Z2849 u53 53) u56 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z6493 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2117 121),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z422 65),(R Z5252 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1479,Z7074,Z1479,Z1479⟩,(R u62 Z2365 62),Z3456⟩,⟨⟨(R u7 Z716 7),(R (R Z5391 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R Z7596 u28 28),Z1654,Z1654⟩,Z2560,Z3737⟩,⟨⟨Z943,Z5627,Z943,Z943⟩,Z1934,(R u120 (R u116 Z2909 116) 120),Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),Z6890,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u108 (R u107 Z2216 107) 108),(R Z3233 u64 64)⟩,⟨⟨(R Z518 u43 43),(R (R Z5317 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1554,(R Z7192 u28 28),Z1554,Z1554⟩,Z2417,Z3534⟩,⟨⟨Z758,Z5425,Z758,Z758⟩,Z1706,(R Z2638 u52 52),Z3778⟩,⟨⟨(R u117 Z1053 117),(R Z5685 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1971 u118 118),(R u57 Z2943 57),(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5142 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z6927,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u108 (R u107 Z2278 107) 108),(R u126 Z3303 126)⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R Z5339 u26 26) u90 90),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1584,Z7402,Z1584,Z1584⟩,(R u107 Z2444 107),Z3615⟩,⟨⟨(R Z806 u78 78),Z5466,(R Z806 u78 78),(R Z806 u78 78)⟩,(R Z1760 u100 100),(R u117 Z2758 117),Z3854⟩,⟨⟨(R Z1098 u30 30),Z5763,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u71 Z2012 71),(R (R u121 Z2964 121) u125 125),Z4419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4623,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1104,Z5777,Z1104,Z1104⟩,(R u71 Z2022 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5193 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,Z6939,Z1369,Z1369⟩,(R u108 (R Z2294 u100 100) 108),Z3321⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R Z5345 u26 26) u90 90),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1590,(R Z7444 u28 28),Z1590,Z1590⟩,Z2463,Z3632⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1787 u43 43),(R (R (R u117 Z2769 117) u118 118) u125 125),Z3862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4787 u26 26) u90 90) u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1139 7),(R Z6310 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u120 Z2072 120),(R u121 Z3059 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5216,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1443 u90 90),Z7026,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R Z2345 u125 125),Z3390⟩,⟨⟨(R u14 Z657 14),(R (R Z5367 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7536,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2507,Z3690⟩,⟨⟨Z897,(R Z5593 u100 100),Z897,Z897⟩,Z1902,(R u120 (R u117 Z2855 117) 120),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6538 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2128 121),(R u126 Z3200 126)⟩,⟨⟨Z436,Z5270,Z436,Z436⟩,⟨Z1490,Z7087,Z1490,Z1490⟩,(R u126 Z2382 126),Z3505⟩,⟨⟨(R u7 Z725 7),(R (R Z5398 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z7694 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2584 u52 52),Z3755⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5655 u100 100),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1949,(R u120 (R u116 Z2922 116) 120),(R (R (R Z4265 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5086 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨(R u57 Z1248 57),Z6895,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 (R u107 Z2222 107) 108),(R Z3258 u125 125)⟩,⟨⟨(R u107 Z535 107),(R (R Z5325 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1562,(R Z7297 u28 28),Z1562,Z1562⟩,Z2429,Z3575⟩,⟨⟨(R u14 Z772 14),Z5441,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1729,(R u116 Z2647 116),Z3787⟩,⟨⟨(R u117 Z1064 117),Z5710,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1981 7),(R u57 Z2948 57),(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,Z5821,Z1110,Z1110⟩,Z2035,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5197 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,Z6951,Z1374,Z1374⟩,Z2318,Z3337⟩,⟨⟨(R u14 Z605 14),(R (R Z5351 u26 26) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1595,(R Z7448 u28 28),Z1595,Z1595⟩,(R (R Z2480 u44 44) u64 64),Z3645⟩,⟨⟨(R u65 Z843 65),Z5519,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u107 Z1808 107),(R u62 Z2790 62),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4792 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),Z6358,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2089 57),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z369 71),Z5237,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,(R Z7058 u28 28),Z1447,Z1447⟩,(R u62 Z2351 62),Z3427⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5374 u26 26) u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1637,(R Z7578 u28 28),Z1637,Z1637⟩,(R u121 Z2541 121),Z3708⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5602,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u117 Z1914 117),(R u117 Z2862 117),Z4011⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1199,(R Z6566 u28 28),Z1199,Z1199⟩,(R Z2159 u44 44),(R u126 Z3206 126)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5296,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1498 u125 125),(R Z7128 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2396 u78 78),Z3515⟩,⟨⟨(R u71 Z740 71),(R (R Z5406 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z7742 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2596,Z3759⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5664 u100 100),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,Z1954,(R u57 Z2933 57),(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,(R Z5097 u84 84),Z289,Z289⟩,⟨(R u121 Z1277 121),Z6919,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2233 107),(R Z3263 u125 125)⟩,⟨⟨Z547,(R (R Z5329 u26 26) u90 90),Z547,Z547⟩,⟨Z1571,Z7302,Z1571,Z1571⟩,(R u107 Z2434 107),Z3596⟩,⟨⟨Z783,(R Z5447 u100 100),Z783,Z783⟩,Z1744,Z2659,Z3823⟩,⟨⟨Z1077,Z5732,Z1077,Z1077⟩,(R u7 Z1990 7),(R u121 Z2953 121),(R (R Z4311 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),Z6041,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2053 u56 56),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5202 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z6972 u28 28),Z1390,Z1390⟩,Z2325,Z3373⟩,⟨⟨Z641,(R (R (R Z5356 u26 26) u90 90) u100 100),Z641,Z641⟩,⟨Z1601,(R Z7502 u28 28),Z1601,Z1601⟩,Z2489,Z3656⟩,⟨⟨(R u65 Z851 65),Z5559,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z1842 u4 4) u44 44) u52 52),Z2842,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4798 u26 26) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1161 71),Z6390,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2102 57),(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u65 Z415 65),(R Z5247 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),Z7063,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2360 62),Z3451⟩,⟨⟨(R u7 Z710 7),(R (R Z5380 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z7591 u28 28),Z1649,Z1649⟩,(R u121 Z2548 121),Z3715⟩,⟨⟨Z924,Z5610,Z924,Z924⟩,Z1928,(R u117 Z2866 117),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),Z6887,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u108 Z2175 108),Z3228⟩,⟨⟨Z493,(R (R Z5314 u26 26) u90 90),Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z7134 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2409,Z3525⟩,⟨⟨(R u71 Z748 71),(R (R Z5417 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1701 65),Z2632,Z3764⟩,⟨⟨(R Z1046 u53 53),(R Z5680 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z1963,(R u57 Z2940 57),(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z5130 u84 84) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,Z6924,Z1341,Z1341⟩,(R u108 (R u107 Z2272 107) 108),(R u126 Z3294 126)⟩,⟨⟨(R u68 Z577 68),(R (R Z5334 u26 26) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1581,(R Z7333 u28 28),Z1581,Z1581⟩,(R u107 Z2439 107),Z3612⟩,⟨⟨Z803,Z5454,Z803,Z803⟩,Z1757,(R u120 (R u116 Z2703 116) 120),Z3835⟩,⟨⟨Z1088,Z5752,Z1088,Z1088⟩,(R u7 Z1997 7),(R u121 Z2961 121),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4783,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z6130 u28 28),Z1129,Z1129⟩,(R u120 Z2059 120),(R u121 Z3055 121)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5210 u100 100),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1426,(R Z6993 u28 28),Z1426,Z1426⟩,Z2336,Z3384⟩,⟨⟨(R Z649 u78 78),(R (R (R Z5362 u26 26) u90 90) u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1605,(R Z7524 u28 28),Z1605,Z1605⟩,(R u108 Z2497 108),Z3672⟩,⟨⟨Z864,(R Z5587 u100 100),Z864,Z864⟩,Z1893,(R Z2850 u56 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z6494 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 (R u107 Z2121 107) 121),(R u62 Z3181 62)⟩,⟨⟨(R u65 Z424 65),(R Z5257 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,Z7075,Z1481,Z1481⟩,(R u62 (R u14 Z2367 14) 62),Z3458⟩,⟨⟨(R u7 Z719 7),(R (R Z5392 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R Z7633 u28 28),Z1655,Z1655⟩,Z2566,Z3739⟩,⟨⟨Z961,Z5632,Z961,Z961⟩,Z1937,(R u120 (R u116 Z2910 116) 120),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R Z6891 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u108 (R u107 Z2217 107) 108),(R Z3234 u64 64)⟩,⟨⟨(R Z519 u43 43),(R (R Z5319 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1555,Z7212,Z1555,Z1555⟩,(R Z2423 u43 43),Z3545⟩,⟨⟨(R u14 Z761 14),Z5429,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1712,(R u116 Z2642 116),Z3780⟩,⟨⟨Z1054,(R Z5687 u100 100),Z1054,Z1054⟩,(R Z1973 u118 118),(R u57 Z2944 57),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5149 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z6931,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 Z2280 108),(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1585,Z7410,Z1585,Z1585⟩,(R u107 Z2446 107),Z3616⟩,⟨⟨(R Z807 u78 78),Z5482,(R Z807 u78 78),(R Z807 u78 78)⟩,(R Z1761 u100 100),(R u117 Z2761 117),Z3858⟩,⟨⟨(R Z1100 u30 30),Z5767,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u71 Z2013 71),(R u62 (R u57 Z2966 57) 62),Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4627,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z5788,Z1105,Z1105⟩,(R u71 Z2023 71),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z5194 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,Z6941,Z1370,Z1370⟩,Z2295,Z3322⟩,⟨⟨(R u108 Z591 108),(R (R Z5346 u26 26) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1591,(R Z7445 u28 28),Z1591,Z1591⟩,(R (R Z2475 u44 44) u64 64),Z3635⟩,⟨⟨(R u1 Z823 1),Z5502,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1788,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4788 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R Z6311 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u120 Z2076 120),(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5223 u100 100),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z7037,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R Z2346 u125 125),Z3422⟩,⟨⟨(R u14 Z663 14),(R (R Z5368 u26 26) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7549,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨Z909,(R Z5596 u100 100),Z909,Z909⟩,(R u117 Z1903 117),(R u120 Z2856 120),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z6542 u28 28),Z1182,Z1182⟩,Z2136,(R u126 Z3202 126)⟩,⟨⟨Z440,Z5271,Z440,Z440⟩,⟨(R Z1495 u125 125),Z7092,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2386 126),Z3506⟩,⟨⟨(R u71 Z733 71),(R (R Z5401 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z7733 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2585,Z3756⟩,⟨⟨(R Z969 u67 67),(R Z5656 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1950,(R u120 (R u116 Z2923 116) 120),(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 Z1253 57),Z6896,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u108 (R u107 Z2223 107) 108),(R Z3259 u125 125)⟩,⟨⟨(R u107 Z538 107),(R (R Z5326 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1563,Z7298,Z1563,Z1563⟩,Z2430,Z3579⟩,⟨⟨(R u14 Z773 14),(R Z5443 u100 100),(R u14 Z773 14),(R u14 Z773 14)⟩,Z1734,(R u116 Z2649 116),Z3789⟩,⟨⟨(R u117 Z1067 117),Z5711,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u7 Z1984 7),(R u121 Z2949 121),(R (R Z4305 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4755 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,Z5830,Z1116,Z1116⟩,Z2041,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5198 u26 26) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1378,Z6958,Z1378,Z1378⟩,Z2319,Z3339⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1597,(R Z7450 u28 28),Z1597,Z1597⟩,(R u108 Z2481 108),Z3647⟩,⟨⟨(R u65 Z845 65),(R Z5525 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1814 u67 67) u100 100),(R u62 Z2792 62),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4793 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1148 7),(R Z6362 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2091 57),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z370 71),Z5239,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),Z7059,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2354 62),Z3437⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5375 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1640,(R Z7588 u28 28),Z1640,Z1640⟩,(R u121 Z2542 121),Z3710⟩,⟨⟨(R Z915 u90 90),Z5606,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1919,(R u117 Z2863 117),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R Z5062 u84 84),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1205 u56 56),Z6884,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2161,(R u126 Z3209 126)⟩,⟨⟨(R Z490 u90 90),Z5301,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1499 u125 125),(R Z7129 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2401,Z3517⟩,⟨⟨(R u71 Z742 71),(R (R Z5407 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z7745 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2602 116),Z3760⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5665 u100 100),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,Z1955,(R u57 Z2937 57),(R (R Z4273 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,(R Z5114 u84 84),Z292,Z292⟩,⟨(R u121 Z1279 121),Z6920,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u107 Z2241 107),(R u126 Z3291 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5330 u26 26) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1574,Z7304,Z1574,Z1574⟩,Z2435,Z3609⟩,⟨⟨Z790,(R Z5448 u100 100),Z790,Z790⟩,Z1746,Z2665,Z3824⟩,⟨⟨Z1079,Z5736,Z1079,Z1079⟩,(R u7 Z1992 7),(R u121 Z2955 121),(R (R Z4312 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),(R Z6062 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R Z2054 u56 56),(R u121 Z3045 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5203 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z6976,Z1391,Z1391⟩,Z2326,Z3375⟩,⟨⟨Z644,(R (R (R Z5357 u26 26) u90 90) u100 100),Z644,Z644⟩,⟨Z1602,(R Z7512 u28 28),Z1602,Z1602⟩,(R u108 Z2491 108),Z3661⟩,⟨⟨(R u65 Z853 65),Z5561,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z1843 u4 4) u44 44) u52 52),Z2843,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4801 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z6398,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2112 107) 121),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z418 65),(R Z5250 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z7072 u28 28),Z1475,Z1475⟩,(R u62 Z2362 62),Z3452⟩,⟨⟨(R u7 Z713 7),(R (R Z5381 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R Z7592 u28 28),Z1652,Z1652⟩,(R u121 (R u117 Z2550 117) 121),Z3733⟩,⟨⟨Z926,Z5611,Z926,Z926⟩,Z1930,Z2868,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),Z6888,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u108 Z2177 108),Z3231⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5315 u26 26) u90 90) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z7136 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,Z2411,Z3528⟩,⟨⟨(R u71 Z749 71),(R Z5419 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1703 65),(R Z2635 u52 52),Z3775⟩,⟨⟨(R Z1049 u53 53),(R Z5681 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z1965,(R u57 Z2941 57),(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z5138 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1358,Z6925,Z1358,Z1358⟩,(R u108 (R u107 Z2274 107) 108),(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u108 Z579 108),(R (R Z5335 u26 26) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1582,(R Z7354 u28 28),Z1582,Z1582⟩,(R u107 Z2440 107),Z3613⟩,⟨⟨Z804,Z5458,Z804,Z804⟩,Z1758,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3837⟩,⟨⟨Z1089,Z5761,Z1089,Z1089⟩,(R u71 Z2007 71),(R u121 Z2962 121),Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4784 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z6131 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u120 Z2064 120),(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z362 71),Z5212,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,(R Z6995 u28 28),Z1427,Z1427⟩,Z2339,Z3385⟩,⟨⟨(R Z650 u78 78),(R (R Z5363 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1606,(R Z7526 u28 28),Z1606,Z1606⟩,(R u108 Z2498 108),Z3675⟩,⟨⟨Z865,(R Z5590 u100 100),Z865,Z865⟩,(R Z1894 u53 53),(R u120 (R u117 Z2852 117) 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z6533 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 (R u107 Z2123 107) 121),(R u62 Z3182 62)⟩,⟨⟨(R u65 Z427 65),Z5258,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z7077,Z1484,Z1484⟩,(R u62 (R u14 Z2368 14) 62),Z3475⟩,⟨⟨(R u7 Z720 7),(R (R Z5395 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R Z7647 u28 28),Z1656,Z1656⟩,Z2579,Z3741⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5636,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1945,(R u120 (R u116 Z2911 116) 120),(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),Z6892,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u108 (R u107 Z2219 107) 108),(R Z3235 u64 64)⟩,⟨⟨Z525,(R (R Z5320 u26 26) u90 90),Z525,Z525⟩,⟨Z1557,(R Z7217 u28 28),Z1557,Z1557⟩,(R Z2426 u43 43),Z3547⟩,⟨⟨(R u14 Z762 14),(R Z5431 u100 100),(R u14 Z762 14),(R u14 Z762 14)⟩,Z1723,(R u116 Z2643 116),Z3782⟩,⟨⟨(R u117 Z1056 117),(R Z5688 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z1974 u118 118),(R u57 Z2945 57),(R (R Z4289 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5150 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z6936 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u108 Z2281 108),(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u68 Z586 68),(R (R Z5341 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1586,(R Z7413 u28 28),Z1586,Z1586⟩,Z2451,Z3618⟩,⟨⟨(R Z810 u78 78),Z5483,(R Z810 u78 78),(R Z810 u78 78)⟩,(R Z1762 u100 100),(R u117 Z2764 117),Z3859⟩,⟨⟨(R Z1101 u30 30),Z5768,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u71 Z2016 71),(R u62 (R u57 Z2970 57) 62),(R Z4484 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4667,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,Z5817,Z1107,Z1107⟩,Z2024,Z3018⟩,⟨⟨(R u71 Z330 71),(R (R Z5195 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,Z6946,Z1372,Z1372⟩,Z2310,Z3326⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z5347 u26 26) u90 90),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1592,(R Z7446 u28 28),Z1592,Z1592⟩,(R (R Z2477 u44 44) u64 64),Z3642⟩,⟨⟨(R u1 Z828 1),(R Z5509 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1790 u43 43),(R (R u117 Z2771 117) u125 125),Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4789 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z6313,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2078 u100 100),Z3071⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5235 u100 100),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1445 u84 84),Z7038,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R Z2347 u125 125),Z3424⟩,⟨⟨(R u14 Z674 14),(R (R Z5371 u26 26) u90 90),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7558,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5597 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u117 Z1905 117),(R u120 Z2859 120),(R (R Z3985 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4887,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1187,(R Z6550 u28 28),Z1187,Z1187⟩,Z2145,(R u126 Z3203 126)⟩,⟨⟨(R u14 Z453 14),Z5276,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1496 u125 125),Z7094,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2388 126),Z3509⟩,⟨⟨(R u71 Z736 71),(R (R Z5402 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z7734 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2586 u52 52),Z3757⟩,⟨⟨Z971,(R Z5657 u100 100),Z971,Z971⟩,Z1951,(R u120 Z2924 120),(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5092 u84 84),Z270,Z270⟩,⟨(R u121 Z1274 121),Z6898,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 (R u107 Z2224 107) 108),(R Z3260 u125 125)⟩,⟨⟨(R Z540 u67 67),(R (R Z5327 u26 26) u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1566,Z7299,Z1566,Z1566⟩,Z2431,Z3589⟩,⟨⟨(R u14 Z774 14),(R Z5444 u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,Z1737,Z2651,Z3792⟩,⟨⟨Z1070,Z5715,Z1070,Z1070⟩,(R u7 Z1986 7),(R u121 Z2951 121),(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4761 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,Z5845,Z1119,Z1119⟩,Z2048,(R u57 Z3029 57)⟩,⟨⟨Z334,(R (R Z5200 u26 26) u90 90),Z334,Z334⟩,⟨Z1388,(R Z6961 u28 28),Z1388,Z1388⟩,Z2320,Z3341⟩,⟨⟨Z625,(R (R (R Z5353 u26 26) u90 90) u100 100),Z625,Z625⟩,⟨Z1598,(R Z7491 u28 28),Z1598,Z1598⟩,Z2482,Z3649⟩,⟨⟨(R u65 Z847 65),(R Z5531 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1819,(R (R Z2795 u53 53) u56 56),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4794 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1149 7),Z6366,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2093 57),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),Z7060,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z2356 62),Z3439⟩,⟨⟨Z705,(R (R Z5376 u26 26) u90 90),Z705,Z705⟩,⟨Z1641,(R Z7589 u28 28),Z1641,Z1641⟩,(R u121 (R u117 Z2544 117) 121),Z3712⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5607,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1924,(R u117 Z2864 117),(R (R Z4143 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z5067 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1207 u56 56),Z6885,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R Z2162 u44 44),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5302,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),(R Z7130 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2403,Z3519⟩,⟨⟨(R u71 Z745 71),(R (R Z5410 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z7760 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2611 u118 118),Z3762⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5666 u100 100),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,Z1957,(R u57 Z2938 57),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5117 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),(R Z6922 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 (R u107 Z2269 107) 108),(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z5332 u26 26) u90 90),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1579,(R Z7310 u28 28),Z1579,Z1579⟩,Z2437,Z3610⟩,⟨⟨Z794,(R Z5449 u100 100),Z794,Z794⟩,Z1755,(R u120 (R u116 Z2693 116) 120),Z3825⟩,⟨⟨Z1080,Z5741,Z1080,Z1080⟩,(R u7 Z1995 7),(R u121 Z2956 121),Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4777,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),Z6111,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z2055 u56 56),(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5206 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,(R Z6982 u28 28),Z1392,Z1392⟩,Z2330,Z3380⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1603,(R Z7522 u28 28),Z1603,Z1603⟩,(R u108 Z2493 108),Z3663⟩,⟨⟨(R u65 Z854 65),Z5571,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R Z2848 u53 53) u56 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4814 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z6410 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2115 121),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z421 65),(R Z5251 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1478,Z7073,Z1478,Z1478⟩,(R u62 (R u14 Z2364 14) 62),Z3454⟩,⟨⟨(R u7 Z714 7),(R (R Z5390 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,(R Z7594 u28 28),Z1653,Z1653⟩,(R u121 (R u117 Z2551 117) 121),Z3735⟩,⟨⟨Z940,Z5616,Z940,Z940⟩,Z1931,Z2869,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z6889,Z1222,Z1222⟩,Z2187,(R Z3232 u64 64)⟩,⟨⟨(R Z517 u43 43),(R (R Z5316 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1553,(R Z7178 u28 28),Z1553,Z1553⟩,Z2415,Z3531⟩,⟨⟨(R u71 Z751 71),Z5424,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1704 65),(R Z2637 u52 52),Z3776⟩,⟨⟨Z1051,(R Z5682 u100 100),Z1051,Z1051⟩,Z1968,(R u57 Z2942 57),(R (R Z4285 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5141 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),Z6926,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u108 (R u107 Z2275 107) 108),(R u126 Z3302 126)⟩,⟨⟨(R u68 Z580 68),(R (R Z5338 u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1583,(R Z7401 u28 28),Z1583,Z1583⟩,Z2441,Z3614⟩,⟨⟨(R Z805 u78 78),Z5465,(R Z805 u78 78),(R Z805 u78 78)⟩,(R Z1759 u100 100),(R u117 Z2757 117),Z3839⟩,⟨⟨(R Z1097 u30 30),Z5762,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u71 Z2010 71),(R u121 Z2963 121),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4785 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z6178,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u120 Z2070 120),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z363 71),Z5214,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6996 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R Z2342 u125 125),Z3386⟩,⟨⟨(R u14 Z653 14),(R (R Z5365 u26 26) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1614,(R Z7530 u28 28),Z1614,Z1614⟩,Z2500,Z3677⟩,⟨⟨Z876,(R Z5591 u100 100),Z876,Z876⟩,Z1899,(R u120 (R u117 Z2853 117) 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4848 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z6534 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u107 Z2125 107) 121),(R u62 Z3191 62)⟩,⟨⟨(R u65 Z430 65),Z5266,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z7085 u28 28),Z1485,Z1485⟩,(R u126 Z2377 126),Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z5396 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,(R Z7690 u28 28),Z1657,Z1657⟩,(R Z2581 u52 52),Z3750⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5637,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1946,(R u120 Z2912 120),(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),Z6893,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u108 (R u107 Z2220 107) 108),Z3255⟩,⟨⟨(R u107 Z526 107),(R (R Z5321 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1558,(R Z7248 u28 28),Z1558,Z1558⟩,(R Z2427 u43 43),Z3572⟩,⟨⟨(R u14 Z770 14),Z5436,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1724,(R u116 Z2645 116),Z3783⟩,⟨⟨(R u117 Z1058 117),(R Z5692 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z1975 u118 118),(R u57 Z2946 57),(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5156 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1366 u28 28),Z6937,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u108 Z2284 108),(R u126 Z3306 126)⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z5342 u26 26) u90 90),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1588,(R Z7424 u28 28),Z1588,Z1588⟩,Z2454,Z3619⟩,⟨⟨Z811,Z5488,Z811,Z811⟩,(R Z1764 u100 100),(R (R (R u117 Z2766 117) u118 118) u125 125),Z3860⟩,⟨⟨(R Z1102 u30 30),Z5772,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u71 Z2018 71),(R u62 (R u57 Z2971 57) 62),Z4531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25816 ok25816)
