import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s31548 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 8043600165833586163756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695947) (lf 1103475376589717516) (lf 1695947) (lf 1695947)) (node (lf 1941733) (lf 8560181050895361425440) (lf 1941733) (lf 1941733))) (node (node (lf 10537246853) (lf 15301927012) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 16643981384) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1103490773510832196) (lf 53332287348761) (lf 53332287348761)) (node (lf 1108019663920054450) (lf 7305766433879904206896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832446984211) (lf 139646433034264) (lf 47832446984211) (lf 47832446984211)) (node (lf 12752142506) (lf 9150566945342316298294) (lf 12752142506) (lf 12752142506)) (node (lf 1144037465621381278) (lf 8191048004439824875540) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211529)) (node (node (lf 14966579351) (lf 15435874344) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 1144039658134208584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 828753600967917590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511))) (node (node (node (lf 1335435) (lf 94567060045848) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079569) (lf 1103509461987557396) (lf 16175079569) (lf 16175079569)) (node (lf 132507192090799) (lf 882806693040783396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433735) (lf 123154362794056) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 16107044950) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 1103512766159634536) (lf 136354476007636) (lf 136354476007636)) (node (lf 16712130791) (lf 1071964475802632260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1035951066443415576) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 1144019866924679232) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 8191102047635353419796) (lf 15101304993) (lf 15101304993)) (lf 3326223)) (node (node (lf 123708011454609) (lf 5771952168) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511682) (lf 1117009263874195540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273269289) (lf 1044936278686892054) (lf 57731273269289) (lf 57731273269289)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 85770966990876) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 9372026947921477763116) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762365821102) (lf 855785095410728998) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 105557411561496) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 8560027917512914272268) (lf 122610245001371) (lf 122610245001371)) (node (lf 9187586568371679461560) (lf 7969885257028256448574) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1946378261) (lf 119857237147676) (lf 1946378261) (lf 1946378261)) (node (lf 4362592305) (lf 9150593972437638709312) (lf 4362592305) (lf 4362592305)) (node (lf 15772442819) (lf 8781532965983954173972) (lf 15772442819) (lf 15772442819)) (lf 3244321)) (node (node (lf 12013838499) (lf 1144034160575987752) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1080983764853276758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 7305649328194964455450) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391845))) (node (node (node (lf 221195) (lf 94567060389932) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1103509463195516966) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 7305703380186586021930) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 15301640216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1026920777310076982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810589) (lf 7453376395475658784780) (lf 1810589) (lf 1810589)) (node (lf 140204243271902) (lf 8560199086184591867974) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214846487) (lf 8043735265026314502172) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 119852807929928) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7305631311597431685142) (lf 61029942616135) (lf 61029942616135)) (lf 3309875)) (node (node (lf 1026915284114751620) (lf 1117024657037197352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906463885) (lf 8855464099248444571744) (lf 15906463885) (lf 15906463885)) (node (lf 130307900137643) (lf 7231916398394055458848) (lf 130307900137643) (lf 130307900137643)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 8043645201829859950636) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 1103490769752735756) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 828753601907441700) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 15704612970) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 123159530176596) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332425) (lf 1103509465208782916) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 7969885249331675054128) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 1053958868151468056) (lf 86871553228934) (lf 86871553228934)) (node (lf 104465551409306) (lf 9371972910223507357750) (lf 104465551409306) (lf 104465551409306)) (node (lf 193520556818520) (lf 7969714097152671875092) (lf 193520556818520) (lf 193520556818520)) (lf 3326217)) (node (node (lf 53328528777241) (lf 17046683688) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369674949) (lf 1144040757645852744) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 6494019608349008805910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195211))) (node (node (node (lf 1597603) (lf 105562176487448) (lf 1597603) (lf 1597603)) (node (lf 15771984035) (lf 981879282807259180) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735759) (lf 7969849213937586257956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 126452897726550) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880044) (lf 125358956118106) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16644833497) (lf 6051207673089068548108) (lf 16644833497) (lf 16644833497)) (node (lf 16577781943) (lf 1044943977549987910) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1117021358502264856) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117047) (lf 8634031095177303195712) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913040483) (lf 7231916391796985692180) (lf 6913040483) (lf 6913040483)) (lf 3162391)) (node (node (lf 8265006124671624773776) (lf 126450682888232) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457663250566) (lf 9150593983432754987092) (lf 126457663250566) (lf 126457663250566)) (node (lf 66527500738633) (lf 7969876227838769135638) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 981870489734168604) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 12214517814) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 1103489671851704356) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 202317723713640) (lf 972878685722574886) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1812111379) (lf 94562832187416) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 7969759128750899150860) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1941725) (lf 8191246189211708604484) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682651) (lf 128653330300956) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 8634112159970596012096) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339076) (lf 8560181044298291658772) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260711)) (node (node (lf 15235080355) (lf 1035953265466703912) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 1117015860944044118) (lf 14698504387) (lf 14698504387)) (node (lf 136355549880548) (lf 7969885237237047148570) (lf 136355549880548) (lf 136355549880548)) (lf 3359079))) (node (node (node (lf 1269899) (lf 12886007872) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 128655746220096) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1103489672657010736) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 891813892698193962) (lf 679987) (lf 679987))) (node (node (lf 10182728842672787832836) (lf 16643981336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1116992771199664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 8191327223218675843084) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148553160883421374) (lf 8560289158177139441734) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112411) (lf 8634085118581622439964) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 128649974693960) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 6125057705276382412822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277119)) (node (node (lf 1368103) (lf 11543314476) (lf 1368103) (lf 1368103)) (node (lf 1810573) (lf 9371981940512506298464) (lf 1810573) (lf 1810573)) (node (lf 1071986469458690250) (lf 972878685319921696) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 94563771940908) (lf 7046766629) (lf 7046766629)) (node (lf 16040714439) (lf 1103509461450686476) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 7305676355290286866468) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 16644137080) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 131955623329876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972287513) (lf 1103509465343000646) (lf 48933972287513) (lf 48933972287513)) (node (lf 8121147447) (lf 8560262124484747264048) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 123151745466392) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 9150666024534118629430) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 7010501419716539875348) (lf 123710025212121) (lf 123710025212121)) (lf 3260685)) (node (node (lf 87046200935750735069642768) (lf 1053942375476805672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276495052932) (lf 1144046255204073544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 7305703369191469744150) (lf 66527500755045) (lf 66527500755045)) (lf 3375445))) (node (node (node (lf 172037) (lf 9060401176) (lf 172037) (lf 172037)) (node (lf 3288703019) (lf 8634058105779951190060) (lf 3288703019) (lf 3288703019)) (node (lf 6107586579) (lf 134702523695130) (lf 6107586579) (lf 6107586579)) (node (lf 131407411994799) (lf 8781623046772594769956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 136354072559706) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232909840411) (lf 7231799293808627335180) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161176) (lf 999917876880851032) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698143899) (lf 1008892084880736284) (lf 14698143899) (lf 14698143899)) (node (lf 12819292319) (lf 981890277923536960) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 1044936278552674324) (lf 7181492323) (lf 7181492323)) (lf 3293463)) (node (node (lf 2617548835) (lf 981901273039798312) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 8855473099850629562452) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 7969885235038023893014) (lf 66528037642281) (lf 66528037642281)) (lf 3318163))) (node (node (node (lf 1630343) (lf 100064618266664) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 126456051843126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1103503965503078436) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194345) (lf 7305793449980110340134) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 1144008871808172056) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 7969786150348663422988) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884563640414) (lf 8560199085085080240196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506840682637) (lf 864776895194464284) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 8855491103254022799424) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474425541) (lf 8560262109091584475156) (lf 128108474425541) (lf 128108474425541)) (lf 3244331)) (node (node (lf 1351717) (lf 1144039658134208552) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1144050653250650198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 58830516477995) (lf 7969732118148251156512) (lf 58830516477995) (lf 58830516477995)) (lf 3359083))) (node (node (node (lf 80999653353768227677749252) (lf 14228217940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 14227767368) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 1103509463866605616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 7969876238833885413418) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 1116998268757737496) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 981884780365398070) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862863) (lf 828744804740546580) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 8781695132953935151192) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 12214255656) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1008926169741606984) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 7010501420816051503126) (lf 131407277777063) (lf 131407277777063)) (lf 3178821)) (node (node (lf 30239724199971) (lf 123156845821996) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062970471896088716) (lf 9150621013826612281444) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1071985919098699946) (lf 7305766425083811184672) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 9060401163) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 1080958476085690412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16175079631) (lf 1103486372243030036) (lf 16175079631) (lf 16175079631)) (node (lf 110621361578709332299202606) (lf 7231916400593078714404) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 15033172054) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1103503968992739416) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798679) (lf 891820490707484740) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 139646433148952) (lf 5972893719) (lf 5972893719)) (node (lf 11732696719620923899950) (lf 1026926274868215872) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 123710025179297) (lf 828753600833699860) (lf 123710025179297) (lf 123710025179297)) (lf 3211535)) (node (node (lf 123708011454623) (lf 1008911876090232872) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630151028807) (lf 1026937269984608340) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 891813891356016662) (lf 62129454243913) (lf 62129454243913)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 126452897726488) (lf 2483134469) (lf 2483134469)) (node (lf 3288703013) (lf 8634112148975479734316) (lf 3288703013) (lf 3288703013)) (node (lf 14698569923) (lf 134702523744288) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 828759099599880230) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 981870486713761816) (lf 3288604689) (lf 3288604689)) (node (lf 1378131176212152338) (lf 128657893703776) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1558295504352788506) (lf 7969687071156861091852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136904835801273) (lf 1071984267011932264) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 8634058116775067467840) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 7453367392674450538516) (lf 15369789603) (lf 15369789603)) (lf 3277083)) (node (node (lf 6644097059) (lf 126450683002920) (lf 6644097059) (lf 6644097059)) (node (lf 7047028805) (lf 9372026969911710318676) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 8560262110191096102934) (lf 136904835916005) (lf 136904835916005)) (lf 3473761))) (node (node (node (lf 1188989885655154692) (lf 11543830572) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1062946280693858444) (lf 139650191573046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 134702523793446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 8560181054193896308774) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 14227767320) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843421) (lf 1044936278015803404) (lf 1843421) (lf 1843421)) (node (lf 140204310388959) (lf 8560289157077627813956) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990878240020267148) (lf 1008892084880998428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115221553312) (lf 116554004594760) (lf 106115221553312) (lf 106115221553312)) (node (lf 9003056068993060733092) (lf 7305604289999667413014) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211569)) (node (node (lf 125905692565667) (lf 1144040757645852712) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663117) (lf 9150621008329054142554) (lf 1663117) (lf 1663117)) (node (lf 1630361895557480490) (lf 7231871362397781671968) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506539))) (node (node (node (lf 95118293082253) (lf 14630469643) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 15301640264) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 134704671424600) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 882806693846089776) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 125351037042712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259563) (lf 1080963973643943990) (lf 12819259563) (lf 12819259563)) (node (lf 1144037465621479630) (lf 8191029990041315360788) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3482023)) (node (node (lf 10671579287) (lf 704552) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 1117015860944044104) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 8191093041535610290198) (lf 131407143526567) (lf 131407143526567)) (lf 3162439)) (node (node (lf 100617059360931) (lf 131952938975276) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 9372063014101892137072) (lf 7449731147) (lf 7449731147)) (node (lf 15906726061) (lf 8560172043696106668064) (lf 15906726061) (lf 15906726061)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 8633895976193365557292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695943) (lf 134702523580428) (lf 1695943) (lf 1695943)) (node (lf 15906676909) (lf 8191327234213792120864) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988677) (lf 15301959780) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 17046683720) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 1103492972534120516) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040053) (lf 7305793455477668479024) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856673923090) (lf 116554004594712) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12752142490) (lf 8486511180285328752694) (lf 12752142490) (lf 12752142490)) (node (lf 1144036915530023070) (lf 828750302298767380) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227913)) (node (node (lf 14966841503) (lf 15704342568) (lf 14966841503) (lf 14966841503)) (node (lf 14295802051) (lf 1053968763756265544) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 7231871356900223533078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663))) (node (node (node (lf 1597579) (lf 1105944) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 8855392013067104190508) (lf 15772000427) (lf 15772000427)) (node (lf 131956429406352) (lf 1103512760522489876) (lf 131956429406352) (lf 131956429406352)) (node (lf 140203907735783) (lf 972878685588357156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695879) (lf 128651921014856) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 16643981398) (lf 132503030833297) (lf 132503030833297)) (node (lf 15034163412) (lf 7305577262904345001996) (lf 15034163412) (lf 15034163412)) (node (lf 16712130743) (lf 909835988728627270) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404098780955983101962) (lf 1053965465221333016) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114341567) (lf 954868679890862144) (lf 17114341567) (lf 17114341567)) (node (lf 15101272225) (lf 8781397857995132813332) (lf 15101272225) (lf 15101272225)) (lf 3195157)) (node (node (lf 864779649745649808) (lf 119852807815208) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263053914246) (lf 8855419056655101018196) (lf 113263053914246) (lf 113263053914246)) (node (lf 66528037642341) (lf 1071957876451164182) (lf 66528037642341) (lf 66528037642341)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 105565330604086) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522516036) (lf 1103478676735262756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372026984762097385646) (lf 882806693175001126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1319057) (lf 4832165912) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 128658162139236) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 8781388846397831544844) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121530463204868280) (lf 8560181067388035842110) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 8634103152771341254720) (lf 4362592289) (lf 4362592289)) (node (lf 15772442787) (lf 7453376399873705295892) (lf 15772442787) (lf 15772442787)) (lf 3277089)) (node (node (lf 15235063971) (lf 1026943867054456872) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 1117012562409111638) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033582820) (lf 828753601236353050) (lf 131957033582820) (lf 131957033582820)) (lf 3424613))) (node (node (node (lf 352267) (lf 981879282806915083) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1103512761730449446) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 7969786166841337839658) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 15435874328) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1035927976699035702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 7969885229540465754124) (lf 1826911) (lf 1826911)) (node (lf 140204243271870) (lf 8191327255104513048646) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 123151745466440) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 7969714098252183502870) (lf 61029942616103) (lf 61029942616103)) (lf 3424567)) (node (node (lf 125355399856260) (lf 1144046255204073512) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810629) (lf 9371972933313251541088) (lf 1810629) (lf 1810629)) (node (lf 131407411962059) (lf 7305703374689027883040) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)))) (node (node (node (node (lf 9518817198302440800260) (lf 3383707) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3288670247) (lf 8633941012189639344172) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 1103492968776024076) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574827) (lf 7305658340891777351716) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385041) (lf 16107266160) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 125358553464916) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 1103512763743715396) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 8191246178216592326704) (lf 8523817079) (lf 8523817079))) (node (node (lf 100065692762246) (lf 1080980466318344216) (lf 100065692762246) (lf 100065692762246)) (node (lf 532525) (lf 8855473083357955145782) (lf 532525) (lf 532525)) (node (lf 1585320401457315872) (lf 8191075026037589147668) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178765)) (node (node (lf 53330676293661) (lf 100060390408232) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295801989) (lf 1080992560946430024) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 828755799991205910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 9060286488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1053936877918928940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933395) (lf 1103500666028621846) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 7969885242734605287460) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574581133446) (lf 131950455947350) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026328720) (lf 126458467762266) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136354476007636) (lf 6272568601973985820684) (lf 136354476007636) (lf 136354476007636)) (node (lf 2039929) (lf 1071965575314260038) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 10469310492) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117039) (lf 8855392024062220468288) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 7305703368091958116372) (lf 7181475939) (lf 7181475939)) (lf 3211543)) (node (node (lf 1008911880453079184) (lf 131948912115752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 8634103163766457532500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738601) (lf 8191237156723686408214) (lf 66527500738601) (lf 66527500738601)) (lf 3440987))) (node (node (node (lf 13221798021) (lf 1026906486007955484) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 119858981978166) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 1103490771363348516) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662138928) (lf 999900283486847014) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3422724115) (lf 94563771711512) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 128658296356966) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 8560054939110678544396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16376496348) (lf 8560181070686570725444) (lf 16376496348) (lf 16376496348))) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 8855473088855513284672) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603338648727339044) (lf 8781541973183208931348) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309863)) (node (node (lf 12013887651) (lf 1053967664244621352) (lf 12013887651) (lf 12013887651)) (node (lf 15772246211) (lf 1144039658134208598) (lf 15772246211) (lf 15772246211)) (node (lf 1925227) (lf 828752502127362080) (lf 1925227) (lf 1925227)) (lf 3408231))) (node (node (node (lf 1400971) (lf 1105992) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 1103490772168654896) (lf 65426780905495) (lf 65426780905495)) (node (lf 1666396739890462770) (lf 972878685991010346) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980732527781374738436) (lf 17046683672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 1144014369366540342) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 8560262104693537964044) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 8781695123058330501190) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 131948912230472) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 6272631657866327261206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887)) (node (node (lf 30239321546787) (lf 116559775957036) (lf 30239321546787) (lf 30239321546787)) (node (lf 1941645) (lf 9372026976508780085344) (lf 1941645) (lf 1941645)) (node (lf 1071986469458690218) (lf 999900283084193824) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 981879282807144492) (lf 7046832169) (lf 7046832169)) (node (lf 16040845519) (lf 1103512759985618956) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 7969759141945038684196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 136353669906516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865689) (lf 1103512763877933126) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 972881985465417790) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 125351037157400) (lf 1677910037) (lf 1677910037)) (node (lf 69823350956087) (lf 954868679756546112) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 7969732111551181389844) (lf 15101321437) (lf 15101321437)) (lf 3293453)) (node (node (lf 87046201075363972919787536) (lf 105557948629032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 1144050653250650184) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 7969786155846221561878) (lf 57731273498697) (lf 57731273498697)) (lf 3391829))) (node (node (node (lf 303109) (lf 119855827861528) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 8855419034664868462636) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 1103489671180615706) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485263) (lf 8560289139485441769508) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 1117019160485757030) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 7305586270103599759372) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 206716307046488) (lf 1044953873154637912) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14698111123) (lf 1116978477548240924) (lf 14698111123) (lf 14698111123)) (node (lf 17114325175) (lf 1035933474257289280) (lf 17114325175) (lf 17114325175)) (node (lf 15504023779) (lf 7305766418486741418004) (lf 15504023779) (lf 15504023779)) (lf 3326231)) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 9371981933915436531796) (lf 5973286983) (lf 5973286983)) (node (lf 62129453998121) (lf 8191246163922941165590) (lf 62129453998121) (lf 62129453998121)) (lf 3375457))) (node (node (node (lf 4899282961) (lf 9060401192) (lf 4899282961) (lf 4899282961)) (node (lf 1062946280693907620) (lf 128655075131446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 1103509463061299236) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074417) (lf 7969876236634862157862) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 12214255640) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 131957099724906) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810651) (lf 8560081960708442816524) (lf 1810651) (lf 1810651)) (node (lf 1720444884563640382) (lf 8191327254005001420868) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 720662262378037388) (lf 8412580074508629049372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272048) (lf 9371999937318829768768) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474179749) (lf 8781623037976501747732) (lf 128108474179749) (lf 128108474179749)) (lf 3260715)) (node (node (lf 55528088969251) (lf 1053968763756265512) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663173) (lf 8412724223781565628506) (lf 1663173) (lf 1663173)) (node (lf 1630363545429098570) (lf 8560027928508030550048) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851))) (node (node (node (lf 9887580933094851559428) (lf 1106006) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702695) (lf 704584) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 134702926594110) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 8560172049193664806954) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 116553870278680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 1008906378532274230) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862815) (lf 7231799298206673846292) (lf 140202833862815) (lf 140202833862815)) (node (lf 3318163) (lf 8781695136252470034526) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 12885426216) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1026940568519524424) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7231862349700968775702) (lf 135805324288199) (lf 135805324288199)) (lf 3195205)) (node (node (lf 10846928735012546469922) (lf 125355869110316) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 7305793446681575456800) (lf 16175177963) (lf 16175177963)) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 123154362793995) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1144008871808401452) (lf 11745468587) (lf 11745468587)) (node (lf 1974497) (lf 1103489670777962516) (lf 1974497) (lf 1974497)) (node (lf 132507192090855) (lf 7305703376888051138596) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433739) (lf 954868683179196480) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 15301640278) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426767385) (lf 1103509466550960216) (lf 66526426767385) (lf 66526426767385)) (node (lf 7986798647) (lf 972885284000301124) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 1008926169741606936) (lf 2214797333) (lf 2214797333)) (node (lf 11732696719070564040734) (lf 1053947873035092032) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321377) (lf 7231871355800711905300) (lf 15101321377) (lf 15101321377)) (lf 3244303)) (node (node (lf 106113677893777) (lf 1026926274868150312) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 1035944469373567060) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 909828289865531414) (lf 62129454243881) (lf 62129454243881)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 131950455947288) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 8855473077860397006892) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1103490771094913056) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 7305703377987562766374) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715085) (lf 1053928081825431576) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 131956428636256) (lf 1499315) (lf 1499315)) (node (lf 122610379350171) (lf 7305631306099873546252) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933528) (lf 7305793463174249873470) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888236557) (lf 10469572636) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 8855419045659984740416) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772475619) (lf 7969876226739257507860) (lf 15772475619) (lf 15772475619)) (lf 3293467)) (node (node (lf 3422904355) (lf 136347495612456) (lf 3422904355) (lf 3422904355)) (node (lf 7047159881) (lf 9372062998708729348180) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 8560289131788860375062) (lf 136905372803303) (lf 136905372803303)) (lf 3490145))) (node (node (node (lf 1188989886728896516) (lf 11543085067) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1433647) (lf 12885491776) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1103490771497566246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177905) (lf 8191327237512327004198) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161207443) (lf 704536) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 139654083887216) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 7305793435686459179020) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 8781650085962545086532) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990879889489035404) (lf 1026906483658915868) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 1008922871206674504) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 6051252714582900473878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244337)) (node (node (lf 125905692565637) (lf 1080992560946429992) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906463941) (lf 9371999951612480929882) (lf 15906463941) (lf 15906463941)) (node (lf 13355938164155175485482) (lf 7305658338692754096160) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3162479))) (node (node (node (lf 10537279629) (lf 14630871130) (lf 10537279629) (lf 10537279629)) (node (lf 12819226795) (lf 15435874376) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 134705745166440) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859795) (lf 891813893100847152) (lf 1859795) (lf 1859795))) (node (node (lf 116558702747780) (lf 128649974579224) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819259547) (lf 1116992771199778870) (lf 12819259547) (lf 12819259547)) (node (lf 1008928926708908190) (lf 7231817312605183361044) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 12819095707) (lf 14630469672) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1144037459110920264) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 8560027923010472411158) (lf 135805726941383) (lf 135805726941383)) (lf 3211591)) (node (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1103466580496564236) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 7453376406470775062560) (lf 16175177957) (lf 16175177957)) (lf 3424633))))) (node (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 8855256905078282829868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1827023) (lf 1103486371706159116) (lf 1827023) (lf 1827023)) (node (lf 1941677) (lf 8560289137286418513952) (lf 1941677) (lf 1941677))) (node (node (lf 11611119757) (lf 15704580202) (lf 11611119757) (lf 11611119757)) (node (lf 1450033) (lf 14227783764) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 1103500669115629636) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007269) (lf 7969876242132420296752) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044749778962) (lf 1008922871206674456) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12752076954) (lf 8855446061760190873654) (lf 12752076954) (lf 12752076954)) (node (lf 1843297) (lf 7231844334202947633172) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 1318945) (lf 16107044904) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 1080990361923141704) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 7305658333195195957270) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457353))) (node (node (node (lf 1335443) (lf 1138712) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 9150539918246993887276) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 134702523662358) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 1044936279626416164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 1080980467862077524) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 17046683734) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354476007636) (lf 7969660049559096819724) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783975) (lf 972886383511928902) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 8043735284817523802176) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714764448) (lf 7231889370199221420052) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227925)) (node (node (lf 1008894837821505680) (lf 123151745351720) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177349128326) (lf 8486511196778003169364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 7305793441184017317910) (lf 62129454227529) (lf 62129454227529)) (lf 3277145))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 12214403126) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 134702523777060) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372022478413690945710) (lf 891813892429758502) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1450129) (lf 123151745089560) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 828753600296828940) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2007277) (lf 7453376426261984362564) (lf 2007277) (lf 2007277))) (node (node (lf 2214830101) (lf 125354795368476) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 8855464081656258527296) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 7969885233938512265236) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 11476983971) (lf 1035951066443415592) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 1026943867054456918) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093924) (lf 7305703371390492999706) (lf 136355080093924) (lf 136355080093924)) (lf 3457381))) (node (node (node (lf 614411) (lf 1026915282100977708) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1103489672254357546) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8560081977201117233194) (lf 811091) (lf 811091))) (node (node (lf 46731190509587) (lf 15704342552) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 1053942375476953142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 8191246158425383026700) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204243140798) (lf 8560262136579375169606) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375612447) (lf 981870486714236956) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 125351037157448) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 8191075027137100775446) (lf 57731273252903) (lf 57731273252903)) (lf 3473719)) (node (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1941701) (lf 8855473106447699329120) (lf 1941701) (lf 1941701)) (node (lf 131407411962027) (lf 882806692772347936) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 8855301941074556616748) (lf 7046766631) (lf 7046766631)) (node (lf 16040714443) (lf 1103500665357533196) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 7969741127546529169444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9961593105864873607178) (lf 16644104312) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 1103500669249847366) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 8560181059691454447664) (lf 8121147495) (lf 8121147495))) (node (node (lf 100066162565254) (lf 1117009263874179096) (lf 100066162565254) (lf 100066162565254)) (node (lf 532509) (lf 9371981917422762115126) (lf 532509) (lf 532509)) (node (lf 1585320401457315872) (lf 6493992585651732906004) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195149)) (node (node (lf 53330676293657) (lf 1008906378532012072) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543813) (lf 1117021358502264904) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 828759098526138390) (lf 1908841) (lf 1908841)) (lf 3293515))) (node (node (node (lf 1089541) (lf 4832034827) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1080958476085805100) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1103503964563554326) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485287) (lf 8560181053094384680996) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187857) (lf 131950724382806) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 128657491050586) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 6493929530858903093260) (lf 1794139) (lf 1794139)) (node (lf 1693419988264484952) (lf 972888582535184458) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14698127515) (lf 864776894657396764) (lf 14698127515) (lf 14698127515)) (node (lf 140200686117023) (lf 9150539929242110165056) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 972878684514615316) (lf 6778806339) (lf 6778806339)) (lf 3227927)) (node (node (lf 1008911880453062800) (lf 136347495497768) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 8855464092651374805076) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 8560172038198548529174) (lf 57731139051561) (lf 57731139051561)) (lf 3473755))) (node (node (node (lf 1237127) (lf 94567328481320) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 1103492970386636836) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317723664432) (lf 1044936279760633894) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1812127763) (lf 981879282806915096) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 131956831289446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 7231916387398939181068) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2089087) (lf 8781541999571487998020) (lf 2089087) (lf 2089087))) (node (node (lf 88521223348365) (lf 136349911810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 9150620994035402981440) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 8191264177221939052564) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424553)) (node (node (lf 15235113123) (lf 1080989262411497512) (lf 15235113123) (lf 15235113123)) (node (lf 15772377291) (lf 1080990361923141718) (lf 15772377291) (lf 15772377291)) (node (lf 61030076801099) (lf 7010501426313609642016) (lf 61030076801099) (lf 61030076801099)) (lf 3424615))) (node (node (node (lf 1663115) (lf 1138760) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1103500667773452336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1044936280029069354) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 1053942375476805656) (lf 117108525670547) (lf 117108525670547)) (node (lf 12886417590) (lf 8634031089679745056822) (lf 12886417590) (lf 12886417590)) (node (lf 123710025195727) (lf 5903633724897170210836) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195139) (lf 8560262138778398425162) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 11543085096) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 136347495612488) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 6493992586751244533782) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326271)) (node (node (lf 30239724216359) (lf 11543429164) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832672909) (lf 9372063005305799114848) (lf 14832672909) (lf 14832672909)) (node (lf 1071986469458493610) (lf 1044936279357980704) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 9059893259) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929636) (lf 1026915279751938092) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1843407) (lf 1103472078591655956) (lf 1843407) (lf 1843407)) (node (lf 110620845065368920025317422) (lf 8560054952304818077732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 17046790270) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 139652204838996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769417) (lf 1103500669518282826) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 999903583229689918) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 128649974693912) (lf 2214797335) (lf 2214797335)) (node (lf 69823350956079) (lf 105558888218688) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025212065) (lf 8191093040436098662420) (lf 123710025212065) (lf 123710025212065)) (lf 3326221)) (node (node (lf 106113677910173) (lf 954868679756480552) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 981901273039814740) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498665) (lf 8191147084731138834454) (lf 57731273498665) (lf 57731273498665)) (lf 3424597))) (node (node (node (lf 565253) (lf 123154362794008) (lf 565253) (lf 565253)) (node (lf 3020251173) (lf 9371927868729675431980) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 1103490770692259866) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 8781650068370359042084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 270353) (lf 85764591550488) (lf 270353) (lf 270353)) (node (lf 3691405347) (lf 125359358771296) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 7969669056758351577100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136905775456473) (lf 1071975470918910040) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 1053947873035206720) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 7969849205141493235732) (lf 15772459235) (lf 15772459235)) (lf 3162395)) (node (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 8855491114249139077204) (lf 7047028807) (lf 7047028807)) (node (lf 66527500509225) (lf 8560181045397803286550) (lf 66527500509225) (lf 66527500509225)) (lf 3408225))) (node (node (node (lf 4899282969) (lf 123154362794024) (lf 4899282969) (lf 4899282969)) (node (lf 1062946280693907596) (lf 131953610063926) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 1103512761596231716) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 8191237165519779430438) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013707411) (lf 12885426200) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 136355146301546) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853149) (lf 891813890684928012) (lf 14832853149) (lf 14832853149)) (node (lf 1720444884563509310) (lf 8560262135479863541828) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990879889489084564) (lf 8633941003393546321948) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272032) (lf 9372026958916594040896) (lf 106115624272032) (lf 106115624272032)) (node (lf 9003074085041039229124) (lf 8560289130689348747284) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309867)) (node (node (lf 55528357437477) (lf 1080990361923141672) (lf 55528357437477) (lf 55528357437477)) (node (lf 1810635) (lf 9150593986731289870426) (lf 1810635) (lf 1810635)) (node (lf 1630363545429098538) (lf 8781388857392947822624) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003))) (node (node (node (lf 9887652990688889487364) (lf 704523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 14630469704) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 134703329247300) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 7969885246033140170794) (lf 2023651) (lf 2023651))) (node (node (lf 116558702747794) (lf 5771952152) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 1026920777310191670) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202699612367) (lf 7305586274501646270484) (lf 140202699612367) (lf 140202699612367)) (lf 3326211)) (node (node (lf 12819112095) (lf 589864) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1144034160575987784) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7305649325995941199894) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 10847144907794660253730) (lf 126455380754476) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 7969876233336327274528) (lf 15906726117) (lf 15906726117)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 85770966892568) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 954857684774584364) (lf 129204361732267) (lf 129204361732267)) (node (lf 1843345) (lf 1103490770289606676) (lf 1843345) (lf 1843345)) (node (lf 140203907735787) (lf 7969786163542802956324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695883) (lf 105562176667712) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 15435874390) (lf 132504104607919) (lf 132504104607919)) (node (lf 103971162662587912732344344) (lf 1103512765085892696) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 999906881764573252) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 1144034160575987736) (lf 5972893717) (lf 5972893717)) (node (lf 12953575607) (lf 1080969471201968192) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 7305658332095684329492) (lf 15101305049) (lf 15101305049)) (lf 3260687)) (node (node (lf 123705863938193) (lf 1080969471201902632) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027664488512367419458) (lf 1053958868151484500) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66527500755017) (lf 972878684648833046) (lf 66527500755017) (lf 66527500755017)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 136348502523928) (lf 4630683653) (lf 4630683653)) (node (lf 3288702989) (lf 8855491092258906521644) (lf 3288702989) (lf 3288702989)) (node (lf 981901281160872082) (lf 1103509462792863776) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9372026984762366017710) (lf 7969786164642314584102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456909) (lf 1116978477548142616) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 7969714092754625363980) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 7969876249829001691198) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214830107) (lf 116558702215196) (lf 2214830107) (lf 2214830107)) (node (lf 9371810785588483047582) (lf 9371927879724791709760) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007363) (lf 8191237155624174780436) (lf 15504007363) (lf 15504007363)) (lf 3178785)) (node (node (lf 11208532131) (lf 1080983764853276712) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098123534404) (lf 1026940568519524438) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905372803301) (lf 7305631313796454940698) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 1188989886728962052) (lf 11543863340) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1103500667102363686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 8560262118987189125158) (lf 16175145137) (lf 16175145137))) (node (node (lf 12013756563) (lf 14630469656) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 139654620758136) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810645) (lf 7969876222341210996748) (lf 1810645) (lf 1810645)) (node (lf 140204310257855) (lf 8781695121958818873412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302559) (lf 1116978477548503068) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1026937269984591944) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041038983332) (lf 828750302432985110) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309873)) (node (node (lf 94569074278532) (lf 1117021358502264872) (lf 94569074278532) (lf 94569074278532)) (node (lf 13624713357) (lf 9372063002007264231514) (lf 13624713357) (lf 13624713357)) (node (lf 131407546245323) (lf 8191102054232423186464) (lf 131407546245323) (lf 131407546245323)) (lf 3285391))) (node (node (node (lf 11611021453) (lf 15033491552) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 15704342600) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 1103489673596534846) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 972878686393663536) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 131948912115736) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 8412697182392592056374) (lf 12819194011) (lf 12819194011)) (node (lf 1144037465621479582) (lf 7305604288900155785236) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3383707)) (node (node (lf 14966579355) (lf 15033172008) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 1035953265466703944) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 8781388851895389683734) (lf 135805726941351) (lf 135805726941351)) (lf 3227975)) (node (node (lf 819750800901554310) (lf 139649520484396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 1103469879031496716) (lf 7449731143) (lf 7449731143)) (node (lf 1974509) (lf 7969885240535582031904) (lf 1974509) (lf 1974509)) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 864785691287486508) (lf 26940786663461) (lf 26940786663461)) (node (lf 1958095) (lf 1103489670241091596) (lf 1958095) (lf 1958095)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 15704342539) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365801) (lf 119860995244116) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882073) (lf 1103503967650562116) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007253) (lf 8191237171017337569328) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 1035944469373550616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11946770586) (lf 9150593966940080570422) (lf 11946770586) (lf 11946770586)) (node (lf 53332690018337) (lf 7305631310497920057364) (lf 53332690018337) (lf 53332690018337)) (lf 3293449)) (node (node (lf 35736342732825) (lf 16643981352) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 1117019159478976584) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 8191102048734865047574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162443))) (node (node (node (lf 1597587) (lf 100064618266648) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 9371900847131911159852) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 1103489670912180246) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 7305766427282834440228) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 123154362794070) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 123159932829786) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644776148) (lf 8191020978444014092300) (lf 16644776148) (lf 16644776148)) (node (lf 17114783927) (lf 999907981276201030) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671595675) (lf 1144037459110920216) (lf 10671595675) (lf 10671595675)) (node (lf 106115691372703) (lf 8265096213702441074752) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 828759098391920660) (lf 1859683) (lf 1859683)) (lf 3277077)) (node (node (lf 1008911880453079196) (lf 125351037042728) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457193447558) (lf 8855446078252865290324) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129454227497) (lf 7453367393773962166294) (lf 62129454227497) (lf 62129454227497)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 116560447045686) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 1103486373316771876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1974385) (lf 909828290939273254) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 11543085080) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 136354743648356) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867162) (lf 7305658327697637818380) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2007261) (lf 7969885260326791331908) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397525) (lf 126454307012636) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362477601) (lf 9371972915721065496640) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 8191246162823429537812) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 12013854883) (lf 1117015860944044072) (lf 12013854883) (lf 12013854883)) (node (lf 15772278987) (lf 1080987063388209238) (lf 15772278987) (lf 15772278987)) (node (lf 136355549880550) (lf 7305793443383040573466) (lf 136355549880550) (lf 136355549880550)) (lf 3506533))) (node (node (node (lf 1155211) (lf 1053936880133685292) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 1103509463463952426) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 882806693443436586) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 16107044888) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1080963973643829302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 8560181039900245147660) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203706269886) (lf 8781623065464292442182) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2080595991) (lf 1116978477548617756) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 126450683002952) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 8560009908611962896406) (lf 61029808136231) (lf 61029808136231)) (lf 3244351)) (node (node (lf 125355869642884) (lf 105564659515436) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613965) (lf 9150621011627589025888) (lf 1613965) (lf 1613965)) (node (lf 131407411765419) (lf 891813892027105312) (lf 131407411765419) (lf 131407411765419)) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 954857684640268332) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 1103503963892465676) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 8560036937906308562980) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 16643981323) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 128657088397396) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 1103503967784779846) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 8191327243009885143088) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 119852807929880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 368669) (lf 9371999931821271629878) (lf 368669) (lf 368669)) (node (lf 193520556769312) (lf 828752501322055700) (lf 193520556769312) (lf 193520556769312)) (lf 3244301)) (node (node (lf 87045020344130017658339344) (lf 1035927976698888232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182341) (lf 1144042956669141064) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 7231916392896497319958) (lf 62129454243941) (lf 62129454243941)) (lf 3342667))) (node (node (node (lf 106501) (lf 116557292929048) (lf 106501) (lf 106501)) (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 1103509462121775126) (lf 6107586627) (lf 6107586627)) (node (lf 131407411994831) (lf 8191327236412815376420) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139277) (lf 1035951068658057312) (lf 139277) (lf 139277)) (node (lf 1080969475564880016) (lf 131956025983066) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232909905995) (lf 828744804203675660) (lf 52232909905995) (lf 52232909905995)) (node (lf 206716307161192) (lf 1044946176573243466) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10671579283) (lf 85766739132444) (lf 10671579283) (lf 10671579283)) (node (lf 12819292335) (lf 9371900858127027437632) (lf 12819292335) (lf 12819292335)) (node (lf 6778806307) (lf 999900282278887444) (lf 6778806307) (lf 6778806307)) (lf 3277079)) (node (node (lf 1335331) (lf 139646433034280) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 8634112170965712289876) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 7453376400973216923670) (lf 66528037642313) (lf 66528037642313)) (lf 3490139))) (node (node (node (lf 1368199) (lf 1138728) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 125356540198966) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 1103500666968145956) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 1071957877524906022) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422773267) (lf 1116987273641295896) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 136354877866086) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 7305703363693911605260) (lf 15101305051) (lf 15101305051)) (node (lf 69826438225983) (lf 7969903274725300846660) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682645) (lf 139648446742556) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288670369) (lf 9371981922920320254016) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727093284) (lf 8191327227616722354196) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162411)) (node (node (lf 8338730055520019054755) (lf 1117018059967332392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 1080992560946430038) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7305649331493499338784) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1103503966308384816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 7305793452179133595690) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 1053947873035026456) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 8855392018564662329398) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862875) (lf 6124994653782087483412) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227907) (lf 8560289168072744091736) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 94562832187432) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 139646433149000) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 828752501456273430) (lf 131407277777095) (lf 131407277777095)) (lf 3350935)) (node (node (lf 56628540153895) (lf 119858310889516) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906414733) (lf 8855473108646722584676) (lf 15906414733) (lf 15906414733)) (node (lf 1062978719843958954) (lf 1071957877122252832) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 85770966892555) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1053936877918814252) (lf 1400875) (lf 1400875)) (node (lf 1974479) (lf 134702523645972) (lf 1974479) (lf 1974479)) (node (lf 110621361578709332567638062) (lf 828759099465662500) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695889) (lf 100064618528822) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491159056) (lf 14630469718) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287234073) (lf 1103509465611436106) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523800631) (lf 1044939579503476798) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 136347495612440) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732417495893667069982) (lf 1008911876090298432) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321433) (lf 8781388850795878055956) (lf 15101321433) (lf 15101321433)) (lf 3162383)) (node (node (lf 123705863954589) (lf 981890277923356712) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 1008922871206690900) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 882806692101259286) (lf 66528037642343) (lf 66528037642343)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 125353386082328) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1103472079396962336) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452495) (lf 828755801064947750) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 401425) (lf 10469212184) (lf 401425) (lf 401425)) (node (lf 3691405331) (lf 126458870415456) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224209946) (lf 7305604284502109274124) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905775325369) (lf 1071978769453793374) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1116998268757917760) (lf 17114325151) (lf 17114325151)) (node (lf 15369789635) (lf 7305793440084505690132) (lf 15369789635) (lf 15369789635)) (lf 3195163)) (node (node (lf 3422871587) (lf 1144030862041055272) (lf 3422871587) (lf 3422871587)) (node (lf 5973286981) (lf 9371999948313946046548) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 8191327228716233981974) (lf 132506789404901) (lf 132506789404901)) (lf 3440993))) (node (node (node (lf 1188972293469110276) (lf 136348502523944) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1062944631225090188) (lf 136351656640566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 1103478676869480486) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 7969885243834116915238) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161191059) (lf 589848) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 139653681234026) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 972878683977744396) (lf 15101305045) (lf 15101305045)) (node (lf 1720444884026638398) (lf 8781623064364780814404) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990879889489084556) (lf 9150449837458353291292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 9372062987713613070400) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003074085041039229092) (lf 7231817313704694988822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178801)) (node (node (lf 55528357404677) (lf 1117019159478976552) (lf 55528357404677) (lf 55528357404677)) (node (lf 1941707) (lf 9371972930014716657754) (lf 1941707) (lf 1941707)) (node (lf 1630363545428901930) (lf 828753601639006240) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457387))) (node (node (node (lf 95117487743109) (lf 1138774) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 15033172040) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 134703463465030) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023635) (lf 8560181056392919564330) (lf 2023635) (lf 2023635))) (node (node (lf 116558232961156) (lf 123151745351704) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644571321) (lf 1035927976699150390) (lf 16644571321) (lf 16644571321)) (node (lf 140202699612319) (lf 7969669061156398088212) (lf 140202699612319) (lf 140202699612319)) (lf 3449251)) (node (node (lf 14966595743) (lf 14227767336) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692867) (lf 1026943867054456904) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526599) (lf 7969732112650693017622) (lf 131407143526599) (lf 131407143526599)) (lf 3342661)) (node (node (lf 10847144912193109418018) (lf 128654404042796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6375989323) (lf 9372026982006338224234) (lf 6375989323) (lf 6375989323)) (node (lf 1941739) (lf 8191237162221244547104) (lf 1941739) (lf 1941739)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 9060024344) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 8043735273822407524396) (lf 11611234467) (lf 11611234467)) (node (lf 1974417) (lf 1103503964429336596) (lf 1974417) (lf 1974417)) (node (lf 132507192090831) (lf 8560081973902582349860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302663) (lf 9060401224) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 15704342614) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1103509466953613406) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114800375) (lf 1044942878038360132) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959257) (lf 1026943867054456856) (lf 5972959257) (lf 5972959257)) (node (lf 12953575599) (lf 1116998268757803072) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961569) (lf 7969741118750436147220) (lf 123709890961569) (lf 123709890961569)) (lf 3293455)) (node (node (lf 123708011454621) (lf 116553870278696) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106405347394) (lf 1080980466318360660) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500754985) (lf 999900282413105174) (lf 66527500754985) (lf 66527500754985)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 139647037456408) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 9371999926323713490988) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1103473179177041956) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 8560081975002093977638) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 327704) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 7969732107153134878732) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521802424) (lf 8191237178713918963774) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 10469687324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8634085138372831739968) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 8560172037099036901396) (lf 15504007331) (lf 15504007331)) (lf 3211553)) (node (node (lf 11476967587) (lf 1117012562409111592) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1053962166686400598) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 7969714100451206758426) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375461))) (node (node (node (lf 106507) (lf 954857688062918700) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 12885606464) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 1103503965637296166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587504) (lf 8781695105466144456742) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161240211) (lf 15033171992) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 864791188845625398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 8560172032700990390284) (lf 14832803997) (lf 14832803997)) (node (lf 140203773386943) (lf 7969903275824812474438) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846491) (lf 954848888681562140) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1117009263874179144) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 125355869642914) (lf 1144042956669141032) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832722061) (lf 8634103170363527299168) (lf 14832722061) (lf 14832722061)) (node (lf 131407546245291) (lf 7305676353091263610912) (lf 131407546245291) (lf 131407546245291)) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 15033524320) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 16107044936) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1103509464806129726) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 1044936280431722544) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 136347495497752) (lf 47832447000599) (lf 47832447000599)) (node (lf 12013887643) (lf 8634058111277509328950) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161129118) (lf 7969687075554907602964) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178761)) (node (node (lf 12819095703) (lf 15301640232) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 1117018059967332424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 6494001593950499291158) (lf 131407143297191) (lf 131407143297191)) (lf 3260743)) (node (node (lf 1035923583015338118) (lf 819749695013699628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1103472078054785036) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 8191246169420499304480) (lf 16175177901) (lf 16175177901)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd400546f18de2002a377c6ef00151bb6376800a8dd71bac0054f9d819a3e72804c40320113d460358f508ee301ac3b84f1380a23c4a78dc0c31e35155e342855683fb013c0fe4201809e08020ffc04f03fd080e0278202845701ac11546bb8d061aea22dc68708b50436026810c821f0134087408780ce021a085c04d0215042602681088aab1a142aa455d8d0a15722acc6850ab1156e342855a88bf1a1c22f44598d0e116222ec68708b91af634186bc8d831a0c36046bf8d061afa5e3c069178d04d60348134874f01441d343a980a20ea237bc6a10ded3c9e1b58f26840b013c102502d85063ef2815c11f0321041e0b9804d020d40a62a0802a9f6b02dc7da502787d63c5a812c6010d95408e30282529fb705a41648fda9e43146c79050218a46108a1d5c0510755407e2fc8254a03b1874373476b8f621daa80dc4e914511e3e3b7878e8e6b200c39a501980be02cc11d803900e1405e063811102054056034817d201d404e13e86448e3b16647a3408d8e3a0232808c0c5080602aa807c0c5201b10140554fa99f5201d2393c7dd0e4d402e3bc86fea013013c2ba83a88e3302343c487189f1f09947c7477b8ef61e264028788a00f01ac13880aaa00b015448e5003854602aa3aec08d0eba04121e8c06d07a1276e4ea89db0c22278a800c04f04e602aa003c2c9000d3ffe04b82ae9ffb00bc03a4ffb883e02aa390c72101190c6e367831a9ff311542554807822a041238bc71701191fbe40387ef0cd53fde32e82ae9f4b082401980569f33045405a820b04be001a3a5c03507720162003cfa50f621d2c0f9800700063e627d2c7070e623e923b4c7dd0ed13fd632e82aa9fe708b415347558f621d527f8c04d030204227f5c16900c23faa3bac7f50ee93fbe0df825483cf03440f34fed86ae0bda3c1c76f0f053cc60a68f309fd70c5c091876b0f621cea7d4cfa901193fa602182451fcf06fc0ee4fe58e3202327cbc1bd1f2d3f8e35582f29fbf02bc7ef4fe18d560bda7efc07100b23f76381870e9fb703340814fd9885a139425a4fd789ca2f8a7eac4290885086603182189fa71cb43a04fd1817a09241534faf80ce02f41248fae9f9f239454780e712913dee21484931ef51bee37d87989f9b3d042854fcb8d161aba7e4c80d0f53201c3d44fc78a163d0435847fb8ffa1fea38fc71f01193f163d087bd10251e4e40387929f87067c1ab4fc18d2a13a436a4fbf8b223c2a7c4c0bb1f11202640588091ee93ef620380aa83cf01340bf81e68e9f200c3a74fbb836a159c0fb47478fea1d1a7dcc7410e071fd43814fb584163ed27dbc0c30a4606aa7dac03100ad1c36402870c9f1b3e341494fb39df61efa7d8c54b1f2b19ac7ca87be9f5f010c0434fad833e0d627d5c15f027602340398fa98e2e200c3854a3b8c1628ea38dc71b01191df63fa877c8f031d2c3d887809f4f06d40fa4fa580ae00040814fa3880202aa396c7f50e591d7639687f50e351bce379875c9f4318444fa4f8980ce05347c4472990061ca27cfc0571f1702347c586fe9f2f09fc02782d103f91ce63ee87388e8b3e5c3a24f9d82ce040a7cdc8030e891cde40287368ef3200c3bc47498e7a0642083c0d1020d1cbe39787dd0e913e6608180570e523e5e40186fe8e4720143914f9590161fb27c9c6f30e953e4640687d3900e1f4a0f3c2d3020d077e0ef801303cd3e3e0da81f29f1b02343ab8f8b90061c5a7c4c041010d3e1e22a80f68fd3204432586f98df21fa27c2c68b0da63e0e77e86ac9f03005401481dc9eff126c4684f018d163c027bec6230dc53d1624a85af1e8907260e381c90d013d3e2708f4e9ef711143cc86b10df71bec40046fd8dfa20227bcc1890a153dde346859d0d593dd634586d48dfb1bf43fb86b09ee71a641cd846c9ee31a8c34182eb0d7d1bde34186f69edf1a2c3584f6d8a16109c3db879508893dae34b86d49ed310b425a4f67885211127b2c4d30d951fc63f8866a8f2b1ff43ca4f638d3e1b8a7b0c7910f4f202c3d34f5f8f4e202c3fb46f78b761aea166c6f70ec60b327aec46d1eb71e443cdc80b0f353d661818305058208aa7abc3571eab0a9414e80aa9ea7138403d819d02ad3d460e6827d04553d3e0cd807b02ad3d3634e84811e9703fc2374f498cde3c323b8c279045510c6214843106fe002c3b888030dd53d1e36886491012202c3f14f458d5a3d0e2848f418ff61ff43db4f3f8d2e0c4c1654f3d88ee3cee21384429e730c0c183806b037e09ec1154f3786460c0a79ac4d9034e06940ba83529e6701b4204836b07a13cc606880f09e5f025c05381a4874701441d14f2d8efe3cae3ee872e9e5307040e186809e4f014420483a29e4b1ae42554f23882602aa790c405035b05dc27d41a7835a024c0d34f1f8c0a1b2a361c6830d853c76341869f0d7d3c6e28d840508453c6613b86429e2f14843654f158a261b2a28ac177034a145436544fd88060e960288363074913e627e80a709f13c4e20183a29e231a4424c86b09e1f19c4786c4e10d953c2e357854b1e131fe43e0c8070f813c1e3388f058c0a3c0e26c86ca9e031abc77fc6d31dfb1fdc77dc80b10112f1e06f8134974f3bec5d38479178d3bee23f848b173d2cae34886b094472cac1858a229df310d421b802a840b071413c82049def139477ac42d0965) (ReplayFast.packedGroup 6 0x462601780591fba1f72083c06700d21b240ab810702b1461e37d84449d6f182c75b51858136023c1554cbd827e32f28c1c279038a07fa8c0c3b90422151c4d3517984e645e28bfc6610cca11b20e5c1cb039a1a028bec681039a0c1a8bdcef708fe13943d487b50a1545e60de81fe8dd706c4375517780ca0fdc38b5175842639328b9c5cb045545c634986d2a2df03048b6c175015545ae060916982ee02aa8b3c4110751202640487f6a2cb10a425a51639e121aba2a6c52b0a9945868a680ab00d20c1a8afd0b90ba94576325915b8df21ffa7e4cfc909694566089811d1b25455e3c7800aa2ab0bb435f515389620f028a8c04701ed453e0b380cd0245418e057802f20c604dc039514d80d609ec055514b84fe07f28a4c233036a08628a3c04b0055451629e91438d521a028a0c29f0c0a01f412a510b87fa15841cf410f82f2036408744098812442a89fc5d5227b0c4489dc217060144e63d788130f5a1f4430585d30563198436842a9856202541545137863a44d615d8300a2671384042815aa26344c489989870b4e2b1a899c5b10b4625fa898cad9130a16ac562512fa0ae0d62896d12909d21e4477d86d09edb11d47b6512b8a52152a894c42708ea1112893c7b10f7d4476213911c9f6314a47d8512588ea448e2748fc12243142c88fc7bb1025447623a8fc1088a1e54407511b8b561ab288cc4d708b103ee3458f7a81eb03ec00880f4a22f182c36951158cf61552889c27b067944462198458a21f127c87f510d8be61b2a885c36b0755442630186caa20f1a0c78f51058f861f52881c5f90d954406273850aa1ff1344219845aa1fb1e4c3e085490cca110a87dc43308b943e634286caa1ef1f442ec50f58712156a879c223060d43c630585d6a1df14d42f450ed8ce61b2a875c19f06a943a61888302a1cf134c1e684c4a1cb1e4c27490e38f6a1422870c539005512de27384b6a1bf1fe435850dd89a6436e3429024a1b3135409684c6a1af03bc22e50d58a7214dc01550d389161114071815b030a143a868c4330989400e14d9002a19f1b84866c66d0d9542c631586292161432e31580aa833b06740cb80aaa19317d436545dd8c7e177436550c785420d5a862c2230bd5430e1118300a18306fc11550bf80ca018c85750bd86461b94371830104fa104c31f50bb8bb21ab485cc7fb0fa942de36e8302a16b3f643d587fb0d6142ce20290b1884202aa857c52b0bb142b621484b8800b1c6c00281f4a15701941fc8716a153019c05d80aaa14f00440ee50a589a6132a851c3630745428602381e2a0c7030c831500d82ee030c806509f8fda1ca4385509d828601c284dc68503c5426629d85e8a10f02cc8435097816600ec3fa509589b6056a849c03507620e7c80580589d073a1474483b71d053a161d883b31d09424613a83491fed423e03484f109de02ac00c8134a11b18141f8508b897e2f1a844c16b0592040a820c3632081421e01d8074a08b17d482250858c0a420e28e86caa053150c8144577804e035406b83ab0aee15ec34050819f120534020824d01f641fe26e907d8d0e1b2a7edc4df0d950dbe1b7836d0d011cbe1648fdb0e5e07ca7c7c2c9018e3e3c3978102a0f718a4370474583623e943a281f29fef03147fb50798276063a83bc3631e2541d6026817f015541ce28d81aaa0e33f74039506f8bee17ba836c5350aa941ae2f990698c3a17b2833c2770ca60aaa832c65b0d95418e28d81a8a0c317f4365505f8a463c9282ec33d20b70aec1835059864202aa82bc2750306403a82ac5fd1e193c8e0c18f22a0a7190c32090518a7617ba827c35d0739413630f80aaa05b05fc026902ca097042401383a2a093064481fc0730e1a1cfa16ec413207d0b6616e82d90d013c8e1418f22a08f103c1d450458a6a17ba392c7250e1d410e2f985ee9f733ee40c85041881e0e8a81fc6df2065202e38187250e5a202c02c503d89ba116a81dc1051e561bc2173d03901760b9a81cc6570d9540de1f786caa06b1a0c3654fd38a0e118c0c88fd302091d2638b8748a0670a0c3215031826e03c2817c7270de1409e12786caa02f137436550118a523c2a7fec5f70d953f7e36f828306793eae2a983909f530fa43654f99819a057c385873502453cd61b18390901703ac23b8104900f030c0d2480582a21b2a401c4d903510da61b483670d011ff63dd85088f0303dc26f815685cf409c21142df85be19e417347698f020e7a3a9c7530ed20c5a3fac05f1f5110c60588faa885f10bc21847f380be3f7a3f8c4e11e691fb60b090168fd7014480847e182c2201a3efc1611f311f7602f8ffc8fb7011c0ee412380c2048a03ac05f00e90496030812480e3017c03843c380ca0f0a1e0c065078101ce02f80728faf1ff43f847cd8ffa1f323cfc7fd0f3d1d8e3fe87628e9b1ff43a647c38ffa1f0a377c7f50ddd1c963fa87248e2f200c38b46eb90061baa3dec8030fb51e1e40187868f771ef43dd47af8f7a1eba3d0c7bd0f411e663de87988fa31fac3eb47cf8fd61f3a3c2c7eb0f091f163f587c48ebf202c3af47c990161f423d8c80b0f911dbe3b787e08eef1dbc3bb46f58f621bd23d2c7b10fbd0ae63ee82b88ee71f743d247438fba1d0a376c8050dd91d8640287728cd71fcc335475f8fda19aa15cc75f05711bd63b082b88017)) (q (ReplayFast.packedGroup 6 0x4282931d1c11dad4986027801b0b6e428442bc8572487490c104820f0cba38f2921ce0d0416197470e523587660ec4027856718ba496c7294d25904e490c69c882701460244028804f1cae108c32e8d251d113fe6051809107663bbc93084229a7316240288d3924c60eec1dc8ff9191a496c7634ff9904e01447fc8c81246a12aa931c827248601449178c91104e3b9491984aa9a73209c1d883b5076634e476a8c89245e405c2554d398766209c2c48ff9076a0f8c9178c9b0d95162669c858907620ed460d925b1a7d4986051809f1a8348a428045899a72014460e8d49245e0ee49118d368b0b162433a85849a73209c05180911a72108c9218d409f1b0f646514d41809e014468e865d1a563496105858d1a4934e61d88d29983633ea692c8571a373d0c3594c1b803a003434386850722306a67dc0a30122108c32e91c1009e497468d8d411a5202dc1058cfb24be34e267dc04f1a36159c13683fd009a33cc05180910846191c91780a1013e006400d806506c247d42e585cf1a4a08ac1168f8d0d9648e40b384e1026a33ea92fc3d5207149761f19038a4b748bc9115259a4b20eec1d98ea8a4b33a941da8eb2a4af04546f252559b3a04546f45253a072108a927d24f077249461d88ea8a49f3a641da8e9ea49b0144027804d076200d47228d991bce39ec13680b502c2015c37f87010e0e42ac38686f31d460a5c1ec818b00e633527d5c01d001a3eaa907c051009e391410692110cba3aa26dec553241d07b602f802f00e61c3c38587030e5a1c5c02b81ed02051c960a18724996f32dc6de813f197532de0a18139196d1bee35986fb1e79492e028804d1ac2044c683524989a648f2923c68b0da149161e685e8a487125424b883ca483209c25452298d4a48a291fc361078148f604f80191e1a04d2918c4d10d9548964008185242f1eec285472580e61c9407550938d3e1af2701c5fb0aa936ee29485489b3f0a841ac4d878d460bac35e4d699a3e08246894d0d88ca35a2450c35d2125227e028804f1133382c1078e3a912f082c08e8d0c90a3214444b88a7092e227a44bc481090a2282428c835105611f44184827904e1a0c051809f247213ea413c8972462013c02688271b6e396c44c82eb10a208341058eef1d1e197490b4899a462209c0268db7013e02440d58e03022a013c72d80a1103e08341058eef1fee3a3a413d23d104e22626b2c76106fd2266026804f1b0e028404f80910356359408f881f041a082c6dd8ff71b29209e027804d247a361c9188d9f112e0bac41386f7242d209e4138481113222bc0f78854904f207c9128826a47b367c08c883508fa20aa6cfc83110a6015444f48a9823220c244bd231247a0134028804f1d623a9c6cf8e4b08ca1afc35086a31152225c0f78852a47b028c04f86bf0d3e1402678d23d022a046c678523d9a06044c6ae523b8032003407b5239a45e3d9291bd22f0d9548d6917923388a61b2a918c4a30d06405c917c0a3012217f421147f18122028c211865d0fe240e2916c113022a342a697cd9f022634ba915c00d0036180430281e4a40f481c7a6522980a2013c3118588a42b48541c8522789c20692912c1ef1071488e1f186ca9c0b485441b4ddd9bba083470251ed86460d5a411d1ed1045488626a86caa43f013c026833305760ba290ec2c9104d486e028804d1b3204546f35219907220ac1cd8830a42f028c048842290a3207c42980ff10a1385e10582091c2d4856028804f242714cc2c3521180a2082c73d520f801a483600d81e2a41747748714f73884e3dcc904c509240f1e6c3d951c1814602448e0520585760c0a901c179021148061ae83ad073947fe07b80f109be11628fec411075547ee35386e2a3f3098c059871aa3ef07240fe51f5878618543d2878ca3e73c34043431b82de09bc18d48ad8d1e1a4457c83330d1e1a243468bcd0dca1b8c27984f10c7222b4455841d015547c608482e8a3df23844a280e7151547b642180e710dd47ae02781ff004202aa8f4c62323cf1a9437051e58d1a1ab28f1c37b23c314ac2a451398d4e0ca4372466589ce44e433286630ba63e44368513989ce44e48eb51df8d161ab28eec4890b4a476e1bd90fca3b30f341f851d789ce12ca8eac6090a62174a8e9c605010a0952828c06d00d64142750cea107623aaa8e8ce43076239128e7ce371c8e173c72751cd8f861f9a8e5c1ef1c99470e27291c2a33b039c8ce4f7d8d4a3df28e4c1d50a9d471e0718444a38b1a8435e51c381fe367a8e0c651084546fe01081fca37b3bec36951b180da01ac82280670046003c2fb91b0a377138c30386e6a0d317cc83451b98cd646de3cc8442a36b03dc0ac45f18bde17c42f98642a367181c36951a3899e468a8d8c39107e146be30386e2a35b019c007806b0042078c12b51ab8b563c2a8d4c06700d609541288603231d4646033806b054246428cfc06700d2467a8d3c1d5234b14ac2a551a380da01a427784c8a34316c4357519f89b6067c0ab519b80da01a4268919aa33b109c23d84449eb71a7407f847b01ce11bc7ad84448f03019c00f800f00d21e040a9519b8866132a8ccc6c902ad465e0178056a32b019c007806b00421b2c8c9d09b04ad46462ff8254a31f003c01081e2a0d301b40359068859b0b34407518d84960aaa8c5c4e70969) (ReplayFast.packedGroup 6 0xcc1f38165073232d2429c153104206dc1d883b31a8e11a445488531d09351e02788a91ca52086028804f1042395c1db88a91ca120860a981b71b920144026801b104230a46d88cf51b220edc1dd80b70416097c6d28db507ca499478b8d751ac20f4c019811f02ca36bc02b91770dfd20860db805110423a0c6358d1e9043054c0b681b71b92028c05080510036097c4108119022a32346fe8f1707ca337476382e707ae42346718edf0bee0fdc1159097105308cc73a482184be082c05b815302da06dc6b48dc909c6001c6a38051191a3b0429286cb06960f9441488210cae3372410c605104220ea6e4c0a30122014421188511b9237fc64690389bff372442880a30122108c1d887df207120661fd816d08d22064000c0b70416097c38b875d0dfe000402b4dc990a2013c0268dff076a3a4472e8dc91b7137fe4288051009e013400c800d1a8a3a246d88e5719ba02dc0b6825f07a60f9c76f8ce322ee00bc385903100e535a602881b702a6013c0268d691d4a36747248e7d1b9311a4429c20b10a535a60288153009e01341d98d991c8a48446a3c46310a522a66908d1e836f06dc45483b10766306c68f8d3a9153054c028804d19ea22a46a24d1588c620c20dbc153036e028c0488051009a496432e84231a2a3a946cc88a988c622a268ac04d07620ecc3ef8d9d1d3611a41f28f1724aa20c20dbc1b702a5337666e8ec707763b2a66ec3b707723b920dbccfd036d22ae64683b71901229e1d883b507663b520dbc4e30d9606dc292922e8b1317f468541ed88d2229a0dbc6cb014202441a790650c0a0ab20a9c1ed036e054c26c858907620ecc26c87df076a347c452c7df0142024476a865d1ad116260a981ed036e0ec41d985890fbf3484642458987660ec4050804f009a006c36583e51da636a47298e850a360f5c05b825f1bea3b3c0b086050bee0fac1fa822b19ba22ac738415383da06dc6a380510a26229464681531dca0ee468f8ec682a706dc0268051114a36c40f681531a8e146c6fe8115016a32340278e570a26162400d87df1f4a38ac3ed910921411f7e02680511b62146c6fe8161022a02d40278e570142027c04886ff0e0a1d0c0c88193026e0cfc7fb8e8904be1f7c1a282c51d820cf47ef908f1dce3724855813b1dbe0f6467148a587760edc0f681b71a8e144c02888a51d96324468f48a5876e07b40db8d470a2622940288d15190240e268acd21207122961db81ed036e351c28d85130b1202840488051114a37cc6408d151d0635a678f82aa9a2b01440268da502c2045405a8c81009e39443ef820b058a0b2475d8d15067e064c365874107d61c0c8cb8cda9a2b01440278e5104be3204050809f00363f7c76686cb07ae18142fb83eb1d8a08ac66d83f91cde22ae0178d14914b07b40db88ab1a8d208614688209137226c14688a49aab353405b8051009e382c663803304761f747ee80569a9b0a14105889e9a8f01447718c8f076e3b246a0c3e31a3d34f60b580069a6b20247e54d298bfe1b2a1ccc25f036208ec3fa807507321c3c3a381f491570f946908f14913b1a7c35d48619156227414688609a43007400686870d0a0e4268fc3e50d95345611987f49a17028404882ae99fb00640068cfc9a030064006907d01ed33f634380f699f31ae4419c6011065329e1888ca3825a4812419c5fd0b9120be8bf856888cf1a9c90f41b783da054c0db83b9076248ec343849f09ae11342398051009a145c2918db31bfe045441e88310d1e1ab43fb879b08da10b441984c503730f5c36541b783da16240a98517036e06e42918df68373115491d41b780a2006400681b71f0e3b220dbc0b5105e11cc027804d076a48ec24f84551062205441e8ed91b563a7472a839b072e1a3c23386ad0fee06dc0dc826b04be22c675f90911d0d215630085c8905f00640068f87009a145c2918dab022a37da38fc5171d39112e1cd88a683ef0ed41d880a30122013c76a8e530846197442a8e8483db1624225415380a207b46a3804d19ea22c428b851b1a8a04641db8d371062120c23b883d105e443c38f83e700a233f4683815303ee328a458c58903da22c4028804f1a3a028c04884230cba215469548b180a2351c051809f012235241dd8d450a2e209c45884230b3a350445741ed87620ed41d98c1b03da354469f8d550a2e496a0f6c3b103da34a242ac20b10a9112e41a805510a907b61d883b303da028c04f8051009e013428985170a3634ec68f8cf71a12045490c844b21fe116c28186770cf619fc2c586df1a6a0ba490e471f813e006409a83e72129112e0278fab1ad2207a0f6cc1b009e01346a78d2119f234f4291851d1a1648b405a83e507a607b46a68d0107ea0d8491e84ad098a0f04225878b1f561c0c7d28d1483db03340b080b507a60f9c6a68ca707ea04ec0f641f7827620720dcc161011a1c7c3a18f9302c207dc16280ff05ea0cfc0c941b7837206dc3af52618d5a38163af87f68b1314142c44839907a1ac47bb86b30d1220e42c685a91c0949062998556a46b006400684dd09c203e269cc453207134962e485c70a66156a68dc0a1012219642e48603055522ce051809124a5215e03084308b13490469c858d1a4a0ecc68d80a30122108c69283b3076234e42c48827009e006c93088b3246a498c42b92658aa6))) (q (q (ReplayFast.packedGroup 6 0x30ec7d441b580a230ec0508091001a021c27086eb1c021b2c32c82aa800f01440188cbb015e001c0da870f00e506d60288cbb015e01346b080c7009e376c071924b00621c0c3968057211208346f890911c01001e0288cbb015e01346b080c7009e376c071924b0142024465b82651be205ac13582c92112001c39882090ed6373c18b833f054e08b411f81b51bbd0996050809100a20d2417e8ddf1fe606d602780511bb606d413280af04321d5438987dc86ef054c028804d03d63584063804f1bb6038c9258fb504be1bfc3a78729211237c41bb8817197632dc17e91491bbd205e0a981eb00a20ddc09b80e32496013c6ed8fb50e0e1bcc12f820b016e02440068087045a0c3414846eb87720f9c6f9437780a201346b080c701c6492c0278ddb1f6a1bfc38087230e1a02dc01880eb102e37cc1bb807319ea32ec6ef8fe91b9e1bac03283d91bf5205e02883e700e632ea405c05104be09ac1328e8105fa3982392cfb504be3e2a0f5c1eb02c2013402881651b66057c6ac8c2902a6046c07187251e2a144c66a83eb02b62072392c04d00a2013c6c28c29023602d401880a3012248bc21187251b6a0ee41068da500ae0f9c3808cb30e1a32d2392d249207107ae0a9811b016a00c4051809f0122014400c8c35245e108c40588490e4a1b2c26e84e109a60f8c09a8cb7102e211c42583b906ee07ac3878cb519ce1974667820b108107ae08d80b500620144026870300ae3ed40f58db50cba36420f5c72d018e1fb40f586ee909701440268cdb1b4a371c7cc8cb48e4b038c028804d0d0a1b1c6908c29190230240ad80c702861c941bd884a909348bc02883e707d21b2c343868319020edc2508c8c9017028c048842300a2054c0278c5b1016331c1f383e91ca240e41dc8e5890170134028804f1b0a031c62d922f023602d40188143196a1c943878711087e1cb440587430fc2395c0c884a1104e1394365923909c2212244fcd4d00a2227c67cc2091c3530d60a98cf90e8233ec61a8703023602d40188051009e013467e8d8518b6031c4058d011cad33f661a811b016a038c7da8fa519fa340440e80a101220144899841b07ce0aac7414d018a3a09b267ec051001a006c84d8c4a99f7054c08d80e3212a335440e4cf98a0a054c08d80b50322335604f8137003201440a98c35196e04d4267814319aa33ec1f28cdb076e0ee46718cf919cd33ee0288c090d9530d609c813700a2027c00c84d907ce30d409a8cfb190209b267dc3d909b201441db8cfb0ce2323428b84c499f713641364c3580a230d41364cb5828632d267ac063036a1bb265ac0b100e5307626c906090ab050c82448338aaa0ef633d845c87330fa481c426d87d61b2a0dbd15b0c91054e0db8051009e21541de83b902a6391468e8c5b1cb21ae469f88330d95054e42a81b71a0a054c28e80511a02307436541539a0a0ef41dc885510a606dc028815304da32d46488d490732380265ac051196a33ec6834cb58122027c0d28f2519f63c3c40dc4e108b909b642a885300a2493c63b87f11bcd054e05180910846191c68283bd006a0ee442a8853036e054c0288185016a059465a924f241e486c8e0865d00ae3aac92686ff07fe09b440d8716996b059405a80a30122108c028804d19fa33d46a48115196a470432e8d4b1a560ffc10580570dfe45dc38b8d4300be3e3267eccfd1a6d351e08a8fb900ad34fe00c800d08a603cc26d84aa9a6f0064006923301ed341668283bd006a215442981b702a602840488051009a006c9278d990cae0f5c60d816d1d46379c30285f707d60fdc05a822b19aa39a413287f504660aac73d4d05877a0ee442a81b700a201346828db51836380408a80a10122014440f820b04123a34716865b2319341667c81b699e708ec03a4c1b8a4648ba1dec05110a6215474c81b71a6e013c728804d1b4a32041de8cfb245e3b2c106881f022a0e646f943bd80a2214c42a81b7009e39440268da50a4637cc08a83bd041a207a3c2c5330aa90ef6429885500a201346d281b70a4637cc08a8e9908e63b2c1de86b90f0a20f4459c7ff0d65215642981b7009a0ec44598c1b10aa351c6cb4855983622cc1d88853036e0134291885519e604546824855836e306c20d84d9076a0ec44298cfd1a7e1b2c0db83b110a60ed460d8523116604546fc86b90836215269fc04d1b5a1ae442a8d008863097c2184c1b91660ed41d88853036e013469f8c1b1ad2045467d8dac9ad333f49178cfb1bf20e661cc86ca99f7028c0488cfb084534fe028804d18ea493c6cb87f124ad22ce0a981b710a60ec41da88b31a7311a44184cfb99fa1ae469c84aa9837306c67d8d3e9167028c048804f009a00640068d97184e33cc6c18dad1166108c28284d90a46357c05a816501e204dc0c887410e061b2c7d2922b1ae522ce35c804d184e106c25584531165351e08a85231bc934ee26c8d1e87db0fb481b4d338aa60782685c1b103e532d602780511a3a097c135826d1a5634cc6a583490ca6342a454c60d062645c2429c3e3115120861d983b71d3106de0db84d91041214634786b0904306dc1f1882110a201446a283b11a75208691a81b68733027c048814f034906de0db8153009a006c6e4882107620ed41d987df1a8e214c67b8d931b5236e405b820b07ca499478b8d771ac6) (ReplayFast.packedGroup 6 0xe5c0a98113102a001c1da83b1001a027c06380530142013c28285170a3a000405a844b1caa00140f581028897054c0898d39000d00060278df71bb237e40b683fb08d207dc0008de087db137422e4397872e12a21cac60100a31a14781400d813e014c00686b90952027c029800d00a2136435c8d21071241842e44051813e014c00686b9094d00360a98113013e001c028800d093e0e5a006c053013e014435b8007003a00341ca43979a72209a1cad2152431014604f883d094e027c239800700a2013c4188389243211a423588370b0a16a430386ad0ffe1fdc37c8efb0da220fc914864910750dde37e86d0852f130409a426583ba156a126c4d3026907de05180910d72197468d84230b9207c628e90f88207058406381030e5a1d040c8819302860cfc66f8ff7199907ae2828161016a0284048800d07ce040c3968f2b0e821c140c881931f4a04dc19f808708360abc63490271c31040e149908911623b62002c161016a031c7da820b04be1bfc38187291f361f841cd83970009027e0a981131062027c0a98113000e040c69c81eb0a2620541da83b10766013c1cb81f11ca622946fa8e85016a058439241f1800e027c0a981131a7207ac1d983b10fbe0f9478a41ed828604e465c41eb800e0ecc1d887df1a763b4a081c103013e146c29081530226001c1da83b10766013c7298ed3114a20647424103813e148400383b307621f7c68f409f82a6044c0038d39013e054c08988271079027e00383b307621f7c05180910846027c0fb83e32072001c04f81ed076a3fe422588ae813f001c1d9815302260ed402786b310021eec04f88a71cba0f4c1f38eed19d60fd41b081030a1d027e05180910846191c0a98113000e0ed41d883b3018e013c32e809f1d0a394c9318fb504be0ff42b386ff0e521ef414990891a6a186204fc00707660ed435988010f76028c048842302a6044c071809f009e0f9c0f890ff09f607ac1ca8469072e396c67481030a1907c60278fab2486207a0f5c153022620c2029c007009a014c61283b11a82365a029c1530226014a081c03700be031c0b08cb501621c3c385872d0dde1c5c0f8810280a707ac029881e83d7054c0f5800707620ecc05180a1012201440278853249e3a6c63a8e431f4a3ed47108e791fea19741259083084507ae00383b502a600c40508051009e013400d86ff0e021e1c38681eb249e39346d080c707a60f9c7578cd907ea0d841e1807519ea172c116822b1cd907ae0f5824d0e021c3437f87bd02a600c400383b301460284048804f009a006c37582651b0236746578523084647041e986470cba368c03a8d9b1b1a0ff42b382630c2a173c11685cb0456362a132cd21000e0ecc051809104ca148c92e842284cb001c3f8851b1a723ac2126c6ff0e521c040a98031000e0ecc027804d102a09946f48d9d1c920f4c3f68161018e3ab41fa8361049a1bb2132c153009a3484380870d000e00c41d983e5210620d41f3829704ca138c4138f4310710a5e6ae8cb5195d09960a988150dfe1ca400380c704ca37ac149c16d08d20412132c153018e1bfc39487010062001c02787e10fda05841ca8469072e1bb4725824d83e21c5a0f5c6ff0e52001c1d883b302a6013474d8d97018e07ac291871f1bca11a43f041eb800e0ec40278e430e0e1bcc37f87bd1f36028c050809100a2006c21191c10c8e19747508e7907fa159c131820b05263e9c30a822d22e6399a003c15301460244028804f009a001c0f58c771c8a3664089826506ee493c29184232382191c907865d1d5639ec13180b71f6a1c1c3798297067e093481c437780a207ac63b8d4084cb054c026805103d636640898c77000e496475287f10a36345475341eb800e054c028804d04ca07ac32b837722b23a241dd8e8d00a21bac66780af009e38ec1f687011f4a36f470d43ed815e01440268d91009e38ec018870d00e601d46de813f113e386c6e28237101639843a282fd05923a021bbc65703d63484003815307da1d3c0638113016e027c028804f0b121dac1e9837707763964770825f1f6a1bfc38087290e1a4224761834b20c61d547744377822602dc04f8051009e395c1bb8edf04be3ed41a586ff0e021c3483187551dc51dae67383bb19c516263a782650b1236f444f458987c60f4c08980b71a4200c402b86ff0e021ca43868dbd1aaa097c2c4876b20723c6a2c4c05100e601d409f8cf3046616246e082fd1c211dae0288ce519c21d560b691768e9f02dc0188051009e0134006801b1b0a36c4105811d0776015c6da87010e1a1bac6598075045a08ec6998d748dd7348405183e905cd195e0f58d210e62001a2c4c051009a35d471380c7211107ae00380510b1207ac3988cdc8b13001c0a9826500a2038c050801b0dd61cc474185890a42117c3a783eb0cae180430285f704561d54430876b10ca217c1bd84771d8d1dae028889b08ee20a46714755833e208a3a7c5890a42014437586ca8b130144375922f0b111cc604f80911836148c78681a48dd71a1c82f88aa8b13027c04886cb1e2e489a1bbc0b700a2013c0268db11cae3b04105825f1a790996050834f06ee09947fb81ea86ef0d3c2c44265869e1b2c126c09f0122138440141eb80a2348464881b587723202003c15300a207ac6f383771bc6001c0da824d00a2)) (q (ReplayFast.packedGroup 6 0x251c2d18cdf23a918f665a8323042e0efc30385d719d61f4c3f286490c7a33526daccb5064632f26d9c3d1003a45326d7c3111b5704841814da98b7214cc5a847858b721e126d3c7d31b4b1f943244d9b8d2618343684d99952219945444bb595922a5468e8a82840f20dc32582070ad52ebe5d78bb49b2f0dec53e4d93818a0aba6c7c30d14c136361ea86ca96a31a842c04b4996a218345a44baf8c1a2eba6c5c4a30d85361630586111709360e4a08665129535d6305861117c92ec63058611176135ce3058611159934ae341869f0dc210341e8837106e634aa457c417115d352e35684291a9535a621491d69a73298452e8a6314da29bc21491d70d1634e268ec52b1a3a478a6b0cefb1f81350e4a2892b1a8642b26afcf6108853566866907a9a832acc4a78aa51a822b726abc37b1a9b43f43fc4d4989ce34d26a1c68b1a9122be3a78d4d07aa22ba695c69f1aad22be1e8836506e608fc2ad841b003a01b48018d2b042e0efc81a90651aaa33346a188ae9a9b1d3c1e8836506e63534342925f0aa9353610f874f07a200540f18d4c9aaf1a0417c86e49aab0cdc43e4d4d87b209626a5cf5f23ad35267af911a9a8f0f5481a4d4389420c344a18945127624f465d837b190935060c5917a9a7f039c7bd4d3d802a078a69dd0ad1a733d7c3574d378a5643dc3d64d2b843601b4150841707a200740138d2b07aa34ce3658673083e41641814d2b85fa04d4690c17106ad347e7a086b2915f298c24688ae9a3b44142ec4d1b8c122eca404c8090d6134561cd85688bb714c430885da9a0f182c2d185129a0b06fc2ad4cfda3be1ab467dc68f15492e2e1bd8f3c8e9f1d3c67d46678cce2e2a67dc4d319f3131c67ac6710d9533ce3058f8499d7252c1868a6a99d320443694ce794ca29b45358a5f0a56168c34790ba99cb298c49c8a5f223a05148924ce3929e0c345374c23871a1ff60ed855a8e9f1d3c3fe4c1f8ff63f2a60ccc1f18321b3c6114c358c1a45c2449c171034521ce0b880aa8e9f134c1e2821700da0efc17e86cb0cda1b943a7841d18691d3e342868311022214446886f112614ac34588730bb211e43a74c3b92860c34531487da19a1b923fec4d305fa1b2c33686e50d0a1a0c10f82fd02661ff41ec83c5079201b4116887d187533863fc91de90d700044354cdfa172479266ed1050a95336e244848b16fd335649d830d14b5333e532830d1289333649e830d14b9331e2d291e2997b25241868a689977122423a8a729973063445b48af94b6299453685a9115d32de13e865e996b1b9c37286a50e4932ce179835499631a7c3724caf81a603e23fec3d909a60f141e4821700da08b409982fd043e1b2c341866d0d0a1b943fe8c3b986a00ac056802d018a030c20f8c290b9244c461e8c7f193e30446388ca102ca09841ff87f48ffb1a1434183bf10de2204449848d110a21cc29585d909d21ff43ec4c35843604c40554c2984fa1902613c94b21e2253a60dc68b0d2229625c4d1df165629625c1c5ab12e522c61778c78915f29b45348a6514de477c29590b90bb11236245848d11d122ae421830d10d1229e05a8d46914b0fe48fa489f82ca3f4a44dc6c52325226602f91f890cb167c8e54861816a40aa42fc695225905ae0b58f8e8e5f09ac3974577882215da048c5f9012100e601c8cf290ab229c66e46658c161992429c4d323b1212e13a916e9093109c7ad4847806e427240fc2691f751fce01787f28c2b135440f42cf89a218520e3c1c7059d0e5e0be8396908305f414b483f806e32d241ec4d9236120ee0b981089073036490148378b1e44aa41ac3131ed520c60c18fde8fbb02bc3ee48298bea43ba411c17d211517962f28f50903f04b4264481d825a2066263867f060d205e209827d0155205633c830090170a141ab48038ff61aba30ac12d0c291fc62dc86bd0b06160413f82d1081e428c2ac87ed837a07f23f0c2bb05c11f7e19491fa8f7b16540ea912a8ee309cc101476b804a00440f142cf859e08023aac1bd04011d3e85c86b08e8b14d42fa85568e6319348ad86b28a1b06142864725881a09f42f3863e8e3f011c07c47079d5e3ae42e78e6c8ddb0c3c4fd41ed83da32f46df463d8b4a18f2375c667171218245c746678c1a182c5c146578cae165c2d889a88caf26b42cd8b868c7b16cc2d789ce83e706c413581f28c7706fc0f046158866131a2c4c68106d2148629f802a8a271a2c7c186d088d715bc8fe444b838a1dc2123c553009607841239222886322641058cf8872f102c26084fe83ef17dc2a083cb0bd107ae495893503aa25120a9c4db1a51027e31d80a90c790246111825280a71834369880f0ec61f3416586670ad5001e23d8481090e2ea2000c04d000e000402983b30762214c6d440538002001c0f580530762027c1da804d014602440a9809f009a1cc41f18d5e82a7108c39890391acd014e0f5800100a6001c0a9803107620ed404f8397246e027c026804f0d92134c91e83e307aa360c6d68cb11aae369c0fb805f07ea10c46c7439787d20ec404f83b5009a028c048842307ce40e46d641eb8002001c0a983b1013e00c428e85170a46141402686cb1a020f946af8dab196202d408d816510a9027e0268d21184d000604f80010e62040e291800d8d0e001634184aa8003054c0898007013e) (ReplayFast.packedGroup 6 0x377e2dd8b509a870aec8a24983958616ac4c14d4189aa33e60968cf899cb134c07d881d0ccb0f5487c83d50cc930ee09a905c902b205437246658836199240cc2bb06620c02332c66501f630ec0bd8819060d30ee18088198ce6377a332c0fb0cca43b41834665a06a03ec40c8de5024204d401382c307a20c046ac8311199a0efc61d848d19ca35046738665061a350a672cce514dd3796150825304aa105c1ef902707a219cc0138307060205ec09a481989a643e440c4ddf87b2419412a481980da03ec1e284d31032377c09888ab20060f6412a4de1810609526efc4d3078a01b436582a1228219c4339825304aa131c180808302620c7c90680aa9bb31a146c64d25812634922c5c6a10b1536fe2da859d139136ce2d185a914fd36664758f1114b1360e20083d0923f34ec5bb849b123d34ee24a849911f134ce053833c9177062c45d4d25826a025c01383d0977b13a45de4cb589ba0e2c86b48a381a603c2437c00111451d3e692855c86e3122c6ed86b281f70dc43a780fa8147007405147d98a1611140c280e32265111e17b8c4481f7373c10b83bf10de111c07d8cb51a6634ec3e987d90fca2a2c5488a951526168c4014d3b8bb214ac56490f1158934ce5548ab1155e360c5594d2b8f921f8a65ac4e120691f6604284e1077e1f643d790ad024210046f248038c161922392c69706261b4a07dc08509c20efc5618aad151e2b4c56b903515aa1a2c2d180fb024234ea07dc15901c603ec472444790de085c1df8d2b1a6632d43928db31b32111c5458a911526200c5234447810a111c2148dbf149e377c55a4dbf89c214ac2ec87d50fb21fec3ca87bb21a62aec52685a30d221aba223c429010a1384563852b0bb21f543ec87950f5e42b4090815901c6111c1bd8a809b672aa45588aaf1496200e29585a30d22200c2ec4cb5810a138420683d1004e00548da82fd196934ce4378d2b010a2b0c5568a8f15a62b5421485a31a661c9452986910d5e376c6d94d33955a10a4569808509c20efc3038dbf0c9237843f2486f843602142708217077e40d46f88a7d1bb22a2c5438a9510de2a4c2958d330bb229743ec87d10f5e20446fb841b151137de27384b71eea20d40908311240a291a6ecc41b09c240d404283bf1bee10a469b8dd91b822ad429585d90fb21ebc856812102b2038c07d88de9bb313845648abf0a5617643ea87d90f2a376269bcac715ba34dc55e4df789c240d41df8aa915622a9c559852b09161a2c2ec87d51beb1fec88d897a9be321f46ac82fd1bcb0f440ac8de3804e005407b4de18f261ea422290ad01c604840ac40a381460f426efc48b1bb62caa392c3330e49376e27087f910021e4c6ecc7bb21a5373e27090f89b8310a42708d690f561ea43ca87b521a536e63d788130da129f64728a7d00aa260a699c4e100da105c20f8d33024e02aa6d9cab91b333c0c33686e0915f136481a47258d4e1ba231ec7990f8d176e13e86e686e31d3c10b83bf115e351c31e868506e2176c7818a871b322a3a2edcdcf0d0a36cc3928f030bb5363e4a3830d14cd19966c789408bb736e4878868b0faa1fec3ca85db0a663704332842914ee123c6ec4dc1954e29d424585af23bd176e87887d50ff6370433285db156d37065538aab091633a26dccab3129e2afc214848b1b7217643308a830b5e3702392c6851e061c926d9cad51b663c0c55e4dcf8d0a2b647818dce9b57165c6cd8c1f983e203a674c59723c9176e34986110bb636ac3e8831119d136ae21485310d26176c3ea87d90fae1ebc1598dab2159376635684430b1a0dd42aa4dcf95b62aec5578dc98916139c6b48dc78f52438a6e2c2e31b6b05e406c81348e4b2b5c3458aad15a62ae42738f4514f9175e061842286e336d45da8ce7199a1a147818bb5043e086c7998217077e33ac6e389411286122c1b886a7127e24dc77b8f5f16550dc67998217077e0dc43748333126e2cac3fc87d323aa17646e2894686e31a1410b83bf0c0e103439285d707a214cc3ea83710ff61a0459582bb126d371e1868a6314c2122c6dc91d50bae176453386071b8b149c6e24db988521f543ec87950f5e36e26e2c6a50b161ba419981fc976b0c8c65a463d9a8e22bc3a783bf0c7a2ed26dec5a30c95339e4a6830d14d92ed610b8ce709b21b2c3398bb49a970484613c31d24092ed66e28bb5152a2a445498d8315152ed66e38bb5129a25144a78d4b184d2ed66e48dbd176a43c4305868b0fb21f443d78811215a36bc3694bb59592168c5da4dbd955236f423c8a969b932ac456e842921e21f643d784b309d62a8a6e3caaf15b62b14214852b0bb21f643d784b309d62a826e2cad715aa2b0c5698aad12922a3c34585a3085236fc6e0c6ad0ff21e4c3d48db89b7f11e454f4d4b8d16168c4014ce799ce352c5438d999b322a526a5cd4b156a2afc55e8abb1b07168c878868b1007200c3ea4d4b9a9636cc2458dbf1b7a360c4a74dbf955219945644dbd8a56168c2ec87d50fb21fec3ca87af23be1ab455986631b7342b40a084449b672ac43328adc9a972abc56d8ac51a6f34dc6b44ce795ae2b545618ad3155a2ae4547868b0916168c6a5463d8c7a13643658cb50cda0cdc370840d083a36ca66fc48b165518f66da8cb50646085c1df8c3b199a18f48f3848d19ce0c344a5894d128a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4e2fd90f89f1f02940c18f589e533ca40ee4f8d824212e27c5c6a305763e1e18083030896049c09491f09f0b13540ac8155078a42a27c1c0e31ef706140aa4f6185760ccc1814f5f85760ccc1804f5ba1d23f027a8c6850c023c327a0c4e91ef13cce3d5879f1e993a0e3cf87aa976b2ed47414b0f8d161a445874f258c0241fa776c041010d3ba62c685549dcf17f481a4e1b8c0e197a4a4ce1b12912ef62738bbc9dc709cc32f4edf9e9a23a276cc53117e13b5675d8a6c9d9f1aa429f86809d9b13ac2738bc89ce339c44fa4ecb93fa3b26187894e9d8b112c1804ec3860e0c0c13d822a932716a44c940a381463b062fe907e978b13ac5e24eaf8ed630ea74cc67d06011bb6376894c9d2307544c44e8d9e121ab2744c5fb0a6616dc2aa4e2783aa25f26d7c2bb065e0c022c4c6a90b11199626884330096011c22e44b789ce1eac40784b701f736bc7ba40a381462a3c2fe80fb0d063c34051893d0cca389a6ecc68305761a8c34040fb908603ea682cd0504550dc6055822b06420c0207dc0fb06e2028c1df8a93152a2a2c6ec841b13d62a2453884950b523b026ecc5fd1d3134962168a1c908717ec6ec47d985760c22132d16323c101462fd805081f7106c0518a9310862a1c1df8a8901f647a454682651a4a2a2a132cdf70ff21ea477b8a8481f7210c07d85fb0fb2099207dc0a3152a2a4c3458a5d151614ac07d8e55861627aa07dc0a30bfe199407d808504ae25dc0e891aa9b9322044fb4d478bfa22ba1b8c8431a8e0dc26aacd5523c135661bd91e31aab46dc3e34d259a8e17ec132437386e639521b8c3230dce2054206862b1d120f42051c84306e2351c051806d082e0f440148d250c5608ac40a83371ff5349642183d100520dc46a385fd014601b437386e1066a0cdc33c866d015608ac7868d25060d351e2fe8843014601b47468e911aaa35648014ce184820c1a1b8c5fd06e2351c3418ce11e1a25226a3c41b06e2210c6a34d058a7234126a3c3bf15ae2ab456a8dc915710dc66a383709d1b13843324dcf861629821b8c41b06e12e0e025839086e3210c1b88b8304c937064098d389ad33abc5314d398c221a4c3684b8386e21f666e7866486e3338442183710fb22e0a69bc7ef21bd1f6669c83bf1b822b1c5588abd1a6e14ac2148d6909ce085c3d587af226e204c52b8f6b0d2e0c443ec87d69b830efc6e08e8d1d8627c47628ec11d8f11e454c4ec58b5625f2761c4290a561a2c6b484e70f561eb43d787d70fa2204c15990af227a3dd2746caa713de122c7468ec18a56477c3fc87c10fa6152c11a90ae9b830efc4a28aa9156a0f646e04ebf83aa3c2a69ccac915ba2afc69c87ab0f86399c5414d3995660efc77b8aa497070dc442183bf1d423ab475f8a651a722e0c5364ebf9d5e372475dc30b13f53abe18589f09d5b2984751c30b13dd3a864fe8e9d861629ba74cc2a11d23199407d91d28fb30acc180437186e2210c1df86651d222ac455e84291ad2139c3d587a90f2a1ed424687d89d231a2c42183bf0cca03ec042825703a23a646e08ab51d2225f274ccaa912f63a4629591aa9d1b16ac4bd437199c2210c4a78ac915662b7455f8429010a26242d583709d1300a4115426584ca105c1e84e8782420c12716c0e711d5338667081370cca0f547164ce1826e1994743830f13fa27a41bd85a9091e3382743c1370cca0c3c6ec89f2987704d461d8304908717f44214e8593d60c3c49e4e8386462052740c217226d384670887c69cf70aec89b831d0d460bac22582e09cf30cc48a64e7589d21b42738c30f128d394e187894490fb0e6c2ce848310f933e60988337098e339633b86e49087134c87c884290fb1ac43ff87cf0ad1210e269884319f221f46728e53197a134c867860719f247a41df8945126a251c29585d30faa1f0c3de892a9ca7394c4214d1d8a521a347df48439a3a210c2698cf9127939be29886111a2938ae2ae8557071a438268ecce51086389a66fc7bb09d21422634c4a30d75210e26990f91085130e26186809087210c68e84d319f2134c81a894c90873474269884319f22522440c30b14d1210e68e8ce51102134c67c8cdf09a60f140368935108624e43658671098e04c47aa83d307b224ec1bd8c07047a31a266fcd411289220668e83c519ca0efc440841b19bd358618589e899bf0c2c4fe89e519be27c418987f71ac227b26ffc30b13e52206440830b057621644fe8935025a207418189ed042e09ec1888331215e45843e88f5310223f044f848818576134c6ff8945110204b440e830304f60cc41159161002601ee03d91b49a3b339470d8e2b09a638b429584d3078a0efc18783730d9619c433984c7026234742e987d50f86399c4f44d1d80da21647aa83bf0c0e197c20f858d13d202ac68e831f227539a656e8611159d337e4f28cdf13e1399e2d491e29cc33e844fe4e5d8d3e1b8272ac935061624e2729cce510fa0dca6fbc68d1bed207626a881c9c7711e42458bc484cb00a400a82649c5b40d437642a7818a0a9a715c30f13e50dce18683729c4f0c3c4f54e21881a02aa70dc30f13ed386618589f686e70c3c4f3426586e60d941324e118f321122670d0fd19c1382e29985b70aad37fe21d8133098d21f6191887d0dca12f46fdc6791e6d37de2c886ae9be30ccc6f2c6a70dc9) (ReplayFast.packedGroup 6 0x480c5a38a0322660c2c7ac89ef0f5e27b257fcaff177e2bc43058f8b06221b5a57fc6951f821b44188860b1f162bfa501ca6b1d2a29848c98dc90d2a3f643058db88f5f1a547ec87af102620d47e086d10622182c7c58a029f731a5434b8af49eb3139c80d4ef38d2a1a5c524490f89ce13a44874e9589ce3ee22a3d0e109c23b9c2a383111eb2025405484228a8f482490185471b922d1c16182bb021643842708ee71d2a3ade04980a708453a568b784f9241e3adc1768e949d6f0a0c1768eb722f52d1e9048ea08a8f49c4270830324123b0c18381cd1dce2d1c6ec911302ea055c34180252112004c2a391ff07de3c322a3c4e1060648247618307039a3b9c5a38dd9222605d40ab868322fa1a84012810b1e72480c27c86b50d6e1b2c1f7809f22de37249458546968f480c27090891d8600a4012843d089a0c1c2258f392412480c27c8b469db714ac2ea4b47855245cc8b78e8f1c5e396c104898512e60a344b64a37968e0c2c51b4a3b8c2228ea2a3cedb1c6a151c779528ba2f635cc944c60915a145f68be8ec2a40704b490492850cfe3b0c009843b0866135490143c987924282943c9fd223a27b2942c12d214a43641e28f8f0a014a0e1f08156a4134824824812d20bd49f60ea88bea44f32d41c190a0a4330dec7ea5209a43249f4904830b13de27a44f288c7092e063428787b70f3e489c4f6520994b6298452188d5092e297c34e80ff09ca10b4904846e933b2d1458e8b3b133a0dec21485ad1aa94a068ee8da4a4ff0dec2d284291aa949f634f8683025a49f421982cf2336429465a84e30792209c85081caa4fb486434f84a322a949ee298869b0c1249e60f7856aa4ef3d8c2098cb08397138493a91e51d860c1c18180130036009413d81cb066e02ac219807aa4eb13d41e284c89d073a0c2375273881613ea917d22f22c949c67a88dfea4df358452d4dff9bfe2992594c69f22a928c61858a3094432ca41858a209e6710b4799526d9d860c1c012926c9e6713947998fd887570dbc1d5526d805210f40e5463d8c7a153a935ca1f06162c92934c15502ae499e02080f6a4cb0a048fb52638aaa012c0ee447d88fa2d6424088f2a1cb43945b1847b11ed497e04b8500a4b73d3446352599e9a235277fceff0d61495e34790b48fe314cc3f85255815209f4925524f8b620a3c398524d824e104c27d524b89f61b9a924c0db0215481e9038508a4871a943714995851a0a2c4ca523d851a0a2c4cb52378c961f9491b87e2a4770a2c32552398c163e9291bc7d31df63f7a91ac4eb0f4e12d2872c4770922244223ec47d092e240a79ec48921ca3cf2919cb31061628a2917c7ab0f2a3f52916c4a3113948ae0228158a44f10b42728f4ca43f0dd47ea521d8c161c9290dc44b05a30b441805113860e444c1814dc18f5e370290cc3331f1548563d887e297d318245f4513f8fca1f8c3e98efb0da21b5c330913ea423182c34b86d0a0930c8c824520f867a3d62906c30b148548162718508a05f181c3704f7b82423dea3a8c2b5205e03a2377c28103f906ce0d986ef0ea20862705c5fb1c1543de2fd855c897312cc87b84b8a3172cac523412382461ce43784f439e861ac28a1c6850a66450a8afc42923153b1e2458ec6964f457c35740538d2e014a589cb13164d480e07b9088a3f327ac8fac30b14b947c6246849514e12c4e24a8b129f1f02647c7482b88161402000c00110552ea6034801722092de68508300839f006c0e782250155001e5bc848d21d224340038ba096f32ea47638b788143028486b4ba9972e2ea42418b5aa3cb01a40108ec2a3b321645e4c30b10d12de65bc847717912c3634586910d1a2c328eacad709ce2ab28e5cab108fe2a5a82fc69f0646409c7b1841309f6026482f4dc79fb213946e351c38816103472e51c1861627928bfca9f11ca294c8bf91b7885a3d3287bc12121ed46d68a48abd1546120447451b18d221a3c52451ab8616296a8c9c9ed231b0c2c52f517f955a139454f517b95422abc47391c314a945ce8b988d7090229ca8b9c49708fa236a8b7d16315661394552516389d2139c54b515992e60c2c4b640a1814208aa8a4d0e9217544f6899913b99e63a82899c9f9061629aa844d089060605d40aa512d86020d5c88dc271017a0aaa887d10f0b5e16c44ba510f930a16d453f510586060c1403590a0a1ef138c6fd50f180d201ac18250ef882606b2874c49921c711fc24a88f4a1c3023c04c81ab0f01435e850802b21a704a476150b99ec204a485c50bba176433e243849b16c542ee47b8483122142e67b09031024e0422856c09709f5428616082c30055427629c81cea0930c14181806b0cf24122848c0a9012e0aaa6fdcdfb204d423e1918354a1170c8c659508982aa056405d81aa9b07360c1f8507b87e202fc211506384e208aa82fc17d1f1d41261918f59060a40de13e86e295e71a3c3488af2a0630aec19986a71d8a0ba2815c4fb08261b8a2f2c3010bca1a02813c3230dc93fe61e4802a9feb182c9234ff38b5e1aca7f4c4e51b8e3bda0dbc1b723bd3f7e2988611227e45c27e9c499092a23ea7dfc60120693a1e33183110baa12d410b8e869f77066c1ab4fb989d22cc27dac5fb20693eae18e82bb23e13e9e27592469f4b45747e54fa18c1a165c3244f998b0e160c208c4110745)) (q (ReplayFast.packedGroup 6 0xebc23647b786661a9c3db46dd825a0c0c3438433059e4a1436e917c8f5b11fc92b46e98202002c3d68ad713fa122c3ea8e910dd11f562d589888f5b002c54a448d8b563afa15ac3bf09650736597830b144d040615a8107157a3a0c0058101057619cc159867f020e2b740838ad514ae14ac34b9285156210a43eb87ab0faa203c5a3905515b104067628e83020e002c0e68ad5020e2b745aa852b020244dc2258c27024e048489b82171562457c3d687d10baa39a43548faa8203041c56e8107026e295c558848d02420402246c4e706060c447b5880d0f26123490c8a80839b2b7456a852b025a0c1c2258ec31e7247940968c2714ae0c1c0e6821706060c8426a8f4f039e0f1426586150ce2138c82a82b715b13b160838ec513f51c9e005867f25090dc63058370856f182c9088f910ba9002e7a8800b156a0adc0058f510e4e4124090812d1f6642e42458fb915fa495c57a4fb98d222aa485a8a9a9f673d440058a8a8e4f002c7a889f31ea2002c1858a64856f002c15ac1071ea22b1a074c48b13de27dc42d89e713ca10a4295869116561fe440087930fde1eec7ea8445056a0adc1bc837d0de21c9c0748f7b831a143a784c5a304613b161858fb29d77188c8f48e27a0ae197a6bcc7a722c92bce3c3870a91671f14459488f845e3b6a118c2310fca1f043e991a5046b08d476d46e99d8a1aca03dc4e30c0e1ba2005c00b153201ec85c800b01fa11e45798ab913e221e64be8e270ea316ac77940fd820e2af203dca89001701ec07e8751091642e4824812d02420c8c8d8800b153e2a5c295842921be209e3d487d30fde12d415984e306021b9c3cac2170c0e1752005c48b216a2ab4525852b084e122c191887916561fe43c987d30fde44a422182b3056a032c1bc837d0602002c10b878f0baa17641fc83c08ea303f403d90b9209204b40908107026e04065518ab1111e2b5452b848d084e13947ec852b0d3a35e491788270f560de41be81010f2a1f5c3a8912881fb01ec824812d02423a0c5438a85085a1394347847f1fb2209c3d580fd0ff640c48c54e83820e2a4a03dc07b1ad138167028b2a80f747e47848ebb00f6122c0838f511d063d847c2812122621acc3fc87a923263f647564e83a36201ec245830b13de27944f68b2b09ca3a0c3fc880101c61ea43dd8fd90a1613847bd407b891637240968f61236214ac18589e513da2cac213807a9d773c240838eba9e133c248fc8fb3020e3ee47c2848b13ce297c53090550ce6371c0908f3905de25cc0ea8c449f7342e47dc501b93ce29a452f897322621a3c0ea8ef29f73122c4f38a6914d646c42d18ef30d5a08e43ff86f90c993c268fc8fb31e12122c0968f6114d229ac8d88a5f0a56168c21386ad00f71fe43f782b300f53ece0838a6c9f0b0ccc3538f611be21b8c0938f4d8c5213ea784d0550ce601ee09684d524ea47945aa8f39060e0c0c761844b066e004c0e6807b039d3bce3568ec59e12469274acf4d0f361fda6bcc69d01fe35e266ec69d19b93a0e24586b10ff21e4c8948445085248ca6bcc4e5104d35d635085bb0d79337607f882697d718ac7aa8a039f7602aa413ce830969162e20284fa8397137c09684330396132c65a83c8820f3d440838ab5020e162c55c47b785763b143f0458b8b161edc82f8e7b020e13847738abf154e27c454c8abb17d613ac3058235104e280a5f5ca9915763bcc2758fb312f92fa634a842d09d63f2436a4b55804a434a501ca4d157e484455d458b825a041c3db904915fe4a1433d867f1e9e479418183071d860c44190831f042e112c00d80ab078a18542718413081e162c5018cdd157d280e6ba8be917d5209e7c88eda8f6f041c6b447a18912482a2a3c1d51f650dc60ea85a7234a473411841078a8e48247a8810715920dc45de8aa91cf62a6c5618a4f11c210b47a687a11026484457f8ac486e33d442a38e7b1f72482494286770cfe10cc21d812d1d86006c0098303063e0c8418884d524d20dc407b81850d7e3e14239861509c6448436a410796aa280c9048547020e2b5c73d84e7153e45fc472879f09021edc284410796aa280c90484f90a8e3d4474a84e7104e138477386831e1a39ec083901b09c23b9c6bc501ba036182c844c9f903aa261280dcef309ce1b44406880f0fa61e7c76d823513da27948db88c69af3139c73d8ef303be35e480d8fb31542295407f88e69f67182c2d386d11f66469280dc8bf12e203fc4bc4e9596aa482427c85471ea245bc41386831e1a39ec74a810703be35e47acce9113f90dc61818ec3069600949344107821e042c08681071e9e009416180a5014e0dc274acaa514b203fc4754a03a4122d545568a0315fe2aba695c7bd12f52bc67e08f6b15e12bfe2708ee694072acc8b1860b15fe204437c8a0314e92bfe9088afe96ab151c904812d250a19ec33f843323ca0c1c1818ec300360c84188844b042e04b426a8f4f1dce45341e2861509c63c8c207858b16aa34ac743ca9f151e36e68928f83223934ae6b98cdd9db63e4436b4b5595b62b5c4fe8ad10b1e18241188d2b1db50ac615885d48cc7198c25a4a4194820c2c5aa4bbf8fca203432583410dad2d1e273852b0c161b5c74386d08f5f0a3c3d742318a56192c118823919ba3b6a501c5a50c911ebe2d3864a8a8f151c09084e11dce) (ReplayFast.packedGroup 6 0x27ec56781d715b1007676a810100162d548f2868324da049c00e82b1066a0adc42c8106856f002c34191e516aa0404936801d05620cd45e491e5056d14b653481d714cd0ade0058127020d0ac62f286e283af163c3048230803b049c33b843d003a05a60838123866a40dc1804107883a105405541018016479426d812d09de0c0c7618cf9066a006c7a99275015503a633f9226819f137c22d400b819e002c7a88ab480173d440678ac31ea204040058679056619fc07480cf0a9a352c69d8aa915922a6c3458bbd0d6210b43fc87f70f521f4c3f78efb1dee17442e682b080173d4400581010dba03a40678d3b15522a6c347880909ca10b415b8ac88017033c7a8812301d2002c0838ac9177a2aa43458a8b1536109c15b41239ea2033c005812d09aa0c0c1888ac9151636e454d41079c7611fc5cc4101819e49c2074cf51019e041c56340cf81d22ae4067810101d242ea067c0cf020203a44f88879157d033e06780e9024619e46a58d68824703a409690491ad104060838abd01d3041c07481011fa624a424b8b8c820303a406782bb020e3d4456a89f702462b5c08091d5061629a459781d68203033c07488851112040426f82c3058219fc09684cb0a7a03bc7fc412381d2033c4fb867902460c2c6a58a68824727dc09690491101040607481010246122c5474123819e0aec08080e900162c3c1598f51026e221c56b8a8f0cd62ab48ea842913062e243fc87f70f261ea43f790fd1df611148af852d0a5e0df47ba80c902d2048a335c0cf01d204040058ad70cfe3d4409684d521b2138c1619269244a075a217c26f01923faa0e5cf5506b103a606780e90cfe15343cf852b05760acc8d881cb13de27b44f290e9085a38120e5c0cf0cfe03a42a686791a9645bc15d879f2362041c0e590e9104e10bc52c41cba362472c3a8897a81d3072c3cf80cf057603a44f789ed08fe2bc2074c0e903961e7c06782bb1b9e1cec45940e98016072c3cf852b019e0aec1598107026e47c48fc8ea101d246c46e7830b0852297c66f866a8397033c33f9285019e1c9c8cd86790ce647640e54d998b4a2a023cfc107019e0acc15d852b1d8a19fc2a6879e9a970c8c8249027249a1b8a3cfca5715461a7455884e5085a1fbc3ce8ede8a9b04b482492848a7b137c22e83dd02b1148629e8520875f203440787c10f3e46941d7854c9a5704b418148798d1621e2067c0cf020e46d207ec6910919033e0678ab901fa033c4f88a990d1e21e262fc38308b903f606780fc972b3f1423748758b46307c7fa42b781f61ac2067c2b721d2033a374c60b1e1111b621480fa83af260c8ef40fb8ff21fdc3d48efb01f612d2067c2b708da033c0eb8a9f0d1e1ac454f84ad0ff21fdc3d4879b1fb2352c8bf41d783ae033c23682b713da1394374880913fa341c76089f890131a3c40446e988da075c4f684e5095a0adc083800b0dd2129427c8d07193241544fc41d7972a11b415b81d70d16139c68387511d822612413cb2f0d61075e067846d056e075c613812121721eb455241d7819e11b415b91b103ae292452c880990123cda0ebc2b723622e54067846d18be10bc76081d6885f2a944758d99085a3a520ebc2b708da033c62f852b095a3cdc1918121024e42d4180887511b62a8492a8f110b463d1411587f90faa09940d7882703ae10ba62fc4ad09c613948b788db06463c4437383010ff2181c616c2170fa63b6a5cac46d056e2d1c374475183aa1d425a3c4e70d163d0a246c52b09192cbe3fb88011df61eec7ba850b062206146594809824242d2067c2b7019e126446382b7019e126418588d48e7711fc8c940cf819e372237ec68b10111bd67338a5a819f11b415b86fd019e3d845a381210f5a27b2067c2c50a5612b48b78ea10d16464c597842d026e2fa47e08121101a203c76187ef0f3e06bc067846f0dea1cec8a74b47895a041c7a88f850616406a37ec46d056e1bf44598af0965f0c4418181210f592bc64f689e509ca10b459587f70f36496a459d20d0d0e46c41858a5f09ca10b482a8a6b0b461ab43fb879b24b11bf623684ad056e04dc37491f901d246c41858a5f1b8e1bf40908f5a8fab22cc2a5446d88da0adc08387d50dba472c578916f15662ab45978ff51d822aba597ca970d1e37d44074af1955a27bc19190b90602292c10b8b2b0ff21f043e98edb0c0e1b8c3528d2b15551f5623682b700161ba459784f90faa2d548b78aad15e244dc613844b024e3eac3548aab0c2216442894af1955a1f543458a4b168e043c37e8af124220c4455783010896415462f82c918592d1e5438a9706060c44892911d030a038c2708154965f0adc374812d06060c1c0968217020e47c418884d50d163a1c35887f90fee1f4c77d90af1eea0efc27184c88fab11fc2458b9488db11b43ea47d7a28a3b3c86b47d58faa3ab436682b7025a135418183110fae27b44f5847f22463e0c94347d7825a0c0c18884d50616464c6dc8a5c8fab1ba4236c6dd1d590ade236810716aa3b1415b90b9226e309c2258121024e3eac3548add09ce2b545518acf1b823f6215bc46d0202041c3ea87d70242139c5518be906220adc18047d789ce0c1c15bc21715aa295c29582b71d822b623eacec508da041c3ea812114ae2a8c79988e88fab3cdc56e446d8202041c36e8ab0875f))) (q (q (ReplayFast.packedGroup 6 0xc8c1ab86e3050a181c06587f90ffe1be46de88ad0fde1cec5d1842d173d1cee2148427178108c629681010572002c0cf801d0e760ebc44482310a9d222615c8887075e002c0cf8547111229643748a5491131a443a886e90d621fe43e08e6714fd151e557854715650ebe1d789ea910f2d54005819f226e0c741ab8271045644b4442c01301ee42521d7c3af15211cee0058101033e00743558323217232ca2a7ca33146a151e2d18cf30e760c4440541019b920404339905523f2040415d82b3003a153c2a3852b061627bc4f284290d2238122a3c5470201220607f8d9c8a9f47e408082bb056600742a3854e90d329ac6838a6e8a9f2984214852b14d6290c2d1869124c10406080852d8836002a0cec3331ef904068998101003a067470c830b0b4627f467983410e750ebe3748a94833b29a44f386e914dd04068998101033a39546e4830b13de08c62148884833b00740808a5d14d2168c2a7800b23ca136c118860714c214b443486a523ce297c37184e309e242e419a819d14860ebc46a4101803a04b40808303062244cc44388811c31221e53488818b4644ea43cc429084e2cc239dc60b22ba477a36ec42d1e9509b6136815681971ac4359868f0d22168c57c401d803a19cc82a801d01961b72136c4db04d91b7615d82b30db91c9e096928309951b765498ad515b22a8c52b852b084e1a743af87bf198e2a022a3c2c30cfe002c26d812d21b2146c93443e18cf20df617686bc8197002c26d82bb05860f842a386dd033e0df40968a8f153e2b5c52988e501962ab236ec3e11b91151e339800b20aa37240cf832311020d5a1f0c6730016415426d82bb05860acc1f0819f06fa048417d812d06ae22042a388790e4e10a436e8aa114aa032c473472788521cec3938a828a8f2a445428a47152a27ac543897709d61a742a348819ec609dc42cc41d05550f86339800b20aa0aec15991f907c221642148881110b27e439d89e8910310a48d5873b226521662958dcf145228045198859142521e62958a97155e292c53a8859884e1a747ca8cc6904f182468a43e189b640d415d86790cfe04b486c84cb07c2055c28c915490131f046d2454f9412283493f8a06819713ac1d7401d803a002c065841b0a9d1bc60938f8e8a9f2b5476a854f10122a8c34a86f10c162b62404c2b915611e5e34a8b950da1153e5e88bbb17f2109c39d8b92875f109c34e80ff19ba11bc090879d02aa1e4c8e342c78b5a26f20e6c5a50c161a54275842d0da244fc40683af0c961f4c44740cb8016136c7738b550196073473d837d02420b1c42c88090852209c1bd84430f2e1e443e287a7096a13ac5e78a2b0b4a153c21484430f2e1be4431c2390c99209e5b48ae5104e23ea404cb9d15da20244844859976e28fc5fb8b8f08520dec2d284430f2e1f148e489de858f002c06581cd09b63b9c1634799882a140a1bec00b033e136c93442c78a5639ec3cc837d0852216434486a110c621e41bd8d55088646e42c98791179a2c2c77d879b09d611bc1638f6a90f32dac6c286f090c710a439d860b0de228440eb8b6690b30df42148e7b095a1a0c93681210e4e21641bd8d550b5a261242ccb6b15ce23f4413c4eb19b91c9e214873b0c160dc4539437d86fa1a243508bb10de228743938b9e86fb39ec256868324da04841be8b9f15de242c404c4eb0f3f10b466e4799952a1d4621486dd0e762a0a0e6c0cb039a002c26d8ee714421d4434486a10f321e7c51e8a0b142e28ac51c85a506f613ac30690fd177d1e7e214879f10120dec090844306060c2c3c88311169246f23a8ca21085212b4341926d02421e644048a170ea228aa404c4290f3e0dec221830b0f2248d459a479f86162c6a3cccb53061628fa3a8c4eb06f6357c25a46dd97220dec6aa85ad13c5073600584db1dce032c0e686dd0f321a243508a410ea228b451d86f08ea310a43a8837b1aaa0c2c2c98b4a8f33002c26d8ee701961b740e684ad0d0649b40908a410f3228b45068be906220c4c7c58a048f3312b4185899c8ea30c2c58e46dd839a10a439d86dd0d121a843a8860b0de228440eb830b16651d4650d81d70ea11b760e684290e7612b4341926d02421b743058371162a0c2c50846dd88521cec50d84290e761b723a8c30b169d1cee1bd85a51aa91b761858b20839b002c26d8ee71446073434486a10dba182c3788a1d0e4f075c5cd46f189d60dc43688121101a30b418346dd944e075c5d941cd895a1a0c9368121039a0df63058371143a08c42d28b5886e31a54275842d1f921b42065c00b09b63b9c06582b9155a27bc5578ab306e2182c11885a513450ae60968303063e0c8439d40cb8016136c77387270dba0b147c58311065e0cc439d8751146214ac1858863146a28a4519860b0d2a109c369880d0f261f4c3f78443088a3b6c1be8379019606ec15c86f08dbb1b7400584db1dce3a8c3a8cb3d16762ce45048371132d1c9e3938f8b065e0cc4935873ba3ca002c0968ec31ea6006c05583c509da1852393d26b0dbb2d5400584db025a444c0cb92688cd73e5441b45db866e049c18145d1866a18ac37145cd89e21b9a2a6c7991e7514f60cf908a8a5f0cd42ed8300856310a4692401d80164794158801d033e41241918357024e0c0413882b78456006c08342b18cda1a7c352905515aa) (ReplayFast.packedGroup 6 0x223615f802a91130a040ff486f90de23cc24c8b5a90df124c24588f690d31a2c77f43778d160dda42ec4e91785216635182ec8fdf39fc1058e4c8faf16744ba479d89c609b23ccc799163e2cb42448b408f332c4c247848b162d1cc646e84eb11b51c9e487891b09d6244223eccbb08f91c1e48e84e512311ba670b8e3881ef012407b46dd89b640d206ac0d501ae1a022a7c2bf05c1151e109820d1c7114f6270908c8a5f0bdc170450383de3cfa238cb051606166c4c6446787363a9a1e4c9c703de2f9a1a0c68501010ae621d84c684db307c92342318db61a02050c31f20b1020626d86ca80370074239800b0036028420d82310101032e3058f468103007400d800b09b611cc0cf85250de2105420e80cb0a0604b415c81570ce602041f591f28197002c0cf841d06460d5c36e889d20ce3d8a00dc00b0836372400e80cb003642e41a08467079209b42388a1884db120c13644719422284c237c4eb10e9119e1ed8aa1090629fa1edc6e9075d0d0606582bb11123b52080c3411e01006e15d800b025a3d4c1838ec30606105400d8e7881d30404074849108f62db21e4cf7f14350ebe541849b11d5032e06581cd00390b3e24d8a70856f123c24d890284db126c46541cd839a29cc24d88da839b120c24388d6832f065c24784791421065e50e8483141d032e76a801d08e6002c26d90350196065c26d86771165065e23991548197032c00e819713d5032e0e6801d056e11cc00584db206a23ec239800b09b640d4167868304da049c06542cf8016136c21984ed07b6116215bc01d23ea46ac23b918c839f11dc24888da839b3b5400e84731651065e0cb88cb08ee23220cbc49108f62842080cba1121a12145af40e991fe11dc48b401d8016007434380e9033e41540809137063a0d5c13888588203002c26d801d01d2067c34386cb032e040482a86ab001636cc8d886dd0d5a1fdc3cd81cd2362294c5568ad711ca0ebc54f41cd833e07342a789fd13f20b3c4f641cd9b6646c413286ad0fee1e6c0cf8547039a1ba455088e7075e29520e6caa514b223ac541842d01fe0ec4238419788661c9a080c01d01d21a1c00590550142127c0808ad513f62a8c56c8a81057642e415c8add039a2ac2050c00b09b61a1c365819f0a4a0f941f586f108b2055c33f843301960c8c05041018d0e415400584db093e2a0456a888d154623a452b852b0d3a03fc08082b30cf20f24558842d0fde1e7423783af09c6409c56e410195b227ec56a800b05722ac429e81cd15b903a608082c1003a002c26d867f032e116c07781e5056e1aac15d82f108b2388c0e7886b01d1073e035806710ba39ac11b8cd6832f0074343905508ce007408082b7001636cc15d8b890fee3bec3fc886b0566136c1e48197236214ac3f781cf0a5e10b45508aa5243a2922297caaf1566487452543c98cfe32d409683c888cf0074080800b0cf214bc28b86e482030074343905502010b3e2758d068203040415b801d0e620b3c6e4800b09b644cc2d18cfd0ff21f048f083750e0e1162167c467059d1cc608082b70d5636cc17885c91d650b3e8f2800b0bb60b3c050410789d63fd2080c101003a0adc0838dc91b6642e467e87f90f82002c26d91e106ea1174383c6771f0e0c4489e41cf94c221a452f84eb14dd041e6e482b7003a0404383800b09b636cc8d886ad0ff21f048f0837508ba1a1c136812711fa1a1c13681270cf6002c6d991b10d5a1fe43e091a503a221ac8f28ef9039e0c041128106839f22b419e827f0152073a383c01d0202002c26d82b71b6646c435687f90f8247841ba845d0cee1f4c43591e50bb60b3c18086e3042e181c76d42cf866a041a080c2b7003a040485c82cf089a03bc3438db319fa1fdc77d870710de2b4c5568a9f15ae1f5c2758d9b15951c1e15b801d1b661aac08090b9089a03bc343886b0fae027c2df82f71d7235cc9448ada820304046e4419795a629a44fb828d0e61040600e81010016065c3cc82b70d560bc443587068f331a1c1364707856e007400591e50d0e136c09386cb083a10541eb81071b661aac3838301200e172480d8ded1cfe0d1474b470784f60a0c2e487068bb305844534101801621ac8f28517020114b610b85d889db04b426542b7856e3b52065c79901950b3e005812d059e0c0c76183071ea61bc4276801b2299065e0cb814722250ade29682b70cf20aec8aa42b7856e22267c5800b065e0cc444442b78016007426d90350a5a1a1c15b826d019604b4093879891fb02047db90948bb30efc2ec48ad812a024c19e43c98cfe466c1e484ca8faf47943eb426d8016136c889819704d90ade296800b09b6007434386cb115a23ec050c00b09b647942ed8301056e089413e86e30cee116465a83830141032e26d80cb028e1492456c00b09b6007434386cb0a5a22b447dc67f11670f9422c48ad866e0cd40058889a3ca221e43581068ea3366456c473b8a56174a297c4db0d0e0cdc17d8fb704d914b6005801d093e3b52080c5db0a5e041a065c3e508bd007629681010462032c00e873b15a62a3c58785a30d5a1fe46cb90fc8e77007408086ab0dbb14f400543af89d61b72118c2bb110d032e118867320aa002c26d8101046219cc36582bb0cf20acc33f819f003a1c9c06583af033e151c214852b0ea21a2c69b40cb8a56)) (q (ReplayFast.packedGroup 6 0xe42692c6a50a763492715c6011c5539ee3008554877b13741c483bd14a52c4e6b18b131ab939e674691e0985b16a46164e6b8c0a3c32734ce63043e2de2731c02b0266441272ac06b00da41123fec603071e1ff271dc53903b2294a718c6852211383e3428e0e9c5310348194e279fba1f72711c3c70bd1386634286830b91385e3418687094d384e4be8ab503aa27c2707c24903bd38163bc87a29beb19742e44903823a240a6e7c687151137260968c269207240c34188e8940f236424788d692071a1c503890294070a7c5014dc7a0162cca6e0c19f0a4936e6111913683eb06c412f81f49b4f01f412c49bd8cde1b144de4cdb8d061a1c0034ba596ee336c5ae49278d0a1a1c79a4907974a126448349218916124c49047278c4e197a383c7270e0e249a6d2c6a905d1366626e8b4a9b2f1a6c93c4cbf8b7a17ec65f865e9aef2d7c3b8865e9acf39346d082c91d2d2c9e29886090b2e2c9a6afc17702e237ea510c32324ee32c45108f629aab0bfc41185e4944328848474d4b850a1f4269dc6871fb522ce17082e502fe22cc0844d3786460d4a692c62d0b01345631687de9a0f180c2ab47f19ec61fc472e4cff89ba0e2422c4a318bf628c250ec413143933f63168e5c99e70f3430a4cdd8826102c84c498382fa260a66bc4d30989209e2cc882699a3334410582091c3d3346707820f1c7d33263439230997f397482b8f62996b139c9234b958d2a2e5436a4cb3899e136c09a4ca58d160992616ce67091e3a32614cf3b084e3d72261c4c3060d03762fc8223060a0c0433e80dd108217ba4cbc53b132d308e300855c983f034c06b84c697f3186c84c4bf780d609f45154bf58d8e05525f9c0af00b51e9e04f863f08261b92368c4030751198e2738efb0f4e198c3684bef94361b925f4c4dd08bd2f366528cff027634224f0cbcf179a273c4f0858f13ad2f560ea8ac695db2bb43264bcf979e2f544e6859713912f9e52781d513c92f562c885a313a92f3e2cf85ab0b622fba5e6cbcd17e6166c5f84bcd8b2a169c5fa4bc9a37e02aa5ddc03317752f0e08f81151b392c5608f8b14820b009407840cd819a04125e0c4d720f92efe35585c89777083c02b4bb388ca12721cfc36107ea0e7a5d4c02f00b12e8e0c0810c9743180c2aa4b9d8bf21b725cdc8df11b613a447542798a6616e42ab41c5838a09e40fe4b998d42080c052810c972705cc0aa4b8d8c1a30d42cd828f0fd12c862fa8b20971316442b64b6d8bfe094a5b5c3cd21492da626784ef098d2d9e068810a96bf0a041014b5582fe04325a9c68d20212d3e26a9034969717dc81a4b498c1620248d245498c9247342a44a9f9e022a7c7d24b3da22e2a7e1888a9e95871f3c4084753860a0d5c0b88a2a84333f2c3ff86f91f4106ee0dd875304311f4629587c50fa22b0c2a54b3b9b4e174a3b7c04b0edd0136026910501b200aa59cc4b11b8521362b385631d510e960b8806901863e8a128c06b00ce094442641258aea0e92064c031019204e405a81250e6e016259ac3fb24012cce1fa836107392cc6064815f02492186283816510c12cbe84f883e9653179c6144b218a6a17aa58ec61d0cbd2c6e30e85ea962b04546bb4b138d72359a587c53b14d10b3634a82cd1f812c2e33c8677025a42dc86c4b039d663a942b28e4895f30efc2f44af18bfa2ed2577c48b1f8d11b6273846c95db456c3574adda24e15b256bd1870d592b4e15d90c295971f043e9912b15873b6c0e8821704a52ae630e8828955b17fc150865e953f0a141a942078a52203440788110f821f3437c8206951f29a41118e9894d317e48624a3b822228ea4cbc5f3132d14f6042853c89db13542764a5f8c0a308a529c60121e900e6059803890a717dc42948478162211a095c4d5025527de30189f6948313448884a3f81a220ea44bc209112d1fc635087f094770584486400380ae000c0fa4a398102002a14fc29f053202aa51ac32306ae0a7c82449918d3e1b841418cb091db23b45728055132128ce35286390dc528c68f486231efa16dc7134a2d9d763df2515c0c31f79289e371827d02460c1406e8134944718a48654a2186a6287613b916a94370cb419580aa94330cac37182771f85285e0d083569427139c7b54a1180ce01b41f84a0f80d201b42654a0d85aa1a02505c06900d6026404d905d1751282629b83870aa91cde39b8700940f124c24788f48afb15f43404a05833e4252500c6a90b0d2476714891d1c6127de29c81d90aad278e0ad815701a6454242ececd10ba2f524e3ca891faa2a9a4dec6210bd5268e2fd8340933b0e1c21a845c932f186c2f5498d80d201ac183491992323af23b7c06d0edd260e0c18302925324a47318cd1046e3872494c929045e08ec6644929997e08cc709491d8d9e38ba48dc4050a01246676986cf1dad0ae67938584825704ac15c49178a021322488c27104ee17aa453c5350aae229c487c04b0aa9070633e81c124c5242601290a68edf0d94015476d9212342408a8cf68c2f185c3b7876c921b031c082490b85420962484c1130236358a47fc17f021123f673e820b1c9123ee13f81fe91cb20ac265464585061912465ce931d621b3c75a48c98d52223434046e98dd2385c70448b385ca036c34048ad89c23e4a453c5350bde3f9c2ab488d857a2232374c20f0dd1) (q (ReplayFast.packedGroup 6 0xabc2099138924f09dc7de411f816a047c02c4903814e024c052865d05563c1421148c38caa108a44dc0b71775224e26b845c90df08fc155481f82c6098438b47f5880e1b7c28b85008fe70dbc78947eb86d2451a397c86f092b3b1c24d849512090f466f481191ab908465958b08827f14a45c4405b8232047408f8cec805b00b411b822f195900b665482331ad90066463893501ce27aa000c68305420bdc01680190d061a1c1508001027e272c20d805a827f05343b44001827e00b400c86c70d0e0a6c15092671872272c08d8abd1c2e14940009014827f00b400c86830d0e0a8493389cb00b7016c022c4ab18f100b6016804500661a0c34382a1045a04fc17b87f5015e197463d821117e61c043868071026e03d44e588c3023a31e209fc02d0d061a1c15182a1045a0bdc3fa87f3026e04fc07a89ca85930ffc38b413f98061fcc09b8143027e30e44498c3083e71c343ee4045808a00b632e802c808b0b240f9823f11361a148c780450d8e19bc33882a3053617fc40f865d0caa30442f58903181610041e8872f02e205dc263472f8cde19b43f590010b021cba481c655182608fc2ff866f0bd619746088c010d0a463c336829b0b9e240c3f5858122f21cba481cc130d8e19b4338817102ea05dc5fd84c70dc6301460786cf09622f6a40fc2a1003201140f9881f045a22960579188903f1a0c34382f722a2272c08e811318f2277461247f58d060bdc6014769808203e2022c29b0542011405a80af186e3f445fe4447809203e20f9c2a103e50b26150824903e71a0c2234045808a197432a866f0cda17fc32381f30abe160420186c70d0a0e8c7938029002a078c62482c904820fc2164cc5504ae310413483d9189a0d7c2e788a483e7197401686550d0a1a0c14d81f322f207fc6298c5500520e9c6258561059107ce022865d005a195414d82a103e63f4411f889b074e1cbc6448ea3194231846338c91058a0d741fe881f0ace1da2397c6850d06249c164cb87135216ac5be41f398a6315461f8563041a26a2022c65d005a0a842ff822d07ce1fd411f8c5317fe00bc3ee870f0e06011200cc68305420bdc00c41b1933e122c4d240198032007c0d890031206034c36386730d0e0a8c15081f301ea33840ab41f3883206aa0d8c6850ed63114019890301a2309400c801f004a19b43398687053608b405381b1022a03d461c8137109605341718c73180607f4057807118b21c3c10482c90e8e07ca0d8c0a7120603440698c310d0a1dac6228019003e0094343829b0362212c07a86c7010a055a0d8cc250cda19cc1718c7303fa316410481b10e5d2af66188c3917ea04e445b490385421a0c17b89cb0d0a1dac622890318f2230e150868305ee19740168c7b0422230c089811b184a30e44eec1731f6d22c634188b093971a0c17b8c1692071a143b586830542197417b8c7b188a305c108811d117d016e48186830d0e016c23a847f1525016e341805b1b9d26660bd80e0924f249c2b185651925249e631856118b5016e23c8abc808b1a0c02d8211088d00b601682a10d060bdc02247f58d0a1a1c12b889b1705011663b83b518f500b6753866f0cda1a0c14d82a10caa00b41778c75124e13f40098e90805b00b475386850cde1a0c2ff86550fea090412480450bd631946248c8b1e4e084464185cf139616a44ee47f5858a3a9c83b8f27180e320c3fa802d07760a6c00b87eb08063a9c15182a120ea05ec6688c2b1332381c7ce8c328feb00b41dd829b0caa3a9c3418687045a1fd44988c9c8feb00bc05780170fd605741fc87f504de41dc63e402d9d4e0a6c150822d19123a8c49380450caa0f4c007802d1822328464b87eb015e0fe40ae87f5066209bc63f4ea78d060a8417b83b918f53a8e3418e2d85de31ea44dc029002a226a703c0a7214530ae3418687126230aa668c6831c0e0bdc612499987761a0c34382a1045a33444cc8045094e3212703c6830d0e045417b8c3918f2148c2554cd19e561c14395870d0d0602bc017807100ae04dc2da8ce693331a0c3438c0d1263106c2554045808a249a004c009073924b64968e2504123932496c20d042238223f7c30702f60c022a3c5470fdd2306716894e916b230445a48c583a20242460c8c1031a062449648c19332061c49848b5918a23040c588b482d7044c0b54bcd9c0e3342288c51120690776007802103b9222e3118ea290ff17fc8d641ed80da01ac8214017802e07b4445484f8c023a9a2f8c42901ce11120f6c5f10f0217c400b86ab00ce007c0078069083617f4412884501e221fc24c81ed109e220c75384aa909f005c2d5884e83db07b45e64ea789ba0e2450845f1802e17c4445c88b0b62213a2f8c099011e106c0d581a5232201ac4c690f100160c8c33e89970be107760ee8e0a9d471a1474485fb0cbe0f8c8324917813a02640368069122d3a5635086ba9d2717e48284e9183fa160a5e4c6790cfa1602448d0530bd9005e4488e8d002d0c2604e80992336127c27d40178612005c17643098132026c00b806b00d21634849833d0d7a19e41844017802e026404e808f013616346c38bc9001e01ac010806921e20c1c33c86bd069246a40ee884f1c0f083410982111c0d1f66035806906661f62746c06b00d2416a2f8c09d013601b403585f09d0f04ec0c84e8388aa) (ReplayFast.packedGroup 6 0x24ac0f7828f0596192c37c87649f3b16342c78ebb12893e56186894105660dcc2fc88451156428403e907f14be31cc666894503a210a42c78fb086e30c344a08937077e338c392880d0f5222bc4a18ef7127d0bee18689410586048417d88411962338c1b8893e9f233e3c3418a69180a088c2fc90f306021fbc14186cb067a12f434f8bc70d013e3e3418c050446376435182bb1032130c5e390f28e6f2cc439b805697c708142f54abf8446407a40bc06b102d2a6655f84eb15312f165e28be296df139c2728b6e9dfb48148734edd86460c02595cb2b1dfa1c92768cff105d139ce76e8e730b9e3b427c5ceb9109a39327c3c4ef23cd248649088e6941b22345064f2d9e5a033202bc031016a046c02b406380c6097438d4f85818a108a3bdcf110ef62cca66ec2231641160e33c867d0b051ece66e84fa8f371e6c3d985089f070f345fa4f7f867228ca7b5ccff0cf6294a7aec5c70e891b5634984e70da93d6e2d292809ea7122c7b34f4f8c5a42623ebc7d714f616d44c04f4b8d1a167c3574f438a62365a3ebc59f0fad23064608a94967f0a3c4954993804e005407c496992d216ac2da8b1892d3264c4cd49598096154c79a494d815e465a483c90711b9248e474894d01ce2a4a058c0b100e91d466d98750917722ec59f8969030e248a4a8c951031a25625eec85d17b9320e0af8c829d07030c74148f58d2623d266fcd5d1bc1313623b8cde857f0afc62640c982be03223fac1830fe9222e2db888a97331a8c5cc413f8d1a04fa79fc17720e5006e2a2801a803b151400e4e879d0e3df267cc0a519f13cce10591749e230fd491f49558cde2552461c0c5118528b626c8a2c9e1b090488d4c5f89ba317a5d4c0af17512db61508b6c97e700bc5f94b29881a2ca259ac46116692cc609c8b30963717cc58d4a0b8046282a485c5ff12153b3e26890d09917051c6454ebb8bea41b25fcc5f317f1091e0df8246944f0cd451342c78b4a0b1a43ec68f10f93a1e9148eba99f30cac92a4a0b801e282a074c2b701d132ee65d90e489ef13dc67c42bd857a3b3a6dfc5a91b7d2dc61b1836d08b92d865b08b7509d22dc2618c4c11861320e0588e8682cf03c407a8049148103360b380cc91ff034447f489f84fa179c8604117822e227a4aac6750cfa320a290c0ef01da1482477c27f040522ee45d8189031a255245dc8bb11dd347e24c8d1f1ef135366a686b29e130a143264eff8bfe34ea6f0ce6b00151a762d6869d073614a40f7856c897f19fc33b9027097e3cda17fc60505fe37848504edf83fe45e429c85569daf188c3ef4ed39f9a2142766c6a11b52484c92082810fd930ae0bb8c2a8a1b143486342078c1a081c6cd4ec7821a3b1641c8c269d7f44bc87542e385c63af66da83029d5345743574ea78a66294a6e0c4db1b81216636188590d753a462948d969d07101c6004881890e22026f7c65d06b1368e67a84c49ad716e46c34b97840a0c025adca7f14f6296c5228d6b12e92d666f781151b45230e20388c291eb14c4308856a9013182c40491e08bdf17bc2f4827d0c8515263068548856f23d424182b691eb23d4243849316b123d6479847911e9241623e90e516b624142428b9699a3137422c4cab80923a0a016ccd1005a32aa73ac9090e3d3996101827f060138862cd927a9c3f0c8c3168f629c2b127c5204c0b85d60aec18e8c0b184d381e17182e504fe0722702c5fb0aad373e6eb81151b0136963d487b5028a142a6c4c1d11a3935ae1898b8c9abb17dc7864ced8646287650e9026977717d45dd46618a4e19848d985ea99c3300c33d8b6a8daf1fa436b4ad7884e1a3c56b4cd382c20642327c64f0d95032608d80c8848b14d460186011776214c0218245010d20be2b88b5e8c6f1a9427886370dc11e6e34c879b0f6220ba50ec35506a628743714cd180de00b46b5823b1b110dbe1b783a29997251c54680e711c533063058eda996718743ef439d87f6141c230839d1c0a1272656c6a50dc932a61fb915282ab055c0208154993b011c02181588c8b404c32283009927034c09a4c8b81a605c409a4c8386de0e9a4d7c9af0b562e0263ec5ef07ba095a5f6c85d17d927264e4858f0b32269a4e4c9a90b4a272263bc5f7248928b63368f1e90bf16ec51648138b463c023cbc6951cea1e5c42f88130222485a63ac4f903063df2639c5f90446095a633ccb30d95319626e8ee698c70c8c93b4c5b8c3a1b8a626cc27226e0c7406c918305d1312630d8b0e988b18848264c4187160fb261cc60504b130de2258da49867009c00a80f092432a44073894a920f2a1c0738940809f01b402782811c41102e4908906846f01b42059168845f08dc6698cc1045e332a618c17d24e530ae7978500984b22242f54c1385420d4a605c6a3178720e417145498b1e14a42a443d197860f4215cc1c50571301e1ba83bf0a7920ae86c84ed130620aa602c5f9044617ba601c3cd20dd021e05f808685c319f433a82e098030a0c8b64bff9e1a3eba11bcbff1cca08dc70f4bff847608cc70a4bfd813e190c20685ee97f70f1c5fac5f7213121be138886e97b71e9430c41c9839207fa5ddc5350ab52e260618651080e40825c1c36308d52c261da910a957b05948bb4927818a249a2bec4050a2e13ea2bcc5790af9277637086750bd1272e13b8a230156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c33e867520d60c1c61886e09947337c33985db11621a9c1998df119463d3437147cb8f96365a7f5c7d30f953f7620d816994e2296c0b48fd09da7039c46b416982d21a0c66f81690d06136c6edcfc914f105a60b48cd49b4b1394769416989c2335453981691bb6001c54084270d1e29fc2d186ad14b635846d28a769bb7001c58c8b6516ee2dfc213830b142a02146ed885082d305a466a4fd389de439a7e8c30d12753f3658f830d12b905a64358a791f9219cc336898d0bb605a27e4cf1f1aba006a7c6c5f7079a134c83d466b8a521a6433542d385a62d527b6c18d11f136960428dda963721ac834861d0cda19bc62d86e11636105c0c1827b1ff50566042853d02b20efc7c64d7989c22d2a09ec4e51b4a3d9c7b68791027a35e26d2c1411b4a45927e3c605010a095a6a5c6f91a96192a574cae70b462ba258ec5c5163926a62d585911351277643585f30c3a2c7483489dd0bd2415c33a8c5a9e4721ac5b590e7079a17cc17e85ed083e3c8a74cc2231d3230127e0cfc105fa2daa7e2c4130a013f062fb83cd180617b429d82dc9f7b439c33d8fb88bbf3d8c2ef83049f73134c1e68c0305fa13222f1c4cf09de19ec33a84c50bc63e527d9c4cf0c3a17cc8668f949f633e943404fab8d3e134424f8fa09f4b21ac8144fa3871611627d0c86b09de468c1b28f949f3b18b45874f9589de1b826fdcc310bd1319e2698ffc963b17cc58e4af1a04e19b433b8dfb026604c426784c515e2319a7c8c4ef0a493e3e2e1889c87070e0c6684ee981a20422413c531104d3abe1ae837e9d17159c75a4e63899e3e4a729c4e31b8135fe271902e9ac738bc1048e5a99fb3e4c0ef405383de166c0294ceda21a002a576c28515d930e634290c897e3134487d4bc9841235fa016c929023200b259fc597167d2e1e3018d3a96a703fc6b14b3f8d1a18247544b2788fe3b4a592c08518710226044805881ef115407b4aa78d421afa54cc42724c127ce304864893af31dc33d90e686e319fc1b88229060d273e024922a928b17e487690f29223394c4f948c588662f1a455c32321e233b2439c87311562fc42d68b86915716842ca8b7e90e726b44e7859313ad161e33e86790cfe161c9328bc8908b0efc77b4833a3061f82407c6010712137441947e39c42485432541bd8a7206f42ab47958666316a3b7c9f1091627aa3b1c06910e51c7e8b78a99154d1a5e34380071935140e26b845e89873be422e44bd88ca118c74544478c12277a21dc42d16490f763408371887610e401543658dca3a0c29242fb8e3e111c2ad42cb86663d7c3ca86e281231a345934077908a0dcc455822300ee0bec33e86750a6a14ec87987ef059633ac835861d09861b848e1884120061dac04842fb80ee0dcc1118a69163618b4462407786e624e41118ce305f624dc18986970fc629a430386d3101e1d8c03b87ef05660d9462489470a0624aa1b2c373044601dc3f782c105861f8c5348911180a17e44558ceb17fa0f744a2837106ca1dbc774407792720dcc3f18a691222338c17d89370d2e0c4c30386d3101e1d8c4188c0504462114455833d01560c0418282b30ce60b0c1608135079e398c25e892b00ee31cc55f850303b6193c6c7894507ba33aa488c6310c4223161658cea8fc70bec1b982230bf219f429d83010fde0b2c19e8ceb05060a6c2f683d9157d0bee1b982230bf2211445582bb10320c0419787e3012231cc05e80ab106214ec1658ceb188a0bec2f64831980a103453447e386e6088c15d83010622338c3f18a691f1e181c673868b0da6203c3fd883119d64684495483186e631244a38f4b12551f8e1b98223103217e442288ab0a8614d429d82cb19d61f8c2f6861f20062afc0f1c04303c51f8e29d853506e6088c15d8301065e43cc40c85f90bc6130c81a84bd1d5d130e4a38ce7059633ac1b982230bf2211445585ed164229a44a2867d0fde362417dc091078e400a165c94706e6088c2fc88451156191c17d82cb0cfa14d418087ef128a130c67387e30c0e18342f68ce3066a2d4c0e8809118e602f41e380aa8fc7339c1b9868d1d522d4c3b2c2851189130e49c83730446191c4a382fb059619f418083110a6a149c495828f0986192c3f387e30f9a3bec6cb9171126e3d7c67144c386e6088c3f7830121e617e445586070c1a17b467191c3066a39748b088410ed601f463942fb8b3624aa165c93906e63014534840d0c0e251c11185f919d621144558365128a0b2c32587e50fce1f043fd883703a2024463989111e3202f405583370fde37dc1828ce702620bea165c373180a22ac1428abf0122010c0e88d1d19ce3e4416583cf21410f7649c8373161e18b4671860707ba0aec49b872510221be426185a71255130e49c8b3f0c950f761b98b0f0c5a338c303853b04460c047c883111026339a1b2c3731272088c67586850a6a3374303892b051e192c3f183651df618b46718725126e0aec40c86a921e6450c2618bc686cb24e4675837306e224ac1478cdd081a181c29a806d1156251c1b283cf0596339c3468ea886e331cc1ee8bba86cb337429a86850446076c0ec90a116f200ac879903301be08c2165c3731f220acc1868f8f126e29a43038c05081a088c2fc884511560bec182831110620a0c1b88cfd16360cdc4a38ceb01561a6c7ca83651f3a) (ReplayFast.packedGroup 6 0x25be2098a02903b13a423f8376820344c440e8a7913fe040453f896f209a002c00e8473115125be0b489ff1626207453c810112de413426f86871ff925be82688010f761fe44b78a770e5e29c487e837517d62df453a496f894e22a2497c96f061e24ba454c68b162a0c445768fc2903b29fc4ff8a7902d22c4c3ff881d0c0a32ec53e481d94f205a44ff8b130ffe1be4080881d14f6088c8a085f9161e3a4c303862f0c62414c6de80a107960a1418082ff060920763ff86f90ff21f0430688370eca36f23a8c4a91d650dc61798eb2820329e44ff8751020105563fb8efb0ff21f4c09684d5141620d427190d9103a185433f8217077e34ac88990af02ea05541b88a7c8ea31d4452d8a7f1f961fdc77d87250c0e0c4c34888a9222e358453d8b0f14f927fe0b48a8282032b845748ae702d22bac3458adf061627fc57181011d512b8e303860d0c162b8c5878ae49a4b2e8c6ce4b6396c2139c2758b6299db02142708156859b03fc1664cbb8c16352a5f5cefd1f1a19ec2038c7696ff067c8cf8ebf1b812df62738508962b394c69a415989c20562589c6af1f961a4457545d98c5e18c40554033806617620d6c32318b6409c81581ad02fa431c8244a35857605f41814a1586461a9c89c8a150fbd286630e85f318b6407433c86751bf60c0a50acd55226d068650a830f12b505a60d08ec102d11ee677f87b890cb103c1b747b98d0e137c67647b3a3d231d43d9430988fe3692157c59f16f9068653f88d702d228644328309034228d453c869f204e318c1628ba3208629cc4ba8a77090203fc2d38189162606b42689106834305a450c886509ae127c3dc8fab1f1e18dc19190f1055e13cc34f8323144e02ac0d08b14861305a450c88650d3e29141758f71065244e41848a1c962b0d5c0628f55200e41445134865943228d419188d714f21d44540904302d21a1c4328cad09c6347c53b84d71e3d219650c83230f7216fc43286a722720aec09180dd161521964ba8a7b150229141798d370ee22192585c7a70dc528d63dc893a8f931efc3e48eda94471a944554a218bee41fa0b3cc1f02cd286652d87b91fa1281631681f707463492494c173021923e604b80a703451ee60b484df0d0e376a165c6a705951bc658a8dd10232356a36ec1d514f119ae279863f0dcd179627986e48ba31b9487786e28b9b235c2438a728a232dfc47c848716c90d9626f86871f910abe34f83651cb902f61298257017a0aba15fc17b02ea0fac8cc416994e205a419190f1057e3d8c65885110bbe318c34f8c5b0b9a174434185e503be41240be8d551df20d5c8068cbb094624a44f445e5864643c4658869f0ba23fec86345df89e640bc50b8a228b9b0c8c8788beb032a431c378451194e205a419182bf1962138c7b186070a2217342ef8e1f14f2413453b8a7f12ea241449d88d714fa169c7bc87b90c0a352a2efc511057e128c7c745cd8a22416c0b4451182d20c8c15f8cb11ec6318c34f868321e22bc427985cd144e02ac0d08357053e0b0c51a862d0bbe14447c745cd82d20c8c15f8cb109e62bc48788a2105d63d8c631869f0d061b740cf8a191f86280c0558fdd017a1ae450291991bc627a40698411087a1794159858714f229fc4ba8a7314f60754213866a857f29c40b48d5106463df42e68d5f057e423a2e6c1691aa2173458583231efa43c415f8d37211e3cbc77c42bf86460bcc35382bb226e44e415f91831da140be15290368b9b05a46a885cd06463df4585902f05e5173619190f11a6e423c152829d0332288c2e680aaa05f2bc43538c2722720afc279813496170c8c7be902f16160a8400585c518b6277480e867918623cda585c32321e20d5c7dd905f032a2c2c51186e2a0bf0c8c87883571f760654511924b20bb1014373502f864643c40cf8357053a40ba81bcef9144617326a8d037000e3542815c3232056409a6a8c169206e416c6a84bb5897e2ed4262505b8646337c339866d0602176c81386e3102e41660628fbaa06f03a481b50578dc6414633c8edca06f29e481b8d518b9244c46a8504d9276410e18789e89aa3129c07a893b1da63542161c823026a0b0c2f2503789b23f242e491312063129c64d502f894e3f766e084f31ea92bc62778af082d305a452d486b80160dca0b4c1690d063f7466f8fd086e321ac1b844c390d6130a40bc86b102d1d8e435876287bb21ac1ee48ab90d622aa1b2c86b06c928364358a0c944321ac510452190d61482741c86b1d053afe4358ebe943b21ac50e42ff90d60bfa11bc86b046d217e435885e9eaf21ac7ab4c4590d631123f5c86b0fd5249e4358926939721ac4e54c0190d63002501c86b140539a64358e68919321ac464502990d643525f7c86b17dd28c64358a30997f21ac65f4bf790d62fda5bcc86b16f10a7e435829e943721ac50d4a2b90d628aa1d2c86b0749288e4358a228ea721ac3a940a190d60282446c86b11192fae4358bea839721ac0e5502190d6428280dc86b220938ae4358e2a8b1321ac2c4500790d6401a80ac86b22d54046435914ca01f21ac8b0484b90d6212a801c86b2005403643590a8a01721ac858500190d642ca7fdc86b20193fe643590569eab21ac8074ef990d63d52055c86b015500ae435802a994721ac77c41699fba05a4250800719463f427a6c61d14d2)) (q (ReplayFast.packedGroup 6 0x4bc73c4b738fa6054c779852b1cf207441ba852d00392ba6086810f16ce2e4a440c881021a2d9c0b98ae896cb4694595d1e1025f07441ba852c803f007c0974a35866228d2080c6ab020121ce2708fc8836306c443942078d26081a591caf71c552c660618f3e95ef14dc5c24a27886a317a0a7c14f08a603d23a9d0f10ea5207e0528a268b3f16e476642078b4e081a139c2731dbd099e05c881e8377099c0dd404da1e2013210cc59f0431229e2fa88a695cf43c47344827a1e22de229ec699104d14b67e3852d0a792b861868cb91285269e49c894b134e253a48ac49b09062452515c0071d6527e67e58cbb0ffd273619b8335201d10ee21d8b22935f0c8c585415986ea05624d3c60b1655262e0868b5502e60d524b4c6a515cd256e1918cac8edf1dbc187893d0916250a497ca4d0916291a41ac1890a1d20762d18cea8faf000482a42af977a0aba393c1310cb6132433f89828cb704c426545dfa00608fc3f7412f804e00445bc901b043604bc05545878ce6161a18fc6df0bbd070634681c085b724ac187896c83831a3c3488af683431a1473541538fae054c0e081a105b6137c343812b0d5634a488481008383054c18f812b05b606843558101038233522d5c2f31155068616d812b02a61aac0d08101063f16342d541a185b60684456904c83430b6c937872702a6135c34380170d960684239881d0cb60c7a40ec2db2099068616d81a1003a29e20d0c2db13860682393c2db0dfb002c82646d38c0a41fa313c2f321d50b6e16d85af0b5216d40a9858d0b562732161c6a50646412457890270dc605f416145ab8a662d7216dcec102a5093634586d282a7054c887415593f20c3c4a5415382aa054c456824d0b6a3352126cbc312e505565e9815483830bcc4d3415582a6382c744804b115a16342fd86850d9624247f381c11e720c04190824c82a71aac8988c370d5644c416d812b125e17fc0a9815517022d9457085ab16320c4c37e84e309d62dcc1868d4112b516ae2ff80170b1a2ab44d386070c4e1c9c40e90c716ee0664515415582a616d44bf4153935e24bc612812b0b5216ac4c585ff1836163435887f71df6329c4b48b2b106a05543038b6302a6000432f4ca78b523352612c92f17a7269c0958fe2925f24bc5e98a78863f002c6128dc1063e0c84800492f8b5216ac00e892e986f005c2c685fd1d0d30967e1800a97d7067c0054bd38b6a16a44bf4bc581a23fc2227c44f1f252e161c28e7a83ff460c0ff4a17853e285a5bec53324260d8c7cc4339867218ac8fd4b15870e2c525aec3891cf52756301808093570aec7ef486993ea0c3c00589468caf029404982aa85c319d433e867b0d0a381c0688109014a05fc17041ff90d207fa2cec59d0d56195c4d5859f170916762da85af0b3a2752095c12b221d2c56299838f0a410c962fd84d721f104ae095805106492b8e8c18c2493a307fc4448ee285c314e40ff82e090d309cc129472786220d2470d886888af115c3654327871e40a2192d14913a21c9c355812b115a17ec19282f70b1a04ac571832695d334b408d8de8864b3b141924ae38712445467f43258e4e04ac2fd86850b1a0c9491185fb1846155433e86750a720ba444491790cbd0c9e0d380f51a5a37a4665859f11690c9600b8325064e232a4e8c6ab025612ac4d4c5fb20fd269e6cf80170b1a24665568e831825232e20f841701551c9e0958e890bcb0f8c7c9444b8d4e3d7c2258ade8b131a9c19d85e483c300a400a81e0825704ac0d842af978a2f4a0d8cdbf135236fc15789a682572ba40958ed70d56232c2fe841b082e107c4d781b1095627440ef8727014a0c9c15d8c270262260c3b183570b1219545fc83d312311c9e00b858d1df21c9c05549d195d2106c46581b102563b5c4d7841f082e005c2c68aad0c0e189c43480ab0622431c0b88c26938716a42d5892e936b024c04b84fe8b130aec18e800b0b112686049925e91973b04574486585760c742c4cc27226e36d461b45818d0e10cc34045218d0e328c46445018c3614ec534837285af0cbc19880aa82570aec57482d70c4626bc3038b7d0256138c8a4837685af0aec16b445b8a0205f426542d796fa0b5c35486ab025612a434386ab002e163417b914913a2116c432858088b7137c33d852108b504ae57491e916fa0b5c34386ab002e0bdc25491491342274446584df025610cc5208fa30b11268635582f7133f12a48a48eb0919726bc5b185b50b522ef44e142d785b60b5c3038ae90c4626bc43483110d521aac17b858385762b8a0f1c25303c6095216dc9b505b616ac5b2847916b90b6e4d08479133d0b5e57486ab002e163417b80e9094e17f420d8e8713a226bc16b84e309f2329c37e42d78b1a2ba435582f701d2129c63c8583002e17f474389af0d52232c16b82db1b3a1fcc35582f71d623a942348b148b071aa42c285830fe527460d38de912d222d42d585b51eda2dda4d7c9af0b6a27425e1c30d19aa16d449549d18b5227425d2c4210155246648c918112392df620d8ae883631aac4da8ba50b5606c24dac5b50b52123c4da4b1594e616a454d4b13877e3b3a576d13908261f7a575c2bb063a37146134ae98d5644c2573c4cf1f412b9675e82e895c72f0c1814a01857628041814adf85763d841998a0190720ba20fdc1fb1401) (ReplayFast.packedGroup 6 0x35fe2548a4090671a9c19988331ebd272e2248fd5120d26ae3fc87f70fa63bec65e8ce31356363a076c67b01da206a16fd137184e460c16f42fb8fbe44e451a89ca81ab035417d42df9b6a0b7a2a7c54f1fe20b7a6bdc3290d4e28726adc6750d4a171c68343418bea0d026aac40720252a7e30582f3153d354618789e49a8327bc18789409a6f18745904a1986462862699c5231bd9346e19183571e5e357c8064493994e124c742499b93362a4265cca7d0c0e182437186a510d1329e463830f116d31f64a18bed861e27c25eec3cd18092ee61118c7c976f13cc05545ef9c4e25320fcc3cd18ee101c2f740bda30607e405e42d1a3060b4258ed06306920c0256ec58d0e8a054a565c4811e8105ae496816a845f0264035808f013602748f5801700ce08ba128d003163908be1178bcd04a128ce72a86329423024c8564a0f880e4172121c2431f851f263e491a492cb0e14192496186c2455c78846338c6a18cc055469b8d3607bc2ca8add0f79257e1958a328deb1bd44af842d12c11f2e2ca852b15961f2a37ac429084e2592021c6f5008525ae2fa8201104206f2335cdd3022a35ea0b5ce6d1a623684726816b1d2d0cb605280a7065a19aa2b4c9910c7d0e461cd8568810f360c02080868047008c1c88a1092af255c0f645118d56244c2884413882617ba4abc67b141d24961ba83ec8bc713bc2f18fd31f72339245ec5f71e05063649288bd031a25aa478cd390c222b2c40648bd91e224944ab44cb814a08ac3f7417f82fe0c0a21cc3010fde0cf21ebd0830a2e0f5c262418b831622f21e7c12d09aa10e41e784ca976302a469945698a5215a4893854a975f2edc5d88bae976f2ee468d8bb6924b06240c38b40831724940c588f0855b029404982ac97af3f5c5eb45d38e763b642e943cb879641ba472c8e5098d2f466f681151b41217642e8bed17ba13945e84c378bf6156a612c5f716f52ff62e4913114492f0e1e59044936326cc27389b09723154c2e24a2ba1223e12512c4ab1455266632f841f082e0a0c81689990155233e20491fd1051065e0cb8a250922233a5c7cdf9022a36b2170c53305c1265e6db81131a9d0ae630d8bf90572265a48cc9191b3d20860e2882f16411bae88385c889871bac26147b19c9204646c0456590421ec22b0c5610ac6159475545619c8a15847274b87932e2c842e24b7b97fa17aa5bbcf270ade20a25b7cb6f0412082c70e4b6f9c7a083c70648079e2e201a48cd1911231173e1dc85ce8eb7025405281a4800702dc12f82910eb61c0c3a3800296c739cc2e7c3b10b9d2d862018f8495c32d8c5b08b6f16f51bae3758ae0832702d40c945cf9dd63b842e78e7693cf2d545d186e48f63279c74d47918f621e425b2c79323392cae073837b1c22478a570cd85172129ae13b863e940f3aac72785651d71279e1d88ea48c7b0dec31e8b8a85cb23ec172499d9e5e175a333cf5b1afe1e82261c667171d010e1de884f07121374300899d1b06010c2618e3b010d244e24d8483122527562678f90934f122c28741599ece3f54071815884af01ac0338256934714c43088d969337123c53f48798c0633220d9d0bf0e7642bc13481b28adb14c42b6443b90f210ea37ac38917e10c96300874e859f1394284412f94fa0b3c09788d2859f0c94097849b148904be167812f093317c446a42cf864a126c2e6412f859e04bc44042cf864a126c66a812f864a0b3c50386910d0e126409789d511c104be0a986af0ff21f4c2958265025e3c2a24cd0e311bd0b3e192849909260b3a24cc3250dea1a1c30180810932433a37ac32509be1a1c24d8d2902010c9653e86f5064a470452146f58dea266c1928b809337266c37a832512e2493c52a499b915a0c940a98a4f0d661fe43e987c10a562cac3ea46f594860c9637a832511011bd619286f5184a0c3402a893a8deb30dc4b945f18616231a192c3250d560bd437a899b134617c415489a7051e39f435584a6934f17c48ac49a3864a17c4899499b8dea0c9435582f50be20aa453589730d56279c14584a71cf917c62f886850c0602042f881a110d51bd637a83950be11bd62f88b8710d517c62f8888102a617c4192899b0d221ab437a87ff0df21f3c35582f5184a0a3c710830d0c96251c4d3893f0c0e479c07f8ba30b92368237ac6f512e5266e2f8832519d517c65b285f11336493c4bf499b96ca0c94562488196e623522f8c32502a617c446a86f580aa04022f8c6910d5a1fe43e08bc30fa62ddc4cd432593461bd40a98ae10d560bd42f8832516e60c3435584a7110224fa2f8c6910d5a1fe43c9893911aa0c9452e85f11cc629822b6c39b0ad92b860d386ab05ea317c57084a91bd1317e4b988d5186f015452d4c25861a24aa4d1c6f513463092076c0ef01da40a2612c6f517a71a1466f4a6783de299a37acbd30dea2384612841b156930960a986910d5a20043dd8f7a97a71bd40a98b651d821a4435687f90f820c346668e6712752dce18688b696cb1a440a986ad16e61fe237ac1530d221ab43fc87c116ca29945e986f514b92f4e0a986910d5a1fe43e08bc30bfe20043dd8bc11272235441a8a6296cb054c53286910d5a1fe43e08bc30fa614ac5b24bc394ca46945dec97303aa279a5c9c8b11cd52e167848b2497030c3449b4b798d4a29425bbcef30a56))) (q (q (ReplayFast.packedGroup 6 0x106c00b8545003a04042478473133622a454a401d802e007420d80170d5615142708ffd0b9206ce1798c7a80cf019c14c8dfa827f00a469e40e58a8a36fa033c19f23d9005e03380e5002e2072072c017025e14040338591002e363a033c017025e03941b98f9d00ce36246c740678bee088c639808300fa0f2c0339021104e1fbc4e68633078e17b2072c017025e039409f8ce30d221abc3ff86f906e633ac11183cb0282204c3258311050a430c17f830482830dcc303860d161e363a09fc0171702290a072c017025e1aac2a280e5027e41a41118815189241ac19b83c704a104fe0728017027e050460d86af0fee3bec671812f036638440978a611426290a0d9c12f1c22298a0a0c017027e04bc27b80e4827f005c09780e509b2088c69489bd0ce610e207ec2230871039600b8372807f138c4eb4017807e054c2d480170b1a1514072810105422ab420b841f0c420284111875281cb270c01fc0e50c0a41fc01f40e581ca00fc0a085cb08561aac7659049024246c435782650ff20dd43d48d7f18fa1a6c7ec8d4081cb00fc26e86871e3e039401f86870282172c76082c315e241240e0832d19262314492826481cb10ac765403f807e18142228323063e05040728691027e1abc07e87ff1522352c304860724862a3209fc6911ba207448d287c50ffe1cbc35640fd8c0a0c8c29586af1e161fe43ff81d10f261ea470e80fd027e06cc30386e30dce19e433684e31e6e1b2c577812109a605148b29129152d06ce35787f90fa61ffc2958d4b0baa085c76e82b315322a8209fcabb1a96181c30486e30d4a2ada07ec6af0ffe1be44a1894b1a96202c304894681cb1814191852b125e1acc3ff87d503a2387452a8d4b0c0e18245bc86e2807f3a140a0831f01fa35443488445064614ac2e58f0b0d5e099401f87f90ffe2fb43b783790f821e4c3e987cf0df203940aa8cb90c910396187885b06463df44b68e711c16074c0f79129027a04fc0728961036503f60a08937126a03f449544458856050454a8c1b185a2a0a18fc141085646c42228a9506460c7c54886af0ffe3a143028a2d235e352a222c42b028246c4222879f107a0c8c57890f110c628b4813881f09e613c46ed431f864643c460e866d204e0c7c3714863861e350469f88c6907b10ac26c86ab1d96181436580f51182305a3cfc52b129e24f41918af1128224fc23c8a990d5a0acc3fc8edd1e6e22dc3e98217024217548dd879e888b46c449b8a47149211e435687f916ca234a0a0c1410c0a41fc222480b8646256c35284e30dc62bbc30381851016192a27bc4d3122e37a225cc4d3079a319c338866f098a429463b817d092718844654445828229f4222832310291116215894f18362a5444a8de9156634fc4754141828228844a44141892611142158a7d097224d44fe89eb13e2122c3598d4d0ff20dd43c984f713de3d4c0a08dc48973124c3b7842b088a29f476585f70d661fe43ff87a90df20c3c0aa8e8521fa0dd427b8941085212e41df8f4f1ce2218c68e44f7864643c426984f7176a214c63384f5017e19cc33681230155124e2158a7d107a3b2c26c8ffd0cda19cc79b8123204e05f444344458856106c53e8a191d9510ae6f186d31f961ffc6f184930ff21f048d281d11c3a398c3458265007e181465d822d10021eec3e987a90f26386c55d8a911c4e0de42698a910916239c4908d1f088a138c212842b1c1e131270dcfcb0ff2124c6f184d90c0a1b2c3ff8cbb0f8246940e88e1d0d56386a60bc2f3182d398e2498fcb0ff21f048d281d11bc61ffc3028cbb1296387630287d1a3220a845b6890b0fa2086c03e8607155a105c1f49039014219cc86387630605124e2498a7c9bc7378c7e587ff0df2387440181549c3b124c4a449c78c0e2c3a249ce1d092617dc83f89c69ca70bcc60949c79f961fe43c986ab000e394c5a389c714ee0dec5444e5394ea476c5434af9996a2be48eb4de38a8a3b046f14e3d97da05148804de9879a301474c867b1bd1124e2fb907f107a13647fe866f0ce6124c715c223218620c48a080a09c4f252c5578a911576122c09ccf530272457a70ecc670ce219bc3ce41398272440270dc2f301ea248460b479d98ee439c303879c8c63088c58786310871384619f8077861a01da707c3bf0365383629d88c89c1725e44f687bd15391a6e4f6830f127d150628d83568a5314a434d44358b2a3a421e5c54107950e0e21a8382942f023c50b4e078016055250aca15184d1ece2f987b29bf7467c7ee4de99e463f047de46978d061a5a483c137120d0bfe03482fe97ff383c5ff416789a2059c87f4de38926244268dc3b11909208e40b8f5e8f4f37043718657212219b4040924a83970bcc0e5429f95da44e43ef86a7065236e474691370576309c51a821b10460a7c68d87a704b21b142bc8a009bb7285c05548158446037440a4dd196da37444854dd38d5617126e8c3230436431c6af8a0f201937164f889ed0f5a27ba54cc4791531090e69d831d048644da509ca13196a0c443038a8e89273f2c3fc84931d0a476c8264dc185e60d4a6dfc2f317f936de101827f06a536b618780189b4b314c1048c609b2f0a0c1ab4d859df202841a94d8380d201b426446fb891e1bea2c1c3330b051e56508881683ff1a9c3ca40bd817a07fa57cc60715f1) (ReplayFast.packedGroup 6 0x3ff42f0812b226e08a415d82c310120c74162866d18fe3184174826b046e1d9c3a38da51a1508de095831d18fe19bc33885f7226e089c613833f058a0c5c18c816f02c61b343ce8c9f187a36d414c819b046d17861618db9181626c434289e10b82077c62985d99336261a161d137057626346dc8c27063a0b0c4d886c52132195c2ec80c517ee0d5a161d137044e0aec4c68db9184e0c742f08657058602aa4cdcbd513f5178689b8d150bc2266c01382271b72025c049913716520aec4c68c27063a1b2c82c89b7110e13fa4dbc68503be1a1c0498c93136e31546288c47182a1b3c46049b78d0a1a1c0f589b31b5a30624d9cf591591266e1e6899b0ce226c60138ffc9337309c09886a9057614ec0139137044e263418e84c50d021b1484c8bf71eaa0d5a013c6c718ce1b1c6ae8db9226e089c01380c50555009e18e8c271b72195c09a86c7057626345e38011004e383489b822910122424605899b0b822f3416d499b984e36e418e8657026a004436382bb131a2f1c0138e0d1212302c7ae46578cae34824b2c6ab12c91fbe1df8607105229f2318c53514be1a146f4822314d230145e18827204238a48798e2b0fde18c45e38e0c8fdb1a0c43947858c0614d45dc8bba850314cc2dc86a11f321fb40548281074636a22cfc69f18c6409c341860304fa1e14820859e84fb0c8c4b086030dc6409c4b78a6b012a09f41ab8255100a14524b7c961161525b61758d7a92c33d4440a42d1883203f2160c2bb05a228020f1c5bd0bf627dc2de86a313a228020e1c5f304460a845b681e303860b047154955842e44d24a8c53b17f23c9c6ef494782a648e249ac6370b123dfc055492f844630ea492c1db03b200aa48bc30f118d084e5268a47149208c446941878426082c72c40b9817208ec80c8187052123ee5de8a64822334440888d7091cb16e468348b3803a04ba36acefb0da912f65ec8b0103de26fa157c4bd055e2f2a42ac3a710a922a62708cfc912f0ee445441f98bee07e23cbd0f30cfa3012213c673060d08c623a84e9084e1e5a07ec6851bd214d466e822314be0f2c4139021050643cc3f780fd178e08c23b6c7f90fee1ea477d8af8816715bc8b340638166018a0e9c1d304890026394877908d20fec0048292897b0abc5eb43d5897a3a3a0dcc3d5037112f625e8d9508c23642218c8b30862083c1058d0c8233047444b811919dd016e02d876c918b11ec24089b2916710c42328bc91ad922a61da8df2911b02a47ff44cb899604d4761486391de2d7c7b1485b92a206240c38b16907b1a8c35f4833880e190a2a7c6a70652153c89c481d8712308a40dc4d511c911b633b846c902739141fd8e4a901704ac780442b963e2cb45a08b4d166e10ac5ab45698ad23972404d18311f60c023f4c12b10b91f864fb802b03b62c8a3e2c67b0ffa328a3dcc4d3220d1dbe274876e8f4f002c765479f8a6a2dea3b7c6951a722b0c737432587120c9238ec53518ed1a4e274865889fb255427e85548cb3142488f8d9a8c43487c75d43278c1a1c72076c32701d90e161c2838d1119176e32c85c0833b067441942df863a0b7c3548aea8b2320246038b3a8b0726c44db4501a4fa231a27bcc3316e113ce2c787e922e113c66198a2689132bb427d913881df137c07789cf103511de15d83dc88db19ec33f88b2888b164c22243918b260e42222c42708ee356221cc3bf1fd110ae2448693073613a4614441d9e4e41dc1f841b18d4e06c220cc2bb0666430a209d0e718ee300c5b589a102fa205a1bcc0c501561064155432d8d4e160a18fc46d1d5908766b98a7c83db0cec46541cb801e008a0c1c61d18b61b840c188ca83630ccc3f04045800234a2019c033003a04bc3558545008a163415c81b0808b005c00e80451d4621ca022c0170d560074019841b09c21ee417a872f083640e47608044810b2f9c4b8403383960adc00e801700662e4c00b801d025e00cc0f6821d0bee148c04284e113c61a1c8414033843a007400b86ab0a8a0bd46d9831f0d56077c17a82a90a0a04dc2e48e251cfe083c4b98d33041e00cc1a28da116aa3a5a18fc6ab0a8a17246d98eb2858717645fd4299882617a210ec01d025e17dc00b86ab0a8a0bc469d8bfc83db3f1c592821d1b25074e0f6867b03a506ce2fb84e119ea07b200ec017003a054c161819f0d5606cc14c42c3802e138400e81530d560a64760910d05e612ac0038c78856713842fb90cd11550a666d9801c84a3328c7d8401d803a072e3438873002d055e2708605232a433478f867301cb0c8c2ed8123204e25bc371401d802e13840e580e5003a0d348e98b251cd60bf40df8c9d213500760e5801d0d5615141798c1317f9039600b81cb0d560074072808509c2055c15090c705fa474a0e5c1cb003a002c00b41cb8d5600740e580e483db0f3427641d389c20f3463b8cf30e4e3f120e5c5f7002e1aac7a481ed036606540cd82f3188a388c6c241b38bee3d240f681b30642074c04b81ca83a70c840f685f70142311471141b389c244343398dc106060a9409385f71e9207b46228e231ead019e68d8c8c803b005c20d801d03a628b403385170365074e00b86ab0036467c27085f71ffa3c3c3368fd3036613cc20e83230c661e9a0d9d19f083a10545f7401d8836005c3558545003a17240d98e6a803b)) (q (ReplayFast.packedGroup 6 0x23f40318e4523a20784123870d1c6e0f4c12e8e4707ea3f92031c0b91c9e031471c80bf198a058400a894d01663cca00ac0b91c9e030c6eb80bf198a031471c80ad012e025437f87010e061e1c386801502c608f468c80751c96018c83b8e4307723934328856f08d6102431f835b1c8e172c1fb83c280c700bc02f8e4523a2204c1da804904ce018c7268e411c6e08cc704857d203108ce2a987570c7501d601782dd1c8a47441da80491c9a00e403a8e09045a08cc2a9863b1c6d0b768208e4301660ee47264297876e0eec1d98e431c9a2e0c722416382ca0ff47258e49076e0ecc14b8e42802b1c0438680bf198a00bc0618dd7018a38e4056801502c6057c720879d1b850a5e8208e44811f04dc09d8dc301a60a5a00ac0c51c7202fc66280b91c9e0584380870d011e0052146c8411b85023e4528039045a08cc704889f1c6d00567238015011e391200ac0151c921bfc3bc80b91c9e02fc662805f0186375c0628e3901260fd4599839f04ce11842af8e411c960b7436f84211235023e00a87050e861c0438681610172393c0618dd7017e33140628e39068e023c2828421032629fc146908720ee390a1a3cf331706194472183ff14fd023e72480b9011e393a14cc54502d1023e8b380b314e615ec36089a508fe26b200ac0b91c9e030c6eb80bf198a031471c808f18b20ff411e8d1907f2186472383471c96145c82080b3082215dc4d08015053205a230cc0c51c7202fc66280c31bae02e472783fd047a346479383f8868f030c6eb80b91c9e0ff405680c51c7202fc66281610e0a1d0c37f8abd04c209747208e37068e063c2bec13b05fa370a1a3c0c51c72030c1a38dd6847b1c04386823d108d0ff60b281631c961fd472043f99c8a1c143a181610172393c0618dd7017e33140628e39015a024c1fc83f51026391c28b87f5186239046e1834520f10fe637f805f04ce39043fa8e4b00123ba46c041618186375c04986ee817302fc662802f0186375c05681610172392c1fc91d107fa01646e7811b178a34621fec3f91c8a0ff405c8e4b018a38e413180bf198a017c0618dd7015a1bfc3a4871702be370a1fcc79f1c9202e4725851702c2390c0628e3904c602fc662802f0186375c04b8093208e203c1d1857d1e4e26842af835b095a391c36683f910ae0f046e1878d0f1e1d243d28715129a18641ffc28b210d02e60618dd702ca02fc66283ff015a031471c826302c2390c44c870301261fec8e880b91e26425c1168f80901f030c04b80932096373a3fdcdd717521bbe6e7811b0ddd1e7e0b08e43018a38e413180bf198a00bc02f80c31bae02b41db811f0dfe1e7c72583ff02ca1c5a3cfc0ad017e33140618dd702c2390c01783b7023e1c0438687491b8604ec03947498e021c3437f80c51c7202fc662802f00be030c6eb80ad0e92099c720879d80ea08cc3b3c2fd1c6d1d260498095011e0fe472384c1110e28420b0c0c51c72098c05f8cc5005e017c0618dd7015a41dc72283fd0e9239241d9811f0dfe058438b4749a0ee39141fe80c51c72098c05f8cc5005e017c0618dd7015a024c3a488991fca1c0c38680b903c23e7c02b8dcf0ddf3ba468c41e1805e3ccc2a986ef03c21d5e11680748173017c38b87571fca1c340178e390dd2382405c8f9e8e93030c6eb816182be05846e188391b011bbe655883f1a3106f60de86ee8e8f308436545918a561642367c09f1d711a8e09689448caf04ac69a46438366002a318c1811235185e35185bd18d10c6e1ca81a101c6203c18d8af70c2e179474484a310a9185e30186850d96185c29983e30aa9185e071880f0342180c1ca86170aaa19d433e89211f9e332c3048631217a027a318c67518d2001c25589230b3a3bc230bc6030d0a488a2f3c9211246332c0488fce8bc3190c519863e8bb33d4431842ff8436095206ed0c304462a3c74c80dd079619e41829141081a2fbc78c82fe896f17e486182230cfa2dea218c60304461e7a1efc00b218e052469443c7816a1d221cbcffd14f90c6e49d83199da629c218bc43116dd0b0e1af8ca915e601ca070c67b0cfa0382082c47b08ea237a009c01302090a668148e7a84d712b427c4229801604466139137044e0aec4c68db9063a009c32385f3196608dc11483bf0bce09ac14c8319062e0a9477c8763026205e418d812b1d82106c0888e1313663f2c3fd84b71a81044607a81df058a0e5c1618dcd0222329a1cbcc551baa35f468b86cb165e0f7c661431b804e0a6489b8227184e0c742f982290bce0c5c15d898d1df204c4659831904d636e411b81df0c8e302c2ec831b058638d41cb8bc110b90e5e07a89231a2d0c6e6238d8c862f0e941ab42c38b960b1418b82c2863326344c18ba5072d0c5e13783ff06361b3c30b42c398a2363214cc3c7045109ae89b8229004e089c15d898d184e0c7409383c71eae066c0554229804e0aec4c68c27063a08a4093826b0c3e311477c8fba84d7009c11485f31e9217a2114d13704520aec0138bf91012309c18e826b0cde19d41748c671b6909ae01385f30bd2009c18e826b004e0c7430f9137044e309c3b1865506ad09ae15280c306ad08de01385f31b7214d411b85e90ca2229a11bc843004f009c61c85e102560b0c0138db9181617040ef823718a63ff211bcdb903be302c16185c1004e) (q (ReplayFast.packedGroup 6 0xbc68c8061019200c405a80590e021c341f3803a819302d4030802f1a32390c01e80631c8e02c472283f506c2145c064870100b103263b08789005e346401e80631c8e0f041c084ad0a8a05a427c40b988b613e2058c015005e017e207851708460e8c823805f09a62dc46ba84a0811f0a4c23487330f06413a039c0d9107501be0178d1902e605e405c8dd680c731640dc4037805e346401b80610591017e823840f18ea13ea024c5231bae0184282851703220594725403b907e3312017c05f1c8a100c017805f07463912017c05f1c8a0124017803b00c60db488c8992806b00d408f405f8092390c0178e490076018c2828061075a017c21f84d708b2035c0378d8108ca2ecc3d187790e52002459980cd1c960a34723406f80c6017c26b8049005e116406b843f1c860d7472483ad00c228fc6eb839d0191017e01d805f198a01bc14c8d8080df00bc72480491c860eb4037405f805e39240248e43075a017c6c0806f88ca29ca02fc063009201bc20d84d9005e392472183ad00c2017c72383f1015e0fd430085f7114205a42af826680bf00bc72480491c860eb4031806117521bfc3bc8b351c96146c0c08dd7011e0d1a024c02f1c92018483b8e4507ce33140248e47048e05fa024d0771c8a00bc72483b3005e00ec1f38cc520ee39140248e4900c22ea437f87050e521d0c3b9805f087e03e406880d31b02370c23280cc80bf00bc724803b00c614140308bb3093a360423080d1147e392c4208dc31906375a017c06300e603cc0178e430092115479a84d90c021072017c109002a018c0798cc5005e02bc02f80730a0a018462c85230a3a145c2018dd71c9605940a38e4707ee0d7c09d8dc300d205340c9815f0f161e3c381871501621c820afc33f1c8e00ec62c83c1095a324c0bd8e41068a38e483282ac829b02bc017813b1b8601a40b28061002a31643a0873f0e7a1c0c386917701631d2c4a680b104b60a1c72680ab120638e209dc13b0585051e79380728213018c62c908481e70054031803b18b24214776407380e6390c01d83e7198a115402480630a2e392c2918dd70a3a018465780f307a6370c60f8e47027612c445c407380c6148c6eb85171c96059405a88131c8a141403083b1006a016437f87050e0600243a18d81032603445b3810911fe20b42c48e410e360c54480403b80e6390c01d8cc5029a375c0a58dc302be018c09b850500c2316401a80b503221d043818059076e34047244073807633140318c5907de020201dc1471bae00ec721806318b201cc72483e5210501ce09b802f015e31641f280731e2a1c44725874310c1051e09b81471b860b7451f8d8085bb0be401780af0e1601ca0b0ce4f04c638e201dc0af00c60d6c72481611b0200ec09b850500c2148c16e416186b6392403181370a0a01840688ff11c96148c6eb816503221d04381816117510d6e09b8347807601841db82c885f31cd48a742dd9bae40fc66942c9975202bc838429981a21da202ec06100ba2ea42a3892d1f5e331214bc92d07de2ffa031c063094639240318904852b0f9c66242678986027c727424788c211947258bc51b0108f66b28700829f018427c87071c9503267f88e4a80c7018c0648e4503c2053a119c23b0bdd053e62c8cd10cee19fc3f940c980c60e0c72480c91c8629040a740c98192375c0318e49087e01841e983891c8e0d8411983b302d20e743188e4a82ff0ecc0bf423387a6391c1c480c91bae018c724843f1b020ecc232836100c205a41ce8b330ef6392c3bf84ad080a13fc795817d019a370a064c063019207861f2907e82ff371c5d440c99c9201847218a411e42322c51f8e4b1b8636042318f2d1669018e26e843f00c2115472180350192018c72291d11d5e1ddc3848ba900b2331405b90811c71018e20180628193390c00a8c591bae03241dc91d11c9a100c929414f9e2639141d68a7308ca11846c08e4b0302162a064c0b5006a018402c87010ec23abc1bf8e4506b63c4a030c0c91bae01840bf40639d82175a030c0c91bae00542918061034a31640b98d81022634640a790611d6d01860648dd70a460184662802f015e005409b806308460fcc2018401080e13847228e471c9e01cc1b0870f0e161df43c38b09078639342e5800b03421baa031c13700c2331401780af00be03246eb864700c62e2432e8e4f1c72098c0f080710e161c4c3798295067e3edc58c815d0592392a0f0c22d047622a470440639c9a018c1dc83b51c86047683b8e4480c704dc0308cc5005e02bc62c84e100e61c3c381806320ca38e2059c0f501e2035c22c406187d603246eb806102a202ca030c0c91bae005403081a50a4639243d8811d03c23462030c3e71c8603246eb815d02e205dc0ba81731b86392c7208d8100c2044c68c90811c720f6405b82611c8e0d7c1fb8719195107860208f3082ff39243d8811d147e34620b1c0d101ed032606481851b9e058c0bf81850ddd058e0c288391b9d058606880f71c8600bc8e88f271e2620e47238c331b8604dc16140c9830a046c68c8dcf05762d9a062ce4105f238da047c143011d02e60648dc281673164365408f811e3462056c299070101d6095803280c73ccc5f94015815a316406280bf018638e46628dd700be00bc05c8e4f02c2005444d8059129a38240b182971e66) (ReplayFast.packedGroup 6 0x2abc0628a91174e172c0688e070342252c09e8aa081d734fc47340e1872a034206dc4d321b6034206bc4d3204903465628aa1018a2a4423c88510ff21e4c5c58a7e819f10a43b640cd94fa054c13240c98a560b2a063c111003903160638ac506ca0312063cf51018b13743438f1f02a902d67f38b20815b00d4473408d8c1606da020c04101a6052c0784035904a00d4047862311c6023446b88bf0b42181c19c841b0ca2232c46f889d067611cc6f288db09c60e6c3cd408d806a2094047862311c6181c474868d0119023e19c81ed23f5023601a86a7104a0ce40c18a7d0a6223a4095808d0d5e1ffc3e7856b03d20bdc0d8408d806a1a9c4128339030629f446b8ed711c614c43ef860710fa236a01ac08d104a023c474803311c228c401a88e311a622fc17981ef1b6e002201ac825011e23a401988e11462238c46980ad05e204bc30e81f7119e208445f81ef0069023e04685fd104a217c047841711ae238c46988bf1aee07bc2d08e3f11b60ea41cd8186811f234c41285fd10be238c45f886303de002417686511ec6107c20b8a1a811b17f4412808f0ca6023446980b510be3d8c47188bf10c607bc004834905d902d604688d3104a23a401988e1146222fc3b882f311c602c60f78008811f023404740ad806604bc47089dd07a63aea047c8d30bfa209474388e3117e35dc0f7800905e6351c44e907f09450236412808d054a0bea046c8d516e61f5c2f8408b94fa123445f408986220c4c56988d280e7235c04488df00e6238425185b91139022646c808911c2236c46b88bf0b5a1a0c26c8f1f0a0218f2044c69f0fe216e42998d6b0c022bdc0de8f9880e7236434f866711ce16ec3118aad1ec60c8c24c4071849a1754188895480df054c03788d5189217c2037c61b155a22a4653406992ce0e6c4ae406588520562017c02f13b5018626a86a280bf182414787e280bb043c5d19249098d016602c913103be172417b8e2480b344cc47d8059051e456202cd1310552172417b8e7e806300c4567404989de3e5414186e4807b35bc08a8dca8077343c1078d26806f2b3c665840b1a5900c64268a06805f183430589d2802b02640be80e10055002601a80091bae00bc00a804907460db401b80311c9605dc28d805f007a069201bc03500920e8c1b683a90076390c0048dd7005e00541dc83b71c9a3924291842307da00da018c049005e346401880091bae018462c8059175233141f483eb100a0b9c02e405994e6018c72383f70076390c1af802f1a3200c403086ff0e021e1c3b08381078215142758169120101262018034807741dc01ac03b006a00246eb8173002a3b1c0d1403b8012375c01a8173009220ec03980db021a148c0048dd7002a00ec0d540499c9200246eb803502e600bc62c810d08da20f406780e8807b392401780cf120900ee2a7881b029d00d66c08e4500c6391c0178d1900c200c401d803d006a2cca01ec03b007a00bc68c80311b02031c0318e471c8a0d841fa80091bae019403083b3076a39247268b891c9e0124725816d052640ec3958733035e1e243c183c30742172c8e786130eba02dc0578e39198a090483140498012375c62c925d1e3500ee01e8d8100c6391c72283f50012375c23484651c9639240bb851900920e6c1da8f1b1e42246c7268647095a1b345c4803b1e22393c5ed878c809339140048dd700c6391c0308f21095a0f9c7888cc50f161c0c5d4403d805e34640188d81018e018c7238e4506c20fd40048dd700c2390c8e8808f007a392c23281771c921464790891b095a3c443c58775015900f601e904f006b1dfc3c18f2b0e1202244864009805e346401a8cc5107e1c34004403598b20fac7d440098012018c723803507ee059403280b51fc900de2dd84a0801300dc7218c5900120ee48e88e4d08060ea42b785731c9e0dbc13782690189002601b8071011600bc68c8e43007a00d403080590e0a1d0c0048e451e260db4034804911260c62034ca2709450026030802f1a3200f404580590dfe096c0318e4707ee00541c988a10012157c6c080691c7201bc04684070caa20cc2f08168811b393c2b0860f1c9a00ec53f406f80c6391c0bc8b3900dd01c67218035005e34640308e490a0e11041db88f70a0623ca034c01504c209741318e411c6e393c035902c807719743288160806f00d40b2802f1a32018401b803b1b02031c0348a3b0e561cb479587230e821c14038825b0116045c669818f1c92141419f803100ae03ac144843f1c7212ac7fb8d8a80e300d401d8d8100d200bc68c80c700c6391c1fb816500ca018405a875c80d311a408e403b806e018c723803507ee0594032806118b200ec6e1817900e212b46da8069078e141466f4071a0ee391401d8dc300e2018c72380b5006a0fdc0b280651fca1e24788407182f201a6034801504b602ac2038e4f04de09a43b38e40807702d40178d19006200dc0318e47006a0fdc0b2806500c212c439b8b310e721cd4388808d0e7a096c0c7833f051238e47fb82a7052e08b40388cc4806f00bc68c8143052900d601d8e4900c6391c0178d19006e390c01e844106be0edc11e8034806f00ec72480370766047201bc02f1a320f9c6628143006d00ee01d8e4b0162474472584050a2e0054211803b016239141f18c59076a40e4726403b9c96))))) (q (q (q (ReplayFast.packedGroup 6 0x474c2778af11cba0162056caf1234602b4446884a815b030427784cf0dca1b9c33b8277098a1034056408b80a22bc427784cf0116132426286770dca01247ca82fd025a411447c863e811713bc04586e71f2a19dc5b483350749022e0288685099e103404585dc815b468c2778763180233945b4408b899e38c427789910c6a2bc40978ed480e738041d88df880833c741a58cb0806b022447086010d0a405c01a88d9039e235a01ac08b008200d403988d700823d4445b868511b202b44748ff30ff220043c987bb019623747b3830f118e3c7c26c88df028a269a01acf51116e1a1401a80cb89a6032a01ac8e3008202b406688e919d21fe43c9808b1ea222dc46c803511ba272c7b38375061e231c2e38ebb06350336020869f01163d44342803518c609f465340cb9e3e245a045c08911c23d44440408981120102038c0e11db9010604580e511ce23ac474868b117e46843fb8efb00e2238403784dd071218043a78f510082033446e88db01963e9c08387ee819b10cc2638bf10cca228a065c8db0116039447388eb11d21a2c45f91a10ff21ea446e87311de9010607288e7011623a403888e1026201bc1c488eb0d1622fc8d087f71df61fe43d485b109c6144c7fa860714fa20a402083bf11ba3bd446d408b91d6236c03780e511ce032c470808b019a237c09e88e2819722fc03780e511ce23ac0658a7d0286238c10385490e622e6c1ba8e148197039447388bf0b4e23ac46d869500de182c29580cb1676138c58987308287039447388bf0b4e23ac46d86950286237c5cd91731e8e181c7c18bf5087223720a1c8af01ca239c45f85a70a8a23ac2fb860514fa01f45a4413da2e61a4a037c8eb027a23a403888e10c021a14781806e827b236c46c88d7039e04f4470837b028615343e3414391d60394473806f11ae04f447088d90d0613646638396827b23ac0378601115d039647580e5027a2384028806e827b01bc0388d4711d1039663280e511d1041630d895081cb01c44d488e080df039446c88db020a1b345cd88df11ae128c6268801027a23a40388f7723be2384471858d00de2b7209ec6f71ee6238a072c8d911b6041434a86cd1736237c47380e511c2235c7a2865911d2033447140e591ce1b345cd88d911be1e8446b40cd8a6616e446b88db16ba39ec46c8375072a237c251889d1e7a23aa045c49f0116238c048c5b91d29022e46d869511ae33fc2198731064d022603888e901ca220403887ed11d101c6355808900e2022435588b30122238c53e808b11ce3b5c475868b11ae30b40a1408b811222cc0a5808b118e03340448a7d02a60532045c0891166052c355822d0116033606688ea811302244758033083204f2044c0c70d5602220a5c5a30d5629f40a588eb0116053630289f882971aac04888e300e229f4412858906522bb449a88db142e22fc347848d118d0226044808a8083214c2198bf100822daa072c8d70d0603944718073117e16b405684dd1e3e231c145864d0fca1f048d38e1f14f90396056869f0d0603944638f050da6237c33388d881cb02b434f822d01ca237c33388d91b32075c53e40e58a8a02b426c88db0d3240d42fb8a7d0c1201f41c840cd819a1a0c60588d51bc22dca066c33305761a9c53e8545104a23a4048815311c63df406687df226e181c10b87c903a201f4072829e819b23a404888e3019a181c46a83331efa239c0a98a7d10d62dcc7af82170f923b6c0e887d30fca2e12038c8e9116601c4475814785ee0cb2066c8b30666490a038c8e914fa14ac45981530d163f2c06687f90fee1f4c77d80710c16239c46b837b02873b0446c409194fa14ac47488b3028637dc3fc87f70fa63bec04888eb0c2201c2048ca7d0a56054c3468f0b03a212640568b3f01220a1410b9022828723a453e852b116637dc3fc87d3028e23ac3ef86070285051e4748df70ff21f4c53e852b116618440a1ce810ba9022e474868b118e022c474813d8be2031c46a408991d223540448825006637a4095880b0cae23747e5860709ce1fdc5878a6911be3bec471866f183a30d4473413b886a449c6dd413191ae120c46d411f92522d541ab40a181420b5c097411d8bbe197a08bc90f0aad042615d8ae480630bbc01840f98ac23e2a078cacf13760e6c4d640e1837e0382000c4d31f260002011cd39158623d2000c0010bfa134c011400189a617f4876800080fb1404470400180fa107c20b800101420c02000c07d01f217f400080f106e503e62fe84d3079a255c67085ed0262124a011c00f2336008a078c12d084e28e203ec4d30bfa01f41e6800101e21b2c0518673130619cc761822500d6232a078c4c1014503861159063196d01f62fe84d30d9619c426984c50cb619b4339806b0836232c091891a800303842fe84d30d9619c42768f9310fe37a43938ee70002086c4654001800219cc43f85fd04aa0c0403e841705ae0284075c12f19cd038607085fd09a613041e286cb0ce6260c1818307083e4042018c031001103862698d831bd2028c26985fd1b45036e305859081a3039c52340c58d563d72031c0db155e03440628a911ea2252c0318adb0d1603aa031c0f101a2038453e8785130a076429a8c050bea1aac7ce8419159a2b8c52a81ef00c60bbc079c32312c103c60688f5102a903860708abb01b6) (ReplayFast.packedGroup 6 0x104300864103be0214118801903aa47ba085c68319be00ec011803502861204109813b1ee2042c5b380f500261f6c7b5810d069e1d6c0fe8b6e821b120437881eb17ce06245a9410b8076008c01a81430902084c09d8f710216093402d838317d20d3c797804107460e2438f83d503be083c717410b85a6042c0868cb1004a2424052871f03fa358a126c0f5007600d40a1848100b6010438f89968427441c27084dd01ea052c3dc80351ee2084c5d18f2100b5084e07a803500763dc4109869f13ce010402d421381ea00d40a184810e3e353c06682130499093e4948ba30a4908fe1ca81de8463344c48e88c0844b07143b88252842710b448386f4838f04ec01d80231ee20d3c3ad8f2f03fa0e8c18b413b838e1b4c09d82da838f04ec49581c7007600d4462813b044a03d47b8803512e2050c07f818919ee24a468441c7806a04ec11280f500763dc40e3897712e224ac07f884919ee138c49484d90a49071e01a803b08f625da0b6c24f100904ee3418f5110e625fa042c1df19ee344c07f8084807700ec4bc4119892e20d2068ca7f051627a2065c05b069e032a066c8d301a224da065c11916dd014e10281c71cc900ee01a805514e5008e7b88aa70196008c0668a488047032c0118aa71ee200ec4b88975042600d201dc0cb00462a9c7b8803500a6050c5bf803b0162038e02a8a4480770804009803a80a72a9c7b8804f02761b0c02985bd0196163435f86750cf22a9c78e8f7101622bfc49b8d5109d20a842ff887f01c629f43b788f114f104ee36180530b7a032c5538f1d1ee22a0c52c8ac9073607bc294816d13f9014e0298f71148a04f44b84053806a3dc478e8aa70d7e19e401180cb00a604ea066c0cd12f1014e1188213154a014c4bc421381fe084a118ca8312ea014e02980b106222e5a09dc0cb154e3dc409d8a5484270e6c24286d11b622d9c6a2403b8eaa1dc401d413b819a2612073c353047e0c02071c1c3106229a481990c281972a9c53d813d1301008e5538f1d0046032c1348ad1151a038c0738b7f028600d41188d790439039e0118aa704d2332a071c023154e09a457f8cca8197008c5538a9c80471afc0718677207a008c1098f71154e013c00481ef12ed008e0118f1d042626240f78aa71ee2032a011c2130d7e008c09d80e7006a11ec07f80b117323672073cb7f01ce24aa09dc02316fe24fc073c0e70069008e21f82130d7e1b0c2c686750cee2a9c78e8f710d0609bc0a1897903de09f42de847d14e62a6c1bd813b004629f42f98281105e2f8a140ce5b082613e209dca9b22de04ec3088c6714f909f61378aa1028610fc35f86771e3a11f432c84e322de1ee44f6830f21b224fa137c2131ee2050c23a84e9006a03fc6928eb084d31afc33b80e32079084e35f80e30cee40f41348aa71e3a3dc449b8a5914a22dfc57f8a550c1a084a134cf7101a200d2132c4f7074509862e485c50c362e1a044c08922920e54288408994fa0adc369808904ca0f6c1308265011227b424388cd08de2342044c5450112126c0b4426584ca4522133c6a71ec20ccc7af8df102fa1e5437142658d56106c0db426184c2054c35582b7236a01242398433148233fc1ba85cd075e32944894261922a173212ec51f1c61096e37486b9179909362409206848f29f40a991a4848715d43aa40b395ee04fa021c38900863dac02380b2847b04ac35740878002137427880430712021a02fc59b00bd02ce059845e82971a0c78240f38bb203cc0a541bd82b206f200fc5bd003d07de14781f68457125c2488a88844b25dc073892a840f069c45a8073912e01ca0fdc1b1140907de2e5894683db01ac81041e98b4619220ebc59913e5073e29f81fa837b14cc47241b780c62b620d8c62f17f506be23c8ad68347124459540038416000a049c093142d064e088886483230c7489b8c270222090c7e19063044a049c1bc418f90e6061e7a88a7882b316e40ac417f82563f2a09ac76b026905ee11f8d550cbd04765d88645131a04720bcce551ea203f20bbc3c9160d007e55684070542464430181a1083e2bdc79287e10bca03d4701867b0cfa266400f416d982623bc0044165a43a1c940b0c9c714f901963c987a900c9057e2db82b882b32bdc140414f86222b4a0a6c1ef05da00220a5c1a105a1050e4be8a77027b015401a4131a1261b3a087c29b05fd041e19186a50dc618b451182bb01cb486c500402f93b600bc22340e189ba38c2066c1ef01970024027c7711b6d0126027804912d2032c21984a6819701247c3863909de32b48d18b6902f6221a027d1a300923e1c31c8887009213bc2678cad02f6132434181b88093178c02789d5099e106c20a80490cee19b41eb4049809218fc7ca40ad99220ec4644404f89de37c4027408b85ee0b92027c04f011602b40ba804f2346402a045cfb309de133c0458f94815b013c7d984ef099e1b94045c67701461312027c08b015a030c2778cb115e21b9c372867716d205c48d18633025e133c262804f021e0efc303816913c216fc06582f11acd032e56788ed16222bec29e8feb0ba502b604580ad09de032c04a8097017603342f18568819b133c0668f95219a18145788058819b2bc431f8abf00b1032e0ba8af1234613bc0658c01081a18540d140cb82ea022c0568af11f2a19dc5b482fd0346)) (q (ReplayFast.packedGroup 6 0x74c43541f382861a140f888010f76297c0f9847722dd07ce284814283e308f4347812b0d6602240f8868d153a345420c919283e304ac7e58cfb0479035634280d483d733c401a41d58da612aa0e3d2511d3d06ce1c58ca283330f4401a40ef80a23e4c0778266831b063456741758eaa08920b6c69d0f222e2a0b5c6b9115505662a2887e82a3127c00c41359abe47b208fc05110d503fe315829b0cbd03e633c8edd19f21a94191863f0dce260c92540cd826a309a05dc04504522852017c02f16e9013e0ac8278805f40144e040038296361c4c5802f06aa0c441ac8003003211cc8e290931232013c05d80e7006902ee8e28d87005e0d643b8892d04960332027c7710012158c1068985006a163c5ac819912fd00be001801908e6361c8e290931232013c05d854706a62614188802f006a039c2cc897481cf263c4ec89b9138a03fc16684e90cd22e5205dc0190d06000c05d824b0d96147c066d07f1b1502ee8e28d87009e1af433a8919125a341c057c9c9130900be00c825d1391000e00c80f9015e02ec001802f02ea148c0d2402f815e47146c3804f01f2262c1a99081049209040b54003815e000c8e28d87009e03e48498683123205440b69103125a00bc09840af9b0e262c8e2804f01f20cfc116801919b202bc1a68d6701ce127c0cf80f5019a34c2073c33f045a24648e28d87009e336405780031b16366407340af815e00242a38e7f04be0a440f9875881f3361c4c58bd10069039e849809f16c203e2001c003238a361c02786bd0cf2262c01a8bd1069a359c4c780e71259000e8e28d87009e0024116833f0a8e39fc4c789b9000603fc08f8da08333027c141843082ef182456a40c18d4e1a7c17990f10cda0d541a980b10182134c0cc40c182ee0d541a980c10cf206cc33c80e70d3e356a0bbc0b10cda3d940bb80b10d4a1a9c027835306aa43c434f866d0d92176c0cc89e11252359a0ccc29d0c9e1b9c27a901482ef1a9c34f8a570d4e071a058c6a50d4e013c1a9835521e21a7c0588199125240bc0bb89e10b82359c52b81c7803a293a0d9c2ab04e20c020bbc39501631a94353804f00120d4c142869f0d1206cc27186e70c0e05dc0e38c1303aa02c42388ea9160902c605889c517ca16c475440b1816226142cb8ea883ab071c35386a5009e06cc1aa8c130d4e1a9434f800902ee00740c2892903aa1674609869f0d4a171c0708a2483ab27842e08d6715fa0c2457a41c78d4e1a9434f804f001206cc0bb835309c61b9c13b83550182419c155861d0112054c3a84177959e12f40bb84e5031906ce34f81d5130e1a94353869f009e00240ea8355030a06cc0e381ef14ad075635386a506aa06140d98b270285071e34f86a5159e050c1848aaa8367013c54e800912f207bc524418d95f602c44dd418ba04e260c81540458b121f7c194913915da44dc08888170126112a020c4e1008a474a01dc0f5034e00ec02041898b3648da0bfc75b1ff5056e30081f081ef0fbc8cc815b01a603da0b8ce8b1d49059e456894e8277087c3e2412d80a21a146138237063a0f7c2fd90c702e2201a086c11114f9042e0d0800a81df3d8425d8df081c72c6c73540d18ae22222042d19100d501d63d68ef702420efc3cb406d845a00cc042822900da01d474e408580ea01b47644075810a01d418780c7003a05fc3fc87c1045a1514085408580ea0074116822880eb021406885a300ea3b0403140d180da01d4505822d00160344355871f1a6a0c4407180ef06060aec17a40ef845a01d40a1806d1416002c068812123261eb475640e380da01d4505822d0016034438f84f90d56267a068c433079e04b441580ef204101d6068807500da0c3c116854501c6253c0bf87f90f820444085c1eb048d038e03a822d0452034603a830b00da050c187822d127229bc52e80cb82fe21ac0d982bb063d01d6355806d003a08b418587991d4247e4937868b0b52355c356406d80ea050c8a4806d045a21ac35988010f761ffc37c86ab00661a9c0ff8333013b06dc03dc64900f61422042c22d06e501b60a1801d025601b487486b280db1aac00e812b00da06dc3ef86070ff21ffc3e087d30df248ec6de80851a2a027468e8980813b00743ef86070d5601b40db87ff0df208e46de408594fa223c123406d803a050c09587df0c0e32cc53e852b21d21acc3ea87f90fa608d2035c06b00da026c04e889080fb3fbc12c405d99ce005c66740419246340a01dc18d031500b6772820d1cad008e709807d031207aa00cc019072a00b401180351ee200ec00c84d9049e016c1a7813b042608fc3418041183a0214071402d8426006411f802309b2017407a8f6b1ee200ec127803502761a0c02086f1069e30740428a4513ca1214016408581fe01540688d6c80bb3dc400c84d9049e084c11f80350276067c37883950083015436e89e88033008c7b88019174600d4109813b0d06010402d834b00ba40d430081df0196337c3ad8c2b040622742b88f6280bb1b2427084d314221452020c04109c2137407a40419f7e1a0c66f821303be00ec7b880191746050c01a813b1866004c0e3810c80331a0c66f8018805b084c011803502763dc41a78f8916de071401640198046042c2698f710076017401a81430902084c09d868302ce03d402d8ffd206a3b9c1a5875b1e5e) (ReplayFast.packedGroup 6 0x2592051c093001e007c35383290576048c012896e8133054c53e80f11e862792049c0451156003c34280bb1fc5011619180c0801f0264049800f0016011400786ab05e60aca04cc157001d024e19186ab001e189c022c045001e44e404981950fbe066c41140938126003c3ef913906522bb43c08097140605f467640938452003a010d18f0c0a095a007c04d0126003c0108323102a02645168a0f01f1026640f89ae812f09dc6cb4021801e025c1508aad0bfe03fc191875323da04d45fb400f801e0074488400f801e008404c9139065205fc1ab40998fbe003c4614021801e013404c8488801f024c04b80a30042003c0f2841b230a08ba051c5890fbe249c89c83290a81024e026809303260292049c0a30c6e257c191895b21e2024c5db40a38146029635286ab0b55028e0268ed72272041c51a80cd053d028601a81190285025e6e98bbf06463df2045c6e3083e286a034c5c91935013619190f1097e012435580c1009a1b8c179812b022244dc15d82c115be0224072821f01a215e434384a5193501360608a1c80771aac1b840318b7a00c400c885880633ed402884dd094500b6016805101fa000427c402d81d6007c301802d0aae2e84018803b16fa19e435086a920ee0bbc097898d0b0a18942ef8547130d00ee016803101d6180c2ab80fd003e014427e803b025e01340348a09011605ec1f0830081170bbc250800716062b3a034c60301d6045c2ab817b104d013600f803b01d6180c01681171742155c07e80b3009a0cf41f3810e809b0264810811c807703ac0168ba10c0603f400f80510d0a0aec01d806914120d9c1b48dd905b20b5445684a1009901a619882bb1d1a180c07581171742155c00f80510d0a249403483070252037c06c80d3141a05c415183e704a901a6075860302f6155a026c1a7033100ee15d80eb0c0600b42ab80fd02f60c02018c0eb13ee00c410082bb101100c630180eb022e2e844fb803122960714180882706c6161a018c0eb0c06155c5d089f7003e01443428e8d05761aa40129143162a1fac06f81a106063e5c6ba803a805b22b433e80310602086c29985370cea19ec07e80eb003e1a140e4804d005a078c1be404d803e04bc0008108805b007c1d380eb13ee01443018acf009a076c2ae8375071e10ac2508007061a24cc034802c809b2b3c1d3804d15ce0ba442e82ef014a119c7e64031915a028c07e801f00622ec40508051014e025c0d586851a5202a429986750cfa19ec07589f70c0607240c182f7011636d4183817b125a22d46f587e91bd9060e299867501d6014430186bb0c2e114487b817b012e19d407586bb0d0a14cc33d80a903920144053801f035614dc30b83a708a2060c1038073080e22ec5b185cf041a0ed4728418392ea2b8401a885b1bb9028633e85330cea19ec07589f7003e01443018cc9099a20e430b808a806319f429986750d0a0eac29980fd0cfa19144c6867501d6007c301865f054609cc16b80a106fa00c207ec0eb0c0603fc07e867d0cea26340c186e5066e232a0c1c98d0c0603ac07f8983119503f60758ba10d0a0f8c69440ef8cbe1b8c7fc86e081d703ac3428651037220a2047c651011d03ae07580fd03e206842db801f01de26aa07ec01f0b7a0684673407180e225ca075c1a1003e03ac72a80fc81d716f400f81a101d5060652b81ef130d05c60d481ea825b1fdc77d87f90fa6363c6718fdf1979047e1518da6803f04b400f8e53023e09ec8c883211195047e30182a104aa1a147d440f180a221a206bc4a3003103567a88ccc814b0bbc0c6407194ce290a00ac01500a248b400a807100b600dc028800709420dc40a98a8080e301c402d8015006e17ec02884fd245a001c25082f31d663a940a980f102a61684567405b80a200dc342800b142a016a03dc2a70cbd01c60ee8a30802b005402dc037023d00562fd807b002a19d42ab80370cf201c200ac5fb19920c8c02d80510bf601ec2278387071e1a1437186e50c5213ec0c08f291c0a14e422b801480f7016c2de85510b6e2e44529405b8bf61a14918805a808f011c794405b8bf6014401b805b1a0a01ec3148edd0cf206b203dc0370bf6014402d8d050646415a01bc037071200dc69b85351caa30dc7f380471882089c33b8182806f14d403d8c37115239d401b407b87a62ae201bc07b00a2286401b407b9caa187465f8051094100de02881ff1caa187465f82ef1a6e28c410280091572102401b8acf000e05c201bce550c3a32fc0288f51000e00da037c1171fcd00de69b8e55146201440ff82051572102430e86ab05de00247528eb50ace00da02dc0a501520cac315924a804b180483f8024805338ec42785330d0a1ff43e28d430a410096012888b072a1aac003802500c6050c35481f110021eec3ff86f902560ccc03d40258a661804012806f072a050c35584a1000e1aa40f888010f763b14014805b1ea20352014c685030a142c06b916e804b0e5435584a1000e04ac0128fe11d65009634281d3004a00a415e80d70879074e0f88801072a050c0e9887710e22254626886c83a716dc031839502861aac25080070c0214cc34286a903e21fe43c981f30552074c2ad896506ea0e341c288c907ba10948b784f908863a3c4ca89ea83a70e540a186ab000e07c440087bb0aa6074c8b7850883a7))) (q (q (ReplayFast.packedGroup 6 0x1c603f80490d06488449d404f8092013c00c84a300fe41fa027ca5b00e2013c541407192ea291419f806b00fe01249378cd5034229e40388aff14fd01c60b285a710221be465d81610f5d013e035804902d201fc027406b94f6014e0358a7d12ea021430880a30092302c5228071003201ac04d855f00fe05d40f780090d72014c53c803114fe166c04f8e5e80a7021430880a30092302c522807100fe16543e58053054229fa035c06b010b026c541406b80e20294024807f206a026c042806b0abe02c4188822301ba12dc54783050292025a058c08514fe30d440687c10c1a01c404d807f014e29e441b876509e502964ba808514fe01c42af80a516b5029e03580f2810b01c404d807f009200c405380850385029e05880a714b502c64ba80b100e2157c52d804900320a845b6918304b502c603880490d0639ac7e840a792ea029c19f82c50abe1d540a640a783a225d4024803114f2165419f807100fe291466a912b173a2d3c56987bf028629d418886d480e3012434180708137026c93781690342335404dc09b1ea205a204dc049209a05a4018855f0b3e00c434f896d0652026c72a8b0a814b296c3068b8d051e0c4456982bb031229f2051c0490d06063c66a40938b4e25d203fc0490d061814038c18f2099014e2e586470d9a157c04f85450c1601242e1813100a6397c0f78a4480bf302c024ca8100be01242f985f90bea0404088926e80932a04049804903e21fdc77d87f90f82029405186cd00e2017c5408a0b04463d4453c804915a601e41888c730cc20744095854a809301c47a88049150101e603c807f15a60aec16b90f3106204a47d240a580e249bc02f8a81018e29e43429221014601c4937805f1502031c53c83412292050c5a38a74814701c47a889fe812701c402f8a81018e061a038ca8100be3354826886d018e044453c805b01e5017e53e8a81012601c4826805f1166335489b821b042e309c18e81f10ff21f4c3e08153234a33040e88a7f0bfa047c863841b1e5e1d8a049c05f0a8a27fa038ca8100be22cc0f887f90fa61f040a98a7d0a5647848d2837503a214b400d405f94fa2a040388cd5001e2a0c53c8a8100be1bf40388cd5003e29fc03bc1531f961ffc37c880280e3017c37e81a114f1017e1ca8a7880b7007c0bc802c809300cc53c401580be01dc00a8545009a07c43fc87d3001e024a00ac0a30092003c03b886b002a01dc02d804d00e20ccc15d812312dd016e026802d00b5028e02f804480ef017c00786ab00ee017c00780a51caa03cc1b9409d801e0dca037c5f50a6a1aac06285c700dd01c602f800f00e202743168cdd06e502760388025009901de03b805c80e3017c0078071009a07c43fc87d3012732f40648cce80e3017c007807100ef10641b940718d56003c02e805f80be01240388077001e1aac5e9805880ef013400786ab1ea23e742e08bcf1d463572038c05f009a038c0078033009a02946ff405f80921cbc02f800f0d560bdc0ce405f80921aac09581f1066620043dd87ff0df2005404e81428093017c01b841b009201dc26d804d2206003c7ce8e310d5601c203bc4db009a3e747188bce80e316fc7164049809200cc01b8049009a0d040078dfe8093106c01b804903e21fe43c987a9066637c47b084e3024201c403b8093096a3da42148b9e81270ccc01b8f611be2138c02481f10ff21e4c3d4812100e201dc20d8aae80ef00543718607024207c43ff86f90ff21ea40958049001e0c2c325843b096a48f2038c07114ea287c5148b8b1ea228ba038c2b1096900de0078373006e017e00786ab028d00de01b8017008b003c6674037801e01347ce896b0d560bbc004807700e1005601b869f0d4e01343528acf002a01145518ac714fa1114540404d801e04ba00ac39500290116022804d001e0352026c69f1525011634f8a9315160054353800f025e005c26d866d220647e201bc0150cda22f200ac015009a1a7c02f86890d4e2a24019812f150a2a2c01b81b7008a2a1c2728f4514e1017e35380150066024c344805f014e028c35888010f7602c455a40a3802a1a9c02f804d025e1a7c05140a78d4e0134097869f014e028e0db8037814600da053c6a7009a04bc0228aa880bf1a9c00a804d025e011401980930d12050c35888010f76017c05380b1859e2a6a053c6a7002a00cc554405f8d12024c00a804d0d621fe43c986a7025e011402f83751faa3cec54b405f8c8e1a9c00a804d025e3aec352869f0b8d011633a867718ee1b6487340158d3e2a4c02281b7002a017c0518ac680bf1a7c4c386a70d4a2b3c5518a5702da2a0200ac69f13f61a9c3528acf0302261c551868900be1f0c3e687bd158e00dc00a8a7d0b1a15b4540405f8d3e050c3d5805f00161bb202fc5fd0d3e2a8c33a861d014d011634f86a70d4a2b3c0c089871546295c0a186750b3601144fd828b00be1eac3f3864b0c0e05dc2fb80a798ee17a44228ab080bf261c1458acf0b36191c3e1874d0f9a1ef410a8e21158e07447ae8a7c808b19d433c804514fa430c36d8a68808b1a7c4c386a5159e1a9c52b805f008a29b2052c61d19ba00da051cf4d0059024e34f8006801f003c1ca804d81460134355832301260bcc0584093801e024c00f8323009a409c2e8902b031628441ab817d0cfa0c1452f81ed10de) (ReplayFast.packedGroup 6 0x16c021808f0d5606dc35987f71df60054179897113121a4404b8a7d167a48e204bc6b30ffe1be432486070e3a0e540068b470285024e1ca8142811f016c032808f025e395402180150bb1023e024803500aa4562043c049038e100c1324043811e016c03286ab09ba021c02183950951021e1c48ebb0b8e0e2475d82f300922ddc043815b0ac902462da85af1309023e00280650c023f6a046c0650c02023427080050d950236032805b0092023456e853514a600545dd83751caa176474286fb0d350236032808d1d4e2074355805b0b8d02360328049011a123c02d86ab0c021d3c1ba8add0d661fe43c988010f760e5479d8449127e05142878142811b0124032808d072a1252046c05b0d5606dc032804d14fa2a5456e808c81171e9c4a48fdf10d1016e02d8065005a054c76088ad0092014424a808f1d120dd4000808b0d65023e032805b005a054c7608015115a01240288495161a1ab43ff87cf14fa03c416d808f061e398404c408f915a059c4d1893681171fe43c98495011d016e032805b00ca14d47608015115a012402884950bf6022c2c685b703821ab43fc88010f261eec0488245001a3a147658f67019e38f44a14091809201940288ec1092a022c2db88ad0b1a070435687f90f260dd4000808f801a3f54742408b80ca057c0328ec10092014424a808f0c0e00545868ebb06ea014486e86b1001a1fe43fb87931df6022a047c5350bf6045c05a8744811700547ea8a89196a2a52043c04905e612a42b2407d8a6a07e42e3862100190196019805c80c31874370405d80fa37fc369807d00921aac00a812f151601746ff848f00c2021c00680650ff1021e7b7821081030014040819f01ed02160028e6a80ff001482a407d803a25fc038c13d00910036002800d10e63d44554406b8b5a0122034c0050101019e2d9804880bf0c7400590eb1f862fac15d9137184e2c7478681290322221202bc2bb05ae0c041818227024e02aa029c37b0091013e01685fb010d00e615d82e2805f06fc48484ca802f0014782400d92820c34530887b1a82005c554801f00722ac4007800d0bb229f2006c9411a820c345308017155200e4558800f005e007c557897b0b62003454f4039803e2abc3018c0b0032013c0de8a4b0b3e25ec53e809f155605d4017860b03de166c72f86b90011005e6a086d31282005c558830d14c200e402482c7003211cc6a08a8723b61ed40a580a08073250400b8ab11a8201241868a6100a6319454340178a8a00e400b40538a8a21ec4bd81c30b5a29f40d18034809f00c42cf804b8c06029a01cc941000a35040f887f90fa61f04355830d1552298400780c7226e00bc53e8247042e074476d8cc10c0e06dc5568399121500360f887f71df61fe43e982bb1fbe00945554007800a0aec3538f5f02761a02002c005083600e2002ccdb000e00140068e1720823212006c00500920ee401c841b001a326c01c8651000e106c00686870d0a1b1436381cb081e19b43388f27009602e2002c0050092385c0294005800e1a0c3438005191a145c25540058072106c34386850d8a1b1c0e58049076a001400380390d8e19c464d840508360f4c05c80390ca2001c202866d0097022c04788b0800f00e436386850cda1a0c34386710092012c70b804f00a60dd41e983e7083613140038c8d192a30341fd83b506c21a5c32886e100be0abc42e806d03e21f743fc870b0f821e1c8f083c280a7019c1db83b31901013e01c841b0806013c70b804b009200e436386850cda1a1c338907700a619441d186e106d6131466d8c8520120abc62e837b0416160a029c0930109013e70b803900a631b420d8cda809700e43418687009624c464c404b80a631bc02480390d0e0edc1d983bb190e323c64f83e708062564092841b181e3144025822b0465012e025820f041630fa025c0531886082462b4039809e012c3428683007217246298c9b00e2025a01cc04900d2012c02986c70d0a1a0c34386c508e6040c2e48c7118a630f410780b700d601fc36881cb0072226c02b81150e8e31ec0f38c2e8073157c201805318e21bfc3808f9b0e1a07d401c8c61182209fc2bf80bf07b232840558c9704c60574855406b80a631c410783e700d608cc608406980d2386463d80530d06040c7f6406980fa012c342868300920244034804b012f012402986830d0e1b141db83b3190231ac1f38259181208ec0cb409198960ecc627407d9c32326c038c4030092428c049404b8096012470c807f0d0a100c09f83a28097012c02986850d8a077c84d83e700f9014e038805320ee0242038c05300921a0c343807119220ecc81840718d0e012434183bb076a01c2049c3bb076e3222048c0490d061a1c07484a7010b32141dc8c9a80ff02b41da81b480e3129c646406b8d8e1b1461e8c9b023604543a38163185d017e342868310ba00cc15740538d0a1a0c6fa404f8d0a1a0c8984049809e012403f88ae809f013c03f8d3b00bd013e0a1805302d22a0c048806b00a629e4038804f009221b453a84e7010a3f4404981050a7629a4111807915a6407c53f860712ea0c4414285a70dad024e0428fd100922bfc53e809100a629e453f809301b5021602780850091024602780491ac202166058a5a80a7014c53d804909460242038c071026e017e66a805f009d)) (q (ReplayFast.packedGroup 6 0xac01380590b92003c27c84a91ddd009e0068425056a2fe2012c02d000214ec354808f084a07c43fc87a9000e004400a80250c362fe47c183bf004e0032016c41b004b000400580070d56044402c400b8002002c0124027855e12ca012c0011d2614ec354808f084a07c43fc87a9000e1aac0d88025086e160426e80a1001a009c05881b30056020c15a908c8057001c00080110d56138c15780610b9207ea013c22104c2073a012ce930a761aa4047842503e237a400880151592003415780fa801714ec3548f07011d001e012803a8003009c0008025000d000601380010056137c0228e31001500ae0038001005a009c355802f226e309c099802b009e00ca015d19b0cca06fc7f3802b0c06007c2e38a08805f001c000802d008a009c35591371d1a00bc10f87c503aa33fa017c007000200b401382bb226e309c18e82df243636d41748675005e294a003c043000300ec022802d004e001c0a9802100221aac0f887f90ffe1fdc37c8efb000200e415d9137042e009404f9183008e03d42f38baf1a460134059820b0c9501363e9808a808f00b489b80390002011400386ab042e179c3558153035e03d404f8089094a354c10e8aa4807301140858026800300b4013801f008a001c3d38143003e0cfc0a9803900020034023800b1279011e24581f10fee3bec3fc87a90f260b147b38d49196a10bc8af40398286007c18789eb007202d2016c047008a009c016886a808f001c0138021008e018c0d0812f004a338c10c8d8e808f21ac022c395004f01140138011122101160228a7d0d56011c03b81b6808f011c26c8098808f004455a804702a63f2c40087bb002200d45658a9a808f009c02381531f9620043dd868b0022013469a805f0da6258a02fc3110022122c577850d0686254a026c4e70169011e0a98fcb0ffe1be44018062804f054c008807f004e01147e587f90ffe1fdc3d486f900ca011c0268c271b920484006805f00da200c5f0406d8cc6457c30580b280bf054c7e587f90f5200445ef915f0da62eaa026c07f004e01940058047802e467c02f40458022001c5644027800e0044564802100fe009c03181f714f9009e03f812f03e21ffc37c801102a62d0c4018b44800f003c0088007002a009c0228eff1bfd011600a8007001e1aac3698058804f009c003c0150da6001c04e40338d560c92003c04d002a003c35582bb06661f64181812901da001c17b87b6804f00440224021804e2624010800f22b100860108027131200a600a8419008500860108027005a00cc02182bb0052011c404806d13be1a9c19981a110f20422036c033008607c43ff86f9004200a4024802d130a075c4c04033804e00544c440278042437401080330d16009c00684e7007e00b40368984807f00342738cdd0c0e43a41bb403989163dbc40087bb0ff21ea43c981388067009c2828033001a190c16d4033804e43a45a380278022024c4bf4021802225fa00dcbf100190046019801b0a8a00e405280a7002200e401384b9006600e4013803f003618142a286ab003a1a9c3d9861d016d0076006814303e21fe43d48021029e0072010c075154900460108010814f021400d40a5818e00e2036cf45009100e601981f10ff21f043ff812b0036181453e824703a200e43e88039006629f400d812b0c0a018c4fc80a5001e07c400d87f902861b4c54a91dd009100e601981f10ff21f0412381d10fa629f400d852b025647841ba852d0c0a00e403189f919c6006c3698014807300e47608014807300fc01981f10ff21f0412381d10fa629f400d852b025647841ba852d00021aac0a181f10256003415d8ce3025a3524354831105ee00e201fc0170035009e0ac801a8023018c0f887ff0df21fe43e0812b0036088c15d8daf10320c1c6f48419079624bc5e38011015a3094293854b03a2408c1428dbd0282338a00ec1f10fee3bec095880b1eea3524303803e8037007453e80c70035007600d801d03e21fe43e0812b001e15148d289b3004e17f405380a500d9029e055801b003a07c43fc87f71df61f4c15d8fdf014e064c4fa40ab8002009e00d801d03e21fdc77d87f90fa61f0409582c5001e0cfc05580bd004e14ac8d28f590d16182c43a8cc1222e1cec271816f03760efc3af8425095e335c0064027803602ac00e802710ce017c4a440278036009c00e40bd8156006c00e81f10ff21f040959089234a009c51e40ab817a018c00d806d003a07c43fc87c109b202fc0558246817f006c00e800f1eb2182c08640bd803600740f887ff0df207a403140b78b8a03ba00dc373003602f41b984db0a8a1aac05b40bd817a0054750837323f200cc0658d68817b15143558ec100b100fe01f800c8177467c8758fad057e09d444340b994a60ef467f86b905c102de04d8058816b000400640b381661b4c5d640b39e4a2a42023c6030576076410f909d226e02f2002c005008d02c60028250815b001470640ab800a3ff2053c00510e502960028f028147001478f40a1800a0dba04dc005221902660028d28812f00148fb4091800a40e2047c0050d0102360028cde8077010c03286ab0092023c2da81cd011a024401d408d8d56019402d808d0086023c02482f3039a154c1ca84ab0aca2d8412188fc81230e54255408f8092023c24d8034811f016c024809100ca) (q (ReplayFast.packedGroup 5 0x44033897e800707840014005803a2612001c00102a2001400d800704d6006400186b9002a00244ce80c30062137488381a503be05cc00f40098002006400186b9004237bc79285c2800f000400c80030d6a05aa002c0010006006435a86b91156000400a8151004e000400c80030042005461983a708a6004c0028b670402001c7df85c2800f000400c86b90012008400a815108e600c432e86511b3e077c1a886e9062200d401e802516b2008c2b3800e800b000400c800308a602440008019089a000c01086b50b8602e407080048007000400c8d87002a054400586770cea1a7c35086b70006001c364800d08a615544c5826b03be007e01a801f1a5e26cc2738e12800f117404380130fb6001c1008559125a02ba005c4dd000200540a8800b004f3b044ce400b800200540a88d87206a00b4132802900162d2c3008ec10146108c7c281df004602548f68641004e1614015402d8002361c0148151002a02a47978403080e002c01385850002054400a8f2f0c023b04051909103be008c015cbcd006a26144e4866a80532d9c924845c804f000410180970cf62d42003c0070001005600a8000804b2a744e2848101cd00862dd801902a21ae426e910714560d64046899c803f35bc0898d0e802b05440464007802a007c0038980803f00c44bf4015802a01ac0188ac0803b015402440158b420122008c5a500910036268800c801f379c35c8dfc801701cc0244001809200d402a8001130d001e2c98048800300040058011002a137c04d800f000e1aac014804300b201bc7af40118016000400e806502223a34008822300f236bc55f80411b25004600e80650576000408886ab000e007c33a8543101214bc008801d00ca001c00081110d5601642f985c5065e01ea00fc001003a019408886ab00b217cc00385c5002217ac113807a8023002c000801d00ca044435580590be601a40ef8e8d0576001c2e28021009216d400886070c3e015c00f83111a5626d4157826d136638ca00fc011101628da00ecf510017002c000801f006e00740088ac911062a6c0128de900190096275814f0cad0076000800b006e007c012805121ba0072012c0370002012c005401f80160004008801f004a220c6f440258002002c29a8bdc803f01941ca8143000e0004005806512d6010c00a80210d56009452c8ad1152a07bc7a5848b00121fe41778793003e01f2012c00b007e0002005c3730002002c088805a8017055404e8ecb0c8e001c00080111ce224441ca8dab0a6a050c0fc9162800f0044003805d0576000429d800b0d52023c0f887f90f5204ac00380110d5600b448f80250b02) (ReplayFast.packedGroup 2 0x7100020214001892a800300048ac400380020c3462f40018002000c00c800b09c2001401a84a3033e003435c82eb15d23d440408007171e0074004400d800202ec4574005800200d40058aff0009002e00580170002000c06b400b80e20b6a004c00312ee014c7a8897e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31548 : (runProg 6 (evenMask 217) (s31548,get4 s31548 0) p31548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31548 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5214,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6054,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7472,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4290 u26 26) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z6602,Z2249,Z2249⟩,⟨(R (R u121 Z2964 121) u125 125),Z7698,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z509,(R (R Z4848 u76 76) u100 100),Z509,Z509⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5486,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z7065,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3352⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u38 38),(R Z5697 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,(R Z7217 u28 28),Z2660,Z2660⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3982 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨(R u104 Z2076 104),Z6162,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2855,(R Z7523 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z328 71),(R Z4486 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,(R (R (R Z5387 u26 26) u90 90) u107 107),Z1223,Z1223⟩,⟨(R (R Z2289 u100 100) u107 107),Z6710,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u121 Z3046 121),(R Z7747 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4884 u76 76),Z599,Z599⟩,⟨(R u93 Z1582 93),(R Z5597 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2495 104),Z7104,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3390⟩,⟨⟨Z804,(R (R (R Z5129 u84 84) u100 100) u107 107),Z804,Z804⟩,⟨(R Z1791 u3 3),(R Z5759 u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2676,(R Z7255 u28 28),Z2676,Z2676⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5311,Z1105,Z1105⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨Z2875,(R Z7588 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4755 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5403 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,Z6957,Z2336,Z2336⟩,⟨Z3121,Z7778,Z3121,Z3121⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4944 u26 26) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1608 30),Z5636,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2550 121),Z7151,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3471⟩,⟨⟨(R u65 Z845 65),(R Z5171 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),(R Z5793 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2714 u84 84),Z7313,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5344 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6442,Z2194,Z2194⟩,⟨(R u57 Z2939 57),Z7636,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R (R (R Z4793 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨Z1389,(R Z5448 u100 100),Z1389,Z1389⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7016,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7821,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z5013,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5672 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z7195,Z2619,Z2619⟩,Z3560⟩,⟨⟨(R Z913 u84 84),(R Z5190 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1960 102),Z5840,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2755,Z7436,Z2755,Z2755⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z5239,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2016 71),Z6074,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,(R Z7491 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4300 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,(R (R Z5375 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2253,Z6622,Z2253,Z2253⟩,⟨Z3018,Z7714,Z3018,Z3018⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4864 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5498,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7078,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3359⟩,⟨⟨Z771,(R (R (R Z5087 u26 26) u84 84) u90 90),Z771,Z771⟩,⟨(R u102 Z1755 102),(R Z5701 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2664,Z7227,Z2664,Z2664⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3998 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1067 93),(R Z5277 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z7535,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),(R Z4602 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1230 u84 84),(R (R Z5391 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6903,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3059 121),(R Z7752 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4899 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1586,Z5613,Z1586,Z1586⟩,⟨(R u57 Z2509 57),Z7120,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3422⟩,⟨⟨Z808,(R (R Z5133 u84 84) u100 100),Z808,Z808⟩,⟨(R (R Z1816 u100 100) u107 107),Z5772,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2680,Z7268,Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z6370,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7593 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4772 u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5407 u26 26) u90 90),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z6978,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3207 126),Z7800,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z682,(R (R Z4948 u26 26) u90 90),Z682,Z682⟩,⟨Z1637,Z5643,Z1637,Z1637⟩,⟨(R (R Z2581 u54 54) u58 58),Z7156,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3503⟩,⟨⟨(R u65 Z853 65),(R Z5178 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1902 102),(R Z5800 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7379,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4262 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5348 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6502,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7645 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,(R Z5452 u100 100),Z1393,Z1393⟩,⟨Z2407,Z7031,Z2407,Z2407⟩,⟨(R Z3263 u125 125),Z7830,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z5038,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5676 u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z7202,Z2634,Z2634⟩,Z3610⟩,⟨⟨Z917,(R (R (R Z5196 u26 26) u90 90) u100 100),Z917,Z917⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5846,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2766 u125 125),(R Z7449 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5249 u100 100) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u71 Z2022 71),Z6094,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,Z7505,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4308 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5379 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2257,Z6646,Z2257,Z2257⟩,⟨(R u57 Z3022 57),Z7728,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R (R Z4869 u76 76) u107 107),Z547,Z547⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨Z2481,Z7086,Z2481,Z2481⟩,Z3376⟩,⟨⟨Z780,(R Z5098 u84 84),Z780,Z780⟩,⟨(R Z1762 u100 100),(R Z5706 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z7241,Z2668,Z2668⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4014 u76 76) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u30 Z1078 30),Z5288,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2102 57),(R Z6254 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2864,Z7563,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R (R Z5395 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2310,Z6909,Z2310,Z2310⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7763 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4914 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1591 93),(R Z5617 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2518 57),(R Z7135 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3428⟩,⟨⟨(R u1 Z814 1),(R Z5149 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5780,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z7274,Z2684,Z2684⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5322 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6390,Z2173,Z2173⟩,⟨(R u104 Z2910 104),Z7605,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4783 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5411 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6988,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7806,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z693,(R Z4979 u100 100),Z693,Z693⟩,⟨(R Z1653 u94 94),Z5647,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2589,Z7168,Z2589,Z2589⟩,Z3521⟩,⟨⟨Z864,(R Z5182 u84 84),Z864,Z864⟩,⟨Z1923,(R Z5816 u107 107),Z1923,Z1923⟩,⟨Z2738,Z7407,Z2738,Z2738⟩,Z3801⟩⟩,⟨⟨⟨Z268,(R (R Z4276 u26 26) u90 90),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,Z6526,Z2213,Z2213⟩,⟨(R u121 Z2952 121),Z7663,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4836 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5473 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2435,(R Z7043 u28 28),Z2435,Z2435⟩,⟨Z3323,Z7851,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5680 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z7206,Z2646,Z2646⟩,Z3632⟩,⟨⟨Z928,(R (R Z5201 u26 26) u90 90),Z928,Z928⟩,⟨(R u102 Z1975 102),Z5855,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2771 u125 125),Z7454,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3939 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u29 29),(R Z5255 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z2064 104),Z6134,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2850,Z7514,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1210,Z1210⟩,⟨Z2261,Z6690,Z2261,Z2261⟩,⟨(R u57 Z3032 57),(R Z7741 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4875 u76 76) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1575 u29 29),(R Z5592 u100 100),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨Z2487,(R Z7097 u28 28),Z2487,Z2487⟩,Z3384⟩,⟨⟨Z794,(R Z5120 u84 84),Z794,Z794⟩,⟨Z1771,(R Z5755 u107 107),Z1771,Z1771⟩,⟨Z2672,(R Z7250 u28 28),Z2672,Z2672⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1087 30),Z5303,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2126 121),(R Z6310 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,(R Z7578 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),(R Z4743 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5399 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6928,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3117,(R Z7768 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z653,(R (R Z4939 u26 26) u90 90),Z653,Z653⟩,⟨Z1597,Z5628,Z1597,Z1597⟩,⟨(R u121 Z2542 121),Z7146,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3446⟩,⟨⟨(R u1 Z827 1),(R (R Z5160 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u4 Z1834 4),Z5787,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,Z7288,Z2694,Z2694⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4190 u26 26) u90 90),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1128 u94 94),(R (R Z5326 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,(R Z6410 u28 28),Z2183,Z2183⟩,⟨Z2917,Z7616,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R (R Z5415 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6999 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3254,Z7815,Z3254,Z3254⟩⟩,⟨⟨(R Z703 u94 94),(R Z4995 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5663 u100 100) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2610,Z7181,Z2610,Z2610⟩,Z3546⟩,⟨⟨Z897,(R Z5186 u84 84),Z897,Z897⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5830,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7415,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨Z287,(R (R Z4283 u26 26) u90 90),Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R Z6554 u28 28),Z2245,Z2245⟩,⟨(R u121 Z2957 121),(R Z7689 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4843 u76 76) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1484 93),(R Z5478 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2448 u107 107),Z7050,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3335⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z5691 u100 100),Z1720,Z1720⟩,⟨Z2652,Z7212,Z2652,Z2652⟩,Z3642⟩,⟨⟨Z954,(R (R Z5205 u26 26) u90 90),Z954,Z954⟩,⟨(R u7 Z1993 7),Z5872,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2807 126),Z7466,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z5218,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6062 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2816 126),Z7483,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4292 u26 26) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1175 71),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,Z6606,Z2250,Z2250⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7705,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4859 u76 76) u107 107),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5489,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2453 u107 107),(R Z7072 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3353⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1743 102),(R Z5698 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2661,Z7219,Z2661,Z2661⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1058 93),Z5274,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6166,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2856,(R Z7527 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z329 71),(R Z4498 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1224,Z1224⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6894,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3048 121),(R Z7748 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4885 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1583 93),(R Z5608 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2498 104),Z7106,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3413⟩,⟨⟨(R Z805 u76 76),(R (R Z5130 u84 84) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5765,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2677,(R Z7256 u28 28),Z2677,Z2677⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4058 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5314 u26 26) u90 90),Z1106,Z1106⟩,⟨(R (R Z2157 u46 46) u58 58),Z6358,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2876,(R Z7589 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5404 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,Z6958,Z2339,Z2339⟩,⟨(R Z3123 u128 128),Z7780,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z663,(R (R Z4945 u26 26) u90 90),Z663,Z663⟩,⟨(R u30 Z1609 30),Z5639,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2551 121),Z7152,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3472⟩,⟨⟨(R u65 Z847 65),(R Z5172 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),(R Z5794 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7322 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4223,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6446,Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z7639,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R (R (R Z4794 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨Z1390,(R Z5449 u100 100),Z1390,Z1390⟩,⟨Z2401,Z7018,Z2401,Z2401⟩,⟨(R (R Z3259 u125 125) u128 128),Z7827,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5673 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z7198,Z2620,Z2620⟩,Z3575⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5191 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5842,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2757,Z7437,Z2757,Z2757⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3881,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z976 4),Z5243,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2018 71),Z6078,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2827,Z7494,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4304 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,(R (R Z5376 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2254,Z6626,Z2254,Z2254⟩,⟨(R u57 Z3019 57),Z7715,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4865 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5500,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7079,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3372⟩,⟨⟨Z774,(R (R Z5090 u84 84) u100 100),Z774,Z774⟩,⟨(R u102 Z1756 102),(R Z5702 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2665,(R Z7228 u28 28),Z2665,Z2665⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R Z5281 u107 107),Z1072,Z1072⟩,⟨(R u57 Z2093 57),Z6218,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2860,Z7548,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z333 71),(R Z4610 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1231 u84 84),(R (R Z5392 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6905,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3071,(R Z7753 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z632,(R (R (R Z4905 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨Z1588,Z5614,Z1588,Z1588⟩,⟨(R u57 Z2512 57),Z7121,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3424⟩,⟨⟨(R Z809 u76 76),(R (R Z5135 u84 84) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1817 u107 107),Z5775,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2681,Z7269,Z2681,Z2681⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R (R Z5319 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2164,Z6374,Z2164,Z2164⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7594 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4775 u76 76) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1363 u28 28),(R (R Z5408 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),Z6980,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7801,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z683,(R (R Z4949 u26 26) u90 90),Z683,Z683⟩,⟨Z1638,Z5644,Z1638,Z1638⟩,⟨(R (R Z2582 u54 54) u58 58),Z7157,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3505⟩,⟨⟨(R u65 Z854 65),(R Z5179 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1903 102),(R Z5806 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2719,(R Z7401 u28 28),Z2719,Z2719⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5349 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,Z6506,Z2209,Z2209⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7648 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z462,(R (R (R Z4798 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨Z1427,(R Z5453 u100 100),Z1427,Z1427⟩,⟨Z2413,Z7032,Z2413,Z2413⟩,⟨Z3317,Z7832,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5677 u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7203,Z2635,Z2635⟩,Z3611⟩,⟨⟨Z919,(R (R Z5198 u26 26) u90 90),Z919,Z919⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5851,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2767 u125 125),(R Z7450 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5250 u100 100),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u71 Z2023 71),Z6098,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,Z7508,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4310 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,(R (R Z5380 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2258,Z6650,Z2258,Z2258⟩,⟨(R u57 Z3029 57),(R Z7737 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4870 u76 76) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1560,(R Z5588 u100 100),Z1560,Z1560⟩,⟨(R u104 Z2482 104),Z7091,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3378⟩,⟨⟨Z783,(R (R Z5115 u84 84) u100 100),Z783,Z783⟩,⟨Z1765,(R Z5707 u100 100),Z1765,Z1765⟩,⟨Z2669,Z7244,Z2669,Z2669⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4018 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,Z5289,Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z6262,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2865,Z7564,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z337 7),Z4702,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5396 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),Z6910,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7764 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4919 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1592 93),(R Z5620 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2535 121),Z7138,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3430⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),Z5782,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2685,Z7275,Z2685,Z2685⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4154 u84 84) u107 107),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1124 u94 94),(R (R Z5323 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z6394,Z2175,Z2175⟩,⟨Z2911,Z7608,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R (R Z5412 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6990,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7812,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4985,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5649,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2602,Z7169,Z2602,Z2602⟩,Z3522⟩,⟨⟨Z868,(R Z5183 u84 84),Z868,Z868⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5817,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7409,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z6534 u28 28),Z2242,Z2242⟩,⟨(R u121 Z2953 121),Z7665,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4839 u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5474 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2437,Z7045,Z2437,Z2437⟩,⟨Z3326,Z7852,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5681 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z7207,Z2647,Z2647⟩,Z3633⟩,⟨⟨(R Z938 u3 3),(R (R Z5202 u26 26) u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R u126 Z2800 126),Z7461,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1051 93),(R Z5257 u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6138,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2852,Z7515,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z325 71),Z4430,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1212,Z1212⟩,⟨Z2262,Z6694,Z2262,Z2262⟩,⟨(R u57 Z3033 57),(R Z7744 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4876 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1579 u29 29),(R Z5594 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u104 Z2489 104),Z7099,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3385⟩,⟨⟨Z798,(R Z5121 u84 84),Z798,Z798⟩,⟨Z1773,(R Z5756 u107 107),Z1773,Z1773⟩,⟨Z2673,(R Z7251 u28 28),Z2673,Z2673⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4038 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5304,Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2872,Z7581,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z362 71),(R Z4747 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5400 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2325,Z6939,Z2325,Z2325⟩,⟨(R Z3118 u128 128),Z7769,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z654,(R (R (R Z4940 u26 26) u90 90) u100 100),Z654,Z654⟩,⟨Z1598,Z5629,Z1598,Z1598⟩,⟨(R u121 Z2544 121),Z7148,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3447⟩,⟨⟨(R u1 Z828 1),(R (R Z5163 u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1838 4),Z5788,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,Z7290,Z2697,Z2697⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4191 u26 26) u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1129,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1129,Z1129⟩,⟨Z2185,Z6422,Z2185,Z2185⟩,⟨(R u104 Z2920 104),Z7627,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5416 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u126 Z2390 126),Z7009,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3255,Z7816,Z3255,Z3255⟩⟩,⟨⟨(R Z704 u94 94),(R Z4996 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,(R Z5665 u100 100),Z1659,Z1659⟩,⟨Z2611,Z7188,Z2611,Z2611⟩,Z3547⟩,⟨⟨Z909,(R Z5187 u84 84),Z909,Z909⟩,⟨(R u102 Z1956 102),Z5834,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2745 u61 61),Z7416,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z4284 u26 26) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1169 71),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,(R Z6562 u28 28),Z2246,Z2246⟩,⟨(R u121 Z2961 121),(R Z7690 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4845 u76 76) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z5479 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2449 u107 107),Z7060,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3337⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5692 u100 100),Z1726,Z1726⟩,⟨Z2656,Z7213,Z2656,Z2656⟩,Z3644⟩,⟨⟨Z958,(R (R Z5206 u26 26) u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6038,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),Z7468,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z5219,Z969,Z969⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6066,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7486,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4298 u26 26) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1182,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1182,Z1182⟩,⟨Z2251,Z6614,Z2251,Z2251⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4861 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5491,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2454,Z7074,Z2454,Z2454⟩,Z3355⟩,⟨⟨Z758,(R (R (R Z5085 u26 26) u84 84) u90 90),Z758,Z758⟩,⟨(R u102 Z1744 102),(R Z5699 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2662,Z7220,Z2662,Z2662⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1060 93),Z5275,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2083,(R Z6194 u28 28),Z2083,Z2083⟩,⟨Z2857,(R Z7529 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),Z4578,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1228,Z1228⟩,⟨(R (R Z2291 u76 76) u107 107),Z6897,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u121 Z3055 121),(R Z7750 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,(R Z4887 u76 76),Z621,Z621⟩,⟨Z1584,Z5609,Z1584,Z1584⟩,⟨(R Z2503 u128 128),Z7110,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3415⟩,⟨⟨(R Z806 u76 76),(R (R Z5131 u84 84) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1814 u100 100),Z5769,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z7265,Z2678,Z2678⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4060 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2877,(R Z7590 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4761 u76 76) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,(R (R Z5405 u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2342 u125 125),(R Z6961 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3204 126),Z7797,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4946 u26 26) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1614,Z5640,Z1614,Z1614⟩,⟨Z2560,Z7154,Z2560,Z2560⟩,Z3498⟩,⟨⟨(R u65 Z849 65),(R Z5173 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1899 102),(R Z5796 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7346,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4230,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5346 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7641,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z447,(R (R (R Z4795 u26 26) u76 76) u90 90),Z447,Z447⟩,⟨Z1391,(R Z5450 u100 100),Z1391,Z1391⟩,⟨Z2402,Z7019,Z2402,Z2402⟩,⟨(R (R Z3260 u125 125) u128 128),Z7828,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5021 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5674 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z7199,Z2623,Z2623⟩,Z3577⟩,⟨⟨(R Z915 u90 90),(R (R Z5193 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5844,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2758,(R Z7445 u28 28),Z2758,Z2758⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z980 4),Z5244,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u71 Z2019 71),Z6086,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,Z7497,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1197,(R (R Z5377 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2255,Z6638,Z2255,Z2255⟩,⟨(R u57 Z3020 57),Z7716,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4866 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5502,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7084,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3373⟩,⟨⟨Z777,(R Z5095 u84 84),Z777,Z777⟩,⟨(R u102 Z1757 102),(R Z5703 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2666,(R Z7238 u28 28),Z2666,Z2666⟩,Z3668⟩⟩,⟨⟨⟨Z35,(R (R Z4003 u76 76) u100 100),Z35,Z35⟩,⟨Z1076,(R Z5282 u107 107),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2862,Z7550,Z2862,Z2862⟩⟩,⟨⟨Z334,(R Z4612 u107 107),Z334,Z334⟩,⟨Z1232,(R (R Z5393 u26 26) u90 90),Z1232,Z1232⟩,⟨Z2295,Z6906,Z2295,Z2295⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7755 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4908 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1589,Z5615,Z1589,Z1589⟩,⟨(R u57 Z2515 57),(R Z7133 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3425⟩,⟨⟨(R Z810 u76 76),(R (R Z5136 u84 84) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,Z5776,Z1820,Z1820⟩,⟨Z2682,Z7270,Z2682,Z2682⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R (R Z5320 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2166,Z6378,Z2166,Z2166⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7595 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4776 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5409 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z6984,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3211,Z7802,Z3211,Z3211⟩⟩,⟨⟨Z689,(R (R Z4950 u26 26) u90 90),Z689,Z689⟩,⟨Z1640,Z5645,Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z7160,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3510⟩,⟨⟨(R u65 Z856 65),(R Z5180 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1905 102),(R Z5808 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2731,Z7402,Z2731,Z2731⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z6518,Z2210,Z2210⟩,⟨(R u121 Z2949 121),(R Z7650 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R Z4809 u76 76),Z473,Z473⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5469,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2429,Z7038,Z2429,Z2429⟩,⟨Z3319,Z7838,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R (R Z5678 u100 100) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z7204,Z2637,Z2637⟩,Z3612⟩,⟨⟨Z922,(R (R (R Z5199 u26 26) u90 90) u107 107),Z922,Z922⟩,⟨(R u102 Z1968 102),Z5852,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2769 u125 125),(R Z7451 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z992 u28 28),(R Z5252 u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6114,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2848,Z7510,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4312 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,(R (R Z5381 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2259,Z6658,Z2259,Z2259⟩,⟨(R u57 Z3030 57),(R Z7738 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4872 u76 76) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1562,(R (R Z5589 u100 100) u107 107),Z1562,Z1562⟩,⟨Z2484,Z7092,Z2484,Z2484⟩,Z3380⟩,⟨⟨Z787,(R Z5117 u84 84),Z787,Z787⟩,⟨Z1767,(R Z5753 u107 107),Z1767,Z1767⟩,⟨Z2670,Z7245,Z2670,Z2670⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4022 u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1081 30),Z5291,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2117 121),Z6266,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z7565,Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4733 u76 76) u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5397 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6913,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3105,(R Z7765 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z647,(R (R Z4921 u26 26) u90 90),Z647,Z647⟩,⟨(R u93 Z1594 93),(R Z5621 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2538 121),Z7141,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩,⟨⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1828 4),Z5783,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2686,Z7276,Z2686,Z2686⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4162 u84 84),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1126 u94 94),(R (R Z5324 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z6398,Z2177,Z2177⟩,⟨(R u104 Z2914 104),Z7609,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,(R (R Z5413 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u126 Z2384 126),(R Z6994 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7813,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4987,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5651,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2607,Z7170,Z2607,Z2607⟩,Z3524⟩,⟨⟨Z877,(R Z5184 u84 84),Z877,Z877⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5821,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7410,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R Z6538 u28 28),Z2243,Z2243⟩,⟨(R u121 Z2955 121),Z7669,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4840 u76 76) u100 100) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5475 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2441,Z7046,Z2441,Z2441⟩,Z3327⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5686 u100 100),Z1712,Z1712⟩,⟨Z2649,Z7208,Z2649,Z2649⟩,Z3635⟩,⟨⟨(R Z940 u3 3),(R (R Z5203 u26 26) u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),Z7464,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R Z5268 u107 107),Z1053,Z1053⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6142,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2853,Z7518,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z326 71),(R Z4434 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1217,Z1217⟩,⟨Z2264,Z6698,Z2264,Z2264⟩,⟨(R u57 Z3034 57),(R Z7745 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4882 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u93 Z1580 93),(R Z5595 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2491 104),Z7100,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3386⟩,⟨⟨Z799,(R Z5124 u84 84),Z799,Z799⟩,⟨(R Z1787 u3 3),(R Z5757 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2674,(R Z7253 u28 28),Z2674,Z2674⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4042 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1090 30),Z5307,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2131 u107 107),Z6342,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2873,Z7584,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5401 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z6942,Z2330,Z2330⟩,⟨(R Z3119 u128 128),Z7772,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4942 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1604,Z5631,Z1604,Z1604⟩,⟨(R u121 Z2547 121),Z7149,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3469⟩,⟨⟨(R u65 Z840 65),(R Z5169 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u40 40),(R Z5790 u107 107),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2703,Z7300,Z2703,Z2703⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R Z4192 u26 26) u90 90),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u7 Z1132 7),(R (R Z5342 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨(R u104 Z2923 104),Z7628,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R (R Z5417 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7012,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3256,Z7817,Z3256,Z3256⟩⟩,⟨⟨Z705,(R Z5000 u100 100),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5666 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2612,(R Z7192 u28 28),Z2612,Z2612⟩,Z3550⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5188 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),Z5837,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2748,Z7420,Z2748,Z2748⟩,Z3823⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4286 u26 26) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1171 71),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z6570,Z2247,Z2247⟩,⟨(R u121 Z2962 121),(R Z7693 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R (R Z4846 u76 76) u100 100),Z493,Z493⟩,⟨(R u93 Z1487 93),Z5482,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2450 u107 107),Z7061,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3341⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R Z5693 u100 100),Z1732,Z1732⟩,⟨Z2657,Z7214,Z2657,Z2657⟩,Z3645⟩,⟨⟨(R Z964 u84 84),(R (R Z5207 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6042,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7470,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R Z5235 u100 100),Z971,Z971⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6070,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2825,Z7490,Z2825,Z2825⟩⟩,⟨⟨Z294,(R (R Z4299 u26 26) u90 90),Z294,Z294⟩,⟨Z1183,(R (R Z5374 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2252,Z6618,Z2252,Z2252⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7709,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4863 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5492,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2461,Z7075,Z2461,Z2461⟩,Z3357⟩,⟨⟨Z770,(R (R (R Z5086 u26 26) u84 84) u90 90),Z770,Z770⟩,⟨Z1746,(R Z5700 u100 100),Z1746,Z1746⟩,⟨Z2663,Z7224,Z2663,Z2663⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1064 93),Z5276,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z7532,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R Z4594 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R Z5390 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6898,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3057 121),(R Z7751 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4888 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1585,Z5610,Z1585,Z1585⟩,⟨Z2507,(R Z7118 u28 28),Z2507,Z2507⟩,Z3417⟩,⟨⟨(R Z807 u76 76),(R (R Z5132 u84 84) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5771,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2679,Z7266,Z2679,Z2679⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R (R Z5317 u26 26) u90 90),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),Z6366,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2878,(R Z7591 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R (R Z5406 u26 26) u90 90),Z1353,Z1353⟩,⟨(R Z2344 u125 125),Z6964,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3205 126),Z7799,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z679,(R (R Z4947 u26 26) u90 90),Z679,Z679⟩,⟨(R u30 Z1620 30),Z5642,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2576,Z7155,Z2576,Z2576⟩,Z3501⟩,⟨⟨(R u65 Z851 65),(R Z5176 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1900 102),(R Z5799 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7370,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4240,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z6486,Z2204,Z2204⟩,⟨(R u57 Z2946 57),(R Z7644 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R (R (R Z4796 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨Z1392,(R Z5451 u100 100),Z1392,Z1392⟩,⟨Z2404,Z7020,Z2404,Z2404⟩,⟨(R (R Z3261 u125 125) u128 128),Z7829,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5027 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5675 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7200,Z2632,Z2632⟩,Z3609⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5195 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5845,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2761,(R Z7446 u28 28),Z2761,Z2761⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z5248 u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2021 71),Z6090,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,Z7499,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4307 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,(R (R Z5378 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2256,Z6642,Z2256,Z2256⟩,⟨(R u57 Z3021 57),Z7727,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4868 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5505,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7085 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3375⟩,⟨⟨Z779,(R Z5097 u84 84),Z779,Z779⟩,⟨Z1758,(R Z5704 u100 100),Z1758,Z1758⟩,⟨Z2667,Z7240,Z2667,Z2667⟩,Z3670⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4010 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2863,Z7561,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4654,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1233 u84 84),(R (R Z5394 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2306,(R Z6907 u28 28),Z2306,Z2306⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7757 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4909 u84 84) u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1590 93),Z5616,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2516 57),(R Z7134 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3427⟩,⟨⟨Z811,(R (R Z5137 u84 84) u100 100),Z811,Z811⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨Z2683,Z7272,Z2683,Z2683⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R Z5321 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2167,Z6386,Z2167,Z2167⟩,⟨Z2908,(R Z7596 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z404 1),(R Z4782 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1369,(R (R Z5410 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u126 Z2377 126),Z6985,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3231,Z7804,Z3231,Z3231⟩⟩,⟨⟨Z691,(R (R Z4951 u26 26) u90 90),Z691,Z691⟩,⟨Z1649,Z5646,Z1649,Z1649⟩,⟨(R (R Z2586 u54 54) u58 58),Z7167,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3517⟩,⟨⟨Z859,(R Z5181 u84 84),Z859,Z859⟩,⟨Z1914,(R Z5811 u107 107),Z1914,Z1914⟩,⟨Z2735,Z7404,Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨Z247,(R (R Z4274 u26 26) u90 90),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5351 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z6522,Z2212,Z2212⟩,⟨(R u121 Z2951 121),Z7660,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,(R Z4834 u76 76),Z484,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),Z5470,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2430,Z7040,Z2430,Z2430⟩,⟨Z3321,Z7849,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5061 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5679 u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z7205 u28 28),Z2645,Z2645⟩,Z3613⟩,⟨⟨Z926,(R (R Z5200 u26 26) u90 90),Z926,Z926⟩,⟨(R u102 Z1969 102),Z5854,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2770 u125 125),(R Z7452 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3899,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5254 u100 100),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6130 u28 28),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2849,(R Z7512 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z322 71),(R Z4334 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1207,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1207,Z1207⟩,⟨Z2260,Z6666,Z2260,Z2260⟩,⟨(R u57 Z3031 57),(R Z7739 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,(R (R Z4874 u76 76) u107 107),Z553,Z553⟩,⟨(R Z1574 u29 29),(R Z5591 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u104 Z2485 104),Z7094,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3382⟩,⟨⟨Z788,(R Z5119 u84 84),Z788,Z788⟩,⟨Z1770,(R Z5754 u107 107),Z1770,Z1770⟩,⟨Z2671,(R Z7249 u28 28),Z2671,Z2671⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4026 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6294,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2868,(R Z7568 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1251 57),(R (R Z5398 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6925,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3107,(R Z7767 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z652,(R (R Z4937 u26 26) u90 90),Z652,Z652⟩,⟨(R u93 Z1595 93),(R Z5623 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2541 121),Z7145,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3443⟩,⟨⟨(R u1 Z825 1),(R Z5156 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1833 4),Z5785,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z7287,Z2693,Z2693⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4182 u84 84),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5325 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,⟨(R u104 Z2916 104),Z7614,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R (R Z5414 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z6997 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7814,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4989,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5652,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2608,Z7180,Z2608,Z2608⟩,Z3545⟩,⟨⟨Z883,(R Z5185 u84 84),Z883,Z883⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5827,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨Z285,(R (R (R Z4280 u26 26) u90 90) u107 107),Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,(R Z6542 u28 28),Z2244,Z2244⟩,⟨(R u121 Z2956 121),Z7671,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4842 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5476 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2443,Z7049,Z2443,Z2443⟩,Z3333⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1714,(R Z5687 u100 100),Z1714,Z1714⟩,⟨Z2651,Z7211,Z2651,Z2651⟩,Z3641⟩,⟨⟨(R Z943 u3 3),(R (R Z5204 u26 26) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1992 7),Z5870,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7465,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3978 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),Z5269,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6158,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2854,Z7520,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4478 u100 100) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1222,Z1222⟩,⟨Z2280,Z6702,Z2280,Z2280⟩,⟨(R u121 Z3045 121),(R Z7746 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4883 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u93 Z1581 93),(R Z5596 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2493,Z7103,Z2493,Z2493⟩,Z3388⟩,⟨⟨Z800,(R (R Z5128 u84 84) u100 100),Z800,Z800⟩,⟨(R Z1788 u3 3),(R Z5758 u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2675,(R Z7254 u28 28),Z2675,Z2675⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5309,Z1103,Z1103⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨Z2874,Z7586,Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),(R (R Z5402 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6955,Z2334,Z2334⟩,⟨(R Z3120 u128 128),Z7773,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z657,(R (R (R Z4943 u26 26) u90 90) u107 107),Z657,Z657⟩,⟨Z1606,Z5634,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z7150,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3470⟩,⟨⟨(R u65 Z843 65),(R Z5170 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5792 u107 107),Z1871,Z1871⟩,⟨(R Z2713 u100 100),Z7303,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4214,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6438,Z2188,Z2188⟩,⟨(R Z2926 u128 128),Z7632,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5431 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2393 126),Z7014,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3257,Z7819,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z707 7),(R Z5012 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5670 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7194,Z2613,Z2613⟩,Z3559⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5189 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1959 102),Z5839,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2749,Z7427,Z2749,Z2749⟩,Z3824⟩⟩,⟨⟨⟨Z290,(R (R Z4288 u26 26) u90 90),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6594,Z2248,Z2248⟩,⟨(R u121 Z2963 121),(R Z7695 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,(R (R Z4847 u76 76) u100 100),Z503,Z503⟩,⟨(R u93 Z1490 93),Z5484,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2451,Z7064,Z2451,Z2451⟩,Z3351⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u38 38),(R Z5696 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z7216,Z2658,Z2658⟩,Z3647⟩,⟨⟨(R Z966 u84 84),(R Z5210 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6046,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z7471,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31548 ok31548)
