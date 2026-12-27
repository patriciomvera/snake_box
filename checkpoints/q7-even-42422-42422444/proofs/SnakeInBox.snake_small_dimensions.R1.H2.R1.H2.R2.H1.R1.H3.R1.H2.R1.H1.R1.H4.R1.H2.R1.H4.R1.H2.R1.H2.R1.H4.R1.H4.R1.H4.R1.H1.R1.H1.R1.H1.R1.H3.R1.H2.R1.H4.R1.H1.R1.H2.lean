import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 101165808025632) (lf 90117)) (node (lf 55528357437477) (lf 963882476215304216) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 963886874261880884) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029808365639) (lf 134702926594110) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1138699) (lf 117653515730955) (lf 1071947978162110502) (lf 1138699)) (node (lf 3288719399) (lf 1144008871808172060) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 8265060184905422045248) (lf 5704933395) (lf 5704933395)) (node (lf 13503584176538181550126) (lf 6272631650169745866760) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 126452897726516) (lf 1812127763) (lf 1812127763)) (node (lf 16577454231) (lf 864785690750451752) (lf 16577454231) (lf 16577454231)) (node (lf 48934106603545) (lf 9150593984532266614870) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 738667311682322444) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 3489890328) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115221553312) (lf 1026915279751774252) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025162911) (lf 1103472078591655956) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277079) (lf 8781541973183208931348) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3506533) (lf 7969759141945038684196) (lf 1204359)) (node (lf 10847144904496058220550) (lf 1035945568885194776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980293) (lf 1026940568519524404) (lf 13758980293) (lf 13758980293)) (node (lf 9076870067985174806694) (lf 1103492972668338246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 105562176487452) (lf 101166881767472) (lf 774698310208405636)) (node (lf 12819226791) (lf 963872580610506780) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 8855446067257749012544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 1035930178205564986) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454618) (lf 131948911951912) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272279) (lf 9150612001129799385178) (lf 15101272279) (lf 15101272279)) (node (lf 69826438225983) (lf 7969885229540465754124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829783) (lf 116553870016536) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 8855355984270085161004) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 1103489670912180246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 6494001593950499291158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 7969903257133114802212) (lf 4630618117)) (node (lf 10920940892388331929608) (lf 1117018059967332376) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449731147) (lf 1117024657037197364) (lf 7449731147) (lf 7449731147)) (node (lf 15906660523) (lf 828739306377019400) (lf 15906660523) (lf 15906660523))) (node (node (lf 1433745) (lf 105562444922920) (lf 999907981276201030) (lf 1433745)) (node (lf 132504104607917) (lf 1116998268757737500) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 8855464088253328293964) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 8781541966586139164680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777031044749778950) (lf 1026937272601968724) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823350956091) (lf 1144019866924613672) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 9372063007504822370404) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619))) (node (node (lf 53328528744465) (lf 1035922479140667416) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369543813) (lf 9150611975841031946284) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 134700912672800) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8191327228716233981974) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3506559) (lf 999900283486847014) (lf 188423)) (node (lf 24741897609229) (lf 126450682626076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843407) (lf 8855392020763685584954) (lf 1843407) (lf 1843407)) (node (lf 16175177933) (lf 6124994647185017716744) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731785) (lf 94567060111404) (lf 7969903275824812474438) (lf 2214731785)) (node (lf 3557187605) (lf 1117012562409111580) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631495) (lf 9371954912317672259668) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 7305577262904345001996) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1117015860944044072) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 1103500665089097736) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 6272640663966070390804) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 864793387331960856) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 1144016568389681204) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727339044) (lf 1103500667102363686) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293511) (lf 101165405372442) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 8781541979780278698016) (lf 155659)) (node (lf 125905692565637) (lf 1144026463994478616) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1035944469373550644) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 134705074077790) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 139646432641031) (lf 972878685991010346) (lf 614411)) (node (lf 4228243499) (lf 116553870114844) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8265096213702441074752) (lf 14295916739) (lf 14295916739)) (node (lf 16175194287) (lf 7305649318299359805448) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 136348770959412) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270038) (lf 1080958476085461032) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769429) (lf 9150611998930776129622) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161176) (lf 747674510937079820) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 117653515763736) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1144008871808237612) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612375) (lf 134702523645972) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195163) (lf 8781623037976501747732) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3309929) (lf 7305703376888051138596) (lf 1597579)) (node (lf 15503581351) (lf 1008926169741606936) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849541) (lf 1144034160575987764) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642343) (lf 1103512763877933126) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891447050372) (lf 116557561364508) (lf 891809490222497840) (lf 918828891447050372)) (node (lf 62125695688745) (lf 1035930175722176540) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307530389) (lf 9371972915721065496640) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317723713640) (lf 7305703361494888349704) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10000416900) (lf 1144016569262653498) (lf 10000416900) (lf 10000416900)) (node (lf 532539) (lf 918836583665713192) (lf 532539) (lf 532539)) (node (lf 16711885013) (lf 9372063002007264231514) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388959) (lf 972854492306014220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095707) (lf 125351036780568) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512599404548) (lf 9150539918246993887276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 193520556769312) (lf 1103478676064174106) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195179) (lf 8191102048734865047574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 1071946878650482724) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 1144040757645852696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695947) (lf 8043645209526441345082) (lf 1695947) (lf 1695947)) (node (lf 16040681643) (lf 5534689829625983565832) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695883) (lf 123154362794024) (lf 111063023288394) (lf 1695883)) (node (lf 1080969475564880044) (lf 963886874261880860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151174) (lf 9150666036628746534988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 999873891047030792) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 981902375571374166) (lf 14429708439) (lf 14429708439)) (node (lf 11732696719620923932718) (lf 1026937269984591912) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 999920078253867162) (lf 9372063014101892137072) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 6493974571253223391252) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919820312) (lf 102258474123288) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8412670172895966150788) (lf 9371981911925203976236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 1103486373316771876) (lf 1876195) (lf 1876195)) (node (lf 3309887) (lf 1071939182069088278) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 9328361496) (lf 855775195645329446) (lf 1237127)) (node (lf 97318390292621) (lf 94561490010140) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 8486466146488078221370) (lf 1974477) (lf 1974477)) (node (lf 15906480301) (lf 8191029983444245594120) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 102263641554996) (lf 8781623065464292442182) (lf 10805715085)) (node (lf 12416606375) (lf 1144037459110920220) (lf 12416606375) (lf 12416606375)) (node (lf 122609976533143) (lf 8855473099850629562452) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 666609717644263436) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897477251082) (lf 1144037459715145824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17114325151) (lf 1144039658134208552) (lf 17114325151) (lf 17114325151)) (node (lf 52232909938767) (lf 1103472078054785036) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 7969741118750436147220) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 981886979388424216) (lf 3422871587) (lf 3422871587)) (node (lf 1630405) (lf 981890277923356724) (lf 1630405) (lf 1630405)) (node (lf 130307497681061) (lf 1103489672254357546) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342667) (lf 8191327230915257237530) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 8781623044573571514400) (lf 548883)) (node (lf 125355399856260) (lf 1026937269984591896) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698520779) (lf 981902372551442484) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 1103500668712976446) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 94567328481308) (lf 7969885246033140170794) (lf 1663115)) (node (lf 7449600047) (lf 125351036878876) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 6494001586253917896712) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 864793392365174842) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 105557411659816) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449987498068) (lf 9371981935014948159574) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1121531563521802424) (lf 7969786150348663422988) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375612447) (lf 126450682527768) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 9150422824656682041388) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579551) (lf 1103500665894404116) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178785) (lf 720658410730946582) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 855785095276511268) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1144034160575987736) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480325) (lf 1117015860944044084) (lf 15906480325) (lf 15906480325)) (node (lf 62129454227497) (lf 1103503968992739416) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 253963) (lf 136348502523932) (lf 972874283515314224) (lf 253963)) (node (lf 62125695639569) (lf 918839882200645660) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 9372062987713613070400) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177905) (lf 891813890416492552) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558232961156) (lf 1035933476740448320) (lf 116558232961156) (lf 116558232961156)) (node (lf 532533) (lf 1116994970222805032) (lf 532533) (lf 532533)) (node (lf 52232909840411) (lf 9371972933313251541088) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243140798) (lf 6051207677487115059220) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966841503) (lf 139646432772120) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 8486466138791496826924) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179297) (lf 134700510019610) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 7969786155846221561878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7969786164642314584102) (lf 10000375941)) (node (lf 11611234467) (lf 94560953106460) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 9150449853951027707962) (lf 13893198023) (lf 13893198023)) (node (lf 130857723052202) (lf 6124985639985762959368) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433759) (lf 126453166161960) (lf 122058139566174) (lf 1433759)) (node (lf 1080969475564863632) (lf 1080980466318344220) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110882003) (lf 8855401042256591503444) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346069) (lf 1117010364661170262) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 1008923970718318632) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 1103469878763061256) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 720657311219318804) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454623) (lf 117653515960344) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027664488512300269574) (lf 954865381221548084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007363) (lf 1103500666968145956) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 8191075029336124031002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666164741) (lf 9328558104) (lf 891803992664358950) (lf 22541666164741)) (node (lf 130304007577741) (lf 954857684640038940) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974497) (lf 9371927876426256826426) (lf 1974497) (lf 1974497)) (node (lf 69826572574799) (lf 7305604282303086018568) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 105557411659787) (lf 8191327257303536304202) (lf 11879456905)) (node (lf 12416508055) (lf 1144039658134208540) (lf 12416508055) (lf 12416508055)) (node (lf 8191327264458147414166) (lf 9372062998708729348180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 6125012663782550487052) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362477601) (lf 1117024657037197352) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424664121374) (lf 1103489670241091596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 828759098391920660) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 1144016568389681176) (lf 12013838499) (lf 12013838499)) (node (lf 1630345) (lf 1080969471201902644) (lf 1630345) (lf 1630345)) (node (lf 1099008066820260004) (lf 134702523875376) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424597) (lf 738678306798600224) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8191102056431446442020) (lf 1138821)) (node (lf 56627600613411) (lf 1144030862041055256) (lf 56627600613411) (lf 56627600613411)) (node (lf 1679437) (lf 1080981565829988404) (lf 1679437) (lf 1679437)) (node (lf 1108016365720846502) (lf 1103500669115629636) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000833945388945089052676) (lf 102258473926663) (lf 8781623050071129653290) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 139646432870428) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8855419045659984740416) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 7453232278088559411208) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029715) (lf 1008908580172857402) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576050203) (lf 119852807651368) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481624) (lf 8412724223781565628506) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2007261) (lf 101164465848332) (lf 2007261) (lf 2007261))) (node (node (lf 4228112407) (lf 94560953106456) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8265006130714777223212) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 1103469879702585366) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 7969732112650693017622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 7453376408669798318116) (lf 2483101701)) (node (lf 26940786647049) (lf 1117015860944044056) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1144039658134208564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196222757368004648) (lf 134706147213416) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81605370723245044590002182) (lf 9060122664) (lf 972881985465417790) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1008911876090232860) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 8265105227498765598796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974899) (lf 101164197412872) (lf 974899) (lf 974899))) (node (node (lf 47830836387863) (lf 963886877818667092) (lf 47830836387863) (lf 47830836387863)) (node (lf 434205) (lf 1026926274868150312) (lf 434205) (lf 434205)) (node (lf 122610379350219) (lf 9150621013826612281444) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 35736342732825) (lf 954857684640038936) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369609413) (lf 9150593961442522431532) (lf 15369609413) (lf 15369609413)) (node (lf 15101304993) (lf 1103486373048336416) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 8191246163922941165590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 882806693175001126) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 116553870016540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 9150503897146556252218) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 7969660047360073564168) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 136348770959400) (lf 972881980096708670) (lf 1187857)) (node (lf 1466531) (lf 1008923970718318620) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 8412724220483030745172) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 6493920523659648335884) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 1080983766665396314) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575583) (lf 1144031961552699432) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1103486371437723656) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 7010501419716539875348) (lf 3326217) (lf 3326217))) (node (node (lf 123158188531870) (lf 126450682724376) (lf 123158188531870) (lf 123158188531870)) (node (lf 98531217821735768159698950) (lf 1026922976333217844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 1103478676869480486) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7969741122048971030554) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 116557292929048) (lf 972868785957175334) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 1026915279751708700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069697327248) (lf 8855473085556978401338) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13503584177088541540398) (lf 7969714090555602108424) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1450129) (lf 117656804573236) (lf 1071978764487688286) (lf 1450129)) (node (lf 12819259543) (lf 1144046255204073500) (lf 12819259543) (lf 12819259543)) (node (lf 9076798001593970114710) (lf 9150566962934502342742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 7969714092754625363980) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539877081226) (lf 1144050653854679160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 954857684640104492) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 134699570495500) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326229) (lf 972878684514615316) (lf 3326229) (lf 3326229))) (node (node (lf 15235080355) (lf 1026926274868150296) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 1035940071326974004) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 1103492971191943216) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 8191102054232423186464) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7453376406470775062560) (lf 155653)) (node (lf 55528894308389) (lf 1026932871938015256) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 981901273039798324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 134703329247300) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 123154362794008) (lf 7969786166841337839658) (lf 106507)) (node (lf 4228259887) (lf 102258474123292) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 8486421113790339317824) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 6493992579054663139336) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 126450682724363) (lf 10134659219) (lf 10134659219)) (node (lf 16577257623) (lf 963864884028997672) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 9371954913417183887446) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 8781388846397831544844) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 18143888187405) (lf 102258473926680) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1035922479140732972) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 1103473178103300116) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 7969903248337021779988) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3539301) (lf 765702103586127908) (lf 1335431)) (node (lf 10847144907794660253702) (lf 1080981565829988376) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14832738507) (lf 1035947767908483124) (lf 14832738507) (lf 14832738507)) (node (lf 62129454243941) (lf 1103500669249847366) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918813498284261508) (lf 105557411463179) (lf 7453376415266868084784) (lf 918813498284261508)) (node (lf 16040452263) (lf 981886979388424220) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 9371954901322555981888) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372026984762097385646) (lf 7305676339897124077576) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83417800140907063963435012) (lf 1116994971229945914) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104466155389082) (lf 136347495333928) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930391) (lf 9371972930014716657754) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563640414) (lf 8781541968785162420236) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819112095) (lf 117653515862040) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 7896161321232462676012) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818520) (lf 1103500666028621846) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326247) (lf 828753600967917590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 8781623046772594769956) (lf 2483200005)) (node (lf 32438747504683) (lf 1144039658134208536) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 1144046255204073524) (lf 6375989319) (lf 6375989319)) (node (lf 15906463915) (lf 7305541231908302716936) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695889) (lf 116557292929064) (lf 108864000032838) (lf 1695889)) (node (lf 132503030833297) (lf 1144019866924613660) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 9150611993433217990732) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 7969903241739952013320) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044682629126) (lf 1117009264881107028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956063) (lf 1117004865827602472) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 9150666050922397696102) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 7969687075554907602964) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 1080958476085461016) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 9371972904725949218860) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806339) (lf 1103475378200330276) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 972859989864153110) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 9328361479) (lf 101166210678822) (lf 319495)) (node (lf 26941055082509) (lf 131948911853596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974479) (lf 9371900854828492554298) (lf 1974479) (lf 1974479)) (node (lf 16175177901) (lf 6493929528659879837704) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 94567328546860) (lf 8191264204709729747014) (lf 3288473609)) (node (lf 29140480991253) (lf 1144034160575987740) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 8486529211176512684116) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 1080987064931844192) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 1035953265466703912) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701915) (lf 1103503963624030216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 918836583665713176) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 918839882200645684) (lf 15503909063) (lf 15503909063)) (node (lf 13134550210374361710628) (lf 134701315325990) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 7453376403172240179226) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 7969903254934091546656) (lf 286731)) (node (lf 94569074278532) (lf 963886874261880856) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 1080980466318344244) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 16443179112) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 139647037456408) (lf 101166479114282) (lf 1155211)) (node (lf 7449468971) (lf 117653515960348) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8855392024062220468288) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 738665112659066888) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 139647037456436) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 1116987273641295912) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287332377) (lf 9371972927815693402198) (lf 53332287332377) (lf 53332287332377)) (node (lf 206716307046488) (lf 828755799320117260) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214846491) (lf 119852807454744) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 7084387488397454164012) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 1103486372243030036) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244315) (lf 828750302432985110) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3342697) (lf 7453277329477995986980) (lf 1335443)) (node (lf 1035923583015338118) (lf 1026940568519524376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026943867054456884) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243881) (lf 1103500669518282826) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253969) (lf 117656804573212) (lf 8781541988576371720240) (lf 253969)) (node (lf 35737416605737) (lf 1080966172666970140) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 8855473088855513284672) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662138928) (lf 7969786148149640167432) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 116558232961156) (lf 963875882433953856) (lf 116558232961156) (lf 116558232961156)) (node (lf 483381) (lf 954865381221548072) (lf 483381) (lf 483381)) (node (lf 16711950553) (lf 8486529217773582450784) (lf 16711950553) (lf 16711950553)) (node (lf 140203773386943) (lf 8781623033578455236620) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579355) (lf 126450682626072) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 9371900847131911159852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101321437) (lf 134702523695130) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 7305676347593705472022) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 828755801064947750) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 1117024657037197336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695943) (lf 8412580091001303466042) (lf 1695943) (lf 1695943)) (node (lf 15235375275) (lf 5682263782215928414216) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302663) (lf 123154631229480) (lf 999917876880851032) (lf 1302663)) (node (lf 1080961229026328720) (lf 1008922871206674460) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 8043744303011894837332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 1071931485487693832) (lf 2023651) (lf 2023651))) (node (node (lf 963857191810515078) (lf 1008923973335646294) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11732696719620923834398) (lf 1035944469373550632) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999920078253801626) (lf 1103458883646619656) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 828750302298767380) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 105557411659800) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635)) (node (lf 3326271) (lf 6125039693076896153626) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1368199) (lf 9060024344) (lf 882796793409601574) (lf 1368199)) (node (lf 95119232770189) (lf 837764092583575580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679505) (lf 8486484160886587736122) (lf 1679505) (lf 1679505)) (node (lf 1957999) (lf 675614717875765256) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 102258474123275) (lf 999907975907491910) (lf 11879456909)) (node (lf 12416606359) (lf 1035953265466703900) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068439) (lf 9150621005030519259220) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1080989264223535204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751483038) (lf 1080990361923141672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451415) (lf 1103475376589717516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 747678908983590932) (lf 3244303) (lf 3244303))) (node (node (lf 6644097059) (lf 1008908577555300376) (lf 6644097059) (lf 6644097059)) (node (lf 14564253893) (lf 1008911876090232884) (lf 14564253893) (lf 14564253893)) (node (lf 125909316706469) (lf 1103490771766001706) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391821) (lf 972862188887408666) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 1071944679627227168) (lf 548899)) (node (lf 1026915284114751620) (lf 1035944469373550616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 1008923970718318644) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 1103503967247908926) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 9060122652) (lf 8781541985277836836906) (lf 1155085)) (node (lf 11879702699) (lf 126450682724380) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 9150548936441364922432) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735727) (lf 828753600028393480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 954865384644313146) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 112155286732840) (lf 16644571321) (lf 16644571321)) (node (lf 12691792317210438565912) (lf 9150666042126304673878) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1121531563521802424) (lf 792710507210866700) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080595991) (lf 131948911755288) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 9371783753541599313964) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194702) (lf 1103503964429336596) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211553) (lf 6493992586751244533782) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3285391) (lf 891813892295540772) (lf 1089541)) (node (lf 26940786663433) (lf 1026943867054456856) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 1035953265466703924) (lf 13758931085) (lf 13758931085)) (node (lf 66527500738601) (lf 134704670769240) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385055) (lf 136348770959388) (lf 8781623053369664536624) (lf 385055)) (node (lf 91880723694654925561987088) (lf 954868679756480540) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 7896161338824648720460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990128) (lf 909828288926007304) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14228299908) (lf 1116998269764829248) (lf 14228299908) (lf 14228299908)) (node (lf 532525) (lf 1144016568389681192) (lf 532525) (lf 532525)) (node (lf 1558297154224275530) (lf 9150666047623862812768) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203706269886) (lf 6124994653782087483412) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1318945) (lf 94561490010136) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 9371909854331165917228) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 1103472079396962336) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 972878684648833046) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8191147093527231856678) (lf 11074117765)) (node (lf 12550774955) (lf 3489988636) (lf 12550774955) (lf 12550774955)) (node (lf 14966972619) (lf 7822338323837052616762) (lf 14966972619) (lf 14966972619)) (node (lf 129757540335786) (lf 6493920521460625080328) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695903) (lf 131948911853579) (lf 7453376422963449479230) (lf 1695903)) (node (lf 1466419) (lf 1117009263874179100) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9150548947436481200212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1144031962157006934) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 1026938369496236072) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454609) (lf 119852807651352) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 963872580610506804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 1103503965503078436) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 6493992588950267789338) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 102263641554968) (lf 8781541983078813581350) (lf 22541666230281)) (node (lf 792728653582860428) (lf 963864884028997660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843345) (lf 8412724206189379584058) (lf 1843345) (lf 1843345)) (node (lf 69826572574767) (lf 6051252706886319079432) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187977) (lf 105562444922932) (lf 8781623067663315697738) (lf 1187977)) (node (lf 16577405095) (lf 1080990361923141660) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040055) (lf 828747003226963980) (lf 2040055) (lf 2040055))) (node (node (lf 837756402512576650) (lf 1117019160754192486) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 837764092583641132) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424395685918) (lf 1103490769752735756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 7969786154746709934100) (lf 3178773) (lf 3178773))) (node (node (lf 15235063971) (lf 918839882200645656) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 1116998268757737524) (lf 14564253833) (lf 14564253833)) (node (lf 1099004218327990436) (lf 1103486374122078256) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 8781388857392947822624) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 747687705076613156) (lf 1204357)) (node (lf 56628003282983) (lf 981902372551442456) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 1117010363385823284) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071983720075411622) (lf 1103503967650562116) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017446539126980612) (lf 102263641554972) (lf 999892582744703018) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 864793387331960860) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 9150566950839874437184) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718415) (lf 7969741112153366380552) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004497941) (lf 1008908580441292858) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 123151745187880) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509781) (lf 8486511200076538052698) (lf 123709622509781) (lf 123709622509781)) (node (lf 1941725) (lf 7969849200743446724620) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 3489988632) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8412580083304722071596) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918370892693662) (lf 1103472078725873686) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211559) (lf 8191093041535610290198) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 7969885242734605287460) (lf 4630585349)) (node (lf 57727649128485) (lf 1144037459110920216) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 1080990361923141684) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044840) (lf 5460866824533992112136) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1187979) (lf 9328558120) (lf 104465953521726) (lf 1187979)) (node (lf 132503030849709) (lf 1026926274868150300) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 9150548943038434689100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811091) (lf 7305766411889671651336) (lf 811091) (lf 811091))) (node (node (lf 10256524826167014998022) (lf 1008922873824018516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 368669) (lf 1035933474257109032) (lf 368669) (lf 368669)) (node (lf 122610379350171) (lf 9371981942711529554020) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 675621314945531924) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777241) (lf 963864884028997656) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931077) (lf 9371954890327439704108) (lf 13758931077) (lf 13758931077)) (node (lf 15101272225) (lf 1103489671583268896) (lf 15101272225) (lf 15101272225)) (node (lf 3391797) (lf 8781541974282720559126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 891813892429758502) (lf 13221798021)) (node (lf 1417261) (lf 117653515862044) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7896161328929044070458) (lf 16040845519) (lf 16040845519)) (node (lf 1941709) (lf 8191020976244990836744) (lf 1941709) (lf 1941709))) (node (node (lf 1140957193) (lf 139647037456424) (lf 891820485338775620) (lf 1140957193)) (node (lf 1466515) (lf 1117010363385823260) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 8486511196778003169364) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 828743704692031500) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233365) (lf 1117012563684425818) (lf 48930482233365) (lf 48930482233365)) (node (lf 17114341567) (lf 1144034160575987752) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1103489669972656136) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 8191093040436098662420) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079184) (lf 131948911951896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165251) (lf 1035930175722176564) (lf 13893165251) (lf 13893165251)) (node (lf 55531981545509) (lf 134702523793446) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211591) (lf 7969759136447480545306) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 116557561364504) (lf 8781623047872106397734) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 1035922479140667420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 9150620990736868098106) (lf 1728595) (lf 1728595)) (node (lf 13503521126143398363182) (lf 8191075019440519381000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 119856096297012) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 1144050653250650140) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 9371927891819419615318) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8191075021639542636556) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1144050654123114616) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 963864884029063212) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862875) (lf 1103464382010146836) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 101165002719252) (lf 3162391) (lf 3162391))) (node (node (lf 15235113123) (lf 1035933474257109016) (lf 15235113123) (lf 15235113123)) (node (lf 1777801) (lf 1080976068271767604) (lf 1777801) (lf 1777801)) (node (lf 61029942616135) (lf 1103500667773452336) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 747685506053357600) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 8191246169420499304480) (lf 286725)) (node (lf 55528894341157) (lf 1035940071326973976) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 1008922871206674484) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108203214782563847118798918) (lf 134703463465030) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 136348502523928) (lf 792726999885283370) (lf 221195)) (node (lf 7449485359) (lf 105557411659804) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 9150503900445091135552) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 828752500516749320) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 131950724382772) (lf 10403094675) (lf 10403094675)) (node (lf 855785096216887446) (lf 1008900880973791272) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348761) (lf 8486529212276024311894) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988264484952) (lf 6494001588452941152268) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214830093) (lf 105557411463192) (lf 2214830093) (lf 2214830093)) (node (lf 4765294659) (lf 1080958476085526572) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 1103475377126588436) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 8191327227616722354196) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3408231) (lf 828759099465662500) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1117010363385823256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480331) (lf 1080983764853276724) (lf 15906480331) (lf 15906480331)) (node (lf 66527500755045) (lf 1103503967784779846) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 105562444922908) (lf 7969885249331675054128) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 1008908577555300380) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 8486529200181396406336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1974385) (lf 828759097586614280) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 1116994971498381370) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816283967642) (lf 139646432870440) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885015) (lf 9371981937213971415130) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563640382) (lf 7969903243938975268876) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14966595743) (lf 119852807553048) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 8265096202707324796972) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315872) (lf 134700241584150) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457321) (lf 7305658333195195957270) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 999889284209819684) (lf 4630683653)) (node (lf 32438613270563) (lf 1080990361923141656) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 7527136375461634375738) (lf 7449731143) (lf 7449731143)) (node (lf 16040878283) (lf 7969624018563054534664) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302667) (lf 116557561364520) (lf 1071965575314260038) (lf 1302667)) (node (lf 132504104607889) (lf 1117004865827602460) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 8855473095452583051340) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007267) (lf 8191327221019652587528) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 1117009265149542484) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 963886874261880872) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 9372026979807314968678) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 6051252713483388846100) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 1116987273641295896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 8855473077860397006892) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806307) (lf 1103478676735262756) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 8781623039076013375510) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 136348502523915) (lf 1071957877524906022) (lf 581639)) (node (lf 3288702989) (lf 136347495235612) (lf 3288702989) (lf 3288702989)) (node (lf 16175079631) (lf 8043744288718243676218) (lf 16175079631) (lf 16175079631)) (node (lf 15906676941) (lf 828744803935240200) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 837764098019508268) (lf 8781560015069509140550) (lf 3288604689)) (node (lf 3557072917) (lf 1026943867054456860) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 8855464092651374805076) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17114325179) (lf 1080989262411497512) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 134699302060040) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 2885984291) (lf 954865381221548056) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 954868679756480564) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 1103512761730449446) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 8781541976481743814682) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3293535) (lf 8191327234213792120864) (lf 548875)) (node (lf 125355869642914) (lf 981901273039798296) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 1117009263874179124) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 1103489673596534846) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 9060024348) (lf 7969876238833885413418) (lf 1269899)) (node (lf 4228243495) (lf 119852807651356) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 9371900858127027437632) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058063) (lf 8781388844198808289288) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 139647305891892) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 1144008871808172072) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426865689) (lf 8855473100950141190230) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905708437720) (lf 7969759128750899150860) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214846487) (lf 123151744991256) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7822257251347178405932) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 1103489670777962516) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 7969714098252183502870) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3162479) (lf 7969786163542802956324) (lf 1597587)) (node (lf 26940786663461) (lf 1035947767908483096) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 1035951066443415604) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500754985) (lf 1103503968053215306) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385041) (lf 125353654517788) (lf 7969903263730184568880) (lf 385041)) (node (lf 62125695672361) (lf 1116994970222805020) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237781) (lf 9150620994035402981440) (lf 121510599237781) (lf 121510599237781)) (node (lf 202317723664432) (lf 8191147077034557440008) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 14228299922) (lf 1008911878707740736) (lf 14228299922) (lf 14228299922)) (node (lf 483373) (lf 1035930175722176552) (lf 483373) (lf 483373)) (node (lf 1117015867454570708) (lf 8855464099248444571744) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204243271902) (lf 5682272796012252938260) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819095703) (lf 131948911853592) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 8265105209906579554348) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212065) (lf 1103489671180615706) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260715) (lf 7969759134248457289750) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 828759099599880230) (lf 11074084997)) (node (lf 102816082665643) (lf 1144046255204073496) (lf 102816082665643) (lf 102816082665643)) (node (lf 1827023) (lf 8486367067296275890234) (lf 1827023) (lf 1827023)) (node (lf 130857723248842) (lf 5903624711100845686792) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433735) (lf 125353654517800) (lf 118759604682840) (lf 1433735)) (node (lf 8855301943827497320592) (lf 1026937269984591900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511405016791359471638) (lf 8265105231896812109908) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 1008923973604081750) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070832476190) (lf 1080980466318344232) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 990912328639266970) (lf 1103463281693196296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919787536) (lf 112155286732824) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630687883331) (lf 864793387331960884) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 1103490771363348516) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 828750302701420570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 9328459800) (lf 7453376409769309945894) (lf 1630343)) (node (lf 97318390243469) (lf 864785690750451740) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079629) (lf 8855419042361449857082) (lf 16175079629) (lf 16175079629)) (node (lf 69826572574823) (lf 6051225685288554807304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187981) (lf 102263909990452) (lf 8781650087062056714310) (lf 1187981)) (node (lf 12819308711) (lf 1080989262411497500) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 9371981933915436531796) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 7305586270103599759372) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407194820755) (lf 1117018061242564708) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 69825364418639) (lf 1103478675124649996) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 828755799856988180) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 1035930175722176536) (lf 11208532131) (lf 11208532131)) (node (lf 13356277897) (lf 1026926274868150324) (lf 13356277897) (lf 13356277897)) (node (lf 130307497435301) (lf 1103500667370799146) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375445) (lf 8781623041275036631066) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1080980466318344216) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 1026938369496236084) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 134702925938750) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 3489890315) (lf 7969903260431649685546) (lf 42334217805837)) (node (lf 11879702695) (lf 131948911951900) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 7010510420318724866056) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 963872583899070522) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 116553870114856) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457816) (lf 9372026971011221946454) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905573990584) (lf 891813890684928012) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 4228112411) (lf 136347495137304) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 7896071249239915102252) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 134700107366420) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 7010501420816051503126) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3309935) (lf 101166076461092) (lf 872488965)) (node (lf 57727649128487) (lf 1035951066443415576) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832738445) (lf 1080989262411497524) (lf 14832738445) (lf 14832738445)) (node (lf 66528037642281) (lf 1103512765085892696) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647199) (lf 139647037456412) (lf 999895881279586352) (lf 647199)) (node (lf 91882494582086001678942224) (lf 963875879145439260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406036) (lf 8265096220299510841420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974947) (lf 972878683709308936) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1144019867529101376) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 963875879145439272) (lf 532509) (lf 532509)) (node (lf 1558297154224275482) (lf 9372063005305799114848) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1148553160883421374) (lf 828744804740546580) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 35736342749213) (lf 837764092583575576) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 8855419034664868462636) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 1103478676466827296) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 101165136936982) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 792724800862027814) (lf 13221601413)) (node (lf 12550791339) (lf 102258474024988) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 8412634134196832010298) (lf 16040714443) (lf 16040714443)) (node (lf 130857051963562) (lf 828743704423596040) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695919) (lf 131950724382760) (lf 891817186803892286) (lf 1695919)) (node (lf 3557187603) (lf 1144030862041055260) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 9371909876321398472788) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 1144031961552699403) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117051) (lf 1035945568885194792) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853197) (lf 1103478674856214536) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 6493992585651732906004) (lf 3260681) (lf 3260681))) (node (node (lf 105563922088080) (lf 123151745187864) (lf 105563922088080) (lf 105563922088080)) (node (lf 12027736550504384708614) (lf 981886979388424244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859779) (lf 134701181108260) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 828753601236353050) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990424) (lf 7969903258232626429990) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 981879282806915100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1974417) (lf 9150611983537613340730) (lf 1974417) (lf 1974417)) (node (lf 69826438291535) (lf 828750301493461000) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879587985) (lf 116557292929076) (lf 999917871512141912) (lf 11879587985)) (node (lf 16577405079) (lf 1117019159478976540) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 8412697199984778100822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 7969687071156861091852) (lf 17114783975) (lf 17114783975))) (node (node (lf 981871590588432522) (lf 1144040758518464614) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 864785690750517292) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658223678075989245982) (lf 1103492968776024076) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195157) (lf 792714905257377812) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 954868679756480536) (lf 11476983971) (lf 11476983971)) (node (lf 1777861) (lf 1144019866924613684) (lf 1777861) (lf 1777861)) (node (lf 9003074083391570215076) (lf 1103489672657010736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 828753601639006240) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 8781397866791225835556) (lf 1335429)) (node (lf 10846892702916925472774) (lf 1008923970718318616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 182524098199620) (lf 1144031961552699444) (lf 182524098199620) (lf 182524098199620)) (node (lf 1108012517094375590) (lf 134703328591940) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 102258473926667) (lf 891813893100847152) (lf 112711552868493)) (node (lf 12819226795) (lf 918836583665713180) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 8412724209487914467392) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718383) (lf 8191102041038283653128) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190542357) (lf 1026922978950807610) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 125351036878888) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 9150593986731289870426) (lf 14564384981) (lf 14564384981)) (node (lf 16376496348) (lf 7969876222341210996748) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375858207) (lf 102258474024984) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 8855301941074556616748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371950412022486253726) (lf 1103478675795738646) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227943) (lf 738672809240461334) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 8191246171619522560036) (lf 1409392645)) (node (lf 57727112224777) (lf 1035953265466703896) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 1117019159478976564) (lf 5302214727) (lf 5302214727)) (node (lf 13282196226605860028456) (lf 6124949611188743929864) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1187975) (lf 102263909990440) (lf 972885284000301124) (lf 1187975)) (node (lf 132504104607919) (lf 1035933474257109020) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 8191246156226359771144) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 1008922874092453972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1080969471201902632) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 9150666049822886068324) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 6051225691885624573972) (lf 3219847) (lf 3219847))) (node (node (lf 53328528777233) (lf 1008900880973791256) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369674949) (lf 8486529189186280128556) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976714764448) (lf 1103500666699710496) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473717) (lf 7969903249436533407766) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3441023) (lf 909828290939273254) (lf 1105927)) (node (lf 26941055131685) (lf 123151745089564) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695949) (lf 8265096210403906191418) (lf 1695949) (lf 1695949)) (node (lf 1941677) (lf 666607518621007880) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 139646432772107) (lf 8781541999571487998020) (lf 2214731789)) (node (lf 12550824099) (lf 1144031961552699420) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8855446078252865290324) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 48929945329673) (lf 1144034161180262490) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117039) (lf 1026943867054456872) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008927827197329612) (lf 1103490769484300296) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195149) (lf 738671709728833556) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079184) (lf 136347495333912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503777987) (lf 1080966172666970164) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 1103489671985922086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7969786158045244817434) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421958) (lf 117653515730951) (lf 999890383721447462) (lf 9740061028098951421958)) (node (lf 1433647) (lf 1080958476085461020) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 9371981919621785370682) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541343790) (lf 720650714149552136) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1543675923) (lf 123154362794036) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 94561490010152) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348821) (lf 8412724221582542372950) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 6493992581253686394892) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 2684583960) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272032) (lf 981879282806980652) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025162959) (lf 1103466581033435156) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1080969471201902616) (lf 1351717) (lf 1351717)) (node (lf 118760544960648) (lf 1117004865827602484) (lf 118760544960648) (lf 118760544960648)) (node (lf 61029942616103) (lf 1103503966308384816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 7969786161343779700768) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 891800694129475616) (lf 548869)) (node (lf 125905692565667) (lf 1117004865827602456) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 1026937269984591924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798886) (lf 134704671424600) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 136348770959384) (lf 891813892698193962) (lf 352267)) (node (lf 3154468903) (lf 112155286732828) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 9371864829330008408128) (lf 14698586323) (lf 14698586323)) (node (lf 16175194319) (lf 7010501413119470108680) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 136348502523956) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 1026915279751708712) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882073) (lf 8855464093750886432854) (lf 66526426882073) (lf 66526426882073)) (node (lf 206716307161192) (lf 828753600296828940) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946329101) (lf 116553869918232) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 1116987273641361452) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 1103478675661520916) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 972858890352525332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3457383) (lf 7010555471708161441828) (lf 1335435)) (node (lf 15503515811) (lf 1144031961552699416) (lf 15503515811) (lf 15503515811)) (node (lf 13758980237) (lf 1117012562409111604) (lf 13758980237) (lf 13758980237)) (node (lf 57731273498665) (lf 134703462809670) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891648401546) (lf 116557292929052) (lf 8191246178216592326704) (lf 918828891648401546)) (node (lf 1450033) (lf 1026922976333217820) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 9150611986836148224064) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856913457) (lf 7010555456314998652936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840616371656237060) (lf 1144016568994218042) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855786745484361882) (lf 864793387331960872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 9372026973210245202010) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563509310) (lf 8191327223218675843084) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10671579287) (lf 123151745089560) (lf 10671579287) (lf 10671579287)) (node (lf 11953868503918561476612) (lf 8855392013067104190508) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315872) (lf 1103472078994309146) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7969741119849947774998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 8781650068370359042084) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1117019159478976536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 7896071256936496496698) (lf 7449862223) (lf 7449862223)) (node (lf 16040878251) (lf 630578721601978376) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433739) (lf 117656804573224) (lf 972888582535184458) (lf 1433739)) (node (lf 864788446912544912) (lf 1144026463994478620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 9150621000632472748108) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 972852293282758664) (lf 2007251) (lf 2007251))) (node (node (lf 14429642899) (lf 1144030862645379156) (lf 14429642899) (lf 14429642899)) (node (lf 11732417495893935505438) (lf 1008922871206674472) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867210) (lf 9372063008604333998182) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 6125039689778361270292) (lf 3350935) (lf 3350935))) (node (node (lf 87046200935750735069642768) (lf 1144008871808172056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 9150620983040286703660) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 134702523777060) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 999881587628425238) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 9059926040) (lf 7305766428382346068006) (lf 1122439)) (node (lf 97318390292645) (lf 139646432772124) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843405) (lf 8412679170193105797178) (lf 1843405) (lf 1843405)) (node (lf 15906676909) (lf 7969669054559328321544) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 1008900883591462956) (lf 8191327255104513048646) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1035951066443415580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068487) (lf 9150611997831264501844) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325167) (lf 1117018059967332392) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701903) (lf 1103463281961631756) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 7010510426915794632724) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 963872580610506776) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 963875879145439284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 1103478677137915946) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195211) (lf 7969903251635556663322) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 972865487422292000) (lf 286739)) (node (lf 1026915284114751620) (lf 1008922871206674456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 1144030862041055284) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 1103490773108179006) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 94567060045852) (lf 7453376411968333201450) (lf 1400971)) (node (lf 7449468967) (lf 123151745187868) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 8043744292016778559552) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058031) (lf 6272640657369000624136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 864793392096739386) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 102258474123304) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769369) (lf 9150621006130030886998) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708437688) (lf 765688909446594572) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228128799) (lf 125351036682264) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8043618180232095678508) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1103490770289606676) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293467) (lf 8191075027137100775446) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3244399) (lf 792723701350400036) (lf 1597603)) (node (lf 22542605918217) (lf 1117012562409111576) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 1080987063388209204) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642341) (lf 134703731245130) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 126450682527755) (lf 8191327243009885143088) (lf 647185)) (node (lf 62126769446953) (lf 1144016568389681180) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 9371981922920320254016) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 792708308187611144) (lf 16175194289) (lf 16175194289))) (node (node (lf 116558232961156) (lf 1026926277485690944) (lf 116558232961156) (lf 116558232961156)) (node (lf 483357) (lf 1080966172666970152) (lf 483357) (lf 483357)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 140204243271870) (lf 5903633724897170210836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966579351) (lf 136347495235608) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 8412679162496524402732) (lf 14295802051) (lf 14295802051)) (node (lf 15101321433) (lf 1103500666297057306) (lf 15101321433) (lf 15101321433)) (node (lf 3309867) (lf 7305703369191469744150) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 7305703377987562766374) (lf 13221568645)) (node (lf 11745468587) (lf 1144050653250650136) (lf 11745468587) (lf 11745468587)) (node (lf 1958095) (lf 8855301948771138011194) (lf 1958095) (lf 1958095)) (node (lf 130857723248810) (lf 6051198663690790535176) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695879) (lf 126452897726504) (lf 1071975470918910040) (lf 1695879)) (node (lf 1080969475564880016) (lf 1035944469373550620) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215052822) (lf 8412679184486756958292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575611) (lf 1117009263874179112) (lf 12953575611) (lf 12953575611)) (node (lf 999919527894007962) (lf 1103464381204840456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 8191075026037589147668) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972785569808) (lf 116553870114840) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630687948871) (lf 918836583665713204) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 1103492970386636836) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 7969714100451206758426) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 9060122648) (lf 8191246172719034187814) (lf 1122313)) (node (lf 130304007577765) (lf 918828887084204060) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174915729) (lf 9150566947541339553850) (lf 16174915729) (lf 16174915729)) (node (lf 62129856897103) (lf 6125012661583527231496) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715081) (lf 105562176487476) (lf 1071965570348154950) (lf 10805715081)) (node (lf 12819308695) (lf 1117018059967332380) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571270) (lf 9150666041026793046100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 7969669056758351577100) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073901723) (lf 1144039659006836836) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1144040757645852712) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 134702523580428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7969759133148945661972) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 1080966172666970136) (lf 11476967587) (lf 11476967587)) (node (lf 1777863) (lf 1035933474257109044) (lf 1777863) (lf 1777863)) (node (lf 1099008066820260036) (lf 134701583761450) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391829) (lf 7010501426313609642016) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 828753601907441700) (lf 1106053)) (node (lf 1368103) (lf 1117009263874179096) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1035945568885194804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720846534) (lf 1103490773510832196) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 80999653353768227677749252) (lf 9328558108) (lf 972870984980430890) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 136347495333916) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 8486484164185122619456) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 7305658325498614562824) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 981886982408585274) (lf 1220629) (lf 1220629)) (node (lf 4228341787) (lf 117653515960360) (lf 4228341787) (lf 4228341787)) (node (lf 12691900407449987498008) (lf 9372062999808240975958) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007277) (lf 972878683977744396) (lf 2007277) (lf 2007277))) (node (node (lf 6375596059) (lf 139646432673816) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8043645201829859950636) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194654) (lf 1103512760522489876) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277089) (lf 7305649325995941199894) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 8191210142822503530532) (lf 1409359877)) (node (lf 57727112241161) (lf 1080987063388209176) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480269) (lf 1117018059967332404) (lf 15906480269) (lf 15906480269)) (node (lf 13282160193960349040680) (lf 134705073422430) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 647215) (lf 94567328481320) (lf 1071953475720249392) (lf 647215)) (node (lf 91882494649641645491159056) (lf 981890277923356700) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9002984002601856041108) (lf 9150539935839179931724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 999900281473581064) (lf 974931) (lf 974931))) (node (node (lf 47830433718291) (lf 963886877550231636) (lf 47830433718291) (lf 47830433718291)) (node (lf 434221) (lf 1008911876090232872) (lf 434221) (lf 434221)) (node (lf 1558297154224209946) (lf 8855473108646722584676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 7969669061156398088212) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793625) (lf 864785690750451736) (lf 53328528793625) (lf 53328528793625)) (node (lf 14295867589) (lf 8412724198492798189612) (lf 14295867589) (lf 14295867589)) (node (lf 123709890961569) (lf 134702523744288) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 7453376400973216923670) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 855785095410728998) (lf 11074183301)) (node (lf 12550758563) (lf 105557411561500) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 8855355991966666555450) (lf 14966972615) (lf 14966972615)) (node (lf 1974509) (lf 7305577260705321746440) (lf 1974509) (lf 1974509))) (node (node (lf 7600842271574581133446) (lf 136348502523944) (lf 8781541996272953114686) (lf 7600842271574581133446)) (node (lf 1532083) (lf 981902372551442460) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 9371927890719907987540) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019663920054450) (lf 6272559594774731063308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945346057) (lf 1008926172358901850) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 1117010363385823272) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 134702523547656) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 828752501322055700) (lf 3293449) (lf 3293449))) (node (node (lf 123156108132496) (lf 125351036878872) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027736550504854511622) (lf 1008908577555300404) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859747) (lf 1103512761596231716) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 7305658335394219212826) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 105562176487448) (lf 8191327237512327004198) (lf 9739988966106397196292)) (node (lf 1062946280693907596) (lf 1008900880973791260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079569) (lf 9371972912422530613306) (lf 16175079569) (lf 16175079569)) (node (lf 69826438291503) (lf 7305631303900850290696) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1319057) (lf 116557561364532) (lf 1071975465952804952) (lf 1319057)) (node (lf 12819259559) (lf 1117024657037197340) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061472918) (lf 8486484176279750525014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 828750301761896460) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983952621706) (lf 1117024658312331376) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691323553) (lf 918828887084269612) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195735) (lf 1103500665357533196) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 882806691967041556) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 1008911876090232856) (lf 12013854883) (lf 12013854883)) (node (lf 1613961) (lf 963882476215304244) (lf 1613961) (lf 1613961)) (node (lf 1099008066820014244) (lf 1103490772168654896) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424599) (lf 7305658338692754096160) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 6494019616045590200356) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1026938369496236056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098199564) (lf 1008926169741606964) (lf 182524098199564) (lf 182524098199564)) (node (lf 1108016365720617126) (lf 1103512763743715396) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 102263909990428) (lf 972878686393663536) (lf 112711552835717)) (node (lf 16040452267) (lf 954865381221548060) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8486511185782886891584) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452495) (lf 747672311913824264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 1035930177937129530) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 126450682724392) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043093) (lf 9371954915616207143002) (lf 136903762043093) (lf 136903762043093)) (node (lf 2089087) (lf 7453376395475658784780) (lf 2089087) (lf 2089087))) (node (node (lf 10805829787) (lf 105557411561496) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 134702523662358) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 8781388851895389683734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 8781541981979301953572) (lf 2483134469)) (node (lf 57727649128457) (lf 1080989262411497496) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1144040757645852724) (lf 6375989323) (lf 6375989323)) (node (lf 16040960171) (lf 6493884492663606050824) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302673) (lf 105562176487464) (lf 909835988728627270) (lf 1302673)) (node (lf 106114751766673) (lf 1080969471201902620) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 8486529206778466173004) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987))) (node (node (lf 10256777027746147745798) (lf 1026937272333533268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738356244527) (lf 1116998268757737512) (lf 35738356244527) (lf 35738356244527)) (node (lf 121510733373595) (lf 9372026978707803340900) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 6125012668180596998164) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 1026915279751708696) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295801989) (lf 8855464070661142249516) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 1103503965234642976) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 8191264178321450680342) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3473791) (lf 972878685722574886) (lf 73735)) (node (lf 26941055131661) (lf 125351036780572) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 8486457139288823463994) (lf 16174932173) (lf 16174932173)) (node (lf 16175177957) (lf 5903633718300100444168) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 139647305891880) (lf 8781623064364780814404) (lf 3288473613)) (node (lf 12550824083) (lf 1008926169741606940) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 9150593983432754987092) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 1026943869403299936) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117023) (lf 1035951066443415592) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 1103492968507588616) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8781388850795878055956) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531856) (lf 139646432870424) (lf 123158188531856) (lf 123158188531856)) (node (lf 14430101703) (lf 1116994970222805044) (lf 14430101703) (lf 14430101703)) (node (lf 1603338648727339076) (lf 1103490771497566246) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260743) (lf 972878684917268506) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 117656804573208) (lf 8781650069469870669862) (lf 79174032212100)) (node (lf 3288719403) (lf 1116987273641295900) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9150666026733141884986) (lf 6107603027) (lf 6107603027)) (node (lf 110621361578709332299202606) (lf 6125057697579801018376) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 125353654517812) (lf 1812111379) (lf 1812111379)) (node (lf 16577454247) (lf 837764092583575592) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882133) (lf 8855446079352376918102) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 7969732107153134878732) (lf 2023639) (lf 2023639))) (node (node (lf 2214830107) (lf 94560953008152) (lf 2214830107) (lf 2214830107)) (node (lf 106115624206496) (lf 1008900880973856812) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862871) (lf 1103469879568367636) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227927) (lf 8191246162823429537812) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 1144019866924613656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1144026463994478644) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 134701986414640) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 972878685319921696) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p33269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49663a3809aa373017c05c805f2371495e1b781c4a4ab021c8ed52538fb21d3a8a4c05f22911da605c87e70ed147e68fc81cca4a30e2420351bba37602e2927c2872325493607c91bca4971f6c3f3c8530fcd46f6047829301ad1d9e02f80b90ece21443a78079000a48c23eec7210ae91dae05c91bd027901de05c87670ed62144421874f0fba01dc00383d0a49301ac14a80d6a48f0654042810123b54916125800f02c9490e23580d6a483030c167523f8bb2083a91ec7530f5548de071843d246d452611982b72292464a3b8c771017148ee390834ca473017c0a9813ca46f08fc3a0c05f0e8148d63b380b8a46702e43b388510e9e01e2918c215043d486e90d80b89083215442086c0a45f054c070807d80be01f2916c05f045e00e403a522b86320d1a914c7530f69489e8c7807ca44b054c070823305021e82911c05f00ed488602f803b00ed487e1b782b6a33f062405f80d10e4219fc1a586a506da0b3a3d0c05f2392203c3d0821d001e00148cf51c980be1d5c3c191c8a37746ec111521d8e420d2a90dc76d0f8f20cc3e351a9802a02e48d4873a8f5f203c3d747d590861f5290cc1ef04ed1f8e3e687e28e8f1d1c05c426b80a609ac90bc1ef041548563b480b8a4270de41895211a3be0712907c373061d4836176837e93df27bc19589daa417017c06d809700ee48263a9875ea40f040409d42478632091a902c3130611480e24185610a6948062b08d30a3ff06a414b836aa3fb11fc25051fb810e091a8fcc77f0f29461e033804b230d330e033804b19851d8e3d7880f0ec5475604580eb04da47523d2c83d0f4947de05f80cb238d47d61f184f8a2f711fc286917a8e971d2c3f951f38dc21c1a400c8551001212642588488edf1dbc05c51478ff2206443047ef90aa1fba3d3c7a7228e0aca8f8c6e90aca1c9a8f7c625222d4636074918c90af216442b91748eeb1dd44298750a3db113c06b51eb88b61662535c32b14d51ea605c91a90f5147a642887a6a3cf0cac5c451e58b5e13d28f1c1e70c0608928f0c8430f39477e3ca875390861d4a8eec1530389476e03080b9237a050a8ecc0f70b7607723aec8530eb9475e882881aa3ab014c05051cd90a61ea28ddd1bb0f3946de03191cc8f33062c0be80b901321d1e3b388510eb51d163f180b90e8e1dc239cc7990f421ce43a2874f0fc246da8e9c76b01711d0605c87670ed61ce43a0874f0fba46de8db8078a3a3210c3ee51cf8f42203c3f051cd83ce087a8e5c389098e0f628e4c075000604ea3d9c09705661d7442987b2a38f012c03f51c58122470e22480d6a38346f405c51bfa37202e23bfc8430efd46f63bf91bb90861daa8dcc76d227e04ea3dcc7450f7146de00383d2a31b022c8c6477b90a21dea39ec0610e7946d6030803901c2054c8d9c075231f02e48c7874e8f1b20cc3c6519ba3361e628d8c193027546be150830aa35b21443cc51ab90a61e223ecc8510fb146a64298768a34f1e440e351a581ca071405c918f0f2105de0468176a34702fc163473d820202e43b387690ed61ce439e87410f221e243bf81c702ce158409e51a181ce01fa3c0c78110661e7a8cfc13b00ea46763bd919b90a21d3a8ccc793232f214c3ba51958e8a1e8210ac7a101721d143b7420d841a007410a4179811a05e28c9c1e7043905e60858178a3230acc05c87b1231f21443b3518d80a202828c5c06b054207b4115483b90be1aac3a4c7491075441e8838704a313007c017820aa30f03bc03f5185811a05e2884c6e12211460e345872ea3031b741db855b096545fe0fb81f90dad45f636c85290e1945ee25191798fe61c243a5c74b109d1d363a68856a2ef06ec2d251758dc21c9a8b9c8470f7721543dd474d8e9a2114384517183620dac8b7c0d50b3545b637986d906221c428b5c6e10e1145a689d8030a2cf169423e88150fe2128a8b2c5a322c71fbc42a8812a2c3120c29a515f88fe128a8aec5550e391fc642587f0a2b71bb4397515980ae083a8abc6d90e191fd642c87f4a2ab0b1415e80d6a2a70a7412c48398e461aa442b885910714546382914f8b464536424884b1029332623e84a0998f13a42708114998b019c661c0f100fd3306083812889ef0e4c27b4cbf820604a262bcc5718b33164311862f198d316666486251989315e6618cc10c5232fa62acc5518b218bc62b514b856a45263cc914790a21ec28a2c457035e13a42ca51438186034c0eb51418fbe44fe4198780a27b03240678030a27707c40f986d6a273116c06b51378212125a7c2c44d22693dfe7c28f3909863dfa89ac1a50b291c4e3778712a26703bc898c1a103ad44be077912d80ce01fa402c8511009077e081812a83b3077c05f81d8a25719a438e47158db21c52894c6d90dda1c42893c379059d449614c86a289ef0244228841689e313dc36684f0a24716e438e45ab8b561c72890c1a503ae16b438e511b87d213c22cbc091071a446a2c9c59701a6164a88fc1a50b6644762268598a23710842248416a23307d412c51178e0e178488ac847103b215440e51138d8e4446334910f8ab21c72886c6d50d9a069c0d48308a217118423980d6a2131c1c3929107908a441642c8856a2071b942838708a203044c0ba4cffa202337427f8cfea203140c2848cd0a1ff12242458030a1fb158487dc4830a65) (ReplayFast.packedGroup 6 0x494c03c5327833e4c22992c1a501ee4972421c061098e210c8a08142a6471dec3ad53218306025a98fc28306de0d1a98ec6db04214c6e01d80e3047e01e298cc5cf0c994c5e141836f0ede1f241a3531581be106c020809aa62700ec1e99311a4a6488a987c5510ab205d400d80a2a61b012405145878b0e12342a3530b834e042c0b953098a824402983c6f70e5d4b0604b92c1038d4c160cc813aa47b038c119828703ce48f2981c105033e05ca95dc65925754c060b981770226151a97fc5b70e3916d62da871ca5fb00e403c52838bae4a0a307c29923191826304860f0dad463635782ce84e303d48c6805104e2028c09992fb8ab64be636e871c872f0e5c1ca86d68edb021c14483190ed94bde8cd821ea40f481c3c0821c886f09c421b522d8d221cb28e7c1e3245a466c10e4221a39e0882091c33702454bd622b83e6a5e705f40e252f180d206b406b52ef8dee15fc39852eda4464bae9048098a5d3015c65f52e78cb6194a972c5c90bdd4b8e3428650a4d701a493546b18d621c72970c28b23a54b7e2d981daa5bb198438e52db86d64b6616b8324a5af0b1c96ac2cf0cc609e21a9c35301ad4b4e14b81b124bd4b460d89138a59f1a8c966c5cf0ca54b2e28e848523014b261c283d0a58f1a1c06b52c5897a052a961c7cd0f454a260d6806925114b063ae8792a57f004c1e952b788b64ada180c30105f21b5a95ec2810bfa1a9c33d5139854a44e295dc5c90ca5473e8e783d68ebf1ddc3af52b98b9e1872879c6570ca543c6879844721e14ade39592a8a56b1d4c91152b3866e025a958c7810449005609e913f002910d6076843501454abe40c87710e9e1f8c03c800707a1452e14085fd0d4e452c10f52ad843e1e6c3d187430fc620a41d583d509fe18e2955c4c70285469e40c91a6a5530a9435152a7893e049291ec25f006a48f2952d13b04254a8e03c92a1a336493a94fc04d22594a762ff838507a54a6e22583e6886f10dc05252998dee1cb294bc65d04e94a56152929388b2035a948c20b03e6194a93bc65b0e3949ce0158212a4c3062c0bd8037242149660768433014948f6124923d00e91e9e043825d03ca1e9a1c8c0f703ad0e3e1c8838f0dad494603a919d2361491e37b857f0e5948e6025912ca46f205c2d147b381be00fc13187b2a46b0c340a5523182a646c2912d1cd0f850c3637f8306860b0c14367830ca43f088c905d1cf07a5467e223919e8e7b065c39e47a784fe1e9a3d9c0830f65478e0419258a397018c91851bb80c646ea3ccc0dd0f31471e0449236a2930a048a4473980ca1ce28dac18d236921660319276848f021c12348558506487a429c08924a11f7622387dc90a30a34923484b80ca478a421c43f239520fe041920a907b0634939483780da498241ac18d247120ce0c69224905b015c099407980be01e203ac05f00e901ee02f807a82cb02140b2421d80c6087204dc08301350926043824882cf02140b3416b810a05aa1eac06507a90f4e03283d2812f020c04b4405811210121e8c06507a10f6603283d887af01941eb4169810a05a2110c063044108960318224843f018c10f422380c6088a0a1c061028504f6030813c827f018409f414180c2050209dc0610275100e04484028133020c04c424b810e092a203c089080d1c3636c870c905701a48e347f790961fda3f5c8550fd51cfe421873e8eef210c3bb481990a248d239bc8510e6d1f96428882c8f9f21443f247c18f9e1f0240bc819102d1fe640c87f88fe720643f94827907a209a40fc83d103d1b0642c86c08f9b1f3441b48298f9a20aa408c7cd10211ffe3e687fe8faf1f343eb480f901e20d2405c80f10511ff6419880a8fa720cc3fe479790661e5a39dc8530e751d0e42987d28d8320fc36040158e86005239fc73f00291cee39d80148e6f1cdc00a521181c2017c908528f863206541448346a51b017c0c580e302b208cc01b817b2421493e031924ea363040403091b0a50b062c9425153811e454a389c6d90e25330602b8cc0882f024420b40a9811602a2052c08b014917c636d85f0845701ac1154259811e096288cc08f223112d636e84b48147022c05140a181160282053c08b014d052e034814a8bdf1b6c2f745f78db617da2f9c6db0be517d636d85f489771b7425d44b78dba12da259c6dd096512e636e84b88e1f1b6438747118db21c42880c08d220105d6046817482e702340b9528b8dde455a944c2a523d91e9e3d38248a50f057c0e35211a42201d2942c08501fe05ec0b252838baa00c2922c6650e39486e33482748e1b1494378870c8f5b0a0c072836f05651e2604387970f2620cc42987ad0f124912903c19500c6481a7c2c5b31f0915a62b5856924360d32940c051025149fe0d285b103ad49f62d881d887cf01b41f3527b8b32166c246854ca4f3197413b522b8d0a1cca8c9d1c90f93203c3e4479d851a018c0ca922b0f3a464a93bc28d032a0c648c9834d0f3b1e7442187c48fd31f343f4478790a21e1a93ac08301be098c01f8096a4e703f40a6813aa4e300b41e4526f811a06ac92f526d8406445a935c1a101ad49a601783c88f530f8c27a476d8f52092a05cc76d0171499e024912ea343012403391a0a4cb01348975263809a3312930c0f90896035a92fc0f924bb113406b525b81e201fe011801d00fd)) (q (ReplayFast.packedGroup 6 0x5c0a78153062207740978f4ea0ff522483e906f0bf641faa44d48921d617f487654898bfe180c87c548780da430243bc877271948de91b886090ef522418888769d5f08b475748c780da01ac345861e917f520427d870d0a52521c43588c71192230c18888bf0386169c40987ef28ee22e2a43c6ed0622521aa45c86f10e70cac439544f91ea513a489c32b1225521e0108017025e032c05e81dd290a522ca4794910652521aa48c91311d2047c439548f80d6019c7a88f47046e3932a45d48b291b24647bac32b11f9394e7ba8e53046e3d8aa45d48703865226198886ea90f23bc487c32b121d5216035806906ca520e16b830ea9031bb4387547f846608bc812547d8cce17daa3dc5c70c3951e6035806906b60c12a3bc11f273151d6324864b0c2d4c7e0c7931ea8e70a048e547398e72087aa38c1e328df0a3c10f46558b9e1952a36c6970b9e185aa35c42b28d30e3420b546781fe06040b354658df21cba8fdc28501be474a2a0c54123091d8618c825f0ec20594001800f23f51d863c7878d0f5e1d841238005012d518e298816aa4770674148923aa3f709fc8fd5461832604040a1545f87361b5aa2ec54309ed516e1438224a8b306640a144098aaa10242c35419a83219eaa2bc33117b9515629093c722154d362bf851b090a4d3427754538d2a1cbaa28c14b061d2b36a289453131e047c566545382360484508545193ae2a4408e8c06a89f219c43c812110dd23d647a8893023e229a47ac11d023623d2a26c847103a177aa25c68b0dea1cb2a24c6e30e09511e242935ea5374a6c1fe54458d7a0b9aa21c6f906b61cc28b9c62f2886207c2f086b50d7a1c1c8b982e6a8871ef442682e70d721c1aa20c1a3277550fe37087048873104421c543d8b8e17baa1dc5c9049e193aa1cc6ff09dd50de2b18532a86b0ec41e08030a4e3006c93852cd8122023c966541d854e1aaa97bc1fd0bc1239697b807891c7238ca0e88e4a867422c78c825f214150c63f687f5099550be08e9416a3071bd48c1542d92120484459542b8402179a471c32d11c54b8e32b92e2a8531fcc25054278cbe1c72392c66b0e4950967a58f4102fa3b6a47bc55111ed238e19588e2a847022c047827704e6199ca0454218a4e12caa0fc81f0f79502e045808f0582502aa0ec33711d91ea637d87a8a837155c28d9366a833203c3b754158aa2075a47bc091011a15ec2a548a98c6a1c1a44bc6310bc121ee048808d0aa65052438c897115221c4090887a9153047408d88f6912f21a444b811f1151505e23e850109455056243854ca8270064013820aa82318c446c4ef1811602347e58f3f03063bc2a07c08b0032023c013871d281b4c7413c540b8cc609da996c43d2659502600c802704214b8e048808f25c5501e319862f11a950162bf85bca807158c29a540192220cc447653ff83023be29fec29b03ea08aa9fdd22127f3467409d53f7852a4fd2052c05501494fd60f6822aa7e7166c05f8478a49710f41c483d92496101a9f8c5b10b354fbe07c8478a7db03d41bc82c6a7d711041c4860307b14fa630183d6a7cf022421f8818a7cb08fc83153e3851a06748e9439589ca0e541f353e182ae05029efc1a9063605ca9eec6e70e494f6e07a93d98346035a9ebc0f527ab069406b53d385264f4a91fc25b247d4f4e13393d183de09629e7c85710894f1e03493c6a79b1aac9e5c74910994c4698883d0a7933b940ab8ecca78f01b427853c58a62100a8fdc25f23f54f0e02b812ea3f7025c3b191faa783064c0808164a77f0a5c16353bda412025a953c045254d4eee047829d01ad4ee632d864ea76f165c77153b5893e144a3bac49f0eea488a9d9c0fd02023b3a3bac77502494ec608891848ed701843b553af80b600c29d6c1e504c247ea9d5c5d127531bf436b409d857e19a404e8276a74f09fc0f2825d04914e9622285fb07a547060c691c10281454e18d915285a303ac05242c985a2030416453a3869e0b5c18f53a1a7424e8c5918631186d4e8e31a862f16394e866208b210c6630d29cfd3990aca1fb4882872297272f8419b8b92a73b13f48b3539b8b8217829ccc47d09fa128a9cbc4bf09451fc623e87f0a72b15948f893938b4a205c43047f189fa47c425187f110b94e462ab871ca71f155c259538d8de61c3a9c5c48d0a9104ce0828172825b04cc00d812ca713121c8c05387890e12ca9c2c6570e394e0e0768478a703197438e537f8ac616929bec553090e12d29bdc7ef103a177c35d84a0a6f311f43f784a0a6eb19649ba5377890e12e29bac6db0e394dce37f84f8a6e31bfc184536f877a4db624284b6a6d7159428185a4a6d30ef425d5367890a12d29b2c25306494d8e2e4864ca69f15549a753619026168a9afc6ff0dad14de2b18536a6bb213c384535b8cbe4b92922c6db2489205640988150fde212425186b70e114d661cf85dea6af17342e58030a6ab121c2a353538d26035a9a8c6590e394d3e2088546a69b0fa4259534b85820dfa9a4c2530c9d240e129831e915f22bc19c8902a68f0224041841ea68b480c401934390921c229a0c6f70e694cfe03187e123a246548e9800b043d4cf604580e901ad4cee00d820aa67315542a6533780aa028a1a6c31906994cd602b8210a66703dc96f53318eba1f6a997c23f265b0e24995c3d32653) (ReplayFast.packedGroup 6 0x2fa2ac2c3392b09561e19c8331157d56161988ab6ab070ce41988ac2ab03048408f8996aaff124436b557d8242047c4c2557b8ac6530aabcc05b042155de19c8abaa4db18cc9365575823a45eaab9c01f042155c60cf837eaadf16a48a6d14d0e1555b61948be0a79f4f3c38451658aca45949cc556b952a0cd45f8556995320cd45fa5567878a559610485f4aac721248f955619b26362c3908d96a7bb19b49ee555f833e0752aaec19f01ad2ae619c83311571470603091c0aa8317fc883553d908e1c125f2ca9b2a812ace5f2833906622aca5f2ca89066a2f92450c8a12a79556e0e18980aab31924399555787de186aaaacbdd065e2a52aa9c6ed0e6155462818a0a97af0cac4c141db833e076a552cbd706720cac5524bd797ae0cbc547554faa9655361958339153d552e544832f17a1228619c833111412a6e198833906562a6aaa4c1d706fd551e5ec832f15215506aa19540aa8b142427e8c1aaa870cd41948a82aa832a141978bccaa7f142428589dcaa7b224c19a88ee8ec30a0c3b0532f887a4cba960c0dd25811db60ca876ca89b1894a26535d81ca4d72a06c7172819532637394c8a3f7020c8fd53e380c64f8a943c0e1250d4e7e374939ea7e711349f948438336210a1a6c2890699481e1469206a29708d48a5514981c64522073c08b01cd50560cf9414a9f31974a7c54cf81fe533aa66c03f2999518e0cb94628873155421c54478dba511a9f4c44527d14f6e14b93daa7e306949f85321807a4c82930c15924c1091e144824690ab039442a553b8882101aa9cc43d10a51f760ce87dc90970a2c425483f806a20faa10c5572841540e0d59502aa6f06aca7154d3807a534aa1dc65d287554d60d0814aa69b1bdc9a655338c464e6a999c1a5266510de0768436907b018441e53638cb24d8a2a0c1ab0a814c260d59308886b014421a511985364462a98c6030e7154be22d952d853e035aa95c6cf063d45e63729179282d54a616b8306a82f047ca0b48978406225aa93c51d096554961ad9464aa47189c100939aa62300ac00d821080ef01dc000800d26215486369861caa3f172432c85f0a967054ca59551d8d5a4f2c385551b8daa0c2a2d3c1b30b4d54668ce9222aa2f0de4a7e5515870a0f52a89c0ed014d4cae12e87ac8e734cac39c551188b606c43958598a8b7079ca2d54dd86560ca44e553ff86720cec5c34fcfa9ba4ffc7e7550f8aae12d26a3c6eb0dca1ba46a3550d8dfa171c30b550b82421fc29dec6ff09d20c2a89cc03527791506089854081cf019c0739138a61b039c98641df8096077a537ca6f14f20e8c538550983de083aa83c4870a9154162e98030a20f1b848838722a77b036c9de8074aa07114c2a18598aa035404a818a69040629e2a81c1ff04022a42a80ca5114be081452954ff858e198c1675415a82a05d2a7ec0f503a953ee00f8128a9f3094c13a54f7852a08aaa7ac5010a0a141c66f54f3a3a20f42a26c6e30b82513438354f1a9e224ec2818936a9e3142427f894aa97b170431294bd0e0d53be441806d00d213f4284887f110a13c42af8876a8df180ca37535d83064d72a76c55b097153ae36386c309f153a633286db221d1d363a68722a9cf16bc2978594a9cb1a0c30d54e38a8605d2a70c18d01ca1daaa6fc20b0be953760c1817b1de9536e43b8884a9b31b3436a830ea9af066ca6ac4c702794d7613180968ff3126409244c98dca13243fc935ca9a7060c06e8098a9a31bfc18754cf807a060409252dd8ab24b723afc03d01ba1d7aa66c2630135532e0f1821ca99319b430254c78dca1c22455c33911555316263894aa36f0a1c8db51cf845e473aa61d3cf23e55306331871ca97f1bb48ab54858df25212491c32b124507ae1a089190dfe520a0f4c1eb03d21b02a5ec6c1108952ee3ef91d1227e474c004813ca973171c2f854b78da21b2c27a4eaf9d5e3a7a3ccc0850f3152d63f3879aa9670a343d0461f920e0ce4458461b8c3e1b2c30d54b1a10e097c84e475f83061d7aa57c6e10e4552b6208864ca9570dd40ee48c78dea231a201c389080552a62a9871c9c9705f472554a7902e16923afc0990ebe0492995c013000a4caaa52c65f0bdd528e1d494a18e861d42a4fc5c10bbd52761608380a6634cc404c407180e246a2a4dc6f306221c3a989c2112453199c38e500d870a4c4a495d229056921de495900d10ee455aa4cc0cf019601b4034859b29361662875c06d00d2121427a500d819e032c378949892575274188887721d601a47e0892b1cd2032c05e81dd201a054c035907710d608dc87a50eb90ee24ac875949f1cd201a40358fa9019602f40ee8f8f02be21ac11b8fc6a93f0c44a4e50eb9256130c43b8e6902ae21ac035806d20de08dc8754e6980da01a40338ec51cd2130c75e492ba93a0c44034887700da13c4495833111f1527643b8714a937123427a54998dda166aa4bceb502aa3992a4ac14d1cc9524ea49815302b23cd2a49cf4b029e3e2aa48c2250f02050a73dc4ad0e3922fe03480671cd222fc73d4e5b8622077245fc14d1cb521de9c688bf0196033c292859b10ee14a403380bd00d2008400b94911cd20c440ee8f8f02b204bc79c5491917e032c06785250b3621dc29494910622032c067859b017a019c010801703ba39ec0a6812f1cb5524606580bd0042))) (q (q (ReplayFast.packedGroup 6 0x3a9203bc06500ed56ee02c812e97e72fcc198832917bd2fceadd8bf2989f05249b94107820e042436b4b27989e18d459356e583460daab6bd6d7209a08dc75256e386260c1ab70c32b123d5b7e464862d12c123be474832911dd5b761948bdc8edb079c3b656db80d2032c1b58304adb31b8c6884b2786562c9ab6bc235047e3a4aadac6db2701558eab194ae943756d44ef435384a64e8a1a8c35106a5283650684ff0a1a286ab6ac3c907f9332e2838a14941b28342838ccaada733bc52585011a255b463198b08884b109438e4d158dc21b9468a56cf8c4a18bc61d56cd8d9a12cab65cbc7040a30f2b64c313061559ae1f1852107f92e76b358b9cad8f1bf430c560dac1a2de2b62c6f32bf55b0e37484cb0e455b0637795faad7f030c2ce56bd8a1e2842b5dc503199d5ae637d86d72a0b1744a8256b789fe340ab5ac50d134d5ace2b59590a28f141c51d44cba28e132a580c331066e2c02ac8c847108a200488295910a694f3e3f78812a6871b849e7485da3e24d0c42e56b18a0614245d153458a064d12b57c05b25495ab6345944b2d574b4c35956a98f9e1d6a5afc6250c662d7ab53c33718095a9628684ff14391fde24187f70a6958e605c87fd0add4e4e1f1861a8e4f4e4c393527380ae49cab0ad615066e58e2b0ad61517115a8e27e95d2978b0cdc5e256a1912e26c2b4fc14f1f6159ae198966a973b2e745f8569d8ac6159450d569b8402266a5cec33717391fde3fb84caad33114c2ca524388ba490a949c06d25255a5e0178496a82b50541bf4397872e0f9a22bc4f309ea115c2cc5695873e5292b49c051025d50c623e9430a68b1b949a2551d8c6a0abca8e569181a611e2409c8132d151aae15686aaad1f123c36b568da32e1f6ab45c5650b455a262b2958ead0f0bb418f5685909a209c30356838abe168ab40c5c72cf159fe335872cac471becb11567d8a162712b3dc5c70be559e61f195d0acef197ca5c562387c618728a7d14f0e114ea636d85c72751500e23f9402973f2e7cb11567599c2143c50c5673855a594ab38c2dd063d59be5bd833317cd59b6588833315f959ae5c2833317e159a614980eb0595599e31a862d18755996046808f0645598e24295c0acc3030c2ca42dd85ba0b7c018565f86fe597606a80c30595596e22d872eacb30c7c8ccc6470dad04960929199038d595e1aa8730a84f1b6ca1353618ac24d8487e52378aca140c91b94aeaa4f1214a9348398cda20e2a28c34f05ae5142b2ac56b295d594e9e691f2aca319b431486a8ac9f0a8c30e559d8cca5672883c5650a06441ab26c2d706ca0c82aacc2d706ca0c7a8b3c4fd22cd200e2b291768fef1fdc401552baab254aa67ac56319e9592e10282031609592614a86b2ac47588c5f95647840a080c58556458ad6158c6805611ac222e0ab21cb8906762a62b20c333171158fe33092faac7b0b5ca234cfd8ad633f2b1dc6d3063d4ffe9ff8a96abf30ce4afc563984022c92b1bc65f287958d637d86d6ac6707fc5ae563185ae0d8418f562f8aa6121c25cc05b00ae12e229bc5631006217429b9591ab2245d2a6fc65f29bd58b68a7943eabff0b5c1935429a8522082af7d5ff2bdd57f61028203160157beaf795fcabff0cc419c95fe94f30ce453c562b901e1f825cbc331172d2ef619b8bbcac53047c2514b9f86622e7ab13c33714e958961d1937a973f0cdc5cf562386662e1ab10cbe906662df2b0fc33113ed587608e89deac371b0c3628616ac33131c7734a8996f20cec544552b86aa54aab0bc80b0fc1578eaf18820ac2b080c58656138aca1c8ab08c33b1525583e19d8a90a3df170437191ee985b1424616560d84022c52b05c48d287158262a286d6ac0f03440ea560586622a42b01c6fb07c613bab00c6ed0e5957fe19b8a6cabfb29a41998a84abf714ac8ab55d98dc65762afcc33714fd517e1cc945eabef13fc2848cfca9bf00bc00f94deabeb03e416355ef866a57baaf9c33714e129e619b8a78abe30b5c1a78320abdf0cec5ba54df87360e34a6f55ed80a6028aaf5c48d26e557a61988a8eabcf03b405155e58bbe4454a1f55e38fe6129aaf0c3311579577e543833517c55776a1a85eeabb7080c9cd55d98c4a1c1aaebc3650df21cc28b3c56522cd575669784fd1a11574e1d18cc8aba31bec30b52d982ea4b62a95d52b0e61573e27f8ad8ab9b0b5cae5c363063d572637086e71a71571e19295c5863e06a40ba55c3813e09da475c8eb113b0ce4195889c91d7225419788eaab831bdc36b5587837e06e45194ac19582561a67ac56519e94d0e3709342ab7f04140944c4f8656313a9b0c80126c156f61948bd4ab770cac62855b986620cac6244c71865631c2adbcbd506522fa2645c331191556d619889fe99330cc464c55b3823e292a8bdc11f22f532361988c8cab630c4c6e355af805a007c09755ad865e2a32ad5c4a52b531fcc41055a78dea1882ad2c1fb03de17c25f7ca93066a2fbaad1c6292b1e558eab1885cab4318a4a24559f8da21b2c277559d877250f2acdc1a7021605d2accc39f2879565e35f84a2aab30d54aac4ac186720cc456055958c5e1aaaac3ca97066a2fcaab5d5872ad5564e4238706ab07211c3855569ab0655a2ac8c33d02c20c8257cc33915f1563e373866d0e45563619c8af0ab1703e41675589866a) (ReplayFast.packedGroup 6 0x4dc2d2491581b600d492848ab8042005c09443cf915623e202ec8a1122a0f3c0f5805d0dbe453a4a4c3ff0c99245637f805d11af235c0f5488f866e0ce4447489b86560ce444d490182c6480a1e7c6f9079d239ea95854691af140c287887e91630cac48a43cf8dfe22c445583ce916307ac2b283cf067222d2432c32b124d20363e4880c879f1be40f586ff11f2033c065806d00d601a4033859b121615941e78fb91d7a41bc437948702a6401445c83790466429a1e7c1eb0dfe23e4485856500ba140c1e78865287e213c40b81eb11f2242c2b2806b00d2033c065859b1f52019c74e886f02a61692432c8f912161594281874d0dfa17ec48043cf879a1bf448043cd8c06550210dc0e1038a04e68ef9222826f07ac4ae85650ac62522038c88b0aca21fa02ec6f30dfe033c065806b00d2253c1e6805d1f460f3c473405d879a235c44286ff12be253c43281eb019e032c036806700ba04dc09c86fd28f225c42cd894b0432086c75b807121810f3e37c859a879b1bfc46b895f03d6033c065806b00ce0f3444286f90b36252c74e907d02a63ab41bc8ff8879b1bfc4a786df03d6033c065806d110a141437e86f912e2166c4bc894b291219ac3918861102e45dc4584071879a0f3c039807092bf07ac06780cb00da01ac03486fd0df225c42cd894b1f523ee42ff8fc692af0ef4a52494b92f215944a7492d8dee01b4034848d125924ee28e90ea925b162427c49198c5e565447ed3cb0e0d239e036806b20b6131c83048c9829e053473e48838da61b2c18541eb9192032c05e806b00d2008400b81eb12ca21dc386894b29361bcc47e917d1106077449d812f023e523c48c88e71e6524660368067098e054c72b48e780d2019c79d82371c9122a616b890283d73dd44b086e32dbe564c48c881d1eea2584b6f88a900d601a44b490b724da257ca9188e712ae157cab194c30cd60cf49bc81eb12594de633182c10d65255e7ba89610dc64f1c28e893b00d201b44419373091a255c8bd88fca4db42dc7ba96df0fde22a403680690b9252941cf83bd127649b44b480cf0196157c2cc95630cd64d8c29c9426a4db4f1c27d84a108f64dca85bc7ef115249b44af85c9216d49b67ba89610b821b8c93650b7929652941cf83bd127653c46644f759eea22a27e4d16b26f2211a7bac06d00d653924b1c06d00d601a437e96450da60c3a454c9630dfa22a24b1c8a900da01ac95c48a99152033c06686a312335214a4648a992c622a44b2974712c218ac43b855f2c0225a4ba389610cda01b4034870d1f92531487748a9a16e258cba38961115254944b448a98dc622a442291050cda4f7419e96731eea239c48c9749a692094cb1d56738c6a59ca9a4c65d269142de85b974780d601b430d50b792c2258c05e80cd059e24b4157862b00da01ac85b90a90c064152936d26d11f95d1632f9743877a50f2ba0c6132de54d7601e935c869b06541a6573d829a5cf2291c6f10a4555fe32b957eaacf19a4ab340e78362039aaa1c3312a85533606f94cc8873196c21c532181ba4c829c5c551271534763338d1ca70f154c9c3573f820654d29a6c55726994ad60a892b4a33f0a448cf51bf80c246fa98bc18f262d1cf6042873ca9770184a5d404380860e142ee849f0755482e301920b28dd5cf60c6970eae770afc15c80d68a47148c8ab57398a4e16f2350c6f50d421cbab55d44b0d165aac8c1573781ee47b29a9c69126a54f5e14c93d686bf0d7c1ae80d6ae6b074c1bf57339ef23ad40a78fb2ae630234048854cae5f051c185572da0a65be2b95c6cd0d9e04523b0c0df0ec15ca636986cb06115c9e8d587508c23184436b56458dfa187268ec5cd040e17c267cd64519f23472b6cc48f07395a3e37f968e9a8f351cb6c571585ea1b5aa4ac32916e54e2e2bb938aa927524c73a94951ca955fe341864ea13f1becabf5089811a023c19250838cbe17c278bd089213e097c78b502d81225c52810c1b106413bfe77f90831e2209848164eff9dfe09741318f0c9dff3bfc12f9020ae4b414c9af5723889a166ab90c057242d5c7e05d80c7058d4d7e246935eae3b49ec2a5533b81aa4ceab8dc2930532193ab8cc1a702955bde2e485f12dee5c5e02d85eea34703448d1533b81860b1a83ac02b26753b0e83a8ec3046642b2b8ac38d0061479e19691e698df309c1958c6e9ccf399c7a68e5902a63cdab89c67d0f9a1f2ab88c00910315c3e07e813c9f1b0b0413d4e67ae1a399c0ac8f8cae1b05340a78e7887330e6420b570b86160c1c0d6814aae131b442a656bf817e5afab83c2a104555c168078ec721623f0c4199078ae070c644ce5235a46a0c12b80d0b921961c8486756ff8dfa414c36b547f806e488a752cea51d0a51fc80b4c5d980a0cac62e56fd86165bee08786d6adf31bfcabf56f78b92194c90b85f0a0a70b64829525980aa4962b7ac2eb0dad5bc626f84d50dad3a96b788ea4a1eb43dc86c872121e9414e16d80309d5b3ab4829823f1d393ab611a82371d595bce151822a8e9b1b843a64cf98aca33e2b78c239045a3a4a4aec96912ba15844a956ef9d7242841199062addb1bfc24882db0dad5bae2af9562aa2354442cc8593035e5342a1cd4390dfe5ba636a8306ad3b42e484f836f1ffd28a6b4e8a290ad62872b73ca310ac2289a752d04d28fe)) (q (ReplayFast.packedGroup 6 0x539602980a8a9b7506c2ab851b29a7016425954c5ac120c92a46c65d04a60c8c18f86d3022254dc3294d378b9e55fa5b8d48d16e234daa55c42700a202a2a51c6832631525e047829f2e6d52360c18d36a9130a3411154878d9a5ba290fc5ff051a487aa42c4452a6151e6261973c8c1f0de4307547180760e1c20d94a3287f036c03c53dd86be1cc2905c55b09753f3607b85bc9de73bcc76a4f43a5721a8a77bcee51e8605f47a64ef39e7e05f47a34d439dbe3b54770844503c60e149054d379dee05ec7794b7183023f325b6cb631a862d9c5b8862316d92dae5b38b23040a2c2a5b2c1ff040230da47ec8fd0d592d8e69b8b6b16ca18a45b14b6b8c4a18bc5b54d378c5a18cc31a8d369a87350c69e862b1a71350e31386311a853c261198f08a56300e495853cb847e01f29e3d49702be054c7d9530184560bcc8bf52f9806a025a976c1010279395e2e486591cad122e2ab92f8824f122c0934e57ae36497a245c10300b204a2093c3f70366155c72b812702b6149c2de848b1ccd4ace0d4831b2601049e06e81851cae00f424c859f06da073c3ca87930eee1d7495981269e5b114ca344e5787ee06140d98e570aae00d4b9c836d270606cc2d7848b25da3cdc796815f0316086a9c1c18d02a6086a72bd41b03664f1c2d7848b27060fa472b53c78aae5ce29c1ce591c92055426189888917506c2ab85af035e12d4245814aa5db155c976532384be09fc15952ed8b7a4c2425a52b1847201d2955c2370bfe1ce2943c4c30a2549b61c4843d07a548ce01a9222a3f346f49d151df835605ca8ebc7b910a939a62f58e68a3873b6476987a71dad44760c691f902751d963eb8764a2070134108820b0cce17ba875c1a103b9439e0d7911ca183042cb8c50b7809604ba853cd2b19c6142469c507788a20e4c1f3506f8bfa51c43d188290c6d401699f83d31ff3003400991ca907719b49ee862b055e20ea561cff9194627fc0dd8ac29ff33fe457481b914753fe60e181bf132d3f2614c924122493f1eb15867a9f53111c2d143cf8cb20f3a340c4470d013e3e33182749eff104499c4f758ce2159c3914f3981c624ac03c45a58ac2169275ec05b24d2084a734c05b0425396e28f91569773089c105485d8a0621724bcc453082d25a64b489bd0a1226e24b8cba92cfa2ee24b4c50f0a1a2e92403c56f02ce46ac40349658b9e18624b0c56d0171217e22486870c99209e413885e92bf124427a495da7ba475ca9949538c260ff24a7c05b2059252e2139382928f13fc7e449358a623f52172c81d0fde179c17284a492674c9422584ee921f067c04680f72385242e02f9232920f023c0458273116d23e601b80ff02f603840b39727244523be0cd84c12e1d236e22192c891af03cc03381b124b922fe047829b01ad22c621e838907a122ae20d92ec911716840c89286910b042ca9b4775806e1dd2432c193027920f60cd92aa8e230e1424f83a68c43534c991883c8c0303b422484270146007c20b43cf8b92193a1bac6850d65033e2a9950680e3033c47c8071290a22c20f4c0cb017a52aa09bc0e300f1033e067855f00e221dc0f594852916141409b89072206213c40b81e8826f521444d40cf80e2510c03880cf026e5214487413780e20cc4067d48511dd01c60f5813709f601c41e794c7109e205c067890b0aca21bc0f4d1771125033e067805d026e01c41e781e909f607aca638845220a1c04065806d00d601a4010831328a221942b291f10e9a0cf4335830f0da61884b7042d3877a199ca1e40cf80ba04dc03883cf03d207ac38080cf0196166c03580210626514443284fb298e211488286e500da01ac034856523e21d3419e866b061e0b4ca448374898b038441e80372a310f363aa922286eb01b4035806920de3ea430084c50d8107a627d81e903d6032c035802106ea51444324375a98e2114882806b00d247c419e830483d30334035806903d25b6a188c5cf269101c61e781eb00e2241c485856510ed01c61e68071026e033c065859b00ba07ac188894b0e2222ac035806911160dd4442830e915701a445f88ab1e9e054c79c48ab829e05647c7471183d6032c05e806903ba24cc45f81c31e9e053c7c74311819607ac05e88770aca0c440ee89350386236ca478529023e251a188c1eb10ee15941888710879b04dc0f58021002e04bc1e6852912950f3602e8877120e248c065806b004251441e6488b920e01ac034830b110b0b5c491471180d601a418582d710c90f36198893283d30b5c185407180e207aa09bc0cf0196166c02e81eb00d2019c455813703d20f343888071910a01c443b47118a0a5cca1e6c711129d07a6034806703d221fc287973283d301a403385032e6601c486541379156033c065859b03d601b40358069111604dc37088d722d6211488289530aca47c473490e720ee3f047bf828d098a0f3407e8199029e04ec0f492b092a7235c45580cb017a01a4033887f03ae399a46bc8d7026f07ac4458953026e159428294da826f254c0f588ab129e21dc09b937d126e142ca774953911622ac06780cb0b3601a40338953129e21fc73380cb017a396a4a9c1eb00da01a42b288771cd23f047bf814f1109222e455890b12a607ac06580bd00d2019c44585051cce06cc0ee831112f2531c423884f0fde205ca3b894726fa) (q (ReplayFast.packedGroup 6 0x2342cd859d05fa1544b84964490eb22dc492808d011e57fca4d80c50176006401382111cda2434494891d117a21d4476891104065b0448d81dd038639ca494c019004e0844047808d068224bc4798e431181243600c80270422023c046896f1252237c4868e438406390a736c019004e0844046808f2bfe39c473688bc9ce3023c0458e87018e02ec11d92d71d4d39b619488c0924b24244b68019011e009c04695ff124a236410882031d0e390e73683191d01232e4b6941112ed22de37a85cf2cf921b643688b71d62232c466c71b2599232e465973112b6023473888cd11ab0b5c84448cb8d9a1b4436a861d05da0234738808f1d463aec19388ca919b24940b188b291970c6449248b78116031c05d8019011e009ca4d82111d1222dc96a8272916f022c721808f1d460984b8f88b704763aa2436d74f2ea62354466862708e2232c06280bb2936230443681dd038639da466c0c70032009cb9688cc91ab5d54313862311a95d564b5862b11995d4e4b6862711b15d3e46880c70032009cb96c22b1d2e08c41088e88add319942f751df805a124c99c91df0a8d0b7e2e4802d04a60b7c9a492bb064a11540b88416aacb023c04892ba878f199c1e39564ac97094ca7c827901d6028ab19d2630701583622a92a8ab27116493548e3a816238a88ad1152a6554feb678c330c5230d2a98c0fd033604f2a06c6c9004e023c00c808b2112503447154058a8644d260dd2490c3128d607e813e93bf339c1018b4e93a72bc41018a66926f0cd454548c3963630ac1008b7e8afb592cb198bb6893b1f643fd42e391860b8c0ad8dc109f60b8c461849d0a1a24dc28796e90db61b7438b89df2342499407789d314162b3460d94550afa075406a8a352e7609ea51ac6db0dba540408d960c94171b6c36e8cd9168e080c60249df85c6230c0ae8d6493a749946ea449dae9e5cb218bc3131c150b8e17186d913ba1b7450b812113290b8eb7488c309f61b6436e82e3139e54fc43789d113aa127c24e940513be5d4c2bb89d30abe1b248f994c3108e564440089c9062e14d2171c6dd05c6231619c898685c7282c284849d093e5d5446188c52b2628eca9882e31469564e24e849f2b25231627d88c50242127424f96e911861b24a0297530abe15dc4cb898b065647ccac88982aeaf3f1c1eb57558db61b7456657538d861b1cb2784eeab271b841729592aea3494c45849378dba231449b54058e324bbc9239405054a5154b9b54bd8d861b1c2c5814909e50b8e2e086e30e0e52f442382e3103a178a2bec57d01ad5d3e36c850d023e047454b4c1b8dba282c60d850d1592046c600574d83c60a0410f574ba4a601ea215c42b07915d1e1fe96bd81da10cc99b564f87d238724a0c6db0db22502648cc130662324260dc6d9183556ce2c085bc9837306c36c86dd2b66334a916c58f245924cea2a88c50d861b1c49980d699d71b6c36c86dd19d5515636186c7034a0684279457d8afa5152519c6db2d7a143451984712c9e28f451fc629147d28ce28685092e4e189451956bd8db61b74a1684712e721894b5e8cd8ae73336c2878a12ae5b1b6436e8c0d142e046c56957278a12143451a571995a6047c54b564fa85a18bc312964eadd31b744384a378a12143451b4ceb99ce33bc3118ceaac9f1434522542d8db61b74a1686290c5e338aa16c6db0dba33943128ce8a14f1b6436e942d1289231636186c700d201b427a48c39186593c85388c4ac9f1b6436e96e919a5429e36d86d9214e306cad9c11f1449429e319893f8a1a287a462c6d90dba268c5a2850d16ad230e27d86db118624fc853850d135218bc31289ad118a26aa853c93f09f6230c36c8b23023e26ba49fc4fb11861b6c36c893f0c4e18cc31890a7118a56cc9d048c58d861b141f186170d8e13bc22d84f5035e1a3c23a88c4a14f1b64523811f1879250e34786b2927f13ec46186db0db224fc4a0cc37023e290249fc4fb118614243168635127e13ec461850d0c5a1b6c1f18a3c927f1b1c36184fb09de13d40d786db0d8a24fc22688c52c9e1b6c36c86dd214e11c45b6493f88ea11cc69648c580d21b7443880d691871b6c36286c30db21b7436388c3118a2504673893f0c5a18d467197192e4e3392462c6c50d861b6436e86c70c4e18cc3188ceb12862514b968cee91871b6c36286c30db21b7436388c3169223145a7862f0c4a2d345a5972d87c65c9e27a861709de06bc22d868f08ea035ab8cc6db0dba0f8c67156e98db61b7466786331689282e36e89d1131204845054711808a1c42b73ca292dce28eab70c6fd061d5b7e32e85cf0c9d5b6e1298257041d456e32b868522b61acab2cc31d26125962b55c5cf0d2a193ab15c1052a6d54c64ea86950b9e58ac3278337137a094ca98537ba6f654f2b15c6f50d2a197439789bd2c560cb44f5562b86aa58aab3ec6950c2d593eb278616ac570ccc4fb56098d2a5492abfc6670be155064ea9531865627aaa8cd72d0061541e32f96aaa7af116c9eb54f18dee164439850218356408282ac6f50d2a186280dc48d07313abe80d8eaf1d15406e80d8233045e40ba80dd01b047241523d9c36f05061eca99ac1ed266952a636e94a8a2b75804969915aa3e3158ca5751518dca15848a844cb88fa1ba48f8856509fa132a092c0fd031a0492a77c55102e9) (ReplayFast.packedGroup 6 0x194a4b7c38527490b0e4ef83ef0d5e25bc68786c50d860b0c15d82c10c2e08ac00e897493bf277c1608de50dba42dc5054b5588b25d04309802f07cd25be68782c112de35bc16182c110560fec505c6d90626498c5aa8e0708e2282c6e34e45831a130c0a04de59a1e0b044b74d6f8d861b2418586d905820c4a687c6d905820c4c2388d0f1c8a277c36e82c12d262d545058de49a1f391436c86dd058235bc189812d16aa343c0ae8e069adf1b6436e82c30582096c1898d6f025a2d52728c33514bd36ae71c8e270c06378a6b7cd6f107e060c0c08db72abe36aa725c05b0791391672282670d8a198c357864e8857015436d86dd0855391e3f3840488570e342154e45858238fe36c95b0965b2c7c1958b2c9c7b1b6c36e801d24d11d9e14782370ecd277e4ef8acf8dba04b24efc9df05821b641898b550db64c446e38acf1bcb381c687c2c10db20c4c705823d1a1e053c0ac8d9f1b6e377e0d091d89a1f1b6c4d485dd07ea380a5aac6d906263622567c9df0db64c4436c86dd05820c4c7058dc71b1208f40ae899b134204844be4a0b92e60b8a4efc01b05860b044ba49738db21b744ef897309fa140c606497393be1b644b98a0a93bf1b6c36c89df141613fc697820316c1277e36d86d90dba13f428189de932313fc5a9497b9a1e18cc5aa497792ee17f42ff8e2892ef37942fd8dde92eb44b44b7497389fe30c24b7c6d90626355a4b2c68312c925b600883d092d7256c81a9063045e3ae24adc95b046e08c4742495ba02e08f4749494d93222b3c08f8a92927b24f44a68e3f046a38f24a6c237047e3c1249ecf131e12391a49cd6d72ddd24c6ac0961d153124be11882371d192496492892f038606ec52b492f966e06e452e4925934e267c0df897c921b166449080d69213394c4848e5d04663daa484c90d046a394246fceaf124a237c4848eaf124a237c7414929962257f459c49259d5e08ec11e82311d21242611a8e7e91e7195cb8d86890d6510a621485391e5921dea5f92e30d0a456cb00855f0b5e21da471c329065623ca460c5c70d161bd4492861691671214b1a48a587d217ba443c091011e43ca291c52309fe14244a645239272140c49e40818102148c4599565110d22467e78ef68a470ce42918331066e2294a0588908a47559429148bb877a549a456c5570a4e4da2291c523010218bc19c88ac8a47148c4b548b3920a18d445d4887910e2304040863311fe0cc44974887811a57c447146558a4e543a291d4070103031405d80810a4624244b3865512b624a40eb888710f62514285896d126206ec459496d90f6009400c812e92633d3408e88b2925321ec048808d0a5a134c26b854e8cab2424459852f1212221c29189670192031405d808b004a006404681bb03ae19544bd85990ac63bec7e8818102523d3a492c3e92c6d1956484956525c625b44bb862312e61a5432a492181920314048808d2e39246ea11820a921b08dc11f8f629213526c46a8a9b2a8623ca291c081019200a448485232d820f9a46cc65d25991956048808f0ca921a636786d30c2d1d1601a863d287e20a43ac4127a59e1942040c127018e031405d808b004a00640478027011a2364a4d86f3123608dc46a8081284653fc13c870f042253f409487452802243448e88711ec23bcc7a3831910d23d9c0a982ef1e652476379917c921b02347e58ef11e7e056443447458176031c167802704561abca8640819236526c05d80c7058e08f411f805f0122022c0408019011e009c046820b121a40948158fd320523bf480f822b05e20bb421e838901b617e47c9902707a6064c14487449237526c460c8c1066222ea486c0c70176006401382c70416237e11b823f047a405246cc8df11b1242645983391211237e047956512da189c31889731a6e25da468c5ff1d8123367258e4c919752c478a4127aaca049a43ac6cf2a4121b676985dd1dbd20262cd85758aa21532093c127017600648964511811e02342884127811e023440481270a230d94aff41279012049c43685752ea617ec2ff871f018e022c00c808f004e0234a40822b042239fc7478e6f1c7a3a840f282610a223a541a69225048d144638f82ef0e5639842888e9c8aeb25cc490949b0ae9202609380c7018a2354404897312ea2484a4d836b12620d040638019004e08ac46882111d2a08c4743480991aa049c43685ff1012189c46c80c7018a009ca4d836b0456237c45e89291d29202606380c5004e25b44b7891d29360dac497834104563a522bac329126114460468e6f0326024474c8389087a131c298857529e62022093c6fd024e4ae443a82ed0a21049e2e7861d10ea0bb438788b71196049c4bd895b08e2259c2b18eb6919721d419e88b70122023443d88cb119a153c36686d1091a1874176870f12f625444b389451166542c48448cd916e21d446580c9018a024404688cd24f5232e048808d0aa2153436686d10c3a0bb423885118e1e232a093c127116e032406285990b3a1bec288852108ce2492288c4850a3613d2093c875116e21b406480c7018a022c047808d121a12f427184d9123616642cf88cd08ce249424c84b305de447c2888e451cf2049c96d4511812214443fd87d911623aca721c17d038d249601480192da9246e04880290032023443d93392da9243606480c50122))))) (q (q (q (ReplayFast.packedGroup 6 0x21411191bb0f3e1e8c07187c70f9a0e5e8cf8ed883f3054c76881a51dce111c76d813527923ba40fc8397105e4744893919b87de3b82893c4c707ad134e1a68ed6872f068c76e8291034a3b9c3908447017e03440fc867f0d4a1a9c8938ed883f3034c0688d670bf217ec11582e926023b840fc84d3072d456e0c48291088a456c2638ee703563b3c9d98085237d456ea5d91c1010e00360068ed707b217e49fe48dd9dd21cce71d80e11dba062406580c51ace1ccc77588dd22b608f47698edb03da4fdc92682f305d217e43058ee10dae489477381ab1d9e4ecc91893fb0f0a44fc76f87e30eaa0e3c9118495000e0f4c21e93b6a2b738ec070818922b63b4c01c925100ea3b3c3a781ab0ef63b9c4ef84c709823b841f78ee4a2b71ccc7758e3b01c23b749268ee1244a01f4773874f03561dec9188ece91bb1ccc7758e3b01c23b740c480d301a23b64141836f047e464c8e4871f0f921ee498f87ad056e0c5412d86a522321a8c76b861306323b848e18ecf244a06ac77347339c76038476e818922b6466c76781ab1dce1c8439991931db11cce71d80e123363b3c0d58ee7088e456c76e81890196031402f8d670e6608f47698edb03da48949fb82f305d23b8430686d702260e3c76f922127f65c443a747339dba3b9c39084470cd603840c491c90f92203c8cf85f90e664fdc46e91b51da5464e070836f047e464c1a5524d81a2184c9fa522581c2062405f80d1098e110c03b829105060a247758ed91dae1abc8eec2670595466e8ad8e3b23363b84222917ca33704048cd51cb8d4e0ada8cdc1891c764fec8c6c3e91dbd45f60808085031246e28adc0d3017e032c71d80ad05160a441428ed71dba3b64a2081ad03523b447668ecf02a63f3c7698039047a49427e7c36327a518ee036808101ae4eec15082971dae3b5476c808703ce3f3c071863b28e5452e2fd974b07ad3e2e8968e3a9d6707d476b81ed1da6009c011914b0c263e2c7598ee0a29712f4017906f1dc2131c2618ee71dca42de0d88efca0df11641f3502b810240a680f90279d1e3b72812c1f51d2a03c280fc28305223b6477580f9089e4922078c0f1052a08ac8968ecd009e3b7c2fc87351da20fec772815507e23b842618e4522825452748c0f524d5350e17e837c8e6b1cd41f88ee11a863ba4040806707f63b941fb8edf070a3b6c932912f10da00741788ecd0986407c11596f3052a3bac7488ed8a03f08a4b3d932509e22d4a39acedb203e3b341f88ee11a863a3c76e8ee9010203bc0339265225e0fdc769886d003a08ec76c82950c1e0fec992822b05e63bac77284f11dce1cd4a8684c30e42342a80fce951a853f4e15195929fa3493c3d187e3098654526a1ced51dd203bc7e88eeb1fa63b64931912d1da6013c11883f11a853f4e7e98ee11dd21a9c11a926507da4056769886d20dd3f4676a8fd11db219e47e9cee9046a0fec77283f71dbe0e142ff828101de44b493280331da621b40f192ac9fa30fec14c8ee9010203bc7e9837906ee0c14ac98fd09fa70a64077918c9fa3019c18281a1225e006400d93d72872052a748c6a71d213f3e04085ff0bfa3b8494a8eea801f0664030800b23a6476c8f0800f0449002e004800b29213f2e13e82951daa079c7c9c2250f0251827b3c18d1ecd3d8e7b18ecc9f173e2c0798e3a9f173ba406c8039047a01e43a791e901f24e9c76c4f6b821a5bea7b3cecd031e3d8e17e8edc9ec3036407b80f307de3b4471d8ee51dd2057c9e54541863615046b393fd0dfa0bdc30686d69e9f3a3c76a4f3f80ce03c406b4f33862a05ca797c18f05062062796c0870512474a784d19b04453c1614082871db2493476b4efd889e1cac2d7859a9df73b6c1788ed4871f0e3c9d74ef780d6359c95880751da600cc0f6803b00620e3c76f4ef185e23b32760c1af02953aee2ff8ee89d6f3b5c7698ed904e6097411d8b069d674b44b0c4829888620a47734eaf834653f2753c3791db53a8e7718e9d8c923b5a74ccecd1d2b0bc476d4e918bf621b49d296170c6d0e5e36a86cd1ace17e42fd83971dc13a3e1768eda9d1b018c3b891cb0fd2004c2034e8982164f7a743c2351dd120a621e8ee30122235a31dc0ab0bfa08d48db87a30f9a18ea33cc3f11dc118ee19e86a70bfa08d40408281257a19e422284471dc23b9c036882903ce3b5c14e932511ae3b4471d863b044520a635385fd046a0a048a5821f23c21ed419982b68c771e8c8d688290e9e18ec9e5815f268539fe35385fd046a0a04743800b1cfd3a1e140806328311d9e2fe88e50ecd3a161778eda91cb000400588e49d07066476684e921813a0676693c90f4139fe33d92c3043d39e68ca884a9cef3ba473ac23124c63b4a739c603070a11141ec498d930e26342848994979b14342878cd896e32e2c19683331799136e5b8942489a7136c26986d689cf1384273917e9ce3056c0aa8f349cdf3ffc73a81571f1539b60ab815d02be3cba4bac9750c2641dc3228393018a01acba0801d07de11a427b94bd2e49394e07091dc92e325a44b84de5926228626b7c4ed0dad343e829937094e3052437f84f2937326e46878a71023e29a2687c11b023a2de24dcc9b912fe04844d94b8b86620cdc1958b8a93c353744f08331139125d632b897494170c6412549df82a605024bad74103f2) (ReplayFast.packedGroup 6 0x54c9e54f05a03e3bac8138ee11e0a02dc07d807f1ace0b6c8be85f90c161a5434b86112df2043c24a8ecd0b3a3b9c8e0883ca2fb3c1413e915b805608aa80fc291203e3b72813cf05204e0b6c782802d1ace0a441448eeb1dae184c32396f920dd407e7478f048c23182c3084f0580423b541478eeb00fe113c78250058e5a1b2c3264fcf85de3b727e4c19b033a3b34742ce851db93e4e03f814a9d671254b7f4ea3851e131c3018f929ceb11142208ee11dc6024441b4e458e3e3b440c680bb1db201fc0a98edb05da3b7480f91931dd12d5607d81732765282e1198136934f0b6c087971492eb020477448dd853247b2432c2f1279120d6070815f24451cce3d191ad0fc61d3c1e9800700f5134e1458248872f05547724287810e022475142218c92134a0fcc2371dd103c61fc8ee9253a3b7a03fc07f1daa03c471d8ee9050e3b6473a80f11c761cd476887331dca07e43c282211d9a19e40aa8e4484430a1c76c80f11c760e5c774807f1daa06b49318edd1da60a340f18221043d1cce07883fb1c750e5e3d181f98fc63ba40788e3b00fe3b541fd83f107ee3b947708edf0bfe545425f84c303f23b9a143cee901e238ec39a8ed100fe3b540c48235050203941fd83f107ee3b947708edf0bfe0e14802873308861e8c77387e3035e0f542618ecc844317fc33c41f9835e3b32078cee900fe3b5411b81f901c23b440d0819f03463b347678edd044203c4903913f000a1d5403d422180fe3b541cb81f901c23b440d08ecd034a3b9c0d18edd044225d47704221846e17fc263921f002608820fcc39700fe3b5411b8189050e3b842ff9005051a3b7441a860f03f120d60d181ad1da2054c7664287850e3b8c044807f1daa08dc41a8ee7072e0fbc772919f00fa1d3c3a9877b27c63b740d681a91d9a3b3c26093b310c90a1e03f8ed5046e0e5c0c483ef07d23b7c01d87671dd623741438e9c91bb467c03f8ed500c606248d980851d9e069c7404767846e0a3c3b3439780fe3b5411b88dd1dd602bc41a8ee708863b841cb874f00fa25d61f7919e906b01fc76a8189035e06c40d28ecd106a3b7246ec0af016e01fc76a8189088e46d477381af1d011cce05b807f1daa17fc1114397a35a02dc03f8ed5072e17e411143978ef647a4057807f1daa06243998edd072e3b9c0d781a51d9a20d6a598ed08e67068c0d681a903623b4476693b31dce20d421f84bd20ee3b8a1cbc0af016e01fc76a8189087e3b8c1f78e81034e3b3c3248ed703ce282a139c0e501c63b4439a8e3a83f306240d681a903623b349d994d51dcd07de14291ca81e306840cf8ecd23623b3a03fce9503f20fc477082730e6a3b440fb8eeb1d9a01fc0788ed901ca456c81341f983ee3bac7668733031238ec0fc839701c223747728fc927c2183e89f875500f907de766873301a207dc5aa97411dc209cc71d81531da23b6c0cf81a503463b3c9d98ee71dba269c41e42739d9a1cd4768815507f63b920fbc0bf003a44b40fb8e3b1d9a054c46e89751dc907de0f681f51dae07dc39980bf1da2067c0d18ecf064e3b7476d83190c1e3b5c7698ed904e6097457f49a78efa1e148e687e3134e07840f681f51da63b5c123825b04ba4fb476c49a784565d042fc8ee10886449a1cbced103463b740d28ee7033e3b3c39980d1134e08ac5aa85f91dd646c422382910f0645f43e4880f01c60e5a4d3ced103463b740cf8ecf0e6607dc0fa89a71dad237671d873301c2054c7e78eeb16aa07b4769803900ea1d3c3bd88dd031206a475993b302793f3e71d815301c206248da91c30002000c01c91bf1da60a1414588dd1db23f3c76b51c382a61ccc0708189238601d400493f8a38707e402f87330312038492891b31d9e0a440d48edc9f9338ec772919f09823b9c9128ee880ff02fc03f47339d3203447e48e3b0e6607e40a98eeb1da249340cf81a503da4fd49d98ee72e8217e4770883d098e110c3c287e307ad3f267e480bf044e04d477480f11db208ec94f8ed29f9302fc068807f04551cce7748e3b017e034411e823f1da63b6c76c93f505e20bb476687331da20de49f682cf04ce34da5aac0d104563ba4ba08ee10bf2062405f8b551f92489477384431d2a3b3426391c2a44b06bc0d881a51d9a1ccc7684fc99dd244b41fc804d2cf621b44d44b55ae823b84068822b1dd23b942fc80bf16aa3f2477381af034a3b347688733098639148968785009e1f8ca8a8ede9f935d047708443097e48944d181491d992d5677281ad03623b342788ee70982268a4bace3b031207b47698039249a25d476e81a3035a06a40d88ed11d9a4ecc77380e1098201d48ce813c92eb38ec0f6924d03ea3b5c0fb833d12ea3b440cf8ecf134f0c9cb81497583ea3b5c144833d1c7607b492680871da600e402f818901c201d48d987550eae1e5c3dc932b1db225d47738ee9035e1ccc7664975831216844d384431dc207343098b5512ea0db49778fc8a49b3b4c11e8ee8a44b13040c480d104565d042fc8ee1238705048e0c7850fc6449a2b9c4bf11b615cc3fe87dea33f3b949e4815f03423b420fccee9233e3b440d093c903f23b6a8cfc15f1db63b940fcd1b5233e3b540fc8ef0a36b11148cd519f8bfa08dc1478189233e3b340d08ed101c21d9a8cfc28f0312054c768819f034a068c7678ee71dba)) (q (ReplayFast.packedGroup 6 0xad60028ee1088a02e476a860300e63b340c9808500c23c1411082ab8ede1dc48ca87e3044b4afc1124221800a3b840398ecd01f60084012807f01b2035c22684491dce210c77140b9805602e4110827329ee3b62110c16104420aac14d82a1052a3b5c76e81f91db10aae05c915a8443001477080731d9a0084012807f087611142218eeb1dce0a8cb9b925f01ae0b6c07981151c7612542488e452d7d02e674780b91dd107e60028ee100e63b34042819301f63c148ed84c31dca131c77380610ede1f2418c928f262e0db493e8ed081733b740b0800500e63b34010802500fe07e415181e3017210ec06b80f7203e03cc768874f1c761dec91840b980e600140b081f90546078c30585f91d9a064c0428ee100c23c1407d802d00360084012807f1ace1dbc3b880b90f921f8c89f883d28c23b9c25e845b07a60e2477182210e3e3acc2ce41f9ae5621a430b86d1022904fe0a98ed0800b112c039813f227e1d541f88e3b000a3b540fc8ed9056a4f241f582ab1dbd0ad613993cb1dd107e6015807f079a0a5415a400587e238ec09f913f0eaa1e0c8ca8f05043a001476c80af0799001678281f9000a01e210ec23314160016002821c827f01cc766802d00fe359c3c78edd072e02d40cd818d03260f347738ed11d9e3b6439a8111022638ec30a8ed5046604fc1f3860901ee1a04775413f80e63b3407d84bd09ae4f2409f4615854218521cbc0731d9a03ec1cb478f80e63b3407d8199072f04ec1cb8e3b07de4f221f9c23711ca46ea1cbc73507e60e5c76843cd80e63b3407d83cd05320a5414b82931dd63b5476e8ed707de3ba42fe945b232a0fc43c18e3b27924c123c0c78128b50f360398ecd1e0a03ec010802500fe035c79f80d901ea38ec7688153031a04ec8df913f00020f3230ac0731d9a00ac6b3819b031a064c7738ed11d9e4c9c088861504550ad673a8eeb0c2608aa155d31b1dd106f63c787c90f5e1e2c8f081e7048e0874155928e80e706f40398eeb05463b5415a829f1dae006c06082991db21d9e92782331f150ad60de80731dd60a8c76a810b1d9e0a9476e829f1dae0c640f38f05101101ce0de82b51db20a4c14a8ed71daa1d9c3cd80730bf246dc73b81f91c7501ce3b3879b037a0ad476c82951daa018c0858ecf052e3b741498ed70632079c0868327101e0214782917d242a1edc770860328de39dc71d807313d91ede0de82b51db20a5476a810b1d9e0a5c76e82931dae0c6408683270cd6035401683e7198e4d047738ee90e4217f463e476782163b3c0de82b51db20a5c76e82931dae0c6414a8ed503ce3c143db42b59df63a1c15a46378ece3ba215ac2731e0a006c0158831088a45f477085f907d20fc476f8e3b1dd21a9c98d90150eae1ee440582b5247e18da418c80f1061214e3538ee8906309cc73f8ee8901f06f406a80c102163b3c7828021004a02ac05a8197031606547738ed11dba4b4439a93db05423bac71d8ed91daa08cc40794851dc1203e03f86818c763ba20dec1bd1d0915c621d845908b611547708ee70d023b8a0dece951daa018c0858ecf010a3c140ca81bd03c615c421d845908b611543b88ee11dce3b8c3f486818a62214a2b8c1bd03c6042c76781951d2a3b54042810f021a3c14012807f1ace15c42fc86091dc23ba43b6880f1dae1a043248ee71dc6110c2988e8c901f3c140f38319236e20263cd87b7a39a092a3b6c07f046a08dc76c8f3f1c751a0632386490d2a1b5c37d8809106115c6012802100fe035c0de81e302163b3c74a8ed5021e043401686810ae2203c7714571805a06f42b887b71dc2078c0858ecf010a3c140ca8e951daa018c086810f004a008403f80d70d021dc43f4838900c601fc6b384070a5e20c436b86470ed920c639484eb0b3915c60de81e302163b3c0428f05032a3a5476a8063005a04340878025004201fc06b86810ee21fa42b8878d01f6359c77388311dc614c4a3183191dae191c36b840707123b84276906e90633b3c407c0630c921db63b68ed68d03359c3408ee7088610fc7708ee320de19146b7468180fe359c3db8ee10d0210f477146818d0211dc32286850dae13ac2cd47b789d241ba2b8c10d021e06f43aa810b1d9e06540428f051d2a3b5403181e301720094010807f0876035c2b88ee70f6e1e7c6b380f724be03cc7688ed91c760dbc11982b70d4a3d84770843d1dc61a042fc91b71d391a0635186450e521b5a2b8c4431dc203e47b08ed883c70084012807f01b247b20dec10b1d9e065474a8ed51e0a03ec010802500fe3bac0f180d901ae112c2268ee11dce180c39081bd10621a020dec44d1dce11247718531015e1e343fe81670ae2167c0de91431da1078e775810b1d9e065474a8ed500c60214782902722fa02e48e987fd23a2078c25e880f27d23b82407c4bd02163b3c010802500fe13a477387dd0a5e14c4771924309ed078e0858ecf010a3c140ca8e951daa018c8be876f101e078c77391930bfa3ba28c9c7211e0a1a020f1d17d005a4bd47708edb1d2a3b54301806302163b3c0428f05032a1dbc8ca810f021a006c6b382f528b608948dd86d71dae078c7438ed31db21724b6d93d2a2fb04340858447088a11047738ee11dc6331c83b50278dfa043c0868d670b9e1b5a30ac60d0c2a1b5a80fc0f701f203cc7688ed91c76) (q (ReplayFast.packedGroup 6 0x33405e843b1ace473c76982cb04de1c742d5842308f100364ba807f001a0a6492f400b80d6002a006ced11c763b640068153015e02d421d807f01ae20cc76a80731dba0dbc722800f0b3e16bc88e81cd1dca000c05cc7950ea620d2007ced106de38ec00680b5087601fc6b3859b0b32003c25e8ecf13be1e0c3e4928f1dae191c9af82e91db5003e21d807f1ace003c2cd40739da238ec4198f4e801f540c771843d1dc2184c273822a801b0a8c005c8331da900166b3802d000a3b8405c8ecf0222044c005843b088a110c21e8eeb1dce3b8c2a184170c8a1b5c39484672a05002e05c8ecf00e63b3478280fb0042009403f800b1dce076c007800d1dd60a1c22d80d701ee49bc0798ed11db238ec0a994e0801b002c773800f01723b3c010800d24de3b62006c0051dc203c476a860300163b9c007800d03b601cc7668f050042009474381bd031a4c94768400f83b603c476a80051dc201cc7668f0503ce050c0fc8eeb0c06003c76e8297053a3b6476b8e87236e1e8c3f193eb1ce63b8c2cb8ede8287076c0788ed5000a3b840398ecd01f602ac1398ed905320a4c0a18eeb1dae39e43c141f983b601cc7668f0501f60a9414f8edd1dae066492a41e783b6002c77380b91d9e01cc7668f0501f6150c771808903ce07e477582a51dba06648ed41f981723b3c0058ee70a863b8c29781db01e23b540028ee10c06492a0f3c1db00163b9c0398ecd01f602ac0a1877d0fce07e20edc0f11daa002c77380051dc201cc766807f097a130c77281db04e6003476c80d50b5e0a6414985951dd63b5c301945b296a07e20edc0051dc201cc76684c31dca12f40058ee701723b3c010802503ce06340cc8ed11dba4c942d880c101aa4fc41ae81da83cf001477084bd01e23b540f38eeb050e3aec0398ecd1e0a01848e991e123a203c476a8005044a3b820f3c1e701e23b540028ee100e63b340308f050c060aac0028ee101e23b54301866b00163b9c05c8ecf0042009403f8087011222bc76b8ee308a6150c06b96bf0c96569a0f3c0f11daa002c77380b91d9e0014770807f01aa079c04380891dae3b8c14f85431dd6167432586032b4e22ba0f3c1e71db203040788ed500e63b340308f050036474c8f082151dd60a7c3b38ed6842b00147708f050c063a1c11141e781e23b540028ee100e63b340308f0505320a4c7758ed70c06021c10a945a81e3002c77380f105363b5c0438f05052a3b6413980731d9a01841508edd03321dc43f481f90ede1f2406a80fb00fe079c768836f23b6066425e859d0e3e0d2a0fcc0b91d9e0014770852f0a8654e477141e781e20a6c76b80871e0a0a5476c827300e63b3403082a11dba06643b887e901aa002c77380b91d9e001477081e7097a130c77285b103c644d4771852f2a71079e07882951db209cc0398ecd05423b740cc829b1dae021c78281e683c7114ca0240f180163b9c00680b91d9e001477080731d9a3c1407d8021004a01fc992844d1da2035c0c680f31c76054c07884bd09863b942d785950a863b8c04491b881e300147708f0500ed0036010802500fe036492e400b80163b5400682a100e63b340cd80051dc2131c05c8ecf0226044478280fb1ace03c48ed808701123b5c771864b05fe1b5a078c02b01e100360058ed5005600341398ed9052a03c611085f90455003676e800d000a3b8407d80731d9a066c26380b91d9e044478291db050e3bac18493710df21c844aa400d800a3b8407d80731d9a20f43c287e30efe002c76a819b098e018478280f123b63cb400640f181723b3c0898d6704e63b6414a93010bf20882005c0f11db2001477081e31dd6180c0fc80731d9a066c2638f0501f6088400591da83f3001477080731d9a03ec1498ed70f0220f20f1c0f11db201cc766819b000a3b842638f0501f60a640f1828723b503c60398ecd0336001477084c700c23c1407d827303f238ec39a8ed1056a3bac143876b0ee205543f180f11dc90ad613980731d9a066c0028ee1098e3c143018e87037907e613980731d9a066c0028ee1098e3c1411981bd0c063bac14380731d9a3c140cd80051dc2131c0f3c0fb23b506f699f8ff907b102e605c81e71dd60084012807f0532078c0de80f901ad06f60f38eeb00e63b340c98085000a3b840308f050876115422d87711dc63b9c3f18389098e0f4205cced9037a02e476a80051dc201cc7668021004a01fc0fc8edd072e10ec41482b501ad0e5e76c81f91dba09cc0f38eeb00e63b340c98085000a3b8478280fb00fe476c25e84c709863b9c77e8ee483f306f413981e71dd602e476a80731d9a064c04280051dc201847828021004a01fc1cb92150ede21440fc87e70f9212f426384c31dae3b9c772857101ae19247718389080e14bcb5f85950e3e16c41a5836f1da10e5e0398ecd0042009403f843b01ae03cc15ac0f71c7620cc76841bd84e6079c77580b91daa01cc0b0972b1d9a064c0028ee11e0a03ec03f80d5054a0a7c76e8ed7063206f40fc816b088614bc773869d0b3a47ac24891e483cf079c76c8273072d079e15a80d5000a3b8405c8ed50c0601cc766819301f601fc14982971dae3b740f38fcb06323a8c25e84c310963b9c772879b2356539c0b54397800a3b8422280731d9a064c782808500c21dc43f1876f232a02e476a86030449) (ReplayFast.packedGroup 6 0xc03481e9087a001c77141e980e604fc76a8281069638ec1198273037b3aec0de400780fe4714039813f1daa0a041a58e3b046609cca428eeb1dd20a7c2ff8ed7236e1e8c8d687e30e9e0f540038a0a800701cc09f8ed505020d2c71d823304e63b3476d82230bf208947758ee901021ce42218ee7001616cc12580031dba07a49684003846652243cf91ad227e1d3ca2c80031415092e261927f1dc908961a58e3b00e604fc76a8281046609cca42422380e604fc76a8281069638ec119827304463bac3018445115e46ea111c073027e3b54140834b1c7608cc1398ee90bfe471c77186491dae46dc8d6874f00fa4c6c9e483f51dbd079e75d8738827f04fc039834b1c76076c1518eeb10a609f41518eeb05363b5c1508edd01aa09cc1a58e3b00fe079c111874f0f6201f442a82b71db63b441b691d910c9088e0438273069638ec02f807f23d21f3c3f288191e5e19f40ce81951da21c7c1a28ee71d9e16cc2cc824b2a0614bc009953b1dc5079e13e82a31dd60a8476e834b1c7609cc22284471dc23b9c1f48ee91dbe4c6c3ab87b910aa0adc768836d2665050e01c823900f21d3c8f493a6827f01ac03f91c51dc6050c09f8ee083b708fc774414380d601fc2258142827f01ac03f813f1dce11340a1c97501ad04fe0358ee900e60d2c71d807f0102035c2278eeb0bf60a147e491c680e73b640398ee881e30a4c8ee4073869638ec04080730bf20f640788ed5056a4fdc30a8ed30072112c77085fb1dd601e422a845b0e9e3b8c77387d911623b6c2638ef081e301cc040807f0bfa17fc7758ee105324a4a039c34b1c7601cc0358ed5046e233c1a58e3b00e601b40358ed5046e01a443a86fd061601a4766834b1c7601fc09f886a80e702041a58e3b000a01fc6b38073046e08f41ec8ed51da63b6c92481ed05e60bc421d82e903b60e3c76f83e11dc2403411295171da101ce2738eeb01020d2c71d807f0446079c76a861b051e03c48de80d71dae050c14b91b71dba1e7c8d687c70ffa1d3c03e80731d9a4f240cc91b507e5079e11184e71dd6020403f924908760f847708449089a40ac7718ee7069638ec1c493a50fbe1f1c044807f05fe1d0407081db1da20bf40f394fc8447020403f85711daa0ad414a93f71da618542ce82228c2b0d2c71d8e9503b518268bf822a8b3b0d2c71d803908764cb403c8ee30e9e114c3ec8ee7224e3a622b8c4e71dd602041a58e3b00fe0a3c07891bd01ae3b5c0a18297236e3b743cf91ad0f8e1ff43a785711dc2111439c4571869638ec03e8079007601cc76f83eb279103c61478081069638ec03f80d5087603c439c8223906e3b82078c0f10fc2465411144e78102139a1ecc34b1c7608dc11e8ed527ee3b4a09fd517027d0d2e1a585711db10d2e07983d90bf20fc4770834b1dd63ba40408067000a01fc22783f701ae3b7c151829f070a3b5476b83fb046a46dc77287a31fa21f8c76692c507a90f6607983f11dc23ba41ec8ed50bfe0d2c775808100ce001403f85711db208d422783f701ae3b7c14f8ed707f646dc77287a31fa21f8c76692c52a2915c61a58eeb1dd2020403384e780fe0032269c04f22590f661a58eeb2de60074079912c879b013490b434b9dd20d2c2fd867886970fc4770844507ee3b7c1c283d30fc246541a58ed5051e03cc774806700fe088ca2d823504623b5c76c8ed3237a0a4c133846305950d2e1e688af07e23b842228ee907ee3b7c1c283d30fc603cc03280810e6a3b4403f93fd1dae0a2c7b3877104e63b64924829527ee118c115834b1a3a0b2a1e6c3f11dd219ac0408067000a186c1e6804d03da00c42e886fd0c2d0f3633583f10c363b842228ee907ee3b7c1c283d323a203cc03287351da2019c03f8ed32cf60d2c81288bf1db2118c13986a70476234c7b38397850a474a1a5cee907ee21b476983f11dc2111476f838507a61f6c8e680f3010201fc76b8eb703ca492414a84630596096c269429d853a05ca181c0051f250bfe0cd819d1ec50ad603f82ab81f2492214ec315263d0a1e1128f671db209cc002807f1d1e3b7414e82871db60bc417982e91d9a3bdc5aa93f8853b3b7476b808d1d9e57fc18c88bc850f08947b38273000a0c5416b931f0f8a1f243a991c91dee0c0c766422582a63a62110c03901b220d403c8ed1047203d476c421d85021d4c8f0821c842b3b340cc8e8083f3052c26a84df2de9079e76e836d2439076e0ed8ecd010209cc76c807f00de050c41b8ee101c23b4406c81e725be07748ec8ee709e2131c43f910a83cf09cc76c80e11d4e3b420edc0e11da209cc76c807f27923a9c8ec41439c7609cc76c80af000a01fc14c829505263bac76a8ed70bfa08dc8db87a30fc6050c77093a527d21ccc1c284bd1dbe052c1fa93c8828738ec1398ed9052a3b5411b82991dd617f41498ed7236e1e7c3fe87c7052e3b740a18073800a01fc0a584bd09d23b9c390923b0fba216418a852f00e5050e0708ed104e63b6403f8ecd1db60de40a191d92791050e1398ed9052a3b5411b82991dd617f41498ed7236e46b43a7879f227e02ac09d800300f503c603f80d9010209cc76c88dd1dd620dc06b8ee108924e941c48ee280e74614767400f83224f9a006c0f911b9002e7688e3b02a600340058ed90d5e01b4770843d1dc602bc05b806b1daa)))) (q (q (ReplayFast.packedGroup 6 0xcac5c8476580820e9c3b280988e4b16fc35a87250c9d20a628194c6901f4a0c879480986562cba3fec18d038d1fa60ad92a68fcf056447c4745847a17743a247e18da60b6c16c943529491f1e2e481e30cca17dc13584388f6f0d7ca7893528d3f1bd42c1869f0e591ed61be837b27ae1cba3d9c0c12c0d1ebe4a687af023a04844ec47af9426046c60447a38d0a54921e6c26707991e8622185a1097e0f4424e85128f3f08f42ee807b29420eaa3cdc449082d02e605c888a8eeb03fc3ba478f887e4f123c1d32911611e0612982df2b8d1db633194a88ed704140cf81748ecf03a43a0c05101451ce656181d91ffd1cd6329827908aa51aa399ccf91a691ca632d94ac8e071ba4b0996c3273e21840a694a68d03197412982788cff20743dd94450bc119e633c9081209208bc7654679925e3a8411e901c8c771a143974637abe24e8c1a7810b27fa0c3a2f1c657294634dc27b94748ba31a0c188459d8d124b1a2a0c3a30bbd0f0e1e194ec8947174425185412a4a167464a45d18946150437286df248e1cbc1b2835b18ca0ca464744a38a821b8468f8a310dc230a431b8d230dca33ec35c86b5094613ec381850d16b6335c101848528364e3c08b839f05ce507c2f144a38dc230a425184711a4d0f962e883e50c2d18de37086e31a4a171c3728cfb0dbe0f8c30b45418a821b8461486e10c2b0ce457144a38dc22d6c31a86e31a4a1b9467d86b50e16211c40e87ef112e348c2e3861519ae128c08f8a3089471adc2514615ac7a31c22d8c3e328f516761988c1e8ae30d6c97745418dca1b8c34a8d1b19ee15fca2195d7192e0ca463544e7805a53ea1f9c3f3023a047c54a43f395a2046c6054397a9ea0e5c286850f19990f66b93973887ab024422993d480ff01fc7898f0104ba3c3a1cbd4f51a0253d42858cd285e70bcc51c8a1709fa28921a5c0e127f50d160d59698868706ac8c2430385ae4ec217fd73305fe3cd40ae8e6485ff055c0a88e5485e70bccb528a0e85e71424aa842b5939a0a7619589e2850f450c2cd4273ade6193a125c2c106f504fe035813e844b4f1c7374223876e482a110c4832d65087610e8c72843f0ffc3359362843b0cac61542158cb2095ca1a92e483ef1974b6f82750cd650720f4c1b10b35079e32e82530ca5078e20892e6814303b405041db8da61b2c18341bd854a4f6209dc10502e903d607283968163060c3d9407f80fe4214130902e80ff098c12f902280e70a6435782cc80171a8c22a8652800f109c05340058cb64c62000c00700023b52001c267059100060008003017601fc81440018002001476a8007800e3b34001834b1c7603dc07c8ed110663b62002c00b1dc202d40038ecd000603641a58e3b00e63b4c07b80f91da23b640a98239000a472414393b30f7207d477480b12e823baa058c00301f23b6407b8ed100163b84353844710aa3b9c2a08edc80e7000c060800b1dc23ba405881ed000e0d2c71d822b00e63b643098eeb0d4e46d49e484751359002e0038ecd00060d2c222844301ee3bac0058ee681630d2c71d807303b63b62039c0f9000500060398ed51d1e0002039c0071d9a000c1a58e3b0162054c03940b181ea001c7668003016204ec0c68072827703d409d80028163001c766800301b20d2c71d80b10f4104ee06c834b1c76017c91340f58006030c06080bb0eda3ba2000c0011db900262d881e2800b04ec8ce92b0800306f40048001000e3b340cc800301b20d2c71d80051db203d4768815327f2488a002c1bd010a3b3c00480071d9a0664001834b1c76001403f80f71da2054c09d87830f920a720dec0071d9a066400180d9069638ec02f91d30efe001c766800301b20d2c71d805f000a01fc07b80f91da23b6491893171e663b3a09fc1ed071d004e3aa9220800f000c07c834b1c763b6474a8ed5043a1e5418180071dc213a477384dd1dca3b641a58e3b0006036407b8ed102be06442d081cd1db60dbc7e740079db23a5476a8281069638ec1198303097a001c3a787d9235a3aec10f801307a9001e1a58e3b1db23a5476a8233060612f400180d9017a02ec0028d670dfe001c77384e309b23b9411080791da600ec0f4913b071e3b7a003c281069638ec11980030886001c0c8807381ee3b42003c00301b206f2001c1e700063b840368073027e3b54140834b1c7609cc02f807f089607dc774808101ae0a7c76b8087042a474c3a98006842b07dc0018ee100da112c03f8ee90102035c1528edd033a06547738e831d9d07de77580031dc2112c0f38073027e3b54140834b1c7608cc139807f043a18dc77487b5105e1a9c2fe863b03ee19fc1a18edc83d30bac76d41e780063b840368073027e3b54140834b1c7608cc139807f0876079c0f4821527923b749dd8ed704463bac1f48edf007601d43a78ee9235a17f48db422384463b9c039813f1daa0a04139834b1c7608cc0f381e9042a3b740018ee100da25d4968422380e604fc76a828104e60d2c71d823303ce07a410a8edd00063b84036807f088e10fc7758ee3054a47120f4c0032335079e0018ee100da0d2c71d8073027e3b54119800500fe052c2748ee7088e10fc7758ee31dd2471414f8ed7249e46b43a78007a6364632001c00500fe001c05a8002800f0d2c71d807304e604fc76a82810466079a001c003258a) (ReplayFast.packedGroup 6 0x20540668893116a4d0c44d833d2905033619c917710dd01b603680692bd5019e32e864e804711c40e7888f10ce01ac0338023002e082c06680bd0596237a447c8a101960084a7795f11199219e450886700d601a4033888f0cba1c7436486c3061e0dcc46f48e182a605346a648cd9136224a447c01700464c749894867911e073c4338ee511c1223e06680bd00d6019c00b80230596082c75241cf9e1e223c78988a11e66005c010812900d2019c47a88cd039e3cc4727837902a63d1247ac8f51e6b1b742ab9380919b005c0108129017a01ac03388cd1e6a028c334871d1a9a08bc6c14f35802e008409488cd0cba228403580690e3a09ec779c6c90d86483a466c8a1019602f403580670042005c38d94ef0ab2028c13d800106f23bcc11788cc9e67005c4508021111e032c011931d0422199c38e94ef2be20cbc19c88e89e2722840358069060a0d3ca4588e1111e3b960118017263a01a4033802102520844a4982ff0cce4bfa470cee500ce01ac45080690042005c1828377069e04a4a49948a911f223c19d88e0839f01ac0338f531c9e08cc7aa41c9839e02ac0e44f0f867221ba782c55127093bf62a993769df75a7c7b94ef78a4a52fa778d1ad0e9e282a775c0ab24453ba625795ba9dcf149429580709dcb01ac0338ea49dc71704b424ee18e521b449a74b8194f2583c5c04edf890e440276ed30b0216069ca284a7d94fa0ce45c24bad87725ba256fc5cd03da17c23dbc7b706be4c1a461d6b1175a13fc5d2457d8afa230a56ccadf15b215ac5744edb811a557276cc6c70d920452658c5510aae125a5c6c32b17192bee04a800086070c0c18f918495c32bec570856b15b5326e37f84f5296e1b5476a4c798c5a31e2649cc93196215ac64d4ed78a4e12ee2ab84ba9dab5a3ca8c42f3872e0bca63ccc79065630ea769ced31f6e10fc7dc4ed3888610f47df47c3893e1e821a6c195069a0c643e191ab02d1314618c8c508757127c02283aa8c1b1b5c249c495092600c2305c04d225a03049fa83f703da183430591028c1b1834026912d01823b4c9fa460d809a44b406093f507ee07b4306910296a313fc2848b509da707b4a8682109da302ec8964ecfa026401c3018ffa9d9b1cc443a85bc9a67079c22a93489a5b014c1084ab1abbe0cc45584d13865e0cac54b4cff99fe34cc68984fd19dd341e6968d070aca34fa75dc65d0bae0944327460f82ae183c09e4eb784a649e2665c4ff19953ace047952e9d4f13040c9492b81c608fc495931a99fb33f46984ea3ad064d3a74ecec1061d2bd657a8a650c4a298257ac6270c662bd2535c339066e29aa027c04f07913a660008f6f04be3dca69acc1d09fe303a4c9c3f3132604844ed4cf199e2142c69a4bc7978e2f2c3118bc09d2b45040c94e8f810e09fc8e94e758cce39d468e94349d1b0e8caf185409d0f1b3c36986189a8f1be42bd8730800b1044002438b8716351a742c3b917213a0e284915e9d0314740964e7f8dc618b43834e7988aa105a724c1551c9139d673a85ee9bcb24c46f28ad50236303a73bc699263139d69ab82090bed39ce68e95dc9ccb39943ca4e6f89ee0e6427a4d0f818e414c6874e69810a14c421f96388ec306043b04e658efe064a687c6ff235e343a693ce651a4e2722732c11b023a2f4272dc485271d39567e681d50b79285e50b9719023a046c6064a17942e265409089dc9ca73d44726823f1e9139167a888c91f21390e36986089c771b4c16d95dc9acf34cc2858cee9a8f0bac27a4ab186722ac2694cc2b152206fc5f64d279a4e2a7c08f89829a4f048408d89e485130a34144904a9a4b0cc461a4d1faaaa0cac19c8aaa98cf30541958c669a03340468dcbd3065e2a2a680c33906562a8267dccf91a5127360c589cc90eb03dc43a48278c46209a31bc2db0c6d1f9e0c587e6817300ec05c4cf78dd2584a459c6dd1165103620691de99d7037c9914cd7831a394a666c0e32795217e32b885e918f231c8c14761832a1d82663c23327c9100e21e8402992f09a4b3443e58df60f925b8c25b16e101ce07c8072992b173c82a41f383e639a2647d42d19d531f606d923298e70b047c74c71806a50fa4a5c449129523be0a888ee91b712fc46d48bf80d622fa635c51d26dd284e3808a1298cb198c7c64c1f8aa64d525c8c65925c92d6e37b922c96ab195ca514b2f890a536a0bcc1a702f12b4616d96fc9587116ca8848c7918e5ab251cc0e3265d28c60a8970c94271b846a349df8c9a194c22c952c81d303a405143458a860d124ecc05722d1273606e8e4292eb04a40968059270d064e0c992ec92ab097c97c476f80c206643b7494d83524eea497c6cd2a351a3634683e12a1923e61d1850926f52396287914d22ed237623d86d12d2a12821b8c3712add234e3a486a88de31bc472d431d8cd20c74ae182dc8b4b1a2ca92417fa40605fc2d24287834a0a1a2d3c5a72695233e9e68706917b19b4884488b87c61bec24284ee90ff1bcc8ab4875889e06f2436c3a32ba656a42ef486b8df613d2434c4710a5921962e488618772529242cccd50a1a289a413c5c12b1e209ca6448538ca61934428c29f0d45212e2ad84b29087030c06086110d451826184830b0542182241ecff51f46054c7494837a0960c6482b47b58f6a1cc2419c331136520c632c85f6905f)) (q (ReplayFast.packedGroup 6 0x2bd419c8b1e96a72d4c3168d0499c734146958c33147a1d2c6714cfd99fa3462803c225177934ee5b4862d1a753fee1128aed26f22ef657f86330c5a2ef46194b6f8c4a18cc5b7497b8e0218944bd4fdf8c5a34aa599c02f04b1250e1ec862d0c4a2f344d4422595da11a411248bf810222844a180d6844b2ccc1128aed274657c437e846308ea259445f816f0bc53f361ab837e96672bb437e82251a6e1a0c4b2937922312bfe599832b066e2bfa599cb0f065a2bf2592cb3306562c927d9c50f0a06287c31989a29d0f0d641ab8cd895370da41b38cd88d6f1b7424386d6844b2bb4231822515da020423a836115350f9636e88931e6108965768701062608941f286fd0d6e2a6a1f2c08107c6121428e831310d605241f2868f19b10f96242851d2c060f8c4358e8708e20f9266cc46308ea035a54dd543153532a62a387190dad2d66b5d8cd886c72d142818b4686970ca45e8422595da118c1b1855f1fa21bf457687011f9a3fec179852d16b21b4c17d82e905ee3ecc8c1859b034a06ac7ef810121723ecc0cc9183044a185c33586af0e9a5a7465442259ffe3ecc1f883e91d6a08941a590bc96b33f443808ffb1f9a08a41b186fd15da020423a8b5901ae06bc9024fcd8dfa25945764b5983d206c41b380d686c72bb423183628feb44dc73396e6899b014413d436186c2401a1b1caed08ea11a4a258ffb1f9a3f44380852d05e61bf41898709108a1fd42e78d370d0625942f188bf0c2e0fc41f490bd06c6133417b97010e71133675a86fd0c2e0f2c0c482291c0e2bb4a2586d708f644347ef84cd05fa5b947d98fff044a04041a544cd95da512c7e686fd06125c0409a84cd16b10d8e16b816f06c60c82803c36301ad4016183830b06c24bc27fdcaed0d063f3e1f185cf2ba13f363708fcc95372a6c7e74ff9964a0cc45a04ca9968218cc6544fd188e22bb27e7cb110c662fb27e6c6e516b3342c3198b589f97166c2a6c1ab0a991ade16b86b69a5b09d469682769f9315945d744e18da2138430b4fbf8586468a1f2c22707ca1214040814705fa00c48c18fb90aa6439a743c61b1d0e4ef27dcd4d309693ede3708563229d3e4e38d86b299ef1b44272964493a327444e785071801274627f850d13a1216642c8a1989fe141c50c44cfa2d621143fa91050dc2217467b8565067a19ac74384cf0c35340e7c98d030a1e289a7c9c503228d133e1e596e1026a133a7a7c1b101ad2bb6576862f0c661c047a78a629f1f06b40344f8da886116ca924c9b828e326a7c5c5772c153dce28384ff142131de61c832b18ed3dbe36e852726fa25d42e781068d6f1adc1904f6b85ae0c84860830e9ecf089cb224f638b9e3cc27b0c33506722fb27aacad12e153d3e19c93a095db1c049d0833915da18d452f448f891e3d3a72dc3511c9d04960a681248a37146c72d46978d2e1a6406b44518d2e51b422893189d9b0d5437c94432a4a59649d1472d9d9a1cb2759c0c301a607525adc181107d20a62c780d68c6f161439840eb84ea09e407582ce825704ac37c95f1288618dc2c281748f6f2d6c3db474ba8ee1d2c414412b8af604aa00bc0171d653b6e00b8eda9937005c64d460d802e1832249c01709253b3600b8ecc9dab005c76a49d9802e276273ac0171ce9343e00b8d0e93bf005c4ef4e73802e39ca71dc0171c7521d600b8874929b005c4a647b5802e1ed218ec0170639203e00b880e842b005c10a47e1802e1f821eac01707a93d4e00b95049e9f005cb5c459d802e16723dbc0170f6d3cce00b91c4871f005c1c7494f802e253a006c017001906f600b81bc9e63005cb7f4f13802e4d5a486c01712193c3e00b91f89dcf005c9ee4ee5802e541a72bc0171cad3abe00b94969c9f005cb384963802e5cea1afc01706bd243e00b890e9277005c9a9492d802e40b2493c0172e490d4600b83509247005c829491f802e490a16ec01705b9245e00b94349227005ca2048f9802e46f247ac017277523a600b93da91cf005c99e48cd802e4c9245cc01725a122d600b92d2914f005c92f48a1802e455206bc01701ad226e00b910a8063005c0184893802e43fa35bd0c106111ad600b86f50d3e4f722efc3a311f21ad435b94290bbd2236b12953c90e7143443941cf911a073a447c0170cae1a140e792e3200a193496986cb0c75223600b86f928ca4b4c396487980565a5a439d6252b0521be37a94528ca3005c7bf934f0822195c18d865108de4b42433c2532c76079a40ac81506363dfa40ac65b0822078c32885cf256d1d8e9a786d10aaa10440f192b30a95187e36b801725050ece2a885bc86eb1a5418842478af61cb20f5c55524ed073e32b83748257595c366855111cd03361d9884a81971d9c094812d0212460205ec03f04c2079404b8763048d01c61bb8eae80db089cb63406b8206052a034cf6b0295005e034801722da2282034cee7002d01761c283a6802f005c45c83391119008e2d186a90abe59fa00bc01700460174437806910e5005e011805d00d2005c474832f1125005e011805d00e2005c034893b12262284491832b122e45ec37086e3124e247c1ad8962802f24ec011892d002e01b2034c8a100d601a416b834f061d00862819150802f02f406581d70abe07aca4c84fb0c3e513c0668021002e04ac45388790376523a066c06b00d2) (q (ReplayFast.packedGroup 6 0x124610e8659043a210c1dc84910e9617c227acb4b0c522d32248c21d01020b6416b8aff1c75089e10e865916be08742e386fd099e02043f68e73044e13ec42b83e30922051c27a485789422d1428389a0894313fc2868914844f2d7c10e943d00b61b6c04083b10b8e1c0411383130fda39cc1cf8f3108f6044caf88b2522d6211c3f784a1162a0cac59547eda87a016c37e820b15be0fa4a3d422781020874a1e83b116be016c49186fd1a0a171c26786db1792245c3f684fb1e62089c083810f05fe268427f89148fdb1bf45af821d287a016c36d80810762248c2e38bc90c1a245c682821d287a1fb404083b11246171c37e87f50db63cc4568810f04520c240d1889a8fdb08741d8839f0102248c10e85c70dfa133c36d8f31044e041c087830929260cf44d889a1134a24548fe856b10ae1fb25e4c081287a0ec402d89232b3a171c37e86db15be0c1c185874b1f1d089e2e386fd0db602041f18ed5044e51ea5e2c66717892dbe58f862916412cf60178b509013202459e4b3b8cce39ca3fac21d0c6e1fd2596c0d1017e0b2a4d6c2f5028a01a24d5c9ab0c5226b2404c62916751fd65af84cf0fea0874040865917220e7c1e083b10772248c3a588090c6a18b46a28ce9128e3432404c21d099e1fd45c883b916be196404085c910122dbc7398215165a5bdcb06864e96df0b7c83a4b2d810208745c883b10782248c32c85c91ce608545b74809901218a45964aff8cce2bfa404c80916412d46016801f2312199c59c468d8d1a08aa530cb5114c618a45304bbd852a2ee607c82ca96df0c7c57f4b518c6a31e2531cb210672298a4d1c0c101aa11e248aca230c6a268a1b1cb5106c5210e5c8821c8feb08742e386fd099e1b6c3808081177a2ee43338d1d2afe17bc10483f72b3a39ccba188a51c760ec41fa93ef08f25434a3d860d01da02fc07b884323d62dbc084810f02260bcc3fa8e67215e245411f8ec49773087432c8bb8977b112c227950c9773171c37e94b90bde22941e08bb928f5133e23884ce88cb11dc23292f088af549c28e855308ae13ca5b7c6db0b925bb25aec50909fe32e248acf271d8a3f0448a8fe884e74ff41394b398102245c78985ee94532cdc1988b1a8e971bfc36d80810b922e44b768e730dae0f04b7b921720361154327473997920cdc61f44cf843a133c31bc3bd1721133e23184cf0e0208747428081167214b45ae847516be57b439c90c12be218dc9bc82c1251244c41bf4637a1821c042968637025a41d40a581a111221d2c316897d95520cac549474b94b6297452c8a530e9625f239cc4cf0e022ce42968b5d16be087474284752bda04b404087e10cbe28a49bc82c11cea1ce4743827706fe0c3c14f8edb2e5528a62678701167214b45ae8b5f043a18dc8c48a290d9652941e083f716de485c9d18aff025a18b43d78e59046e3da25aec6370e022d725afd51f04392d1e11596f32c912ce62678701043a02043f0865f0dfe2d1c1898b39028e39d4af74b478dfe133c10e8e8501021f8432f951f168e39d439c8e87028e0c3a5a3c21d099e547c23a86ff01024624514814903ae22847e680d68c6f0f643168b470c6e143c4d04b478a125ad2514c0811d0e2d7a22bc1b108ad22fe2e6822b03b51ce69fa93fd27ee338a346c29504e918de66d862d168d133e10e865f287a1bf4b3b8d050782171cba280810fc21b6c380812d099e0c4c0ec86371eaa14b417982270e722ef430685931452432a267c21d0cbe50f41e0868d2cee1bf4ba287011d0a02043f08475117e0d6446e820b099e2b7c2d882f291bb1a0c9bc44cf8cbe50f49d48475266e5d1409683c12cee1bf4105921715be4e8ca3d96e107c60fac76e91311122133c4cb8ad515322b743a58ae8899f1bf4a3d83e32e8a45ac4238aa50fde133c46e8ac89a0b0fb4305947a99c333842818cd499ef573c5654a61963e0ce45304ce38182333eaf6827696bf02045af94a500b6248c5b7830e96bf197c3698b5e977b3ad47bc81591ffd2dbe32f8adf2de64de41054b5f8b9a0c3cb7993f70d652d7618981d9025a3de47ff87af0c5a2492125d37910ea092a59cc30b16720c225a9c2952601117e237845f01ad2ce656f97068c6f171c37e86db01024ea4b76813f19ee5b221b4c6f906d218da49fcf73127e333a57ac32906622f62576c60b07f905ae07f816a92eb25d49be4aeb8aa21c72112c3650df218ea10ec225043a2bd45768b390c5a0cd45754b39844a2bd410e8b3895eb089410e8af4967339445764af58e0218943198af5066a2cea576cca50c5a2ce2107c02f003e083a3dbc565229d08767e8821d069e57c49d18aed0f6e0a7c538c44f12f71abc23a8edb06fd1ede576821d069e118c23a87b71e1e55223dbc2252a4a08741a793a327fa25ec37082d72be205bc0d3830f0dfe34143db8fb319ea453a4bdcb6f1a750876576847115da02047438ffb0cd608945768081043a25ec3499443200e23349a5497b94e22d7c5b7923712f529c669d8b53246e1eda10ec21d15da3fec242851d0d0a401c9a5876d08ea447c53881d68f6f3f7c5ae421d844a08744a187b719c62d4c31689a9163a2d743a58b488f6f1894319897b16962c7c8bc89aa843b0894576808108ea1edc5de934b0366250c6828d3b22d6213c40b85a90439341638086250c66) (ReplayFast.packedGroup 6 0x6e453b4ced874656ac2a04a2394465b4a464cced1192397268ac55b24ed293e0b68114948f291c3368a4e99c717f42fd906693cf030406186a2859b0a6416643db87260f6c42949678cb64b9c671864c92a3188c52543d987b2291a419c83313cd25169008d228a47148c4a2896709fa254267dc40f25cd28ee2868a3a99e333c452745879ace292a209c4130b0d33e687c873399f21ccc67d85611a2d343636786d523e933f619d832d130533de272830a99eb196c0054cf3881e4aea5a2cf87168a3b1a676ce4502b2054c79d4761a1623fac84b90d91f0e1d84794448fa13e123c01848b38b9e22ca464c8c91cd533a686083048497092ca4e4a2f944a28bc2b58a4e99cb14c46794b0da0be055c7d14b05960a17f42ff90c4960b416c2fd906491a3234474b85fb1d412c0e5858b05160648dc586400b8016193a671c29f04b133868078ec702a63f0a66eccdd04663bea66ecf69029e3e9a1c8d1230721092ea05824a91a317f44684cdba02e3c1c130904a936b0cbc4da4cd1806e00d40004ccf81c20732665cd091a4215ac6a046658cca4bea65cc3651a8d32d69d58f531e6127d64fa850f0a1a3222659c6bb094932c635485a90b461ab47d4828503224692655c4ff1119322e047808b04f12ade5f48339156d31161958c4498f332d42818cb295bf2b7c60085031809316e2ab88ba930f261c27f898893eb27d428489f693ab0cd4af449cf939e14244ea4c4d86623012625c0572a112e660dd8b9890670ccc4194c2d866a581250ac3311429304eabe8ab298130cd45294a15866a26024c9d5fd125208045ba482993260fcc50a45918b2220a25f7d57717d92f465f38339156922ae06d88aa89c31bec27045df8a12177a4aac0db12a901b62e9806c881b15542064bc980ca4aba18dc31b2cb11cd639a864e8f3f00e43cf4bc5888a452a455c0411155201e0cb8806972700dc95a4b8d80761e0a10ac08f04291dd60ae8774971703947974573888615ca5b9c65d2c952dc61479484926703dc4994b6f8cb25bda5afd5651cad2d66b328e4e96a3067c4734b4d866a556c5474ac999ee14242818ac893cf261419d89b693cb279427f850d13cd27964f2850718b52d2e02c83c8968b053c7e14b2b865a0cdc5ee4b27a4ca58ca580cb012cd9163e983858f06bd2c965928b79065a2f42592c33717192bfe4fe833113b52bd619494568aef2bd4625832b17d90b46290857684db09b4168488b8a3a222a57ecce50c662d322bbc48d0aee580a511cccb19a214345114809901229a41968a8295e70ce452c4aed867257ca56fc50909fe304a4a3d599128d1ad660c850713b51616230847306be1ad42c286a111352b4638093a0959706ec2d44abb97de0ce4af04a9b9ec2581455d4a7d8a3a4db230dc61b2aae18641f496cc94bf33d467e4a5786560cc46264a5199c21424b5b4a4d8c4a287a49dd4f112764c1a51bd5f716b1284e676850d149126b66168c08935726ac528833714a526ae19c833b15f926968f38b92922b2e2c5b8949516e91a3e347861a90af1434565480986760cbc5b945b18df616c23f6cccf04e9133e53e84cf06762a523dac33914ad1d2e249816d2671089e58e833914bd087610e8637044d1a460818ec08d1b1b943718c168c5b0f3c95d869b082d16b69fe868c8b072bb4a3d4227844e160c1ad869106ca20222c1cb5f0e96089c37c821d0db61c040408857122a18b41b487310b0615ec39787b50cce347471d96f3060e0c4c38e89630b5a0dfa3dad0752312082c24b913a8c5b2d7c42b86910fda24543a58227043a1c044d286671a3a2ce45a8862d1a3a02043338e3b0df21b6c7c695252de614b43da830f028a26b44b185eb06fe499494d49a590ae1a443a58b5f0fda2454113808120ea4624105892303da18b437c8e9d288524563a582270df2007c02d804d253624542d78730922b1d2c380852c917f258cb9a485790de089a404c80910ae0ca4587863517b9215e588863517e120261988b268d23089c10e80810e9622fc3488a9b0db61be42f580810fc21b5c1b38ee50e6220240878ec090134fd41874691844e087432f81cf0d220d9c0408ee50e02529436985cd168e215c54d88092949073e04081ce917f089c1b38081043a3b9432f870121061b4c2e68b4708c6215c54d880890af0d9c37c847506b6510c06b8843835e0c3a404c313117d1fd60188f132d1d1fb6b338b6e8e970874040884307820ec41dc89230cb21d2a316c331101218d43168caa8d270ce4579436786ce1a4ca3244cf866e29f2250ca3719ba143c50a4227843a1fd411384a1099e22b41de85272842122494d84732471133e113821d094f1964ba144a18aae22ec10e4227899e087411386350c5a12846748c3b1a8a2f14370862d0c6a30ec10e8a450a1a047c2e484a68e971d2ca8f44a1843a19642678227043a171c31a85ef073e12846058c4310ae1fb2250c21d2972171c2f7805b099e089c31a87f50db602041d8885709420cac6308f3119161c74af881131961128668a85ef073e128448a811f094d245648a89471499215e04094b90b8e17bc02d83b1124656743a547ed928e3062113c21d0b92089a27ac709108e1fbc3dd8491ab2e0b9a113c4cf044e2dbc27a89ab023e143410e849114261964253c709108e1fbc2f7839f094d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c08c83690ae20c6c2e18203065647bc19c8aa9113e0d7415445c38b861b9468d45c39a3629bc6558f352a950ac607481192a3e0ac41a98a6a86cf0ac4a218f8d2a4a0d6c1b48a6b063723549d188bf002d0ac6a21855f11fe2a444eb88e5131a30aa154c8bf01ad07de08c80e918ca0d6ca218f8d06ce3bec9a541b7865e294a095c3390656295208cc8092a3e03a45df812b2886157ca9286f9274657c418d86dd02323754102857d2a02080c4728998823304640db899b162621cc58a41b79e762bb4ac1412b81d22024a928695025504665bf8b770bbe2de2074c21d01d207dc12680e9023206dc0fb86bb05ca29a419c8ad50bbe2ba20dbc1b701d207dc126c33906562aba0dbc6bb1e6a046407481f72a3e06dc19c89d315aa24c48b941b78d7653e416080e915f207da08cc0e903ee547cac640e9a3e6213c40b8845220a21343a48847103a1b840fb951f01d209344e48a6b06720cac5528d1f113a226452a86ad1eea225c10182a90562170c2e285e70cfe011453a81192352143c0db85a885cb094c5b980551a56006c00f8efd053a1b4cae29364853b079c6998416849b03a40fb86bb2a3e198c1608c7318ca0934535829d15020b92126c24d069e57c49a5914316a10a763b691f3108a441419c832b154a2a8c8f8866b0d6503a60fb86bb2a3e03a44e48f3514d60a74172c32b06722a7214ed1f3108e207419c832b1a3e553452a889707460b92074c1f70d7631cc63280e914e62a3c79a86e1053a314c286811f065613d41018b28951f29cc35d81f718e631940748f35150355344398a7586722f5a539c6bb03ee31cc63280e92a3e29ae1958339154d03a6126834f2be24d2c074819f03a6239c00d930f089205d4a6085790d8e151a0fbc1f715320cbc5f089c986a61aea467c32f17c107de53586bb2a3e1c040fb86250c664e849bc8683163d07de35d8a6b23e621343a488470fd6197446781f706a627220fbd1f3109a1d243708a8717f60cbc5e794f904a60a9c0fb49c99a3e1aa435696510cd60a9c13d8093083e0ffc98c898197b60cbc54948cf919e29cc3b682c129f22a944e48a8d1302143c7db49c9858253e41978bd50ac623944e448cf94e62a0453a91f3109a1d2437094f904a60a9c46794f9054e47cc42687490d5a30bc2ef8c0a95030b04a7c8a7594de552c2ef8aa494e73cd41a98a6f0dc2552c772888c919f2fec0fbc1f7119e19b45fc4a6f950e0cbc5e74a6b8d76547c5488353065e2f6235dc6bb12ea1aecb214a6986722b1a4bac33706722a0235dcbbf14de1aec4d58203043a0cdc8f98847103a1b8488b88090cfe179c2df833905ae58f408b839f14e63bf41108a748d7729bc5df951f12ea1aec10e91f3108e207437089ab151e0cec10095231012445c54982d72be216fc37e86b711660584546934515151aeea8f8bbf14de25d410e91f3108e2074370833b14a65404a159117073e1aec28d942115161b542438a8d0ad65644404497594d608748f9884f102e2dfc40495f113663dcc534851d02e225d2535c21d23e6211c40482d714d61bf47b78ec7116608845bd4a6ba746149c53582932be20d3c10e8b83073e3b5c9c3847119cd29be5df951f043a47cc423881d13563d4c19b833914dd3d4e10e91f3108e3d4c79dc81d1e753d4e10e86e116ee3d4c5bc4bbfaa3e2e02583cb070c5e5b42583cb070c6a2efa739c203170929a65348e7316f93dce534850516f50b9635d82e49ed30f8c290886a9ec30e8c2f34f5395da223279dd42b06762a241d18a8694df540453785e695e32bc4797c33918713c9e19d89b8845f37546f1822f1ac93c3e4dc833b2a012e0e40e949f0bce540419d83391705395e72b80168c13051c3044edf86522f8a4a4c66b12912b9e19c8ae69c871b4472148c38676230a674c6ff19d129ae2ab834f2be20dfc0e88edf2a1e3ee4adf480994d6202277dc1a511cd16262c49442931b0d6ca928f8d06d222fc4c6441d909a1d2442387eb0839260e19c832b154645ec4c14c538656314a772c50d1dbb272419789809d8f2df419d8a8c9d8b0ce452e4a8f86762a3a75ac6db0cb24e42750cc0b22be3092576c7350a1a2a265768a888e6b1cd419c833712fd1cd64d9833b13011a06129873480ab2dcc02a86809d3b06ac06b4e8b88221ca42278852883b107410f86a89477142451d4e87a7fa5a1a742cad50a1a265a739c56311c9200e2a885488a0b14144014baf87462eba72ec23720a134ee05f96908c2311dc06b407f811e01fa268c72f0e621344308407f8102022c03f49078df2521c69d830e80ff01fc46f890695ef18c457b4e59aaca263213bd1a124c609da72bc0bf2cc1393e5328b43012a2c2a673c13b0ed602fc727440b8816035a63fcbcb0c622f024c6c69d0d36035a350cb4f19ce18c4677426d80a609b21aec35d0d41215e4c6850f10ad2cc65988c7f0c6231d265dccbb19793946aea8ce6994f597479f4b619fe23e740a98e8a96af34bc57781bf194d0d8e1b18b6116ae13f45a74cbb89fa32ea156c2ad119d393e165837e9c8b119c3cd4cdf99be0e8c65e4d67891a5702523ca4714952b4e5d48cb7012a2b4a6a3c39f28413516673850b1a5d34ee27182ef0e6134ae5b980510d01348e2df935899d333a41904d218b3a193a68bc1c31a2d346632d910e9a2f) (ReplayFast.packedGroup 6 0x464b944495947633c20b6c6db08922e44a348f0502d90cee4ce832b133505b65c8951f089251a434285c90122255c23a95ed092a0cec4a7882d02d9163665d8cb682db1b342e487e10cbe163466c971b02d916360a28a4e82db1b3423a816d2e5615240a2859d1f2505b623a85c91722547c02d865f02da33642ce8d212876485a19dc65f08922e44a34951f08ea57b424a86f300b61b6c048838d0b92249c4ab83f507ee163401581ed03de081c1e78d210cd61abcadd88910676067c51882f3138a0874b82433baa3e2e442e4895700561124a3484752bda125404881ef2b760f3c357866b040e1bcc02d86db071a249c1fa858d06760d8c58187611d32230e10e8a16867702442c6865f0d0a2e44a8f844928d211d4af6805b0db60e342e48927092a1bcc0f78d2107ee07b41e7866b0d5e255c01595bb1122296c10383f5121224f40c0833b0ec23f7411a8fd886772e442e489572a3e016c36d844928d202441c6892711862c1c19d8aec94b7547c5c885c912ae00acadd81ef079e1abc335820703da11d41fa83f707d2296c5bc8b7b1736297456484bf15b529762e489570ec208744e248918de60bd40d381a109b624e452d44959722547c02d86db01220e342e489270fc211d44ab83f50cbe455c36b860d092a15140f681ef040e53641e78d210d5e06849e182f30ec2224410e8b2914fd296e5328a6714ba48dc52d4b9b9d5a24f484d8ec920fa48f485a4b7b96f62e6c75f82351d2d2e6e11f823320e12dee8548ea9046e413a5afc44316f51a165c88429284d163632f922b0d0a114c5c886b328d216345af499380ca022421e91d2845b0a0411694ca9253264c4948bed03fe2e6a5efcf59029a3e52572cd052879297e46a8ae4928b251452f8d0a97b705540ab8e7c97af195c3594bbf8cb63a2a381d3650da6079a275c4fd0aca11f438144e389c613ac89d4ba984ce08325c1c847108a2004882894896ff037c7474b7b81c60a04955496d8ef61f64263844312da535a4a2ca5f128910962118424859f03441674a319cce39b45bd8a3102b6397a5bdce6d1c923932167c0bf059d28762d08a1c81ab03549204b7992122de45bd815102ba398c11a8e6096f7337474d82351d552de65a2815102ba39aa5bbd45f082d2dce02f80651d612d7622786a296371b3458d4b53a0b6110c8304839843a44223d7c8291bca19b43d745cd907235021e3c5cd078e50825a8c6cb1c8517d61e083b10bea245a57dd3fd2e0e0c7a503c9231da9182636d86d10b96182245fc563117d182637f89230c1200c22fac147081e343c11545cd8cce173410385f4878f1b441e38892881f1bfc20748399a7a34bcae48d091a72159441c49c5938a281c0968a17014e2bec4ca4b3f8b92002a594ca17025a3a62393c6e70e4d09ce0f68272878b17bc2f8805b1da90ed61da83c512452c2659f833514c92bde57b8a6495db2ea40908a7e93671bf469b911912c914169cc91630a0908061008e73161108061008205164112d636a82db1f7204a425a499995da2662180c4d5060126664cc82031365103e16d972e87b704a477e439d8cb60f6c207839c96371b4436a8f54955b31043118c3c905f344c5ef833915590cb64178b87065a2f7a417c337105d2c4e656833118792c1e618954518192a9e37c8aa695f30b5c1b289028cc3164c67c440b8cc234842ce840a95db0814b4d49b599fa26d44bf4ae996ba31e2572c2d71969264e2ec899295af1a5c9dc4ad58cae3482137c66904de0b92554d31127852a9e1b2952895270d3ca944a8fa7420cdc5834a81842607bc9484a7393ea0cc44e74a6fa27600c2535d20918e128ee51d967494d3123475143db87ba0f6a52ac9d313b1273e4e7850d0a1e3012205c64d04aa102a4e9c02f2ae527264278817109a1d2442387eb268e32c24c7c20d01d1246688a9448919f43543019068881b4e242938918862357bc335866d06222aea1ddc55f1dc10c762e7865b119e0eec208840d1cee078c1288031063a247a490c24d0871233e2aa89210561117e2aa841103d61b1c362854726721ca40d5868908bd10e64678a9882ff3064281817e8777027c1dd8438929347c44a49436856310440f388670da20ac2498cec70672589c76349198822121c9658c1f1efe06acb9148ff952a30946058c2f0a123a0ca01817b26fd234e394934f0cd65baa45fc56515ad0b96172951f185a03a4a8f82e517dd227e28d8d23288d17461d184a485cb03a455880e92bde2f9432e94f904a60b941538ab30746513455d96ab2dbe1744ab4866b2ad61b8448c489d94ea3b7244bc9d70672263a40acae5067230aa3b1c9752c851d2e53595468d77081404a8f00863b006c18e46518dba598a2e2c6dd1a29170e2ea8cfa819b12240664457890a115a1b3c1971cd10c76062874a86373b34af840cb80a2032a158c651102a1d8a154c2d91c7507de046831c8287038c0a1411996a60c3a074c21d01d204640fb82a905620d4c09542b1a886157c58d8a5311ca266a154d51f03ee03a4a2195251f1a0d6c08c83690ae20d9c18d812b0b8507de074952502320ac41a981f704060cac8f783390d2a2aa20fbc0e903ee549408c82a906a619ac2e28aa50d761c2c2878edc8d77234c42645c5a886157c6178a9506bb23944ed42a9856203a4a2195251f1a)) (q (ReplayFast.packedGroup 6 0x3fd406c88350e9e06d48308447032220620dac0d901f203cc0768f0701ee3fd427190591d2600d441a81b50ea21d743a9815f00be41342358fd502fa062c4558955012e1dd48fd905d2096096c7b2844500ae416c3258643114a5422235c7510eba1d3c271905901f2413414280f31d26017c0768f07006a020c07b8ff501b211ac5c5881920ae06347d1810b0136106c442905c8137026c12f93df209511ae222844120b64174235945c836b1d5c3dc87510eba1d4c82682851d26017c752901726ba533493a82631eca106c0be82b320ba3f540da810523f654dc223906089c703e4826828501e63a4c02f80ed1e0e00d404180f71fea03646ed83e920b611141fa905f106a1d3c3a88757171620643ae87b920ae06440c5818d20c23f547d1838f202e49d413181b51d4a0aca1c7c10b0176430437f82f909c60e3a2bec4d91f4515e66ca871c8a7b0874a61453b835e5c8a29bc159239d11b652c8b150236268208aceb30f663b6c9358114861b248c18644559cb21a8a191d71b0fd907de2368b12813b240c129974910ce52342e186cf0646027422a8ee7224a07da245c65d04a65d24433948d2a5611544f391250fd911be2f287f3196511b60b78c7b065630f2211d2cd0d2d102e4548bd887cb012421b85aa869f150c4bc4349870e106c3c796a901310c6e2268f4e858b2ab461b42578dc63b8caec4087810e4b820f5c52f0b25076e3d78a171bca20a410e965283a72bb45c3416fabe24e8c12a825705ae42241a9834f06da074c35286570f4608bc10681db07fe192418d83e506920b144508edb02de069c205821d01d258fc23681eb0afa540429e91f3109214dc49841eb825a083421181eb1fde2f7c39a44238832375c7f98f9f1ebe1c74310842d1e05102e0e9831b27460954af8834f0cae076c324834905ae4224450816f0f460f943258353045e0834352825729360db4100840b03d6411c211848b288e1cca211c12d142e3d7a205cdc920621c7429f959b06f23fbc2119037073213dc20b937309ce2f7c5174349921e0dfa0f5c315069207aa1f2d08920421844a8143498522111c91d87212e2507ae14883151ba61c7429f959b1f3606641a387cb0f9a07ac222903d084613da0f5c29105ae19ec0f585f920ee2beca68431ba746076c325885f03a507ae148867d0cf61c842fc903d15f6180c80c41dba746095c16b81d316aa2bec1a9822f041a195caf8834f29360c5418d86c50d96191c0ed871d061e2244acd84bd0a5e52a40f5853b025a03a41008a171eb23d7c7ad923b101a1f7218dc1d30cae19340e9868727460954af8834f12f508be1a98b6f03a60d4ca6f94272be214fc11780c308de105a117c1d3284e57c429f835329be0b5c844834f045e034c4328416845f1724205816c83a70c6c9ba81d3043a0c6c1a9820d01d208bc6ea9276845f074c1a9820d01d20c6c93b81d301d208749d1825705ae05c457d825521120d4caf8834f0d8638546f18909061e0a341a487c523c2532c116822f194e37fa1a4c21d069e385436286c72be20c541b6834911a6566a0e9c17106a6526c0e986db16da0a1e1068dd50403229c5b541d386361c741a781712746095c16b8afb07ca190444886f90d9a57c4860831b04aa42241a9949b0cb218fc321865b1212074c1008547050e597c2cd41d3841a2db448486550a8e15e406b81d306fe325c79f85cd0cf2229c5b04655841a2db40ba813b003602a42e688a720923d7432a87ae8b9b08345328b6716162c8c35d8b42840308345b685cd0b261ccc330907d208a5b2c10096150c06209a320d3a304ae0b5c0b88afb2be20d3c37f830f2b364e8c16b831b26be190438e43e5869e0b5c6748a9282e34e8c16b908906a657c41a787f502e21c5c98c89090d2e03e4757837e82e30d4c0b8831b26a2083493b80e882e305c42e786fd05ae0d4caf8834f12120f9488086d687cb526c1a987f507ca2dbc9d08831041a1b7446fc12d0dba285c6c04831ac8e20c21f2c34f2be20d4c48481710b9e1bf49d1825705ae4224a4d81750276440400d802d0dae0f9450b8d948feb1bf49d1825505ae42241a995f1069e190c3fa890908a2035a453c83116ca591c5c347f5a7465824321817106360d4c06180bf27461924af8834f0e3a1b1cacd87f52d7e3da42cc47f58db6083436e80bf02761fd46eb8dd31b9236043908de48feb1b6c36e95010a7a3c9cab0453dac2a3cba0b8d6090b9e1bf49d182d706a657c41a7949b0d6e05c429e84110c9254dc2a293a90dae08341728a17025a3604ab09615106114f63fa86c706360d4ca4d871d24ee196429e47f5abe205bc37e82d70b9e0c6c9d1825521120d3c2a386d70e2e4c6475788a706fd0c6e18d871906a6237c0f5949b0a7b083417287f486371c641a988df063657c429f81710a7a1c6c1a782d70b924ea49b1885313ce5974a0a4679948e19e44d748df86a64e8c12a8bb9069e57c41a9890902ea1c6416b90892202006c0168f632746095c57d907506fe44bc46f89aa92132cb4ab8483196ce2d945e047f5abf24ffa340c6db0fe90b762e495670db60ac4129934903ce33cc5ac82dd2c1a4d94ae591011ec5015633385c904a620c434081e300a9224616b8e871ed50ab631a82ac905b094c96c47618412081c018468599a2488a08cc6cb0da6) (ReplayFast.packedGroup 6 0x4eeba88c7c80d3417c021905910964e1c2428f850ed65cfc8308fd51f46130474a88da80bb106424c804307f612bc7499059007601a41f7905b00ba1f5c3ac8c7d24463c1c0718271209901a682c83fb1d2601a47fa40f194422934512406981c200ec02183ef2446416c3a8874300b9010e0348ff500863a4c0788b0d20be05747b281030342026c0d1846105f204ec046817386c205ca09dc349209a01a47fa80431d2603c458681a10346118404d82f911ea412c13f85b320c2167c82f815d1eca5cfc25e813b1e0e036c02f8fd527160d9c82e84e71c890be60348ff5034616cc83084670b3e0d2482680431d2603c4586905f02ba3d94b9f84bd0206068409d8f0701b6017c82b9235290e50e414182f8869301a47fa80431d2603c458681a10136068c233846111f201c40348ff50b6641842cf80431d2603c4586905f02ba3d94b9f84bd0206068409d8f0701b6017c82b9235290e50e414482f988d6200c27b8fd506ce41720d1c0691fea010c74980f1161a05a60d0809b03ad03c609d8f0700863a4c06d805f010601a47fa809b0b76075c93f81890346068483090571f460fbc1fa906320b62d4c82c84c7070a0f448e887e323a61d641488283051231c4832904d12b61abc078413d8d624132021c3fb00d23fd409e85b320c2417c1fb905907e2418c82d88db0fb61d0c8c392651eca010c80b413d80d23fd409e91871ec905460968129021212ca09ed05f00d23fd40a891331f4504ee0348ff501364684749813b03ae16ec82f8b0d02ba0d347b2413ba3423a4c02f96bd20b201a47fa8189033e06940d181a11faa418482b8fa3010a053c7b282710ece413420c842701c60a0c82e8387087e1da43c741338a4e04b205fc21d20c502f6a048a54816712842c34069813601a474980b31f46053491c8f64816701a474980b31eca056c1fd905e816701a4749809b105501a60af905f07de01bc0d9815f20be04f483081591eca20f408180e120b601a47ea812d093212bc067905900760e1409484e700a23c1c0be83490eca417420c879a80d301bc0d9815f20be04f45a9806920c206440ac8f65107a040c070805f013602340d390c1246a12f405e8f07010602cc0dd959b27be14bc825963905164a2483240bd811a04cc09d836108121d02059d0c1097a416c08180350166417477490591162106c99840b38106430425e81a70206017c04d8ee920b24b248e891d304fa3cca034c06f0366057c82f813d20c206440ac8f65107a040c070805f1bb61b5436786d308ee3c1c041803505f20b5c16c90571dd2416405e905b16a601a4059930b1fa902ce01a9061032203840be834901664172034c0d104fa01a48e984bd23a24b22059c16120ae00d4830805f016602fc825828902d102fe04182590c92096c832809705221d1a05ec1031bb613740a590c1018a3f540be834920ba0e4c83b89d90c32405c32480bd209502ce05f8fd520ae00d4041906100be0d2496480b320b911de03781b302b211dc7b2434d80a232fa0b4c319010a15a418c808502d20d343c6896088ef014465f883c8167474479691d320960a44059426583060992239c7e71fa911ae82f815d1eca0b5c981438f9bb61c72132c2651ec907ee0be852f02763f5209ecff50b363a4a05fcee920b102ce32490648137036407680f31e0e3a4c01a81fb24461d443ae874f23d203cc74980ed1e0e00d407b8ff501f2413406c8ddb017e02cc0c8818f0316063483090571faa3e8c9858e890216221418a904b013641749d6841b202e0e3c82c40bf8eaa1e5c3a8875d0e9e1e1c0fd80f31d2603dc7fa80ed1e0e03e482680d9018202fc7b2818326ba4c840e28955202e096c1b7904b27a207bc82b831522a64a147ea40bf827a02fa132c17d1faa0414a7141b5aa6e3f5209ec7570f7206d483280f301ee3fd40768f0701f2413423989390c92412c675836d124902fe3a8875d01e63a4c0768f0701f2413482e80bf20b60fa449c905908364c54a3894cd04b6097c2ec90171896412a05fc13d20be1d3c3ec81b520ca03cc749805f01da3c1c04180f71fea03e482680bf087a22c49368b8b097a12fc2fc905720c24adc39584772e4504f60da906501ee3fd40768f0701f2413418082651eca0fbc09e42658ea21d741329320860306440c7818d20c2415c7d184d9216d04f682d87550f2e1d3c3bd81fb036a41940798e9300be03dc7fa80ed1e0e03e482680d9017e0c0421e8b5320ba11ac25e84d91f46064c09e8fd501f654da235c5af216e0d1482b8fd506de4bca180c74f0fb21d4c0418b8b16fe415c8258301097a42dc830896d00d63e8a180c8b10c9241720fdc0f31d26017c0768f07006a020c07b8ff501f2413405f80bb1bb6057c41e815920be3d940358103097a137426c905b16a641840c8846b0e9e1d4c3ec8b8b16fe4b241e89057209641641c1830103f60164018446b81b2331c03c41b581e63a4c0768f07006a03dc7fa80d9036a417c271906108d6488c2cdc83d02b213643488f6488d7166c82d844509c6418407c904d050a03cc749805f01da3c1c04180f71fea03643a7846b1032062c7ea459b836a0fbc82f44e389c6416407c904d01e63a4c02f80ed1e0e03dc7fa8447032247ec3a9931b20c506d607c904d050a03cc749805f01da3c1c01a808301ee))) (q (q (ReplayFast.packedGroup 6 0x4cc95385a10ee641843ec8595228a12f482d8445259105ce0218299054a413402e9056827b00b47b280e10eea41642cb852f0fcd04ce0c5802d1eca03fc7d181331d2603845c987750f1641640b3813b8a5e165a099c02d1f463d9407f804307ee416495387730ef651e4098c3f120b501760729256809f11242cf8091013601747fa85bb033e3b6c13e804f033a066c82b8fa3021605ca027d05f01061124048802d013604c406d80df1d26413400688f911d2419482b87210ae641641c6859708424df41e7804e826312fc221806523a658e48e8852f11b6165c82c405d8106110c032802d1eca010c04d819101ba060c8d381c704fa1e54799877f034e3e8c263970e808300b47b2803d0106110c032859f008603fc0cb81810082417c2dd8ff501ba273496091a70f26096c13e91ab02ce4a14297831504861e6c599904a808300b47b280ff0886010c25f88070a5e165c82c88db2d1a4a9a016c04120b604c482c802d07e23a4c01d8366805b1d443a1804120b604c482c8133005a026c1f8846708e23a4c3a090630e2a00ec783805d07060e4c1ee905d083631641d4405d8082416c8318081026600b438a846707e201747d18103026241646ed813b0daa1b3c36989d9202e25ac2f982e50bba2d9a09dc04120b6026c01684670e823c1c83180810eaa1e5c225805d1f4604cc2cf804302763fd44e68fd5261604f427492f50dfa401209ec05d1f4600b408181a729de026c099804120b6418c04085bd0277112c0d0973f24d616cc2dc8e5509da0d5c183405d82624164099905f005a167c021809b027604147ea805d1d2600ec1b3874f0eaa1dec3cb8ea720c2119c2d987411fea2734783413b82763f5409e81b51d26012c09441b59fea04c482c813320be00b42cf804302121d543cb89cd25023c1a09ec02d027a16cc830413d82763f54099905f005a167c021809b09823a9c3c2913f0ffe1d542898499027a010c63e96931e0d04ee098813302761dac9c3812c827704ec830813320be1304020905b02624164016859f00863fd41f88e9302121d543e98513093204b209dc131026600b4984938f0259042601d8834808304c4099905f005a167c02180410932155c259810902763e8c26192870ff61f643bd896d1162064c83081b520b904ee01680410aae04c409984b30212146c24c9059070a417c021973f1fea1e8417c40418082119c01640418266417c09890590086026c3a08f070082417420d82651f46077c74988ab18fa04ec3a784bd097e1f3cb9f906108063fd40d781fa84cb010482e809b0e823c1c099905f0086130c09d813c8083026c3a08f07079604cc82f802d0b3e010c0208fa3098611845a985b31fea0994b158fd484cb39944e640418266417c0989059005a010c0ef8e9318fa1d3c3ec88db20c216cc0d788851fea099402044618266417c0989059005a167c02184c325921f7c89f87d30326145c7ea82e5020a4f0a19fc1a920ad04c6099905f00860fa482d96bd1e0e04c482e83f71d260cfc09d413182660fdc74996bd1e0e0fa482d805920be010c63e874f0eaa1dec3cb87d308c212640988103020a3e8c7ea84c303251186099905f005a167c02192870a263e8c25e84bf02065cfc83095371faa27347fa4133826600b222ec3f71d2510c68258955209910261fb905880833f5427d8041005a167c02183b7115631f420c905d0eaa11243cb89cd1fea16ccb9f86ff20364e2c27b84ee876f31f406d92ea86932b7c583433f897a0d22030c44d0076416c04080610086026c070818d27064884806874f160a1e1c40c90b704fa415c06b833f03564f047ea43679d26010c03d8c7d06cd0e6eb5e8f0686cf3c1c49c91d512d500b6016812c869312fc26190610d223e8a138c7d3043a145209ed2391d2503360668a3f14810336312895080bb026c91c402d819a00b482e834904e24e1c02e813c869341641c38499008612f4a9384351e0e010420d83a70fa21f5c3ec8759116231f482d83f11d2504f682f813d2252010c04d90631722223c64a847901e211342259061097e416a138c0cd005a12a4256851d0a5209c45c89063111e32545b64271827a09c460f402d80ba026c6ed844908f200b482f84ad270904f602185932dce4182016c05d0136112423c80cd093213ec9c3841709ee00b41c1839b20b604f425e84c3097e3e8c17ccec120c104f682d84fb08920244021906307fa23cc0e791871fea1e8483088d705f1033602e8043013612bc25583e920be416c1fb83bd075e418c0668597089211e438a813d039e03441a49061019e3b6c0d38ff5223628721a4c1891d26417c021834f1faa06940d7858b1fea3e8c0708101143e2894319860e839f1a94040905b0136035c2ce827d20ca2c142229756827b020404d84bd098612fc7d19061035e5c8c2ce81ce819b418c1fb8e9300ba026c1f4905b095e417c25884ab093241740669061089a11e4447813d097a164c138c54d2e4504f60218ddb11621f8c3ac8ccd027903361c48043097e1e8409d8ff50ece3c1a034c49d0a29017602e806920b609c422580cd0ab6026c42586d1090a0f9c831861b010224bc944948680d3017482f8499008601a47fa83b720b2212c9c38385090a1e84830845d0b2a06c417cc1af060901a602e806904e310c497d41a38986) (ReplayFast.packedGroup 6 0x3a4c831801301a209f403a90652aae2c144b78445115e4034055806880eb02442ce40699d26010c8e887e323a61d64071807b209a09b44ad4013802a11241f7905b00824164048802d1eca010c04d83d5121e49ac8308b531faa3e8c26380ff00ea535a004c01507f60024049804120b200540218e9301b601a426b906102e644fc00940699d2612f40209059002a00b47b2804320b61a143a787d90ef64b2405a8b532e1e15f2004c02d002a01047b280091faa06041fd8e9320b201140488043076e20fc20c825b032d00260209059002a00b47b2804300d23e8c07e800920c2021482d8b5300ed02161f7801480ef535c26380758f0a1f8c9644069821654d2020c3f5002b005478380410092026c21380a2808301dc83080151e0e417c1ff8e930082038c826842700ea09b482d84bf005a3d9402196bd05ca416424f806911b501de03b80151e0e020e217842d071d01de00a8f070136029c0168f6501064164022845300ee3f5407f8085002a3c1c021809b04b6029400f804900a6105c74990170a5e017c3f38ff507aa09f4127904b03ca09243d587530e7e488c1c2807520b5029600a8f070136028a041c0151e0e026c6ed80a508524e0203bc0151e0e376c21380770a7e4e04a894077802a18047834015a0be00b47b28043007a00547fa80dd030602fc830844900ee3f542a1859720b2127c4428fa301fa04943af859f0832540c1a286f71cdd01de00a8ff5017e41840168f650306417c09981af00ee1ddc09e40778f2a03d200ad05f012200b47b28043002a3a4c06d8c7d00ee3f540c0877502ce04ec82c4077802a3a4c021905f0106416c63e87550fa61d443a1874f0fb20ffc03b9061005a3d942a185971f0a416425e849f070a4b24a8a851507561114312825681070ffc00a807720c2069404d83d508a63a4c048802d0726020c7ea8543220205d40bb801b0222095472d811481070e4c0168f650302067a00ac3f120b6417c0168f6500860fdc82c9063093e00547d1808320c212fc46d82710fbd020e2d99132802b416c1c2802d1eca127c032803d0106010c04d80fd0986048c83081a502ca4b24a8a80b5160a5c3c00a80170efa1e1482587430ffe07941d591ef0a2905963ed9197030e4a9a091c8ef2282236a05fc3ff00ee00b47b2905f008603740c881830b42071c1fb879520b2474446d813080ef3a4c06d804080eb417c0168f65084e13dc9be83e907e241648318b911d26127c071904d04da405c4ad85dd16910106020905c809f00b47b281a1034e11cc7fa40418abe417c0168f651d2600dc021809b08920104027847924461d3c3aa87d90ef61f943e988ef1f4601d41f4905b16a6418c25f81cf07ae06240d68b0500ee415c324828880eb112404d847920be00b47b2804320b24d6c24f88db20b613dc9be80751fea16845074075a0c61a940488043013649ac13e868920ca111c33d85f920ee12f44a18514809f376c2124041805a3d9474980370086010420c84271e0e061c1db40418b3e417c0168f651d2600dc021804100ea1d3c3aa877b100a1f4c4778fa3009e416424f80bf0a31013e2cf905f1d26165c297855f012200b47b280370086026c83183e920b62d4c25f8bc50ade41940ce928920ad01067498123127225ac1f4826d20b63c1c02780411fa9048e2cf905f005a3d9401b804320b212ec24f92230eaa1f4c28c847120c62e4407dc63515f9004622e8081005a3d9401e80430136036c1db8c7d107e10643a787510eaa096c3ec8787232e1e5c0da904d00223f54a67849903e63af407d844f001a1abc16693ef03120db40e881c51fe903ee2f6802d1eca03fc04d83cf27a60a4c18a864d1e6606240b24011a09a096c040802d1eca010c07d812320ca0f3c1f4905b274a0e0c00887f91c9507261f4905a8247010c04d844f0d5e0a6416693ef1db60db42cf81c91fe903ee826825b00b600b47b280432a1207bc2f685eb024600b47b280fb01fa24b47d1864d034e00320dac25b00b6097c90b904a833f02440168f65007a010c63e83b7083213dc1a7852f02ce3f520b9c02d1eca010c25e84dd2a623e8a0b3c02d1eca060407f874f0ea21e1c3ae817302cd065e0168f651faa060474980db006e017c07f80850086026c82c877520be11241f785bb08f2416c1c2883f18fa418c3a787510fb21e1c39b875d274a07840b9906502ca191418a824511e609648254173805a3d940c0809b032e0654830905708a6244c4748430827304e41fd8e92827304e482d802d1eca010c04d80e1033e1d3c3aa87d90f2e05cc0c18f070c02544c2a1906112da3e8c0d3930b1e66094cb1841738892010c04d83f520b206d423c906312de4194357830102e64134799805d067d06d6021859f0b5e071c0c89060833f03840168f65006e064e0219222827300b47b2804307f63a4c01b80e10272416c1fd8e9301c200b47b280371faa062c0bd84fb07fe010c0e383f524461f9c82c874f0ea64d843ec877b01ea064c9648fa3035e2d4a09ec02d1eca05ec07f804320be04f495384091d2503d604d8f33089200b47b2878b250a03d482688f9052e20da07ac02d1eca03fc0c5878b02ce14bc04d8f3302e6419402180e5038e067c82f80f507de416a07ac18b010a019422280f4833f167c2cb9059005a3d9407f84490086)) (q (ReplayFast.packedGroup 6 0x2452008d51f27ea031c0f693fd27ee1c342f4860900a6015c1048c6b0082011410e81f70c5600446208a4b1796012608f80011eda097c7b840459ef650cc4dc4041ade61aca016d51f009a3b44020802d009a3c4c1fb94a48087163c94c4041972200b4026912d01763c4c060860b0b620ee41d889170bda07c40f78b3f0db6359c316402d809a1b6c5c883ed07f20096012802b19350046677862b169d003e0608299183500260078049005a3d940088e93006e00243a88366801300b47b2804120be127c02180111d26002482e8387006e418c3cf901701361d0c1d38419083657b4783404187de003a008c3f1001f003c7fa80450b7600446ed8041001e3fd402285b3013600440d081d5288600b42dd87150b723d94acf936728721bfc4388de5142e0cf41ab8465107218743d74045801e3fd40b4801080832c6c016950f20be003c7fa81a100123d94021809b03aa4304af8916d1faa15d450b8987141a058c4f24011a0b6003c7fa809b1f46004426384c320c249fc82f40118022002482e905b1162002482e8389087a391c3ed4011805a3d947d180fd0012417482d843d001e3fd4021809b0832004482c841b1e0e4c34749807720c2069422685b308f2010425e888f2e45010602292c90fbe1f8c89f87591dd65c3a008cfa320b65af4783845d0012417402183f50346417a007c0110322002482e802d1eca010c0079059008a010402783fb07de3a4c82d80e124461d4c4c9404fa0be002482e8089001e4164008843f032201040348e93005a3d9424f838700860fc43d0905a8083004403a80411d260fc41fd905b097e417a020c0ad04fa00b47b2800f20b20114004905d002210fc021804124461d3c041905b201a25b47d1805d009e418c8268081001a2c12041c02d1eca026c1f7844b20be418c47780811f46035c027c00920ba069c49a804e80eb02b403a8e93005a3d940079059008a002482e8011087e010c911874f0eaa1f643e992c920b60fbc82f85a1276901d6004905d001e41641c38011005a3d9402183f107f6416c3e1905e80bb026c141827f050a415c8259065011e4a22020d13f0eaa02b40168f65001e41640228192801f010402e8fd5011a01d40d3845d00124174008843f032200b47b280430136017c01b80e124461d3c3aa87d90f9e003c3cb827d038e035c225905b071222c42b0840680eb00440168f6500863e8c1fb8e93006e0384911874f12da072202ec011001241740168f650a621f9c22e4041805a3d940c1839a8023002482e8011087a416c020804987d24162020d0610082002482e80110882419482f802d1eca01247498037106a1d443a1874f23d2026c24f8387074e106420d84011e0e1f9c0458fd50356005c006904b209a4e9caf690168093002482e8011087a04c2008c07520ca004482b818f0082417c830800920ba02240168f6501360124749803701c220d404287510eaa0a0c144875d0f2e413400b805d03563c1c7ea826902f61dd492c9058809301d4832801120ae010482f9061001241740168f6501360124041808705060a248268017079a06ac80b8fd501fe05ec1fb906320b217741c387e907561f5c3bc4049a0c2116c020905f005a3d940218ddb01ba0394783904d00921abc21b906323aa0fdc1f290170bee41649f785dd0446127c508408780ea41940089057031e010482f800920ba02240168f650136474c90a88190faa1d743c8805d1e0e0124051841907e20fdc82d871120b101760c7802d1eca010c0c1932100ba071412d904d06da01ca042c05f010901d600890570522063c020905f00124174044802d1eca01d4749805f006e0384042d18f106901d6204801120ae0a440c7804120be002482e808900d23a4c03a808380ca04c203ac00920ba0224020905f0022415c0c7829100d23a4c03a80dd01ca3c1c826906301061f443ec896f0261020e004905d070e00b47b2849f008a0eac1d385dd083209b480b407580124174044818f052201a47498387005a3d9424f804523a61f541d3841908364c34783406980be03848c781088023010482f9061001241740168f65013606c422688f52096004482c8045093e0e1c0348e9300be0384084874f0ea21d4c3e78743074e106c783808b11724194043953b031606342978fd51f460d840bc4069805a3d94020905f0022416424f906100124174021809b00d2419407388b91e0e023420d875f01fe3f52034c02d1eca004482c804520c206c404d844d11ea412c0d9800920ba0a2c03488b5011a022c7ea84db1e0e218c20d879880d34134825828b20b2418c353813112de17ec7e3401188ba03840168f65006e41840d8809b089a23d4020905f106a1d443ae96bd1e0e060c04b8cdb0022418a020c04120c1018642a8b8b0f6101061f7905b001241740168f6507ea010425e84d9116201a47d14041801241741f7905b087a0194044802d1eca010c04d9059089a0fec749906301c240349108081160a1d3c180881904fa035c0d581af1faa3e8c0bd8060802b1f3c20240139f96164a004c01507de004c78380091fea00b47b28183008241640228015008604e420c83fb076e3a4a009c083002501a68a0973c802700247fa801507de04e2004c02d1eca010482c8045002a010c04d80091e0e112421385bb07de11e482d83fb00ca) (q (ReplayFast.packedGroup 6 0x3c4423881d01fa0cac44b953313da0cc40b789fa826704e429480fd0106147427d951f01e2211c4268749027618bc099413baa3e225a099c32b103a54cc19b813313d904e629480830a3a13ec0fe951f027203c638594c701e104e60fe951f112e07f407e8203067618bc07e8337109a1d240b78331027104ce09989c0827326dc099d4f902630a9c35641258106049427d8a492b42211c40e813114861704b5080fc826313ec0928083149256843148889136203f43328a092a3a0ce44e4408389f604c437281330e0a21343a485cf024a03f40418337138e0cac4f893490cd61aa2041c86f2c12020a099c6350c5e18dc4d44131824a147451380fd066e58244dd837513c1049627d81330e3e04c4293851d024a280420696e72c59049627d86e102661c1442291050e3e04c4352968902721c7c2068a050b9e1c7c09286fd13e61adc19482d713c504e627d86e102661c144229105220e19acb4485650e3e149c28e8593004228b42e784fb0dba1bf430c86fd21a2185c17483cb0dae11ec26441338e3e04c4370851d09f618a43178637140628f432d840d0b9e28ac3848b830906287a098c6e10a4e147427d8637026218bc3db8a1e82631b84382962d108e2134427855f2dce15943f58749102e307c440887d0d5a16a41ff8371083e0614658412582de149c1b68131024a27ba098c16f2a81049627d85270a3a0ad410e870b109e205c42387eb0b46157cb738c1f07fe107c092888913e20cbc4e44125843a1c2c42788170b52168c2b2887d030a2722091c3f51721045637695fa822307f417240ff841a0b9207ec7351dba28541a989ca81eb0ef42ab88ad0a4e015c0a840e7804e006448d40c1abae510c5f240bf817e10fc22390e4817f438c22090ec815b265419c89dc81575c5c2f840a7ac2a2da45e181ff187102961008dc6809f2664027409b87c61bec27c94eb1a1a1b44247408da862505a043cd1f011a30940438c0b152a029462186e10135029657c816f1739026eaba89da811b2414046809b2a3e347c26780a38b92079c103820905be1054018409b8aaa4914046c08d1832021c60584ff298e211c3f789db285e2a52046cc35013630ecaec8c35011a30bc56880871816026c61d85c1108e20742a0846717f5026e568808d185e021c60583e30a42276c286870b108e1fbc7c580a2811b0234ab58c35010e302cb6785df17f630ecaec884f102e211c40087ef0a12026c62185890147276c1f98ea08137021c60585090b3e29a447f408daad6021c6058509186a08742ef870b17f6213c40b80871816142432d96090b9e310c0448a691849022623f8b82810f021c17281fd011230d48f7956b187605c468f4089899e02240468c248113133c590808905a630ec73f884f102e211c4008a95185e05fc2e4808705ca31ac051809b1885028e044821d152a30bc2b1835c81373304328408d8cce52a2044c08d0d6a0224459808d09f6155c25a40898112316c35a808c811330ec0468c35289a0e7c044408d9d6a30d40468c2501362fc40518c4319722bd2051c21d011a309424380a30b7e170461d86fd0d6e0b5cb6e40a39a8e579204dc16f1a3d02362ab86dd0136310c0518c3522d60294595808c814b0874423881d05ae227c1108c188147155c36e9229099d026eab580870aae1b7404d93511869026e17281fd043a1c2c423881d2c124e6c61d408da7022e12044c51b0d69021e2ad86dd2256133a042c0512b7d020e1b289e080f74cec8d188f880ef009c04780190122084c32e865280eb54fc162405d80ba3134644405dad4e2e941a98c5c808b011402e820d062640d202ecb9d125201741578b0080bb011416483132141013e4df89d703fe26a2024c55905c901165478b9e808331fc585403395ee2bba016c57b048e0a9439840118a5a0bcc7194001802216c4a8f802d0e1a1b6c20780092aca0174022821d167a07dc2ff804f00922c8c0208f0b1c823c549278075235a00c43a7803300ae01ec6358001023e2d3a024c0450022002438685b1043a07dc2ff9565005a547c36d823700910106008951f2aca00b42d88045043a1c3400481f70bfe1b6c020804980923ac2020c0450022002438685b1043a07dc2ff951f2aca1b6c02090870093012403ac6ff03e233dc89d404580ba0044004802d1d7201140278f190082422a02ec02d0022547cab2840f0dfe1b6c0298f1316764624105892322760c2cb7884e524b20ff2027c0110b62547cab281ef009101160228149002200b449c9565081e013c3f09235052e3362027c045002200b449c9565009e00740178d1d061a597414b80f925e1013e00885b12aca01262fa8b90808b0044004802d1d7208cc49c85b12a3e559420786ff0e1a220c185830516761f8416c82a904160b2438d805706b622ec0ed8f7a80834a846384011805a12f400885f907c62dcc020808d011e022c04880811e323ae484590c921863f8406d926d087a1f7c8e8913f28c23ed417e90bb032a3cb2020c6db0022171ca8f81ed2dda245c5c84011aa3e07b438693f727fa4fd4063801100820bec0a3868100a6015c1048c6b008a08745918b0b169e01244d74041aa3e4fd406381ed0bea462c9fb86db16a24dc42f782d70cce0dec48a4011aa3e4fd406381ed0bea4ff48c593f7002217bc333837b2c62) (ReplayFast.packedGroup 6 0x3e8210dc25b07de3cdca558eef04363ec412f82238c923eb210dc25b01e1078e93993c2838b0874056418382b205ec10d418182b206ca0b8c25f04ba3bbc0ad8f9882d705ac3248faa82d7096c12f825d1dda3e5c0adc0530151046e1ca8d6f20ed00f60ac803c81f735dc297808305de3bd478d831902d5024e0498eff04be42349c3931b0e9e1e1c07d8e9902064f0a07dc52f1bda519c0418fda8133024c77f825f006a106421081e3211a4c6c3a8875d0132566c9748fdb03023a62066d0e1214a0334790825f0c924242066c25b0152014c324903b04ba4242059c443088e02cc85983ef215502ce221844708765c7c8d180b3046e0aac83d83ef20e502ce87b83ef21dd020e86082eb26bd00f60c88183227200f4199921080970334059894302e2188c0fb4009964e0e0415f912d009609cc0e2949b04960fec041800902b64e8408d811f01f6088c074803282b740040ad90cc81f703ec35040099ef63d2c7ab8f79046239c46a180088107526c12580fd015a03a4233808304f23dec7bc8635016509e64148acd0c6a080c81a41c5a93606cc125827907020afc931827309a644b402593a107f60a2408d827d04460712144cf571eee177410e8b6684fb03a45324279836640041c082bf225a012c7bd815b07f64332139c2bf24c6134ca3e40e781ce01fa136ce9f1d7e180c7654269889a3a720a2c5c911e6336473a93790db64e04a8f8657015609a423a827306b205149a5816d29b229c4890854f04d909a669b88dd242d07ee31395da8107020c111417997fa2a5c04a8b86824f05e4093826882f30cc4134402582f200940fd42718406298a136c4710b9218dc430855c80cf094c0e3806684d309a40b788ea84d3228c19c88f08153109c05442658362243212cd40b018d09469a290fd02c20ffc38141f183e2096c123c16f101107c612d95ee837f143c07e4127866a2252063c08f0122031c064812683772b1464281bf197905fe90c827a817b00bc32e85d704a205ca042c4b9042101de38d82111915015e02b808505b604a403b4057a596021416b80570a3e45b45f24057810a0b5c03b8057017901de04282d700ee12141e18a7d00b60b94378882e82e7193c73c8652817b0b944174077810a0b6416d865d00ee322c05e803080ef021416c86d30dba01dc50380bd875e29f203bd56500ed021604294470b92175c28e936d2af2021428e936d090a197437f86dd191605fc1df861e810b197436e8e7b017a0212082c13b01fa2d340dd8a84817b1bfca238173020a0d642e480bc820b05cc37f94470bae1724459865d020a052405ec65d090a1b7405e8c8b0c3e0efc025824712c60f7c1fe41058dfe04120b9d4470b92175c459865d0dfe051c0f88085020a1bfc1ad8172810b511c2ea86ff010a2f92082c30f266a16b2042c65d090a1b74844936504a6041404289d904f1091e32e942309ce2764266812882ff0fd437f814702fd07c60a386ff1d0205fe1f4895e82eb33845ed8246818b1b6c1da85eb1da902ee2e596d8800300041ad80ba8003000405dc17511c61444476833103e100060ba80c9018e031405d952500021154a0580c3a826547a000c6db0b62030c00082e902fd05d60ba8b9084af0b9c592811f113909561e083b112461b6c1f185c7030e123a0bacef72a3e0f041d889230dfe1b6c2f685eb078a1b5c0f6800106260d6c0ba40c38dfe1b6c1f181690b62171cace9681004a0ec41e08187000244f448b82e905da0bc405d80c526be13c423c918323d5010e06186f71dce010c34e8590849f48341c042499b121c720f0c4bd15b215940f042479cd6057c7c8424584060e8c17387bd0f7e207c2374243866e2702116c32b18d1088622788508427392c94d41ffa3424a7c13d41fb868613c20f9c3ad073907c6288891083cb1be4b2683652ab2575c0d58e570e5d07862b08ae283bf16dcada40cd819a291451e862f03ed076e0ed897f136e06fc4de41db9a2e2e6453640678b92019c59f89e70645030e06180c90d36010a0eac5ef0db65bb437f83c500621b541c541d18dde4a2c69b8b5507de51d20e7c21d0e0d072615786ac838f2be416e40138822004c9a741c588da047408f8a52836b13f49e741b381fa0cac4ce833102de267a02ad56500a9068e0a784c4804b006c012419f95ca52e20cbc3bd078d064ea05845e831b18bc354418b910e2b52003c0ed000d061e2e98f66830b021c620417f8dea13420bac6d5120d05ce28d845682e32f346a241698b0659ea051c2d701461e020b3c0391de208b204ec09d091504ee09d816593aa2faa0a8c361115104f61d8943c827705bc55240558146015206ac0d5059e03e4ac588f92c6104e608f8e8c805b23dc1b486f9005a226a099c5f1008904966098a8481e31abc14c8bb88107020c29480ac810704940b7808301e22bfa092c0f1010627ba078c21d0a3a03c4092898881e304cc07888970cbe008407e83392952262a099c1330272286c1128be4827311a4099865709f61c2c422910505ca07f44f082d710661b844818253067a1c9488b413381e213ec0b787a3026626d43b68fb713d20cbc4c5413393e20cbc4cb4125867203f2041c08301e3149c07e832b13d605bcb0f40838a3a14a427d8083024a04e409980f10cb2172413980fd14ea08bc1898aa681e3))))) (q (q (q (ReplayFast.packedGroup 6 0x33e631850d1139033636e913b2d5e456425b4061824e0182034c12700d102fe093876e8177049c5e440b7824e242a05ac12727c502ce093873a815f049c3b840a9824e4852050c1271031027609391d28127049c8c8408b88b61cac0f4406d97221bf4387806d0782061ca8f820b0762022c04083c112461bf436d85c700da061c10e951f1a0a09549d485ed1672043c0838093077a02b429681df292501b637e951f1a0a0ec404580810782248c9d4821d0b8e1b6c1f587130126245c3b0813f00da1a0c196816f059224e4584408b813a022ca8f409d8b8e19644524093821e041c17f80ac8117171cb22860b1d72061cace86db0dfa1964ab28b9108a202ac09e82a91e62245c306810f0226041c20b81731f6a3f847bd8b6f04d6053c12d8b5b1e31020e0568c9303722b82039c2290d1d01be1d18203048a1af435f85e52b521742021c04300de020c3d18072810701cc0458c2512b20cdc0418bb4811730941958c6c80e701ccadc95b680e7089464c8c2480df010c039808b2b0a01ba045c09300de022c19c8aa28133047c27a40938d4a0d54b32808281170cac037408386aa0dd404e407b8b922e445d6946880e7010c039833700dd01ce0218073172e01ba039c04300de05bc1958337171d01be03780732b122a32039cc2700e603f458c84670c6a04eca21855f11ca2a32039cc27163218d407e80730276143c385884d109e1d2440b86f9004501ce6138b1900e603f407481fd0c6a23ec9a68c110b0a141c611891901ea3082039c0fd1806309c58c850d184e18d4385884f102e21343a488fb0df25494011866b0276128c156898d16f901be037807329362fa2039c36d2c422be4ade406f866201bc295916d156d01be386949b0656079462440438c2a30a201ec03d04c2098c6f3403d9b86097c6e2402f85c63622014c25b0666010c03980f1087e110c12d855f007a00a41f78649005e37ac6fb807b04ba056c6e6402f8886157c21f803d00520fbc01782eb05e2192432282f501060bbc03796f12a6a0dfc04595530625022e2218b7b168215b459a408384b6006c086810f01521b5c03dcd731bd6097c6fb402f8c92427412d9087119609740ad9032805300a41f790be80530fbc85180290036043408782f51c42096c36b8647211e097c0508f1e80530fbc8518e2105de434c014802f00f6430417595351fc6400c17882f520da08cc946879d1efa423c9e1864720721b5c13191371e3e10d42a5407b87de428c71084d509be01ec847825f04ba3c7c81c808b00a629ba03dc3ef1c42191c0a481f8805f0fbc28e82ef21a6388486082eb2a6a3f8c80182f105ea41b4119928d0f3a3df484784a9233100a61f78e21005e00a400f807b11260bac17a861e80f70fbc03d84d509be020c847864707ea5b62041c01f1c42096c12f825d1e3e40e492c80bb254901ee00f90c12a6a3f8c80182f120da4a340978f7c807b10fc0378443019a01ec8638099215a10ec04180931e4a098c8208095201600f49748f8281330bc4761409583423aba049c63f053e191c04780ed13be49ac0d3900b1fce09ac820823924c20d347c1408384b64aec84a825f04ba3c94820805329ca196c540407b815e096c03d8e331bf608fc3248ded0f4e097c6e8815b1aed01ee3228649088610fc066843b0abe024c78b808300f60bc404a8233047e41e204ace5d216101ee03d809881071914324809101ee068404a86970b3a13dc1ca84790106200a04ccf111dfe3ff401e80988127096c003407b816a10ec2af8f1700f6024c20880951df202cc77a810b034e0bbc18140b39dfe498404cd2e91d31025604880f703420bac56b811a81273c347948eff04b613dc04180cf07d23c745c8931b03c61d3c74c878701f501ee05780b504be425c04c84f707d2024a039c043087e110c223825b0abe02fc039807b012a42cc0038f2b04be02cc84c90110c8606841c840b3888e433c059803d04c63e249749042816708cc178907a812b110c22383ef21562f5c21d8095088e0fbc22190c52012096c1789073046606cc0ac8f8129563c8c12f826321265c8481f40958b7603dc212847880f7111c22180430abe10fc05f8073066602bc05a843b04b60a9c07c816b218a43a404a8657016e02cc6ef900903023e04a5582f11e4641cc01a807b2546424a05bd0ef0d4a4314048837906e6228438e9009084a069c0b68fe507ea437401d80b703063e0205bd4ab095a078c791903f01d21d1204ac043088e110c0b590c521d2157c21f80bf00e60ccc05780b5016e10ec12d82c906f20dcc804842521ae4fbc1fa859f0a4214ac2da90ef1722430417586431fca0c9c8498319000e315479180950f12072a0b5c4470886010c2af843f017e01cc21d825b07de433c0b582c906f2109427b83b327dd05ae1f78447088601cc0b590f70d4a109482183e9000e0b9486f87451e5505ae1f780f9084a13dc29793850aa214fc7f6913125d240443f38f88817f43c41f780be80e738d41f78e288087110c22380431f760fbc7e24043887e157c0218fbd07de3b4a021c44304b6010c0b580f11f5d010e048843b04b6086c83b83ef00863ec40b88222808701cc35780f9008644920b8c25b02e1086e057825b0bf2184c10d803707de3f0c7d3823100f21d3c8d691b7044508c611b823f01e2) (ReplayFast.packedGroup 6 0x25e14880d3097a478c05784191022105c297858b0fba38da03bc13d00d2051415c825b1c160de46e083731c2a063c027940d0e321b1436186c90e2e258c21d80770016240c20993fd192e04fc6f18d791baa018c146803f01ba05dc0548db10eba05f404b41458db61b64143413d809e1b6c36c8b6d062d04c66ab81531b6d01a602780690db204c43498184826304f4000884d0e9204c209ec6db009e04be36c8b6c80d3013c36d86d916da04bc362810b009e1c5cb8d800b281a1b6c09e86491c724ff46f1828f0c06389c07c8f332c9e0fbc1f88933031238cc6b28dc100d219bc33a8d3e827f1b6c5d4413d8216013c36287172e362d74326412f8d8a042c02787172e3618940978b5d1c7104be31286e30d8a042c02787172e36002c25e82a7025e23f436e86d90c4a061419b8ba704ce04f46ea412f8e2e1b14335864d0c4a1b8c38c86db0dba04bc20c888d07460b8c70e8579071a2d2a097c12f108e0002097c6250e2e1b14371810b2e36002c153812f04ce375447e813d8db209c40c2412f903a1b14371810b0db204bc0c2833717422efc5da917b138504be08586db0cda029ca994123811e0244329404f8d8a221c027411b9e661932027c11b07f6048c08d804f0d861b2436c86c707e213bc22688b511425b8a093c2011b01048e08d87190db21b7438b812323ee09244618e0a82470b0c0a491a3009e3bca08dc11b058603e436287172e360b1a08dc6d90db60b0c10682bd0dba046c05682011aa6371c9f68db302b204b46c0411b85861b6c234898e809f0b0c08d93f7052a1b6c36e822b003a00ac09781231aa6355c02782f127da353c4708d5082470b0c093821d0245049e16186db0db208040568e3f1b8e36040ac814f06f20bc46cc4123852a1b6c7058dd505e24fb4464804e8237496ca7b40c7823a1412033c0c700cd037e06f82630565044e46280fc821f00c45f2410d806257ba085c031021657ba061c0c306623112085caf917c9041e2e0862710d903fe107821281f72ba42c64077acb61cc2018c001109a1d24a92866b0f4608740b786a91a3d009e76c80308033009c00c8077284609bca0740f591a209b2078c1e115b222fc56e40cf824621fa066d40b08d20512064c339155d03062e482df167501b667188ce804b1c7c012884d0e925942021d5f50d6500b60b78023008611a407f4023894e00b42e3951f00461bf403682d72752462483a84970db62dbc10a94c480db0cac4f28001108e1eec0fe87ef04ae227435f9629164900b610e86fd0cce067c2e3813d2a3e081c04d82d300460cac036959d0db61c04ab280a31ec62cec2499137134e22744f28b451192077c2964023894e567406088c1018200b437e8023010d030e76f8bce804704ec56f8001109e205c4268749043a008a060c659005a04ec56f951f0b8e1b6c37e8001108e1fbc10e80c10186021c0558b551a6e178c4b2888702da07bc17b860c8187213c40b968b17ee566420e402d805a01ceaf7822f101100b600088470fde00b43338073018221148828801018601cc6088c010002211c33387ef287a0e7c4e891fc8187030c4a38c02818715acb2a821f21f5030660e8d35181e566466440738aa256d2016c69f005a1b6c37e886f1a321a5436d9363192a0bdc5bb40018182073c3728001004a1b8c60b960900e503060128001039e1b9419b80c32c120cc419580c081870cdc0128001039e1b8c3728bb115f208b2060cb9515f2311a039cbe72cde0ca457c8bd2804b087438591f30002216410e91f300021c2c6818001043a47cc0e786e5183a0cdc79a8bb2800308740e786e323e6009402b8001269a1ce40128001165e4d3402b8485043a47cc7b481470dba297c4d24001804a015c10e91f300020324000802500ae087438591f30a1e07c44e3400180e6009402b80012596263a039c001004a015c03980438e020112012c21d0e16009453980430afe030204dc2092a3d010e10e91f3004a1c2c021850d1435010e10e91f3181e08748f98025191900be12a943c804b009410e870b0e02273c19c8856804b087438584fb039e1b8c36f91f30ae2026c50983e3005e00942e381692a3e0f0406181870bda0752012c21d23e6073c37185710e16284c168804307c6026c27d816f1d0a04b46f280cf02c608340538d81004a3cf2017c21d23e6073c37185710e16284c168804307c61b940b780cf1d0a058c27d812d1bca00bc0128f40813715c40e786e3043a1c2c8f98a1311b208748f981cf0dc615c43858a13043a1c2c27d809b08ce03a204dcfcf0d32173cb1183e3030e182c4a9889b00b616040a4809a80e711c410e870b039e1b8c06680f100e6169407a850f037e073c371821d0e161c041ec8057048503d6573813a80e701cc078c0cd039e1b8c372821d23e61e8c0b78d1111ba26ca066c0cd01e2073c97182250cae1b8c4638a570d1903c610e870b019a47cc68140cd819a01ce0788057043a1c2c27d81cf0dc647cc0398738819307c45dd4073890a222c1f187a900e6052466c80c910f61662078c21d0e1647cc51d40cd81e2033410e870b09f6073c37180f5066226b207ac68b2306512c1f1939309c20bf443540cd8002087438584fb039e1b7c06640f18002087438584fb039e1b7c07880cd890a015c06692cb05c903c610e89f50e15)) (q (ReplayFast.packedGroup 6 0x11c6e041239baa00246ff86db0dba1c5c13d8d7904c653345d78ba2816302c400586c30e6235946ea80091bfe048c110813d828637ba097c443016d048e0048d651bfe375470a8e371c72038c11c80390506067422380b681b708e453594cc8197002407180db1ad902c63628717024611342af800b001202c40198e1d1aca37fc6ea8e1501c608e4141812f01ee16cc23c841900f21d3c3a887530fb21f3c3ae8743299a35e44a58e2f070e0e9c06584fb07de389c4c98b8d24da100c0cc81950dd61fda065c7190e2e38cc24f80cb0af104be0048dff1aca002c6ea823901c6385405880330db61b646e0837f00f21d5c3dc87ad04b6011206fc0091bfe38541b782830d924cac3d680df1bde096c6bc829b223203b41348320808f057c07186db0db21b74141818f06de073455980df0b3e14240238b570376126c2ed8cec808f38346b887ad04b6544a019c0331ab6011c6a940b187d2002c0048d651bfe375470a8e2701c608e401c8075119a16cc4d18079083210cc3a88d790eba533203acd65007200246ff823905061c6436d86dd0e2e37040c78075087a38bc215838d084235e45a580b10af101d66b280091bfe038c05b400b80b6002a031c9771b55012e0048237046a3552005c00b00c61b6c36286c30096025c03a812f0c3a4cd4006412f81e2002a03ac00b0096025c1fe86db0d8a1b0c03a812f1a99025e36c86dd118501d600480751bea08fc09e80971b1904f636d86c50d8604be99a861d01e31b6c09740758db21b7410e80ad029e054c09680090db61b6436e8d8f1b0e35fc98d85bb0e9e14b43ec84bd2a2a17e45b6404b8096002c03186dd07de358470c8075025a364203ac0091bf600ec11f86db0db22db42fc80751b46025e0a781b280eb00246fd82f1012e3782025c00b00c61b6436e84fb07fa012c07888c31a99012e36d86dd155204fc0af815d02ae1c6436d86c30db21b743638d8d1af635fc01d82f105de360c10e804b05e6288c86085b30a9204f43988d930c46332a025c21d0db61b2436c86dd07c6012c03a8c8f03ee119c2fe8c571b2e0cac1d18095063e31d209fc6d90389044e00486d91b0e05740e2400b80121c6436d86dd0e2e002c1f7964f1aca37fc719803b01c6044c2bc93351bc608cc1408a0b0eae1ee49e181e30206096c6d282b302ae2852089c00b07de38cc6b2815d2c9e127c36e81128017018c38c87171aca0ff470e803b159e15e40058da505e204fa0a0cd2d041904fe0048dff01c6389c36286c30c3a378c1198b711c7204fc9518dee827f113c36c8851012a042c6e081590159002e0048dff01c6389c0a7947f0e9e1dec4b68e370b5e28d425e800a827b00246c382f1012e360a078c6db0dba2aa2069c6db0dba0e3421083c880b7016c00486db0dba1c5c10689d3263a0f24219817e80c7355c0318e0a812f08cc1408f091415018e0048df10db61b6411f93a1043a0ce45324033807600e46e54009a81a0022008ca371ca1003e36d86d90dba0d241b18973040628dc684400d85e235ea005c6d90dba0042004c6d90016484c00780088017003400480f90db61b1438b800b1c165c6c06b813f08c62d8a005c00d001203e436c800b0d861b241898373043a37040198da5061e04f4924889d027e2242019c6d906260dcc70a800b0e321b6c38b82f1029601ac6f1801b262215e41468cc51baa35940708536801b1b74004810b0db2002c15387190db61c5c3638097001a003c1b9821d000238546e0884d0f4a1d240968579159a379401981a7035e36c42a48e3702f61c8407895950b7a21a44144033854e1b0c3648da5061e04f40d18217048206ca007c21d1c15003606980d10d861b2400740098d861b2400680d101a6025c004800f86f20ddc748830880131b6436d86dd00120b0c106820111bd00260068063012e1b6405680f9001e00cc004837d035a0292019c6dd012e002c1b98033025a1b6c36c86dd0d4202b49d0811f1afe35ec0aa88e107f63642019c6d90db61b7435080ad2742047c38c86c30d8e0bc40d381af1ed61524598812d006635f40b18c6e80c71b6438c86dd0e2e04b450b8578801b03e4031800c827f0f84227961a826308746ea411b8c3a2db2019c6db0db200ca007c6db0d8a1b0c36c8b2d2cba0b2c0a2800f16d900363628717001a046a06ec205128101a63f180ae801701a400586c52c4502960988d9e80d3085c034836d097a0a9c36c80a506e60de417880dd1c2a37046d2818f027a02b407e81b3028200043bf884d0f2a1e94120833919ad04f638c871702a605346b28cc30af1037605282f100d20de436d86d9043a02b406e82c3041a08046d98d9b02a605346a98cc31b01037605282f100161b141f1967929d6116c5de86d90db608749d0808100d21b244b1902106562cc2052c7190db61b6436e87171c16087405282c327421a84056811f025a0922052c6db0db2083405240a99a9a054c6bf40979f7e0b3a03bc8c31afd01a636186c90db201a414b82952dc501a6ac582c32be9018e36287172e35013e38c94552b6500fe36e81f112d1002e02786db0db22db409e8e0b06f237041b98e15031e1b6403481f7009e1b1438b814504b60ae403b80d329e2449400588531c724ff464b813f1bc635e46ea80630c0600fc06e8e270726025c33786751a91) (q (ReplayFast.packedGroup 6 0x1c00f801307fa002c00480151bf637146fa823d0bba009e36d86d90dba2db45b38b4907c6264200ac007003e004c1fe800b00661b6c36c86dd01c608fc03c874f235a00540138b6d0bf20f8c1b18467043a2d9c3508b430746372cba68ddc804f005400580130066038c00f823f00f21d5c405800707fa1b6c36e80510bf2254c1f18a630d4e375c70f85dd127e18e200ac00b0026007c0038dd11c32177400a8e2b004e1a9c71a8649028637b2013c6db0db2087469e40158016001c6e8801f002638642ee803301c608fc03c87510e860ff422580810d8a1c5c1ff9471070e35dc1d480ed083211e400a80d113bd005604087190db61b1436186c90db21b1c06b804f002a38c4654872d043a332a00ac0090db61b24466831b20420dfc2bb4013800e007c00583e90026358400a80271c5500560048dfb1ba21b6c36e8717071a10ac2108b4b04f635dc1728014804f001c0098d61001237ec0058dd100720fa4711801f147217e4028401380260fa400397468027010403180130016007c1f48047004e020400486db0db21b7420c84670866247c0658189006a37dc6e2823d00721e0c99684bd19fe188c0084035819608fc02c8dcd1ad210f401a80b714721e0c14282830bf212fc6eb8dc9256e374a02cc03900b21d3c3a887cf0eba53346b9843d07121012031c013001600240318419084210cc6e78df901b635d2031c3e9000e5d1c020c6db0dba49c4009800b00121b6438b827b2b760b940208dc51ada361c569817901ba074a020c00b05ca1c5c004827b0db61b6402082011ad1010600f823f00160b9436c8e4e802b1b6c36186d90dba050c13181d3178e51d46c240138016004c6af842b08420052013c6c50d860a8c30b80f08027001c1f497470026002c00acd53001235546a582630e2e09ec36d86dd24e21b64add82e503a63532009c3e91aba0e2421e800b1aa600246aa84190866352ca6680150eb5001e00f80810016002436286c30d921b6436e87170d8e0fbc1fa8033008e004c013844f054601442fc800704f609d407680d7116e1924654804100c6119cb3585bb00ea0dfc1728741010601da03ac0090e2e002c13a804704a6007c040827b01da4a2444e82ed014901ae6a985dd1ab5001e1f78047000e446436d86d902de0112031c6d90d8e08746278732808300246b18e251bfa28e4716400787de011c01382a3089e002c38b8063259e0104003803c8083007c10e86d9003e1b6c0204063804e113c00983ef003e020400580090db61b0c36c810b0e6221d4022820106da0d7c6e28d531b9a36cc6e18dd301b203b413f805f047e06442218093007b002401e8d6d1ad209746b5402787de007c36d86c50d861b64013401387de007c36d86c50d861b6400980278c2e2db2009c5af07de011c151802700a222dc22687190d8e4fcc009859280a303c400f4047803e1b6c36286c30db2046a013c4d90016007c02385af089a0fbc04086c50d861b2436e87170d8e233403194f1204206ac69d8f4303e601444a5865303ea446404f812d004d0146004837f00161b1436c871700a1018e36c800906fe007c040800b0d8a1c5c06b80ed00a309ec09940478b5e020436c86dd03620a940458875123e136446182e5025a35ec05480ac803f002c0048047003e0fbc1fa80331c3a35946ff8dd51c4e01643a787d900a212f4a8a92c90bf2110c2228e37256e38e2028c01f1aca002c1fa8033001237fc6ea80590e9e1f6402386d90dba01442d7852c80a30fbc71383f51c3a0e1438c86d90dba1c5c71b844307a60f442fc84c71b4a06b4035857900a2113c95482a50216429c44d852c80a30bf4031401f8d8a1c5c03a8e331aca011c005801f00a1016611c813680a300246ff8dd50472038c01c80790e9e1d443bd91ad0eba5d346f1813d054237540048dff0e2e07d402880f701da370413d8d7922a649d40be8db080a3023c18d92f11226253471b8da502ea3a9c6d8401f9aca002c00487190e2e17e402c83e92c9e37fc6ea80330472038c03c87510e86014483b83e71c5e007c1c180910af2127c1d384190836579c6bc40918dba56ba028c00b00b20fa40198d651baa00246ff823901c601e43a8875d0bf2011c38c8717097a0b8c2bc80b100a20242058cdd5001237fc36d86d90e2e09ec6bc80450402263c20c94cc812302440b38de281235c1c015812880b3359400580090e321c5c6ff8dd507fa389c11c80e30072024425e82e30f0615e4717805901a502461fe800b1baa17e402380090e321b0c00784671c7a5c1c073806325524adc39640758892113c32640479aca011c05885f900121b14361807507de0fd430e8e272c3638746ff82a3070a08e407192fd0e9e1d5c3ec87b907a649b42218e2f1c6e024446680df1b8101d60058dd4808f002c6ea8d65008e389c01c80b1008e17e400486c50d86048c6ff8e150c3a586c11c80e3050601d41518079022e03dc3a78e370fb20f549368e2e8247011c1fe4117833a04ba023c0b1001635946ea8e3307d2593c1f1800f1baa00e40048dff01c608e403c87570f721d543e987970ea21d7438c87170b3e119c09180470af2127c0ae82e50a31011e08b80470b665cfc71b84c11b49011e0048dff0472011c70a41239baa00246ff82391c2a1c6438b82e30af2048c3b3804786fe) (ReplayFast.packedGroup 6 0x874ab1400d80121c5c13a86dd021600346fd8dd11bda09744e38bab023e2e22006c6dd02162864171400b8dba042c335800b0abe003410e95631bc9003636e812d0019003e8d080068017002c00386c30d8e2b3c1fd83f109de003c04b8e371c66389c25f82e2801f1c6436d86d90dba1c5c6c88579002218cc1b1400d8e321c5c10e85788017001c38c83fb0b79001e0078015000e003400487190e2e1b1c359847500165cc4009400b800e1c5c00484710d661b24005800d1586001c0048475002a002c36d893b281201fa00ac0070d86003c31d86c9001e001c238800d00161b0c4219722801f00340038475089a1b140d888f50315002e00380090e2e1acc003800b0d064ff2005c719001a1134003847108ea0054151866b0abe002436d86c90db21c5c005831f04ea003c040821d119a09a4100824f1b66369c6e28dc31b920dbc628400f9baa1b6c36c82010216003a00ac72b054a0992009c58b0b39003eab180a6801b00cc01380070d4a002436c86dd001a0fbc1fa800f1bfa386c71b80e3263608fc3ab87b9002653ac4344013801237f41778e130506215415b8dbf06da377a007c00907ea0fbc27d847108ea1a9436c86dd10d212f4a75813505de003c6fa8df71be60e1422183d123a2004c07091311b69004e02f82f10029003e02f80e3001e110c0098e1d1c2a4b240ce828300d1004e221823f0026383496492532635004e22180e3033a0a0c05d400f81c6017c70b8e271c1e4c6c0ce82830ea624ac014809c801b001c36386c3002613bc0068471004e0ff400486d90dba016c1b1800f1b8a08fc6ea400d803e004c00384690066009c02f80090db61b747188dfb1c22388c0718283033a110c050874f07fa38cc938823f16be01e405d8de1006e131cadd800c803f1b1c361801309de1b74003847108c611d4019802700121b6438b801f1c660d241cb85230d66389c71b8dff05de06f40718da51b8225b42d087910071007e009800708c611d401380090e2e02043599289037a007c6d18e311bf636f4711823f02a600d4917401f8026001c36386c309de007a01ac96d0e9d004e013800700121c5c1f486b3002600d415280411b42593c70d8df51c32066c04084c101c608fc66c860f035204046d64041867a1b0c36384f300121c5c359866b08d211c436d86d90dba01047198e371b4a004407d84c10746334c085910914a1010600487170d660a9436186c709e6118c234847108ea1c6404081bd19b206a42a484f7008237f46ce8dfb1b6a36a46fc84c10b423392020c6c70d8613cc11f931b0e9e1dec0208da31b7a48c46d740418dba11c436c8362806b1b0c363801309e6001c238802700121b6436e80411be6384401a8e1480831b0c363801309e6001c00483e908e2009c36c86dd0082593c6fa80351c3101060038027002601040ce86c30e621b1c279846908e2017c00486db0db21b7401d80471c6636946ff84c102ae004407d80e305060e8c9118cd500ba1d3c2b380a0808f001c013801300821b0c36384f308d211c400486db0db21b740238d9d1bf6130400880fb074608746694047804e00ec00380130082067436187310d8e13cc00487170d6611a423886a50e321b6c36e80e3047e0a0c49580b704b610fc34180ff20ee373c2a385dd1289010636186c709e61b7423880090db237f47188e37006b08fc1b14013800e00241f4847108ea00cc01386a505de004c6fe8e1b1c6e384c071823f05064c6c3ab87b9056e21541b690eb1b7d004e00386a5004e11d423880090e2e1acc00986c30e6200d48988db8806b001c352802708ea11c400487170d66004c09a819d006a00ec0208dfb1c66038c11f82831e7200a405b4041800e11c423a804122623702020c0270076001c00487170d6611a42388475010201046da80951fa6044c6f38dd90ece012c06592a2808300ec0ce86a501c608fc141931b016e1d5c40586830db61b6436e84951286159c66f863c806b0fa4004964f1bea36ec04081a1012a3f4c0ee8de91bba0db48a4401387d2002407080132c9e37d470c8081047e057c944807d1c1a475c3ab40138012004c6fd8e33047e020498d92890eae475c708401380121c6436e87170b42057c08480b900ba04ec3aa81210f2e004c5678d8706de15e46c58081251100ce01380070d4a002438b80331be2382401a80411b6e11d423880471c0e168402783e91c061acc7058109010208fc3ab92890f722154700404f9c0e382436186c71c0a13bc25f8c90808f11d40048df100be1a9438b83ef0d66382c7028081047e110c94480611c0101060038033006a068407b847103b900d62388009070203dc1bd81ad03ad00ce36186c7006a00cc2794035800e007c00386d90dba21a47034027800e1b0c3638027006a3584279801e80730ce43fe4035800e1b6436e8869004e00ce1f794ea804f358c0048d55000e1b6436e8717004e358443484bd09ba3574032844308ea0fd43598d651ab6020496492890fc63564141819d015e03946a881a10b39009e0048d55000e1b6436e8717003e12f41718d4d02065a4c9e18d4b04f6354c131847112e1007e36c86dd08e20bca00ac009033a02d404e82831bb1004e0c88cce8017002436d871703da0502003c0090016007c003801307fa00546aa8d611aa601ac11d8026802b)))) (q (q (ReplayFast.packedGroup 6 0x458419e81630815002e008810b002e30e40028c330012002c19e88a90e95005e00480050e02005c066822f030a0064000884d0e9208744c0866d0d51006600b822f0216248200bc00901365594085802108e234745c8951f17ca028c00b80c50031008608580090cba00140338be4801300445c08009099e0084af7956508ea118c5b7816d06a22022010c865099e0026086802100121d8c3528005002258445c094e92b46172409d8bbf0051008600487630d4a00140088a79066e0ce4a7485c914f629dc5df80292b45002635280730059001600282d700410016011802b000a0024016c701131e0112004c02b001200b44d940058012173c37e803508f60004423880100460044085802f0d062d542388004805f119c011810b002200ac0048001108a44144268749043a173c00f802f0e5219ac01994af1a0e59cc7e48bb6805f1714085802b0012173c37e803508f60004423880100460044380800d10f22514299853507fe05844b395f10089001600283ff005e0032019cbc30d5634fa015c02b0066173c37e8021006a34cc0f3803d073100ae32e80090b9e1bf401a847b0002008c008802b006e042c51b8049007200f40258aa4807b079c129803c80970024011801100961594633404b8216008c0088c76807300ac01180010b9e1bf401a847b0012197401b810b002228dc02480390a8a00449b2874a8073213c40b8845220a004401c4049909e205c4229105108e2004008800d128a14cc1ff8039a63219aca5785a31a6100de2e786fd006a004435b8489053a1d2a017c9450a6500ae0048023002223642e786fd006a11ec000802b05621d2a015c01102162bc432e800d128a564401c4009805600bc2e780370dfa00d423d80088073042c4229105108e20040088af112922a92004c5cf0cb600340858001108a44144238801004600445788949001100ce2e786fd222600d2017c02300222e02015c5cf006e00e4015829d0043008c010402b8b9e00dc37e80350046173c380898f008a2d5442f83988047559432c802f004500a62b1800c804300443a5401f803e00744d58017003e26ac00e85c91a6601ec0f3401d8256007200fc011044d00760db8b0e802301640088029003a1b442448487005600c4000884700222004014801d090e003424284890da211ec02c865d053a3cd45528b83049a012a00ec01f00420004423881d043a00a400880590bb207f44e985e10bce16fc1cf801d042258bc015c29d17c9008602c8011005203a410e8001108e20740fe85e7073e50840b7801d00ae17640198aa50aa600340108d00803b007401583db017900ce04280e88053004410e8001108e2074012805b005200cc02480110185012602c865d000221148828847103a087400888a904a60cf439292f705c900ce0858029002200cc19a8ac6805301440128001108e0874008816f00522a7419c8bce805305bc02c865d103a177c7b08aa503fa01240144051804a0004423881d043a0044028805b82223d82028c01106560cbc54340338216009410e8011190e21cc4ff4025aa9e05bc559401f85ca00462e28059001e004400f832b0662304c0b7801a803f00440008847043a19fc1018ec500220004423821d0cfe080c5798001108e1fbc02c86691d06007a00dc03311390046012801100b2042c0b2801b2ad1006600681650002211c40080190037014419e88a917c9006660e825100950046008802500b2176400c801b17c9009602c800f027600c4334825902de000402d8087087200944c085cf063a003404485c52a9d016e02c800f0276064c2e2800d00b6273c7db405b827600c400088470fde303c6f28e8280972a645f089011839006e0438001109a1d24423881d043a016412982d72c62573419282b115f2170c41691010036012c67a85bf0bc207f490d82a72b2a0c44ab4405180022114882821d107245d4abd866b00a1016612395ee803f007c00640078da2001a028c3bb0019013eb1880ea809b02cc3ed4007800e0462025c0071ec5011e0038aea8083001c782403f800e4e1201ec007298900e6003968e806f001c9af4035800e1b5a019cd27153e047c5414029800e1c72013c0c117c9007e003915c802f55941588054802b0d1c0e087c9017d004e0da96a28023001c96e400f800e4442006c011001e0032008c32b2b59003e0078a8d02de5612007c339066a05bc5f4400d95460ce45ea400b8c5222f2004c0070cd21c742ac8814800f002c00380090e321b6c36c86dd0e2e1acc09680f307e24a7c0ff961b16da15e47878dd48017001c36d871700160134106931d03de09da005c00d00161b6436e8a16801b1b7409687170012003c13d800b0db61b64093400b800e002c0779265001a042c00380090db61c5c0ff80a702610036003800d043a0fec719400d801a19ac10e91f3109a1d2400884fb001a001c005926500121b0c36c86dd0e2e1b1c179803f28aa13bc13d827508b20a7c473401189f6001c36d86c30db21b74363847107e213bc511818d127d0036003800b01de19ac38b855f034a00343a69563084628ca006c0090e2e001c005926501de069400b82750dba003400892670079004608589c70a1a2eaa006c00d000e002c00891871b2100461fd8006801b001c005926501de069400b855f00220fec00640118cd6) (ReplayFast.packedGroup 6 0x5a8c0184007805a03040348067004e00bc01284fb013a012c002813b011a204c3f796a308d20222002c00501fa0ce40288005805e001c002811f0049001e0178009067a001401280071152002a004c02f005a001401c813b1bca009408e850b001201245454009899605349ca4007805e07c44dc4005802a004400680a50012001c01688a90032001419e81fd00362574054401b963a30cc41d8068802300340048015000e00b4008801918710046008859f005a00cc0528631000e019c0e18045003900460038040801b00bc0168007015e006c008813b0386007c0198b1522ce142c0068b16803f00bc052801b000e0054057813b0022070c157812d017a3d2200ec02f025a3d4200ac007005a026401e813b0022070c013804b002a346c8b3956c802b00bc1a54011800e026401e802d00ce00bc09d80250a1604b40428045017e031c0238f4c801b012c0144009800e00b404c803d009200240f8805a80135904017813b03862a248b380ac800f00e4052802f0656029c1988025000e012404680790dd215943f886730ce24e74004818f0029001e0168034800b1974129804e800719ac00186570d6603e400285f9009200ac01c84630042004400e40058006026404d80c1001a19d433b85f90e3e19ac32b86b3000a03e4024802b0072118c1fa802100223aec15d8b4701ea001c0368037013e01c404080b120fe062400f85fd0bf6189c7d28ff71fae561c0a980e10e79007e33580f500be00e400f8ecf00760384050874f2446070c552402b809241dc32b84630c9a17541f3401fa1b6180c8354003803e0034336866b00560f3c32c85c92a3e0ca4ad2826b000602ac5ee8eb70415007e3368a63007e189c00f403f801a19b4692401f807200344ea866d001a00bc199866b005603f45c28c0b0386142c00f8727067a0d04ba48bdc803f02642af85650ac63064025801f21ea00dc279402b8662003600681b300d600bc01c8025023e00aa006c66d013200f4006809b00b201dc0258095011a00940638082801b00f4060802f009211a404d8025011a13ec006803f00864f3ca3b404380d2041c044403f81820094373807b01fa01f42e086271d1a0b8402e400d80fe04ec03a808b0b82189c09c40078cd6195c35985f90e3e0cf4390907f0a7607ac003864d001a00fa010c66b0d661c7c02180b7052a0084036872120fd00de17780368037025c01e8044801700b46f2801b023a0d04005402d81460254061802d017200040308045025a07c405d89b91ea23d24062823b1e8902e657c80b8818b3d447298f490c1608d47a340b3866202ca03cc331011a4e7c012405d8b82023403a802508fa2104409405181fa0cc403c402d80a23024035402b80ba01240159165011900ae016802a801700b4092400580160012061c1150009013e016804e808700b402140c1819e001205fc02d020902f601680d4817700b40ed40b9805a2f9205bc02d277d02d60168a28816700b4abe40b1805a47fa057d6c1000902b6016966e815300b455d40a7805a2ae2052c02d2ad5028ea5f8004813f00b48b8409d8a56001204dd157000902663798004812f1bbc00240958a520012049c02d190d02460168c9e811f00b455e408d805a2f42045c02d190102260168be2810f00b46414085805a2a12041c02d157d0206016836a80ff00b464e407d805a27ca03dc02d13f101e6016898480ef00b44fe4075805a27da039c02d13fd01ae0168b1080d300b45f64067805a2fd2031c02d1949018601682c880bb00b459b405b805a2dd202cc02d1941015e0168cae80ab00b4651405383a20012028c02d06621ed2025c525000901263868004808f00b4002852517a1011601681d8800700b40014041807204ea01ed5fb000900e6b628004806f4e340024035805a55a2019c02d1ff100c60168ab0805f2474002402da9360012015cab317a213f459b4029825a3d32013c87f0009008e9458004804303448b7400d8a72003200fc48d0019006632c8066802323540a840098a020232002c00902de0012005c6f307f6455a000c22510ee0004005801104a60022008c475007e502c16080cd0cc649e494b87ed00a610b4988880e800300045f9400b80020cb2004c001105d001656080018022002400c95650002033401340018012197400280112aca00040cb810b00ce002c490954d0dc2011c4c140018032004400580090cba001400f80570002211c400802100aa019c006803106620ce455c82511569008668f810f00162a94126800b00020cac4229105067200144be96891541007e00c82e503fa004400580090cba001400f810b00ce00840118001109a1d241958aa501920ce428486e111322a74555809903922722011c0090cba0014008810b00ce2982010c0090cba0014008810b00ce553a00cc0110b92559400580090cba001443085c50772071c08587c7001a0064000832b154a0324044856318be568c6304019a9d200460088017953605bc3a5400b80120044000884f102e005c00580870032305402b8c070042010409d850915222b2c07e40218012005c0088a910032305402b8c07000a30cc371800d2aea03f200cc011002e002400580871522042c61c8019001a000442788170082004409d856510ba140c9b5833d0b4e34a200cc001108e2004008856b0a7a)) (q (ReplayFast.packedGroup 3 0x208c3f987c105ce0cc435f86b905aa12941d083a5001a25d402a800f01250026101800903f5003642d882500061c8c30286070886019410c804d07a1002641088230fe61f042484001800e06cc08f8099000a00040198003009200f40178007000a000401980790169001e0608007000a2c74000803300122c7c0018039005e001c00280010066012458b8b15027613ac0d94009800e0014000803300922c5c0578023001204ea003c0070017030400b4007800a00e409d8049000e026404d800b001224da005c02f0132026c27d804900a600046078c1d187e1704313886d08d22ffa004c02f09f6204c3f78469004a) (q (ReplayFast.packedGroup 2 0xce40474003800a000402980628003002c0178025000e02cc0038001001200b431382030cfe17040fd881b1042208c3f987c105ce0cc435f84a507420e94039885b104a1b9c00187230c0a003c006847d272d003e16a84810d810026003800103f6001c000802d001214042858627040619fc03785c11042) (ReplayFast.packedGroup 1 0x182001c198800108d20012000c005005e01240468003001200b4012800100a6021c048801300ad00260578001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33269 : (runProg 6 (evenMask 217) (s33269,get4 s33269 0) p33269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h91 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7451 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z877,(R Z4850 u76 76),Z877,Z877⟩,⟨Z1873,(R Z5373 u90 90),Z1873,Z1873⟩,⟨Z2625,(R Z6534 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z194,(R Z4015 u76 76),(R Z7632 u116 116),Z194⟩,⟨(R u7 Z1135 7),(R Z4936 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),Z5601,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2851 u53 53),Z6794,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4294 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1386 91),(R Z5060 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2246,Z5800,Z2246,Z2246⟩,⟨Z3071,(R Z6957 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z657,(R (R (R Z4735 u76 76) u78 78) u90 90),Z657,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5202 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2434,Z6114,Z2434,Z2434⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,Z7508,(R u65 Z25 65)⟩,⟨(R Z941 u27 27),(R Z4871 u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u104 Z1951 104),(R Z5391 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2665,Z6630,Z2665,Z2665⟩⟩,⟨⟨(R Z294 u78 78),(R Z4070 u78 78),(R (R Z7695 u28 28) u116 116),(R Z294 u78 78)⟩,⟨(R u71 Z1172 71),(R Z4970 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5635,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2869,Z6817,Z2869,Z2869⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5085 u84 84) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z5826,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3231,Z7018,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4758 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,Z5265,Z1720,Z1720⟩,⟨Z2461,Z6202,Z2461,Z2461⟩,⟨Z3505,Z7216,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7553,(R u1 Z42 1)⟩,⟨(R Z995 u28 28),(R Z4892 u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5415 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2752 117),(R Z6721 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨Z1223,(R Z4989 u78 78),Z1223,Z1223⟩,⟨Z2196,Z5740,Z2196,Z2196⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6868,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z518 u27 27),Z4568,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1557,(R Z5126 u84 84),Z1557,Z1557⟩,⟨Z2334,Z5862,Z2334,Z2334⟩,⟨Z3322,(R Z7058 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z776,(R Z4779 u76 76),Z776,Z776⟩,⟨(R u100 Z1754 100),Z5301,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),(R Z6342 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7287,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z4916 u78 78) u84 84),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5548,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u126 Z2812 126),Z6751,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4190 u90 90),Z7819,(R u7 Z339 7)⟩,⟨(R u30 Z1294 30),(R Z5034 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2226,Z5773,Z2226,Z2226⟩,⟨(R u57 Z3019 57),Z6894,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨(R u91 Z1590 91),(R Z5176 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2402,Z6014,Z2402,Z2402⟩,⟨Z3376,Z7095,Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z4813 u76 76),Z811,Z811⟩,⟨(R u100 Z1797 100),(R Z5339 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6434,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3649,(R (R Z7360 u28 28) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,Z7473,(R u1 Z12 1)⟩,⟨Z909,(R Z4858 u76 76),Z909,Z909⟩,⟨Z1899,(R Z5377 u90 90),Z1899,Z1899⟩,⟨Z2651,(R Z6558 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4045 u76 76),(R Z7648 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4942 u78 78) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2855 117),Z6799,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1390 91),(R Z5070 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2254,Z5805,Z2254,Z2254⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6969 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4742 u76 76) u78 78),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5207 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2439,(R Z6130 u28 28),Z2439,Z2439⟩,⟨Z3443,Z7169,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7515,(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R Z4876 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1955,(R Z5396 u90 90),Z1955,Z1955⟩,⟨Z2671,Z6650,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u78 78),(R Z4084 u78 78),(R Z7716 u116 116),(R Z298 u78 78)⟩,⟨Z1189,(R Z4974 u78 78),Z1189,Z1189⟩,⟨Z2166,Z5642,Z2166,Z2166⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6832,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4420,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5104 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u100 Z2282 100),Z5837,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3254,(R Z7032 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4762 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u36 36),Z5275,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6250,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3519,Z7224,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7566 u116 116),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),(R Z4897 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5513,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u117 Z2761 117),Z6731,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R (R Z7757 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),(R Z5012 u78 78),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2210,Z5750,Z2210,Z2210⟩,⟨(R u121 Z2953 121),(R Z6881 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4590,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1575 u27 27),(R Z5151 u84 84),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R Z2344 u125 125),Z5872,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,Z7071,Z3335,Z3335⟩⟩,⟨⟨Z781,(R (R Z4785 u76 76) u90 90),Z781,Z781⟩,⟨Z1763,Z5306,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6366,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3611,(R Z7292 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3976 u76 76) u78 78),(R Z7603 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z4921 u78 78) u90 90),Z1105,Z1105⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5554,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u126 Z2818 126),Z6761,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4258 u90 90),Z7829,(R u71 Z362 71)⟩,⟨(R u91 Z1369 91),(R Z5041 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2233,Z5780,Z2233,Z2233⟩,⟨(R u57 Z3030 57),(R Z6899 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z623,Z4670,Z623,Z623⟩,⟨(R u91 Z1598 91),(R Z5182 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2412,Z6046,Z2412,Z2412⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R Z4818 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5344 u90 90),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2593,Z6462,Z2593,Z2593⟩,⟨Z3670,Z7392,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z7485,(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4862 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R Z5382 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,Z6586,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4056 u78 78),Z7669,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4946 u78 78) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z5618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z6807,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),Z4372,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1427 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2263 u36 36),Z5810,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3120 u128 128),Z6988,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4746 u76 76) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5233,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2446,Z6154,Z2446,Z2446⟩,⟨Z3469,(R Z7200 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R Z7522 u28 28),(R u65 Z34 65)⟩,⟨Z974,(R Z4882 u76 76),Z974,Z974⟩,⟨(R u104 Z1962 104),(R Z5401 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2679,Z6690,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z308 7),(R Z4114 u78 78),(R Z7728 u116 116),(R u7 Z308 7)⟩,⟨Z1201,(R Z4980 u78 78),Z1201,Z1201⟩,⟨Z2180,Z5652,Z2180,Z2180⟩,⟨(R u104 Z2920 104),(R Z6841 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4452,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5113 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨(R (R Z3260 u125 125) u128 128),Z7039,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4767 u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1741 100),Z5280,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2487,(R Z6286 u116 116),Z2487,Z2487⟩,⟨Z3545,Z7244,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7584,(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),(R (R Z4904 u78 78) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),Z5519,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6735,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4172 u84 84),(R (R Z7766 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),(R Z5018 u78 78),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2216,Z5758,Z2216,Z2216⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z550,Z4616,Z550,Z550⟩,⟨Z1581,(R Z5158 u84 84),Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z5970,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z7080 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z794,(R (R Z4790 u76 76) u90 90),Z794,Z794⟩,⟨(R Z1787 u36 36),(R Z5330 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2547 121),Z6386,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7304,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3988 u76 76) u90 90),(R Z7616 u116 116),Z155⟩,⟨Z1118,(R Z4927 u78 78),Z1118,Z1118⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5565,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2833,Z6772,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),(R Z4263 u90 90),Z7837,(R u71 Z366 71)⟩,⟨(R u91 Z1375 91),(R Z5046 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2237,Z5788,Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z6919,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨(R u30 Z1620 30),(R Z5190 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2425,Z6070,Z2425,Z2425⟩,⟨Z3390,(R Z7118 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),(R Z4825 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5349 u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2608 u116 116),(R Z6494 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3710,(R Z7409 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7498,(R u65 Z20 65)⟩,⟨Z921,(R Z4867 u76 76),Z921,Z921⟩,⟨Z1924,(R Z5387 u90 90),Z1924,Z1924⟩,⟨(R Z2661 u116 116),Z6614,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z269,(R Z4065 u78 78),Z7684,Z269⟩,⟨(R u71 Z1165 71),(R (R Z4951 u78 78) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5629,Z2136,Z2136⟩,⟨(R u117 Z2864 117),Z6812,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z443,Z4394,Z443,Z443⟩,⟨Z1461,(R (R Z5080 u84 84) u90 90),Z1461,Z1461⟩,⟨(R Z2268 u36 36),Z5817,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3205 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4751 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,Z6174,Z2451,Z2451⟩,⟨Z3498,Z7211,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7546,(R u1 Z38 1)⟩,⟨Z982,(R Z4887 u76 76),Z982,Z982⟩,⟨Z1975,(R Z5407 u90 90),Z1975,Z1975⟩,⟨(R Z2690 u36 36),(R Z6710 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4126 u84 84) u90 90),(R Z7737 u28 28),(R u7 Z317 7)⟩,⟨Z1210,(R Z4984 u78 78),Z1210,Z1210⟩,⟨Z2187,Z5718,Z2187,Z2187⟩,⟨(R u57 Z2941 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z500,Z4556,Z500,Z500⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5121 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2323,Z5855,Z2323,Z2323⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨Z770,(R Z4774 u76 76),Z770,Z770⟩,⟨(R u100 Z1750 100),Z5296,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u104 Z2495 104),Z6314,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3550,Z7275,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7589 u28 28),(R u65 Z70 65)⟩,⟨Z1070,(R (R Z4911 u78 78) u84 84),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z5540,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6744,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z334,(R Z4184 u84 84),(R Z7792 u116 116),Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5022 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,Z5768,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6890,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,Z4640,Z557,Z557⟩,⟨(R u91 Z1585 91),(R Z5164 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2388 126),Z5994,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z7086,Z3359,Z3359⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4794 u76 76) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1791,(R Z5334 u90 90),Z1791,Z1791⟩,⟨Z2560,Z6406,Z2560,Z2560⟩,⟨Z3642,Z7328,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4010 u76 76),(R Z7628 u116 116),(R Z164 u36 36)⟩,⟨(R Z1127 u94 94),(R Z4931 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2080 104),Z5578,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2847 u53 53),Z6789,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4278 u90 90),(R Z7852 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1379 91),(R Z5055 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,Z5794,Z2241,Z2241⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6942,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z651,Z4730,Z651,Z651⟩,⟨Z1649,(R Z5198 u90 90),Z1649,Z1649⟩,⟨Z2429,(R Z6094 u116 116),Z2429,Z2429⟩,⟨Z3420,(R Z7133 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z853 65),(R Z4832 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),(R Z5368 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2613,Z6510,Z2613,Z2613⟩,⟨Z3722,Z7420,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7468,(R u1 Z5 1)⟩,⟨Z879,(R Z4853 u76 76),Z879,Z879⟩,⟨Z1893,(R Z5374 u90 90),Z1893,Z1893⟩,⟨Z2632,(R Z6538 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4022 u76 76),Z7639,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4938 u78 78) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z5603,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2852 117),Z6795,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4295 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1387 91),(R Z5064 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z5801,Z2248,Z2248⟩,⟨Z3079,Z6958,Z3079,Z3079⟩⟩,⟨⟨Z663,(R (R Z4737 u76 76) u78 78),Z663,Z663⟩,⟨Z1659,(R Z5203 u90 90),Z1659,Z1659⟩,⟨Z2435,Z6118,Z2435,Z2435⟩,⟨Z3428,Z7159,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R Z7510 u116 116),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),(R Z4873 u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1952 104),(R Z5392 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2667,Z6638,Z2667,Z2667⟩⟩,⟨⟨(R Z295 u78 78),(R Z4071 u78 78),Z7712,(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),(R Z4971 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5637,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2876,Z6822,Z2876,Z2876⟩⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5086 u84 84) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2274,Z5827,Z2274,Z2274⟩,⟨(R (R Z3232 u61 61) u64 64),Z7021,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4759 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5268,Z1729,Z1729⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6218,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3506,(R Z7217 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7563,(R u1 Z43 1)⟩,⟨Z1025,(R Z4893 u76 76),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R Z5416 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2755 117),Z6724,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4150 u84 84),(R (R Z7752 u28 28) u116 116),(R u71 Z322 71)⟩,⟨Z1224,(R Z4990 u78 78),Z1224,Z1224⟩,⟨Z2198,Z5741,Z2198,Z2198⟩,⟨(R u121 Z2949 121),Z6870,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4582,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1563,(R Z5146 u84 84),Z1563,Z1563⟩,⟨Z2336,Z5866,Z2336,Z2336⟩,⟨Z3323,Z7064,Z3323,Z3323⟩⟩,⟨⟨Z777,(R Z4781 u76 76),Z777,Z777⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u57 Z2515 57),Z6354,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,(R Z7288 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3898 u78 78),(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4918 u78 78) u84 84),Z1088,Z1088⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5550,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 Z2813 126),Z6753,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4192 u90 90),Z7820,(R u7 Z340 7)⟩,⟨Z1296,(R Z5035 u78 78),Z1296,Z1296⟩,⟨Z2228,Z5774,Z2228,Z2228⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4662,Z609,Z609⟩,⟨(R u91 Z1591 91),(R Z5178 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,Z6018,Z2404,Z2404⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R Z4815 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),(R Z5341 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2584 u58 58),(R Z6442 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,Z7377,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z7475,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4859 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R Z5379 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,(R (R Z6562 u28 28) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4046 u76 76),(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4943 u78 78) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2856,(R Z6804 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z424 65),(R Z4310 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R Z5071 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2255,Z5806,Z2255,Z2255⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6972 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4743 u76 76) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5222,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,Z6134,Z2440,Z2440⟩,⟨Z3445,(R Z7192 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7516,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z4877 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5397 u90 90),Z1957,Z1957⟩,⟨Z2673,Z6658,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u78 78),Z7717,(R u7 Z304 7)⟩,⟨Z1193,(R Z4976 u78 78),Z1193,Z1193⟩,⟨Z2171,Z5644,Z2171,Z2171⟩,⟨(R (R Z2900 u54 54) u64 64),Z6835,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4434,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5105 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2285 100),Z5838,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3257,Z7033,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4763 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u36 36),Z5276,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u104 Z2482 104),(R Z6254 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3521,Z7231,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7568 u28 28),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R Z4901 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5515,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u117 Z2764 117),Z6732,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4164 u84 84),(R Z7763 u28 28),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),(R Z5014 u78 78),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2212,Z5753,Z2212,Z2212⟩,⟨(R u121 Z2955 121),(R Z6883 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4594,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1578 u27 27),(R Z5152 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2345 u125 125),Z5954,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,(R Z7072 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z782,(R (R Z4786 u76 76) u90 90),Z782,Z782⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3612,Z7294,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3978 u76 76) u84 84),(R Z7610 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z4923 u78 78),Z1108,Z1108⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5561,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2825,(R Z6762 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4259 u90 90),(R Z7830 u116 116),(R u71 Z363 71)⟩,⟨(R u91 Z1370 91),(R Z5042 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2234,Z5781,Z2234,Z2234⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4684,Z625,Z625⟩,⟨Z1603,(R Z5184 u84 84),Z1603,Z1603⟩,⟨Z2413,Z6054,Z2413,Z2413⟩,⟨Z3385,(R Z7105 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z827 1),(R Z4819 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1846 100),(R Z5345 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2596,Z6466,Z2596,Z2596⟩,⟨Z3672,(R Z7393 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7488 u116 116),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z4863 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1911 117),(R Z5383 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z6590,Z2658,Z2658⟩⟩,⟨⟨Z247,(R (R Z4058 u78 78) u90 90),Z7672,Z247⟩,⟨(R u71 Z1158 71),(R (R Z4947 u78 78) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5623,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2860,(R Z6808 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z431 65),Z4382,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u36 36),Z5814,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3121 u116 116),(R Z6990 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4748 u76 76) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5234,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2448,Z6158,Z2448,Z2448⟩,⟨Z3470,Z7204,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7524 u28 28),Z35⟩,⟨Z976,(R Z4883 u76 76),Z976,Z976⟩,⟨(R u104 Z1963 104),(R Z5403 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2681,(R Z6694 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z314 7),(R Z4116 u78 78),Z7729,(R u7 Z314 7)⟩,⟨Z1203,(R Z4981 u78 78),Z1203,Z1203⟩,⟨Z2183,Z5708,Z2183,Z2183⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6842 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4462,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5114 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5850,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7040,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4768 u76 76) u90 90),Z758,Z758⟩,⟨Z1743,Z5284,Z1743,Z1743⟩,⟨(R u104 Z2489 104),Z6294,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,(R Z7253 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7585,(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2018 71),Z5532,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6737,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4179 u84 84),Z7776,(R u71 Z331 71)⟩,⟨Z1235,(R Z5019 u78 78),Z1235,Z1235⟩,⟨Z2217,Z5759,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4618,Z551,Z551⟩,⟨Z1582,(R Z5159 u84 84),Z1582,Z1582⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩,⟨⟨Z804,(R (R Z4791 u76 76) u90 90),Z804,Z804⟩,⟨(R Z1788 u36 36),(R Z5331 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2548 121),Z6390,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7309,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,(R Z3994 u76 76),Z7617,Z158⟩,⟨(R Z1123 u94 94),(R Z4928 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5566,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2834,Z6779,Z2834,Z2834⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4264 u90 90),Z7839,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1376 91),(R Z5048 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2238,Z5789,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6922 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4704,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1637,(R Z5194 u90 90),Z1637,Z1637⟩,⟨Z2426,Z6074,Z2426,Z2426⟩,⟨Z3412,Z7124,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z847 65),(R Z4827 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),(R Z5350 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2610 u116 116),Z6498,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3713,Z7410,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7499 u116 116),(R u65 Z21 65)⟩,⟨Z924,(R Z4868 u76 76),Z924,Z924⟩,⟨Z1931,(R Z5388 u90 90),Z1931,Z1931⟩,⟨(R Z2662 u116 116),Z6618,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z270,(R Z4066 u78 78),(R Z7685 u116 116),Z270⟩,⟨(R u71 Z1167 71),(R Z4966 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z5630,Z2138,Z2138⟩,⟨(R u117 Z2865 117),Z6814,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z452,Z4396,Z452,Z452⟩,⟨Z1487,(R (R Z5081 u84 84) u90 90),Z1487,Z1487⟩,⟨Z2269,Z5818,Z2269,Z2269⟩,⟨(R u126 Z3207 126),Z7005,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5241,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2452,Z6178,Z2452,Z2452⟩,⟨Z3500,Z7212,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7548,(R u1 Z39 1)⟩,⟨Z983,(R Z4888 u76 76),Z983,Z983⟩,⟨Z1977,(R Z5409 u90 90),Z1977,Z1977⟩,⟨(R Z2691 u36 36),Z6713,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4128 u84 84) u90 90),(R (R Z7739 u28 28) u116 116),(R u71 Z318 71)⟩,⟨Z1212,(R Z4985 u78 78),Z1212,Z1212⟩,⟨Z2188,Z5723,Z2188,Z2188⟩,⟨(R u57 Z2945 57),Z6849,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4562,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5122 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2325,Z5856,Z2325,Z2325⟩,⟨Z3319,(R Z7051 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z771,(R Z4775 u76 76),Z771,Z771⟩,⟨(R u100 Z1751 100),Z5297,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u104 Z2498 104),Z6318,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3564,Z7277,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7590 u28 28),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4912 u78 78) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5542,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6745,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4186 u84 84),(R Z7801 u116 116),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5027 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2223,Z5769,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z559,Z4644,Z559,Z559⟩,⟨(R u91 Z1586 91),(R Z5171 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2391 126),Z5998,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4796 u76 76) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u100 Z1792 100),(R Z5335 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2570,(R Z6410 u28 28),Z2570,Z2570⟩,⟨Z3644,Z7339,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4012 u76 76),Z7629,(R Z165 u36 36)⟩,⟨(R Z1128 u94 94),(R Z4932 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z5579,Z2083,Z2083⟩,⟨(R Z2848 u53 53),Z6790,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z387,(R Z4284 u90 90),Z387,Z387⟩,⟨(R u91 Z1381 91),(R Z5056 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z5795,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6943,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,Z4732,Z653,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5199 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2430,Z6102,Z2430,Z2430⟩,⟨Z3422,(R (R Z7135 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z856 65),(R Z4833 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5370 u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2619,Z6518,Z2619,Z2619⟩,⟨Z3725,(R Z7421 u116 116),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,Z7471,(R u1 Z6 1)⟩,⟨Z882,(R Z4854 u76 76),Z882,Z882⟩,⟨(R Z1894 u53 53),(R Z5375 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2634,(R Z6542 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4042 u76 76),(R Z7641 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4939 u78 78) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z5606,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2853 117),(R Z6796 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4304 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1388 91),(R Z5066 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z5802,Z2249,Z2249⟩,⟨(R (R Z3092 u58 58) u64 64),Z6960,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4738 u76 76) u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1663 1),(R Z5205 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,Z6122,Z2437,Z2437⟩,⟨Z3430,Z7167,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R Z7512 u28 28),(R u65 Z28 65)⟩,⟨(R Z943 u27 27),(R Z4874 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1953 104),(R Z5394 u90 90),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2668,Z6642,Z2668,Z2668⟩⟩,⟨⟨Z296,(R Z4072 u78 78),Z7714,Z296⟩,⟨(R u71 Z1175 71),(R Z4972 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5638,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2878,(R Z6829 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z462,Z4416,Z462,Z462⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5087 u84 84) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),Z5831,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7023,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4760 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,Z5270,Z1732,Z1732⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6226 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3512,Z7220,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7564 u116 116),(R u1 Z44 1)⟩,⟨Z1028,(R Z4895 u76 76),Z1028,Z1028⟩,⟨(R u7 Z1996 7),Z5510,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2757 117),Z6727,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4152 u84 84),(R Z7753 u28 28),(R u71 Z324 71)⟩,⟨Z1228,(R Z5010 u78 78),Z1228,Z1228⟩,⟨Z2204,Z5744,Z2204,Z2204⟩,⟨(R u121 Z2951 121),Z6878,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4584,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1569,(R Z5148 u84 84),Z1569,Z1569⟩,⟨Z2339,Z5867,Z2339,Z2339⟩,⟨Z3326,Z7068,Z3326,Z3326⟩⟩,⟨⟨Z779,(R Z4782 u76 76),Z779,Z779⟩,⟨Z1757,Z5304,Z1757,Z1757⟩,⟨(R u57 Z2516 57),Z6358,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,Z7289,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R Z7596 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1090 30),(R (R Z4919 u78 78) u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u104 Z2064 104),Z5551,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z2815 126),(R Z6754 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4200,Z7822,(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R Z5036 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2230,Z5776,Z2230,Z2230⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨(R u91 Z1592 91),(R Z5180 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,(R Z6022 u116 116),Z2407,Z2407⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z817 1),(R Z4816 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z5342 u90 90),Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),Z6446,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,Z7382,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3755,Z7483,(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4860 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,(R Z5380 u90 90),Z1902,Z1902⟩,⟨Z2655,Z6570,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4050 u78 78) u84 84),Z7663,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4944 u78 78) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z5616,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2857,Z6805,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4312 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R Z5072 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2258,Z5808,Z2258,Z2258⟩,⟨(R (R Z3118 u116 116) u128 128),Z6978,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4744 u76 76) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5225,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z6138,Z2443,Z2443⟩,⟨Z3446,Z7198,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z7518,(R u65 Z32 65)⟩,⟨Z971,(R Z4878 u76 76),Z971,Z971⟩,⟨Z1959,(R Z5398 u90 90),Z1959,Z1959⟩,⟨Z2675,Z6662,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z305 7),(R Z4100 u78 78),Z7719,(R u7 Z305 7)⟩,⟨Z1195,(R Z4977 u78 78),Z1195,Z1195⟩,⟨Z2175,Z5645,Z2175,Z2175⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6836,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4442,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5110 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2291 u76 76),Z5840,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7037,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4765 u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1739 100),Z5278,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2484,Z6262,Z2484,Z2484⟩,⟨Z3522,Z7234,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R Z7578 u28 28),(R u65 Z64 65)⟩,⟨Z1051,(R Z4902 u76 76),Z1051,Z1051⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5516,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6733,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4168 u84 84),(R (R Z7764 u28 28) u116 116),(R u71 Z328 71)⟩,⟨Z1232,(R Z5015 u78 78),Z1232,Z1232⟩,⟨Z2213,Z5754,Z2213,Z2213⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,Z4596,Z547,Z547⟩,⟨(R Z1579 u27 27),(R Z5154 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2346 u125 125),Z5958,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩,⟨⟨Z783,(R (R Z4788 u76 76) u90 90),Z783,Z783⟩,⟨Z1779,(R Z5327 u90 90),Z1779,Z1779⟩,⟨(R u121 Z2542 121),Z6374,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7297 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3980 u76 76) u84 84),Z7612,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z4924 u78 78),Z1114,Z1114⟩,⟨(R u104 Z2070 104),Z5563,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2830,Z6765,Z2830,Z2830⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4260 u90 90),Z7831,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u91 Z1372 91),(R Z5044 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨(R u121 Z3045 121),Z6910,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z638,Z4688,Z638,Z638⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨Z2418,Z6058,Z2418,Z2418⟩,⟨Z3386,(R Z7108 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R Z4821 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1848 100),(R Z5346 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2605,Z6478,Z2605,Z2605⟩,⟨Z3707,Z7394,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7490,(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4865 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5384 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,(R Z6594 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z267,(R (R Z4059 u78 78) u90 90),Z7674,Z267⟩,⟨(R u71 Z1161 71),(R (R Z4949 u78 78) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5625,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2862 117),Z6809,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z436,Z4386,Z436,Z436⟩,⟨Z1447,(R (R Z5078 u84 84) u90 90),Z1447,Z1447⟩,⟨(R Z2266 u36 36),Z5815,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6994 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4749 u76 76) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5238,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,(R Z6162 u116 116),Z2449,Z2449⟩,⟨Z3471,Z7206,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R (R Z7529 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z977,(R Z4884 u76 76),Z977,Z977⟩,⟨(R u104 Z1965 104),(R Z5405 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2684,Z6698,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z315 7),(R Z4118 u78 78),(R Z7730 u116 116),(R u7 Z315 7)⟩,⟨Z1205,(R Z4982 u78 78),Z1205,Z1205⟩,⟨Z2185,Z5710,Z2185,Z2185⟩,⟨(R u57 Z2939 57),(R Z6844 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,Z4466,Z493,Z493⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5118 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5852,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),(R Z7043 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z761,(R Z4770 u76 76),Z761,Z761⟩,⟨Z1744,Z5289,Z1744,Z1744⟩,⟨(R u104 Z2491 104),Z6306,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3547,(R (R Z7255 u28 28) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7586 u116 116),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),(R (R Z4907 u78 78) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),Z5536,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6738 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4180 u84 84),(R Z7780 u116 116),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R Z5020 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,Z5760,Z2219,Z2219⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,Z4619,Z553,Z553⟩,⟨Z1583,(R Z5160 u84 84),Z1583,Z1583⟩,⟨(R u126 Z2382 126),Z5986,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4792 u76 76) u90 90),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1789 u36 36),(R Z5332 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6394 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7322 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z162,(R Z3996 u76 76),Z7619,Z162⟩,⟨(R Z1124 u94 94),(R Z4929 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5575,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2842,(R Z6783 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z368 71),(R Z4274 u90 90),(R Z7849 u116 116),(R u71 Z368 71)⟩,⟨(R u91 Z1377 91),(R Z5049 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2239,Z5790,Z2239,Z2239⟩,⟨(R u121 Z3055 121),Z6928,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4708,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1638,(R Z5195 u90 90),Z1638,Z1638⟩,⟨Z2427,Z6078,Z2427,Z2427⟩,⟨Z3413,(R Z7126 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R Z4828 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5351 u90 90),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩,⟨Z3716,(R Z7413 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z7500,(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R Z4869 u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5389 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2663 u116 116),(R Z6622 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,(R Z4067 u78 78),(R Z7690 u28 28),Z289⟩,⟨(R u71 Z1169 71),(R Z4968 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z5632,Z2140,Z2140⟩,⟨(R u117 Z2866 117),Z6815,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z453,Z4400,Z453,Z453⟩,⟨Z1490,(R (R Z5082 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u100 Z2270 100),Z5821,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7012,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4754 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5244,Z1706,Z1706⟩,⟨Z2453,Z6190,Z2453,Z2453⟩,⟨Z3501,(R Z7213 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7549,(R u1 Z40 1)⟩,⟨Z986,(R Z4889 u76 76),Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5410 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2692 u36 36),Z6718,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4136 u84 84),(R Z7744 u28 28),(R u71 Z319 71)⟩,⟨Z1217,(R Z4986 u78 78),Z1217,Z1217⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z6866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,Z4564,Z515,Z515⟩,⟨Z1553,(R Z5124 u84 84),Z1553,Z1553⟩,⟨Z2328,Z5860,Z2328,Z2328⟩,⟨Z3320,Z7054,Z3320,Z3320⟩⟩,⟨⟨Z773,(R Z4777 u76 76),Z773,Z773⟩,⟨(R u100 Z1752 100),Z5298,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2503 u128 128),Z6334,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3568,Z7279,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7591 u28 28),Z88⟩,⟨Z1077,(R (R Z4914 u78 78) u84 84),Z1077,Z1077⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5544,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6746 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4187 u84 84),Z7802,(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5028 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5771,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z561,Z4646,Z561,Z561⟩,⟨Z1588,(R Z5172 u84 84),Z1588,Z1588⟩,⟨(R Z2396 u78 78),Z6002,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3373,(R Z7093 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4797 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1794 100),(R Z5337 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3645,Z7349,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4013 u76 76),(R Z7630 u116 116),(R Z166 u36 36)⟩,⟨Z1129,(R Z4934 u78 78),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z5580,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2849 u53 53),(R Z6791 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4286 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z5057 u84 84) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2243,Z5796,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6948,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z654,(R (R (R Z4733 u76 76) u78 78) u84 84),Z654,Z654⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5200 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2432,Z6106,Z2432,Z2432⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩,⟨⟨Z864,(R Z4835 u76 76),Z864,Z864⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5371 u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2620,Z6522,Z2620,Z2620⟩,⟨Z3729,Z7440,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R Z7472 u116 116),(R u1 Z7 1)⟩,⟨Z897,(R Z4857 u76 76),Z897,Z897⟩,⟨(R Z1897 u53 53),(R Z5376 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2635,(R Z6554 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4044 u76 76),(R Z7645 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4941 u78 78) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5607,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2854 117),Z6797,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4306 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1389 91),(R Z5067 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2252,Z5804,Z2252,Z2252⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4741 u76 76) u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1666 1),(R Z5206 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,Z6126,Z2438,Z2438⟩,⟨Z3441,(R Z7168 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7513,(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R Z4875 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1954 104),(R Z5395 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2670,(R Z6646 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R Z297 u78 78),(R Z4082 u78 78),Z7715,(R Z297 u78 78)⟩,⟨Z1182,(R Z4973 u78 78),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z5641,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2885,Z6830,Z2885,Z2885⟩⟩,⟨⟨Z466,Z4418,Z466,Z466⟩,⟨(R Z1499 u125 125),(R Z5102 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2279 100),Z5836,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7031,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4761 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u36 36),Z5274,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6238,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3517,Z7223,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7565,(R u1 Z45 1)⟩,⟨Z1044,(R Z4896 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5512,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2758 117),(R Z6729 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4154 u84 84),(R Z7755 u28 28),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5011 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z5745,Z2207,Z2207⟩,⟨(R u121 Z2952 121),(R Z6879 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4586,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1574 u27 27),(R Z5150 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2342 u125 125),Z5868,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7069,Z3328,Z3328⟩⟩,⟨⟨Z780,(R Z4783 u76 76),Z780,Z780⟩,⟨Z1758,Z5305,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z6362 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7290 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3974 u76 76) u78 78),Z7598,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z4920 u78 78) u84 84),Z1103,Z1103⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5553,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 Z2816 126),Z6760,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4226,Z7827,(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5037 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R u91 Z1597 91),(R Z5181 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2409,Z6030,Z2409,Z2409⟩,⟨Z3382,Z7098,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R Z4817 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5343 u90 90),Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),Z6450,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3663,Z7384,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7484 u116 116),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z4861 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),(R Z5381 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2656,Z6574,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4054 u78 78),Z7667,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4945 u78 78) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5617,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2858,Z6806,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),Z4370,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R (R Z5074 u84 84) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2261,Z5809,Z2261,Z2261⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6980 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4745 u76 76) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5227,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6142,Z2444,Z2444⟩,⟨Z3447,Z7199,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R Z7520 u116 116),(R u65 Z33 65)⟩,⟨Z973,(R Z4881 u76 76),Z973,Z973⟩,⟨Z1960,(R Z5400 u90 90),Z1960,Z1960⟩,⟨Z2677,(R Z6666 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),(R Z4103 u78 78),Z7727,(R u7 Z306 7)⟩,⟨Z1200,(R Z4978 u78 78),Z1200,Z1200⟩,⟨Z2177,Z5646,Z2177,Z2177⟩,⟨(R u104 Z2914 104),(R Z6837 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4448,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5112 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨(R (R Z3259 u125 125) u128 128),Z7038,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4766 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1740 100),Z5279,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u104 Z2485 104),Z6278,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7581,(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R Z4903 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5518,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6734,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4170 u84 84),(R Z7765 u28 28),(R u71 Z329 71)⟩,⟨(R Z1233 u84 84),(R Z5016 u78 78),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2214,Z5755,Z2214,Z2214⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨(R u91 Z1580 91),(R Z5155 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2347 u125 125),Z5962,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z7079,Z3351,Z3351⟩⟩,⟨⟨Z784,(R (R Z4789 u76 76) u90 90),Z784,Z784⟩,⟨Z1782,(R Z5329 u90 90),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,Z7303,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u76 76) u90 90),Z7615,Z141⟩,⟨Z1115,(R Z4926 u78 78),Z1115,Z1115⟩,⟨(R u104 Z2072 104),Z5564,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2831,Z6766,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z365 71),(R Z4262 u90 90),(R Z7832 u116 116),(R u71 Z365 71)⟩,⟨(R u91 Z1373 91),(R Z5045 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2236,Z5786,Z2236,Z2236⟩,⟨(R u121 Z3046 121),Z6913,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z641,Z4692,Z641,Z641⟩,⟨Z1614,(R Z5186 u84 84),Z1614,Z1614⟩,⟨Z2423,(R Z6062 u28 28),Z2423,Z2423⟩,⟨Z3388,Z7114,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),(R Z4823 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5347 u90 90),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2607 u116 116),(R Z6486 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3708,Z7402,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨Z917,(R Z4866 u76 76),Z917,Z917⟩,⟨Z1919,(R Z5385 u90 90),Z1919,Z1919⟩,⟨(R Z2660 u116 116),Z6602,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z268,(R (R Z4060 u78 78) u90 90),(R Z7683 u116 116),Z268⟩,⟨(R u71 Z1163 71),(R (R Z4950 u78 78) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z5627,Z2131,Z2131⟩,⟨(R u117 Z2863 117),Z6811,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z440,Z4390,Z440,Z440⟩,⟨(R u30 Z1450 30),(R (R Z5079 u84 84) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2267 u36 36),Z5816,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3204 126),(R Z6997 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4750 u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5239,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2450,Z6166,Z2450,Z2450⟩,⟨Z3472,Z7208,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7536,(R u1 Z37 1)⟩,⟨Z980,(R Z4886 u76 76),Z980,Z980⟩,⟨(R u104 Z1966 104),(R Z5406 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2689 u36 36),(R Z6702 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),(R Z7732 u116 116),(R u7 Z316 7)⟩,⟨Z1207,(R Z4983 u78 78),Z1207,Z1207⟩,⟨Z2186,Z5715,Z2186,Z2186⟩,⟨(R u57 Z2940 57),(R Z6845 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z497,Z4554,Z497,Z497⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5120 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5854,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩,⟨⟨Z765,(R Z4771 u76 76),Z765,Z765⟩,⟨(R u100 Z1749 100),Z5292,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2493,(R Z6310 u28 28),Z2493,Z2493⟩,⟨Z3548,Z7272,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7588 u28 28),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R (R Z4908 u78 78) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),Z5539,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6741,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4182 u84 84),Z7781,(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5021 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,Z5767,Z2220,Z2220⟩,⟨(R (R u121 Z2964 121) u125 125),Z6889,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z555,Z4622,Z555,Z555⟩,⟨(R u91 Z1584 91),(R Z5163 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2386 126),(R Z5990 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R Z7085 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4793 u76 76) u90 90),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1790 u36 36),(R Z5333 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6398,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7325,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3998 u76 76),Z7627,(R Z163 u36 36)⟩,⟨(R Z1126 u94 94),(R Z4930 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2076 104),Z5576,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2843,Z6786,Z2843,Z2843⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4276 u90 90),(R Z7851 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1378 91),(R Z5054 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z5791,Z2240,Z2240⟩,⟨(R u121 Z3056 121),(R Z6936 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4724,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1640,(R Z5197 u90 90),Z1640,Z1640⟩,⟨Z2428,Z6086,Z2428,Z2428⟩,⟨Z3415,(R Z7129 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),(R Z4831 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5364 u90 90),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2612 u116 116),Z6506,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3719,Z7416,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z7501,(R u65 Z23 65)⟩,⟨Z940,(R Z4870 u76 76),Z940,Z940⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5390 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2664 u116 116),Z6626,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,(R Z4068 u78 78),(R Z7693 u28 28),Z292⟩,⟨(R u71 Z1171 71),(R Z4969 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨Z2868,(R Z6816 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z456,Z4402,Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5083 u84 84) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2271,Z5822,Z2271,Z2271⟩,⟨Z3211,Z7016,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4755 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5245,Z1712,Z1712⟩,⟨Z2454,(R Z6194 u28 28),Z2454,Z2454⟩,⟨Z3503,Z7214,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7551,(R u1 Z41 1)⟩,⟨Z989,(R Z4891 u76 76),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5411 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2749 117),Z6720,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4138 u84 84),(R Z7748 u28 28),(R u71 Z320 71)⟩,⟨Z1222,(R Z4988 u78 78),Z1222,Z1222⟩,⟨Z2194,Z5738,Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4566,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1555,(R Z5125 u84 84),Z1555,Z1555⟩,⟨Z2330,Z5861,Z2330,Z2330⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩,⟨⟨Z774,(R Z4778 u76 76),Z774,Z774⟩,⟨(R u100 Z1753 100),Z5300,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,Z6338,Z2507,Z2507⟩,⟨Z3569,Z7280,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z7593 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4915 u78 78) u84 84),Z1079,Z1079⟩,⟨(R u104 Z2059 104),Z5546,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z2809 126),Z6749,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4188 u84 84),Z7814,(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5029 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z5772,Z2225,Z2225⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨Z564,Z4650,Z564,Z564⟩,⟨Z1589,(R Z5173 u84 84),Z1589,Z1589⟩,⟨Z2401,Z6006,Z2401,Z2401⟩,⟨Z3375,Z7094,Z3375,Z3375⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4798 u76 76) u90 90),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u100 Z1796 100),(R Z5338 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6422,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3647,(R Z7358 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4014 u76 76),Z7631,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z4935 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5584,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2850,Z6793,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),(R Z4292 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1385 91),(R Z5059 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2245,Z5799,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6955,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4734 u76 76) u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5201 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2433,Z6110,Z2433,Z2433⟩,⟨Z3425,Z7155,Z3425,Z3425⟩⟩,⟨⟨Z875,(R Z4837 u76 76),Z875,Z875⟩,⟨Z1871,(R Z5372 u90 90),Z1871,Z1871⟩,⟨Z2623,(R Z6526 u116 116),Z2623,Z2623⟩,⟨Z3732,(R Z7449 u28 28),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33269 ok33269)
