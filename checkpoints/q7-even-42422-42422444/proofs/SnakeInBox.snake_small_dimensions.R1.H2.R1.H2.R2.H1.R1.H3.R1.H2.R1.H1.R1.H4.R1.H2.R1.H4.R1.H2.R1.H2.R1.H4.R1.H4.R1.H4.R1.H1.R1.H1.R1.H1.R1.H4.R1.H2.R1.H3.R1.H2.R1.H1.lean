import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s42187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (node (lf 99740291179273090748661770) (lf 954865381221548084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 9150621011627589025888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 1035913683047710748) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085573325) (lf 7527109351664846848054) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 6124985642184786214924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1466515) (lf 112159246352436) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 112155286732840) (lf 12550856883) (lf 12550856883)) (node (lf 1761493) (lf 8855464078357723643962) (lf 1761493) (lf 1761493)) (node (lf 17114783975) (lf 101165136642070) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 1144034160575987723) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672799) (lf 1144042956669141032) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101206689) (lf 9150548943038434689100) (lf 15101206689) (lf 15101206689)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 8486466127796380549144) (lf 30239321546787) (lf 30239321546787)) (node (lf 1053962173398212802) (lf 16643981364) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257893) (lf 9372063008604333998182) (lf 15638257893) (lf 15638257893))) (node (node (lf 139275) (lf 3187075) (lf 139275) (lf 139275)) (node (lf 96768634470564) (lf 8486340029205837201436) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 139650191573046) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 828752500785184780) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 13690830855) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091763) (lf 1008908577555300392) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867253227672) (lf 117661971955796) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089087) (lf 855785095008075808) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 8412417942723020161048) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 9371765739143089799212) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 9150566961834990714964) (lf 15772475619) (lf 15772475619)) (node (lf 3326241) (lf 936857586492899398) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9371972893730832941080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1026938369496236084) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962027) (lf 6051252706886319079432) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8634031075386093895708) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 8634085132875273601078) (lf 186922681647172) (lf 186922681647172)) (node (lf 132506789224625) (lf 7453376395475658784780) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517438318590189256710) (lf 15301640203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 17046683688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034719) (lf 139652339056726) (lf 53332690034719) (lf 53332690034719)) (node (lf 2089201) (lf 8560081973902582349860) (lf 2089201) (lf 2089201))) (node (node (lf 53328528793625) (lf 1143997876691861528) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940565911115702276) (lf 9371864818334892130348) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15571132580) (lf 9150566962934502342742) (lf 15571132580) (lf 15571132580)) (node (lf 3178801) (lf 8781650089261079969866) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1144000075715117084) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1117015860944044084) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 891813890416492552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 1105960) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 8486529180390187106332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134471) (lf 128655343566906) (lf 14430134471) (lf 14430134471)) (node (lf 135255098540210) (lf 999900282278887444) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1261025489527685140) (lf 963886874261880843) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911276715) (lf 1144034160575987752) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699579599) (lf 131956697071716) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1143997876691959832) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 9150611975841031946284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 8855446081551400173658) (lf 135805324288167) (lf 135805324288167)) (lf 3178813)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 8486421091800106762264) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206509478091) (lf 1026922976333217844) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243881) (lf 9371999954911015813216) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703019) (lf 100066027552796) (lf 3288703019) (lf 3288703019)) (node (lf 16174948557) (lf 8412553067204515938358) (lf 16174948557) (lf 16174948557)) (node (lf 131407411994831) (lf 7010429357724455305228) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46731190509587) (lf 128651921014836) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824083) (lf 123151745187880) (lf 12550824083) (lf 12550824083)) (node (lf 15101255833) (lf 9150666026733141884986) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 1044936278686892054) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 1080987064931844192) (lf 12416393353) (lf 12416393353)) (node (lf 96114251522628260181950494) (lf 11543150636) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 8855464088253328293964) (lf 6913040483) (lf 6913040483)) (node (lf 3178773) (lf 104465953226814) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 8265123213309972791320) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 1008918473160097844) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016101) (lf 5460866824533992112136) (lf 16712016101) (lf 16712016101))) (node (node (lf 253963) (lf 3383707) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8486457137089800208438) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 828755799320117260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848893111279762) (lf 14228185172) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091735) (lf 1080966172666970152) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221820584010) (lf 126458065109076) (lf 190221820584010) (lf 190221820584010)) (node (lf 1720444884563509310) (lf 999900283084193824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805813397) (lf 774702701744554008) (lf 10805813397) (lf 10805813397)) (node (lf 15235342531) (lf 112161729380396) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8855464092651374805076) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 936859785516154954) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9150638986443679940632) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1117010363385823284) (lf 5302214727) (lf 5302214727)) (node (lf 130857656139946) (lf 6493992579054663139336) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957261) (lf 963853888912556043) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8265105201110486532124) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 8855464076158700388406) (lf 14295916693) (lf 14295916693)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931))) (node (node (lf 118209782161559) (lf 15704580202) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 128657491050586) (lf 69825498701903) (lf 69825498701903)) (node (lf 1974497) (lf 936849888569327652) (lf 1974497) (lf 1974497))) (node (node (lf 87046200935750735069642768) (lf 7895981166252251250712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027664488512300269574) (lf 9371909854331165917228) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273252903) (lf 9150593984532266614870) (lf 57731273252903) (lf 57731273252903)) (lf 3326257))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218878664867) (lf 8043555121041219354652) (lf 96218878664867) (lf 96218878664867)) (node (lf 8781650092566125297862) (lf 1117018059967332404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324271) (lf 1044936277747367944) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 116557292929064) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 9371981903129110954012) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038103) (lf 8265060181606887161914) (lf 14967038103) (lf 14967038103)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 1035944471588290644) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454634) (lf 1117015860944044072) (lf 104466155454634) (lf 104466155454634)) (node (lf 1144037465621446862) (lf 131956831289446) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913))) (node (node (lf 6644097059) (lf 8264979098121896673304) (lf 6644097059) (lf 6644097059)) (node (lf 1908935) (lf 9150666019036560490540) (lf 1908935) (lf 1908935)) (node (lf 127008828350631) (lf 8855473103149164445786) (lf 127008828350631) (lf 127008828350631)) (lf 3244351)))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 9371864807339775852568) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 14227767348) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500738601) (lf 9150621013826612281444) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703013) (lf 8633895967397272535068) (lf 3288703013) (lf 3288703013)) (node (lf 132505178579089) (lf 117659958689846) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 7674512144379207122956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 12214255623) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 136347495333928) (lf 3557072917) (lf 3557072917)) (node (lf 1843413) (lf 119860458373196) (lf 1843413) (lf 1843413)) (node (lf 206716307161192) (lf 8781587010278994346006) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698373277) (lf 1053967664244621323) (lf 14698373277) (lf 14698373277)) (node (lf 140200551833775) (lf 1026915279751774252) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181492323) (lf 9150621000632472748108) (lf 7181492323) (lf 7181492323)) (node (lf 3227927) (lf 999903583229689918) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 9150566928849641881624) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495237412451287052) (lf 963886874261880884) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 7674476113383164837896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 125354795368476) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 8855401025763917086774) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792259289136) (lf 8781415867995595816972) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1237015) (lf 14362001419) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 14362001448) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070931) (lf 139652204838996) (lf 14967070931) (lf 14967070931)) (node (lf 17114718431) (lf 6494001601647080685604) (lf 17114718431) (lf 17114718431))) (node (node (lf 87971467526284) (lf 954846689523728408) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 123156845821996) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727339044) (lf 9150621005030519259220) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457321) (lf 1044949475108126800) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 85765396955164) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 1035947767908483124) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1143997876691730439) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 8265123215508996046876) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 9372062982216054931510) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987))) (node (node (lf 7896026202252887867526) (lf 16644104312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136351858475160) (lf 1053958868151468072) (lf 136351858475160) (lf 136351858475160)) (node (lf 105784551419033653416149022) (lf 125359358771296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 7674737337554715590692) (lf 3195139) (lf 3195139))) (node (node (lf 123705863938201) (lf 819738698689445912) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 8855419034664868462636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 9371981935014948159574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717))) (node (node (node (lf 10268778629) (lf 3457387) (lf 10268778629) (lf 10268778629)) (node (lf 129204227498147) (lf 8855211860285916020764) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192781) (lf 1144040757645852724) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 8191246156226359771144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 139646432772103) (lf 5570224147) (lf 5570224147)) (node (lf 1080961229026328720) (lf 11543085096) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631495) (lf 8265105217603160948794) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 8781370837496880168982) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349911) (lf 1053959967663112203) (lf 101715631349911) (lf 101715631349911)) (node (lf 434221) (lf 1080989262411497512) (lf 434221) (lf 434221)) (node (lf 193520556818512) (lf 136355146301546) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 116558433779736) (lf 15235063971) (lf 15235063971)) (node (lf 1712265) (lf 963870381587218484) (lf 1712265) (lf 1712265)) (node (lf 135805189808295) (lf 9150666044325327929434) (lf 135805189808295) (lf 135805189808295)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 9371900836136794882072) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300482) (lf 15301640244) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13282196226605860044840) (lf 9372026978707803340900) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390292621) (lf 7822257242551085383708) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 126456051843126) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 828744804203675660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 1080963973643681803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 1116992771199516712) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711852185) (lf 128656551526476) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 7674593220167616217120) (lf 2040055) (lf 2040055))) (node (node (lf 14631256220) (lf 1144046255204073483) (lf 14631256220) (lf 14631256220)) (node (lf 139650796011694) (lf 1116987273641361452) (lf 139650796011694) (lf 139650796011694)) (node (lf 15504023779) (lf 8265105231896812109908) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 114361557975108) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 9371954879332323426328) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260748) (lf 1080980466318344244) (lf 114362968260748) (lf 114362968260748)) (node (lf 1630363545428901930) (lf 828744803935240200) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 83565568262155) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 136349911810076) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 8855419040162426601526) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 909828289194442764) (lf 16175194289) (lf 16175194289))) (node (node (lf 47830836371475) (lf 15033491552) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 15435874344) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 126458199326806) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 8560036937906308562980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 1026904284635398168) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 131952938975276) (lf 55531042021381) (lf 55531042021381)) (node (lf 15571132642) (lf 8265123247394833252438) (lf 15571132642) (lf 15571132642)) (node (lf 3244331) (lf 1071984267011932264) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 1008892084880736284) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966989007) (lf 1144034160575987764) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929839) (lf 828759097586614280) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715085) (lf 10469212171) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688745) (lf 8486511165991677591580) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 119859250413626) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 981896874993221643) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 1144031961552699432) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 136354475212896) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 8560081975002093977638) (lf 3350935) (lf 3350935))) (node (node (lf 123156108116120) (lf 1026904284635496472) (lf 123156108116120) (lf 123156108116120)) (node (lf 15503843527) (lf 8486511174787770613804) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643239) (lf 9372062999808240975958) (lf 128108608643239) (lf 128108608643239)) (lf 3408183))) (node (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 963856087936040988) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716465226540220432) (lf 1117024657037197364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090855) (lf 8781695088973470040072) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161191059) (lf 100064618266676) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1080958476085461032) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 8412724206189379584058) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 8191102048734865047574) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 1026940568519524363) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1080990361923141672) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 139654620758136) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 8191264189316566958122) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 125354526933016) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1080963973643681844) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 8855464099248444571744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 963872580610506804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 9371981940512506298464) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 1053928081825628188) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 132505178595533) (lf 7822257256844736544822) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058031) (lf 6272559594774731063308) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1728659) (lf 119855827861556) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 116553870114856) (lf 12282388643) (lf 12282388643)) (node (lf 16711868629) (lf 9371972912422530613306) (lf 16711868629) (lf 16711868629)) (node (lf 17114783959) (lf 891813891356016662) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715631349897) (lf 1035951068658057312) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732412989545260630046) (lf 1117024657037197352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843361) (lf 9150566957436944203852) (lf 1843361) (lf 1843361)) (node (lf 3260687) (lf 999900284157935664) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 8634040080386325397528) (lf 56627600613411) (lf 56627600613411)) (node (lf 1679437) (lf 17046683700) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 9150666053121420951658) (lf 16175145191) (lf 16175145191))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 8855274910680699322396) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839151171) (lf 8265060179407863906358) (lf 5839151171) (lf 5839151171)) (node (lf 62129856913489) (lf 828753600296828940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 13691314252) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 1026922976333217832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 119860995244116) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 101165807730720) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830101) (lf 8486204919017992585240) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 102266124582956) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 8412724220483030745172) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 999907981276201030) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 8634112137980363456536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1035945568885194804) (lf 5436465223) (lf 5436465223)) (node (lf 131407411765419) (lf 828750301493461000) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1140957193) (lf 10200743947) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8855392004271011168284) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 8855446061760190873654) (lf 186922681647124) (lf 186922681647124)) (node (lf 16174948529) (lf 8191246158425383026700) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546408279848181766) (lf 15436144742) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 981896874993221672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 123159932829786) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089185) (lf 855785095276511268) (lf 2089185) (lf 2089185))) (node (node (lf 53328528777241) (lf 774702702281457688) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 9371900847131911159852) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8412724221582542372950) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 8781650092559614853200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666164741) (lf 3424615) (lf 22541666164741) (lf 22541666164741)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1144037459110920244) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 909828288926007304) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940553) (lf 327691) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 8634103132980131954716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134423) (lf 131953878499386) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 1044936278552674324) (lf 2023543) (lf 2023543))) (node (node (lf 1261021641035644936) (lf 981901273039798283) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819325107) (lf 1026943867054456872) (lf 12819325107) (lf 12819325107)) (node (lf 1008928926708973774) (lf 136354743648356) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 100065759117336) (lf 2885984291) (lf 2885984291)) (node (lf 1712327) (lf 9371972904725949218860) (lf 1712327) (lf 1712327)) (node (lf 128108608413863) (lf 9150593986731289870426) (lf 128108608413863) (lf 128108608413863)) (lf 3309885)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 8633995044390051610648) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1035930175722176564) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500754985) (lf 9372026976508780085344) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 9150422830154240180278) (lf 14027432081) (lf 14027432081)) (node (lf 131407411994799) (lf 666609715228344332) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004497941) (lf 139647037456436) (lf 29139004497941) (lf 29139004497941)) (node (lf 837769598262853778) (lf 125351036878888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2040023) (lf 9372026955618059157562) (lf 2040023) (lf 2040023)) (node (lf 16577650871) (lf 1071957876451164182) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 1080987063388209163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911309487) (lf 954857684640104492) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 9150611993433217990732) (lf 7181475939) (lf 7181475939)) (node (lf 3227925) (lf 891817192172601406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 8412697165899917639704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1026932871938015284) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 828739306377019400) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 117658213859356) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8265105215404137693238) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138960) (lf 7010528436916257636364) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954846693886673028) (lf 14227767307) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505339063) (lf 1116994970222805032) (lf 135802505339063) (lf 135802505339063)) (node (lf 190221619183690) (lf 128657088397396) (lf 190221619183690) (lf 190221619183690)) (node (lf 1720444884026638398) (lf 1044936279357980704) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805813389) (lf 83566373699608) (lf 10805813389) (lf 10805813389)) (node (lf 14161633475) (lf 116559775957036) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 9150611997831264501844) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 999910180299456586) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 9371999915328597213208) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 1144031961552699444) (lf 6375989323) (lf 6375989323)) (node (lf 130857655943338) (lf 828752500516749320) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214731785) (lf 981868290710913048) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8412679153700431380508) (lf 16040452267) (lf 16040452267)) (node (lf 14295908500) (lf 9371981917422762115126) (lf 14295908500) (lf 14295908500)) (node (lf 974899) (lf 8781650055176219508748) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 15704342539) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297241) (lf 1144026463994478632) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701855) (lf 131956025983066) (lf 69825498701855) (lf 69825498701855)) (node (lf 139654621692128) (lf 999900283352629284) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10625756950164884652048) (lf 8412490000317058220056) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 8265123224305089069100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 8634103164865969160278) (lf 56631493189671) (lf 56631493189671)) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 3359083) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082665643) (lf 8264916049926136627228) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1144039658134208564) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 1071957875511640072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638256168252833928) (lf 126452897726504) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 8855491083462813499420) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650887) (lf 8855392020763685584954) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 8191264177221939052564) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 1080980466318344203) (lf 101715094462613) (lf 101715094462613)) (node (lf 483381) (lf 1144037459110920232) (lf 483381) (lf 483381)) (node (lf 1144036915530088654) (lf 136354877866086) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260681) (lf 8191246172719034187814) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 8412553050711841521688) (lf 11208532131) (lf 11208532131)) (node (lf 1630345) (lf 9372026947921477763116) (lf 1630345) (lf 1630345)) (node (lf 135805726941383) (lf 9150621008329054142554) (lf 135805726941383) (lf 135805726941383)) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 8412670144302153367576) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 14362001460) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642281) (lf 8855491123045232099428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093893) (lf 3375481) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 9150404801462079504412) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 119858981978166) (lf 16175079633) (lf 16175079633)) (node (lf 140203773452463) (lf 8191020978444014092300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509573) (lf 12214919222) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387137825643986964) (lf 139646432870440) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101239449) (lf 123158993305676) (lf 15101239449) (lf 15101239449)) (node (lf 206716307161192) (lf 8781695096670051434518) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698373267) (lf 1080989262411497483) (lf 14698373267) (lf 14698373267)) (node (lf 105015844192430) (lf 1035922479140732972) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913024067) (lf 9150666036628746534988) (lf 6913024067) (lf 6913024067)) (node (lf 3277079) (lf 1044939579503476798) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9371927857734559154200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1008922871206674484) (lf 114912724082829) (lf 114912724082829)) (node (lf 58830516477995) (lf 828743704423596040) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 9060024331) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 126454307012636) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 9150548930943806783542) (lf 14430134467) (lf 14430134467)) (node (lf 16175194345) (lf 828759097855049740) (lf 16175194345) (lf 16175194345))) (node (node (lf 30238650343447) (lf 14630469639) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 14630469672) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070923) (lf 119861129461846) (lf 14967070923) (lf 14967070923)) (node (lf 17114718399) (lf 828753601907441700) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214846487) (lf 963853888912687128) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 125355869110316) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 9371981933915436531796) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522857) (lf 1071971072872398928) (lf 3522857) (lf 3522857)))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 837755296490520604) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1053962166686400564) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 7305658325498614562824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 85764591550471) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 8486484144393913319452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907527) (lf 112162668904506) (lf 65427317907527) (lf 65427317907527)) (node (lf 1666396739890462770) (lf 8191075026037589147668) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 963870386017198214) (lf 16643981323) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 136351858475160) (lf 1144030862041055272) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424664121374) (lf 126458870415456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 828755801064947750) (lf 3227907) (lf 3227907))) (node (node (lf 123705863938193) (lf 10200973336) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893165251) (lf 9150566939844758159404) (lf 13893165251) (lf 13893165251)) (node (lf 108203214755541699262988326) (lf 9371999949413457674326) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506485))) (node (node (node (lf 10268844169) (lf 3506539) (lf 10268844169) (lf 10268844169)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395921) (lf 1080992560946430004) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567638062) (lf 8560181037701221892104) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 11543085063) (lf 10134659219) (lf 10134659219)) (node (lf 131953275027600) (lf 1008900880973791272) (lf 131953275027600) (lf 131953275027600)) (node (lf 122609976631447) (lf 8412679170193105797178) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1144031961552699403) (lf 10805780631) (lf 10805780631)) (node (lf 434205) (lf 1117018059967332392) (lf 434205) (lf 434205)) (node (lf 193520556818464) (lf 139653681234026) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195149) (lf 855785095679164458) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 117657945423896) (lf 11476983971) (lf 11476983971)) (node (lf 15638077577) (lf 981884780365135924) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266394310) (lf 9372026973210245202010) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 8043744270026546003992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576194228418) (lf 15435874356) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13282196226605860028456) (lf 9150639029324633423974) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 918820095555379332) (lf 3473785) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95119232770189) (lf 7896044218846057807900) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 128655075131446) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 7453160222693544607756) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578662) (lf 12482723880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040033) (lf 131955086458956) (lf 2040033) (lf 2040033)) (node (lf 2040041) (lf 8191102054232423186464) (lf 2040041) (lf 2040041))) (node (node (lf 119859250954386) (lf 6715317487938654404632) (lf 119859250954386) (lf 119859250954386)) (node (lf 1144019321196298414) (lf 1144008871808237612) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772459235) (lf 8855401042256591503444) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 122058139484228) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8486529178191163850776) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758972044) (lf 1117009263874179124) (lf 13758972044) (lf 13758972044)) (node (lf 1630361895557480490) (lf 7305586267904576503816) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 83571943833624) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 139648446742556) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 9150566945342316298294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 936849886958714892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832446984211) (lf 15033171979) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322647) (lf 15704342568) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 128657222615126) (lf 53332690034775) (lf 53332690034775)) (node (lf 140203773386943) (lf 828755800930730020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596055) (lf 1035911484024356888) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 136350985551916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 127558718603428) (lf 8412697199984778100822) (lf 127558718603428) (lf 127558718603428)) (node (lf 3260715) (lf 8560289158177139441734) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929636) (lf 1053928081825529884) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040730831) (lf 1026943867054456884) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574823) (lf 8560081958509419560968) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 3489988615) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 8634085118581622439964) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 123157785346106) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 855785094202769428) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 1008918473160097803) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341803) (lf 1035947767908483112) (lf 4228341803) (lf 4228341803)) (node (lf 122610245099727) (lf 139653010145376) (lf 122610245099727) (lf 122610245099727)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 123156108116112) (lf 1053925882802372632) (lf 123156108116112) (lf 123156108116112)) (node (lf 15503909063) (lf 9150593961442522431532) (lf 15503909063) (lf 15503909063)) (node (lf 135805726957799) (lf 8412724223781565628506) (lf 135805726957799) (lf 135805726957799)) (lf 3424567))) (node (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 981870486713958428) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771728) (lf 1144046255204073524) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090831) (lf 5534689831825006821388) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237139) (lf 425991) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 1116987273641295912) (lf 3557187619) (lf 3557187619)) (node (lf 135804116066455) (lf 8486511182484352008250) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 828755799991205910) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 1035947770123173978) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 1117019159478976552) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 8412670172889455689804) (lf 15101321377) (lf 15101321377)) (node (lf 3326221) (lf 8560289142783976652842) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 126454038577176) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1116992771199516724) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 9371972933313251541088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 7896125281440327368728) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 981886979388424244) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498665) (lf 8855491120846208843872) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1080949679992504348) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 7896044233139708969014) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 6493920523659648335884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 123154362794036) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 117653515960360) (lf 12282388627) (lf 12282388627)) (node (lf 14430150809) (lf 8855473085556978401338) (lf 14430150809) (lf 14430150809)) (node (lf 17114783927) (lf 936849887629803542) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780617) (lf 1053965467167572064) (lf 10805780617) (lf 10805780617)) (node (lf 11732696719070832476190) (lf 1144046255204073512) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101206689) (lf 9150593979034708475980) (lf 15101206689) (lf 15101206689)) (node (lf 3293455) (lf 1044936280431722544) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 9150548914451132366872) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 963882476215304244) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 9372063010803357253738) (lf 16712016103) (lf 16712016103))) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 95119165653132) (lf 9371783744745506291740) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151123) (lf 9150503894947532996662) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 7453232280287582666764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 702645114753925252) (lf 13690830859) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 1035930175722176552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 123159530176596) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640414) (lf 891813892027105312) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830093) (lf 8855139800492854706200) (lf 2214830093) (lf 2214830093)) (node (lf 13624729795) (lf 8412553061706957799468) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 8486529211176512684116) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 1044943977549987910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8855473066865280729112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1053959967663112244) (lf 6376005711) (lf 6376005711)) (node (lf 129207851638955) (lf 8191075019440519381000) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731789) (lf 963853888912556039) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 9150539909450900865052) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 9150593966940080570422) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085498367650955440) (lf 7674755338759085572108) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546408279781031942) (lf 15435874315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1035940071326973992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 125358956118106) (lf 69825498701911) (lf 69825498701911)) (node (lf 2040049) (lf 101166076166180) (lf 2040049) (lf 2040049))) (node (node (lf 53328528744465) (lf 6862963498122637312024) (lf 53328528744465) (lf 53328528744465)) (node (lf 56630687883331) (lf 8043744281021662281772) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 8486511197877514797142) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244337) (lf 8781695136252470034526) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 1035953265466703924) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833871) (lf 936849886690279432) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879587985) (lf 112155286634503) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 8855464061865049227292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967038151) (lf 136351925076026) (lf 14967038151) (lf 14967038151)) (node (lf 8523817079) (lf 1071957876316946452) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261025489527668744) (lf 1008922873824018516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819325099) (lf 1035951066443415592) (lf 12819325099) (lf 12819325099)) (node (lf 1144037465621479638) (lf 139653278580836) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 7822239225953552613400) (lf 2886000675) (lf 2886000675)) (node (lf 15638077639) (lf 8855473077860397006892) (lf 15638077639) (lf 15638077639)) (node (lf 131407143526599) (lf 8855464095949909688410) (lf 131407143526599) (lf 131407143526599)) (lf 3162431)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 55528894275589) (lf 8855355973274968883224) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206375243971) (lf 1080966172666970164) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642341) (lf 9372063005305799114848) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 8264961085922410414108) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353741) (lf 112162400469046) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 7305577262904345001996) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 139646432870411) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 126450682724392) (lf 3557187621) (lf 3557187621)) (node (lf 1761433) (lf 116561923440716) (lf 1761433) (lf 1761433)) (node (lf 9372063017957162926262) (lf 8191246163922941165590) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12550643859) (lf 1117015861950873696) (lf 12550643859) (lf 12550643859)) (node (lf 140200551866551) (lf 981879282806980652) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778806339) (lf 9371972922318135263308) (lf 6778806339) (lf 6778806339)) (node (lf 3162391) (lf 909831590682116158) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8486484142194890063896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104516) (lf 1080976068271767604) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1925227) (lf 630578719186059272) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 119857237147676) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8412679167994082541622) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662138928) (lf 7453250294686092181516) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954848892909928580) (lf 14362001415) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 13690830888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 131955623329876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17114783983) (lf 1071957877122252832) (lf 17114783983) (lf 17114783983))) (node (node (lf 10537312397) (lf 837753097467265048) (lf 10537312397) (lf 10537312397)) (node (lf 15235375299) (lf 117659287601196) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 9371972926716181774420) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 1044946176573243466) (lf 3309863) (lf 3309863)))) (node (node (node (lf 738671712145571973) (lf 3473761) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26940786663433) (lf 9150666008041444212760) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1008926169741606964) (lf 7449731147) (lf 7449731147)) (node (lf 129207784521898) (lf 8560027915313891016712) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288473609) (lf 1035911484024225799) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8634040082585348653084) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 9371999931821271629878) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091))) (node (node (lf 819738705199775878) (lf 16107233392) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416630936) (lf 981901273039798312) (lf 12416630936) (lf 12416630936)) (node (lf 69825364451415) (lf 136354072559706) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1044936279626416164) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884619280) (lf 8486276976612030644248) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736550504384708614) (lf 8486484153190006341676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808136231) (lf 9371972927815693402198) (lf 61029808136231) (lf 61029808136231)) (lf 3391797))) (node (node (node (lf 9740061028098951421958) (lf 3391851) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129204361732267) (lf 8412490002516081475612) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412365) (lf 1080990361923141684) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291503) (lf 909801896486141960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 128649974317063) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 9150666010240467468316) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430036119) (lf 9150539925943575281722) (lf 14430036119) (lf 14430036119)) (node (lf 8523800679) (lf 828750302432985110) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 1144030862041055243) (lf 10268893333) (lf 10268893333)) (node (lf 483373) (lf 1035953265466703912) (lf 483373) (lf 483373)) (node (lf 1843297) (lf 139653412798566) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 8560289140584953397286) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 8486340027006813945880) (lf 11476967587) (lf 11476967587)) (node (lf 15637995657) (lf 12214255668) (lf 15637995657) (lf 15637995657)) (node (lf 135805726941351) (lf 9371981937213971415130) (lf 135805726941351) (lf 135805726941351)) (lf 3309887)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8634031073187070640152) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 14630469684) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 9371999957110039068772) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702989) (lf 102265050841116) (lf 3288702989) (lf 3288702989)) (node (lf 16174948497) (lf 123157516910646) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 8559955859918876213260) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801187861) (lf 12214255627) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 12214255656) (lf 1499191) (lf 1499191)) (node (lf 2040021) (lf 125358016593996) (lf 2040021) (lf 2040021)) (node (lf 25233924214) (lf 828752502127362080) (lf 25233924214) (lf 25233924214))) (node (node (lf 12483526802) (lf 1080992560946429963) (lf 12483526802) (lf 12483526802)) (node (lf 139650796044470) (lf 1053936877918650412) (lf 139650796044470) (lf 139650796044470)) (node (lf 6913024035) (lf 9372062994310682837068) (lf 6913024035) (lf 6913024035)) (node (lf 3293463) (lf 1071961177267748926) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 8412724187497681911832) (lf 100617059360931) (lf 100617059360931)) (node (lf 13960323274) (lf 1026937269984591924) (lf 13960323274) (lf 13960323274)) (node (lf 1630363545429098570) (lf 8191020976244990836744) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 1105931) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 128653330300956) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 9371909859828724056118) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 855785093665898508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47830836387863) (lf 14630838362) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 15033172008) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569931) (lf 123159664394326) (lf 14698569931) (lf 14698569931)) (node (lf 17114587327) (lf 7305658340891777351716) (lf 17114587327) (lf 17114587327))) (node (node (lf 4228128799) (lf 981868287690604568) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 126455380754476) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 9150666041026793046100) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162411) (lf 1044957171689521246) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 10469310492) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448523) (lf 1080983764853276724) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574827) (lf 8191102041038283653128) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436219409) (lf 837755296490422279) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8634058096983858167836) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 116560715481146) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 17046757502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475160) (lf 1053959967663112232) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424395685918) (lf 128657893703776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619))) (node (node (lf 88521156264080) (lf 981868287690702872) (lf 88521156264080) (lf 88521156264080)) (node (lf 14430036163) (lf 9371927868729675431980) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777123) (lf 9150666042126304673878) (lf 131407277777123) (lf 131407277777123)) (lf 3522869))) (node (node (node (lf 684626317392527492) (lf 3162479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649251) (lf 819740897712701468) (lf 102816082649251) (lf 102816082649251)) (node (lf 62128917192721) (lf 1117021358502264884) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332299202606) (lf 7674755336560062316552) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220755) (lf 11543830572) (lf 1220755) (lf 1220755)) (node (lf 131953275011216) (lf 1026915279751708712) (lf 131953275011216) (lf 131953275011216)) (node (lf 118211661586583) (lf 9150548933142830039098) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 7674584207470803320854) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462601) (lf 1008926172358901850) (lf 101715094462601) (lf 101715094462601)) (node (lf 368669) (lf 1144039658134208552) (lf 368669) (lf 368669)) (node (lf 193520556703776) (lf 136355548954736) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244301) (lf 999900283755282474) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (node (lf 1908873) (lf 1008906378532012084) (lf 1908873) (lf 1908873)) (node (lf 9076870068535266394278) (lf 9372063002007264231514) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 8265105198911463276568) (lf 125355869642884) (lf 125355869642884)) (node (lf 1053962173398221003) (lf 15704342580) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789404901) (lf 9371999958209550696550) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 8043618171436002656284) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 131953610063926) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 828750301761896460) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525670547) (lf 12483354682) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 954865381221548072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843353) (lf 136353133035596) (lf 1843353) (lf 1843353)) (node (lf 2039993) (lf 828755800662294560) (lf 2039993) (lf 2039993))) (node (node (lf 14631256210) (lf 6862891440528599253016) (lf 14631256210) (lf 14631256210)) (node (lf 1597507) (lf 100067101294636) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 9150548947436481200212) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 127555697705028) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 8634103130781108699160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13960323212) (lf 981902372551442484) (lf 13960323212) (lf 13960323212)) (node (lf 13355938164155175485482) (lf 8191029983444245594120) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 819738704125280280) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8412670146501176623132) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8412724203990356328502) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 1044936278015803404) (lf 16175145169) (lf 16175145169))) (node (node (lf 47832447049751) (lf 15301640199) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 16107044904) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034767) (lf 131955757547606) (lf 53332690034767) (lf 53332690034767)) (node (lf 1148553160883421374) (lf 828759099465662500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375858207) (lf 1053925882802274328) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 139649520484396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127558718603428) (lf 8486484176279750525014) (lf 127558718603428) (lf 127558718603428)) (node (lf 3309867) (lf 8781650087062056714310) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 10920940888539839889416) (lf 1080949679992406044) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13893198023) (lf 1053965465221333044) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897103) (lf 855785093397463048) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940557) (lf 100059182333963) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 9150593952646429409308) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248573974) (lf 125356808634426) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859763) (lf 891813891221798932) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1053954470104891403) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115755) (lf 1080983764853276712) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202699612375) (lf 126459138850916) (lf 140202699612375) (lf 140202699612375)) (node (lf 3482023) (lf 101166210383910) (lf 3482023) (lf 3482023))) (node (node (lf 123156108083344) (lf 1080947480969248792) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023044291) (lf 9371954890327439704108) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 8486511200076538052698) (lf 131407277777095) (lf 131407277777095)) (lf 3522871))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 1008892084880834588) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396716473473078755344) (lf 1144050653250650164) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192090799) (lf 5903624713299868942348) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 1105972) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1144008871808172072) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 8634085135074296856634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 828759098526138390) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780629) (lf 1053962166686400523) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705567) (lf 1144040757645852712) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 8265105227498765598796) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 128653061865496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1144014369366392884) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870067985174806694) (lf 8634112177562782056544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 8412634115505134338072) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 1008908577555300404) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 9150639026026098540640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1144000075715215388) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 8264979114614571089974) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485287) (lf 828743704692031500) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 29138736029715) (lf 126452897726516) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824099) (lf 119852807651368) (lf 12550824099) (lf 12550824099)) (node (lf 1843415) (lf 9371999934020294885434) (lf 1843415) (lf 1843415)) (node (lf 16577781975) (lf 999900282413105174) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 1053965465221333003) (lf 12416458905) (lf 12416458905)) (node (lf 11732696719070564040734) (lf 819749693805723692) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 8486529206778466173004) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 9371909843336049639448) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921869) (lf 981896874993221684) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 9372063014101892137072) (lf 16175145189) (lf 16175145189))) (node (node (lf 647185) (lf 3359103) (lf 647185) (lf 647185)) (node (lf 96768634421388) (lf 112160655638556) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586579) (lf 8265096208204882935862) (lf 6107586579) (lf 6107586579)) (node (lf 62129856716849) (lf 8191102043237306908684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 1053944574500093992) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221820584018) (lf 125358553464916) (lf 190221820584018) (lf 190221820584018)) (node (lf 1720444884563640382) (lf 936849888300892192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946329101) (lf 9371648634557661675544) (lf 1946329101) (lf 1946329101)) (node (lf 14161600707) (lf 8486340038001930223660) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8634103163766457532500) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 9371981900930087698456) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1080981565829988404) (lf 7449747535) (lf 7449747535)) (node (lf 130857656139978) (lf 6125057697579801018376) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473613) (lf 963853892201398296) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8043744272225569259548) (lf 11745452199) (lf 11745452199)) (node (lf 186922681532436) (lf 8486529194683838267446) (lf 186922681532436) (lf 186922681532436)) (node (lf 974947) (lf 8191264172823892541452) (lf 974947) (lf 974947))) (node (node (lf 100615582834835) (lf 15704342535) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 1053954470104891432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001951) (lf 126458467762266) (lf 53332690001951) (lf 53332690001951)) (node (lf 2040033) (lf 891813892295540772) (lf 2040033) (lf 2040033))) (node (node (lf 10625473221738958618640) (lf 94568200896536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630687948871) (lf 8265105209906579554348) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 8855446079352376918102) (lf 61029942616103) (lf 61029942616103)) (lf 3309873))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 7895981168451274506268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1080989262411497524) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 999900281473581064) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027071633) (lf 116553870016519) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 8855473069064303984668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577716439) (lf 139650460008506) (lf 16577716439) (lf 16577716439)) (node (lf 8121147495) (lf 8191246162823429537812) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 1026937272333533268) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824107) (lf 1053965465221333032) (lf 12550824107) (lf 12550824107)) (node (lf 1144037465621479630) (lf 128658296356966) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211529) (lf 1044936279760633894) (lf 3211529) (lf 3211529))) (node (node (lf 3422871587) (lf 102264782405656) (lf 3422871587) (lf 3422871587)) (node (lf 14027382921) (lf 9371999926323713490988) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526567) (lf 9371972930014716657754) (lf 131407143526567) (lf 131407143526567)) (lf 3211583)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 9150503878454858579992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314784459) (lf 13690830900) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454227497) (lf 8855473108646722584676) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 8412535038512355262492) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 116560447045686) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485231) (lf 7453151215494289850380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29138736029701) (lf 837769595309211702) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187605) (lf 131948911951912) (lf 3557187605) (lf 3557187605)) (node (lf 16711868569) (lf 117661435084876) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 8191291199919214952470) (lf 2039929) (lf 2039929))) (node (node (lf 14698127507) (lf 1144037459110920203) (lf 14698127507) (lf 14698127507)) (node (lf 140200551866543) (lf 1008900880973856812) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806307) (lf 8855473095452583051340) (lf 6778806307) (lf 6778806307)) (node (lf 3211543) (lf 936853188446388286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 8634058094784834912280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061920104460) (lf 1117004865827602484) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076801067) (lf 7453115184498247565320) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 123155772080156) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8486466144289054965814) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792661942320) (lf 8191120057635816423436) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954848893111279748) (lf 14362402902) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135802102669479) (lf 14227767336) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 136353669906516) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783935) (lf 8191246169420499304480) (lf 17114783935) (lf 17114783935))) (node (node (lf 88521223348365) (lf 10200875032) (lf 88521223348365) (lf 88521223348365)) (node (lf 1017928978064261315) (lf 119858310889516) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1603338648727339076) (lf 8855473099850629562452) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326247) (lf 999913478834339920) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 774704900767809564) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 1026940568519524404) (lf 6375989319) (lf 6375989319)) (node (lf 1071985919098699946) (lf 6494001586253917896712) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957257) (lf 1035911486239457304) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 9150548916650155622428) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 9150666024534118629430) (lf 52232641470535) (lf 52232641470535)) (node (lf 811059) (lf 8191029990041315360788) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 16107044875) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16644513974) (lf 1035944469373550632) (lf 16644513974) (lf 16644513974)) (node (lf 69825364418639) (lf 139652607492186) (lf 69825364418639) (lf 69825364418639)) (node (lf 3187075) (lf 1071957877390688292) (lf 3187075) (lf 3187075))) (node (node (lf 88521223381137) (lf 9371720692151699734552) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504854511622) (lf 8634058105779951190060) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798918) (lf 9150621006130030886998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565))) (node (node (node (lf 9731907717) (lf 3441003) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431523) (lf 8486276978811053899804) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192783) (lf 1117019159478976564) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 936823494653018120) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675923) (lf 131948911853579) (lf 1543675923) (lf 1543675923)) (node (lf 131953275027628) (lf 837764092583575592) (lf 131953275027628) (lf 131953275027628)) (node (lf 16577650839) (lf 9371900854828492554298) (lf 16577650839) (lf 16577650839)) (node (lf 8523800663) (lf 8191075027137100775446) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929289) (lf 1008923970718318603) (lf 88520954929289) (lf 88520954929289)) (node (lf 483357) (lf 1053967664244621352) (lf 483357) (lf 483357)) (node (lf 53332689952801) (lf 131957099724906) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 8781650069469870669862) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 112160387203096) (lf 12013838499) (lf 12013838499)) (node (lf 1908945) (lf 954863182198259764) (lf 1908945) (lf 1908945)) (node (lf 131407143297191) (lf 9371999951612480929882) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 8855392002071987912728) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 15033172020) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282160193960349040680) (lf 9150666049822886068324) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 7527109337371195686940) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906966672) (lf 125356540198966) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762366017710) (lf 8781316788803793485836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83417800140907063963435012) (lf 1008906381149601846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680279) (lf 1008906378532012072) (lf 34638307680279) (lf 34638307680279)) (node (lf 1745049) (lf 126457528238156) (lf 1745049) (lf 1745049)) (node (lf 25233924200) (lf 828753601639006240) (lf 25233924200) (lf 25233924200))) (node (node (lf 14631010450) (lf 1144042956669141003) (lf 14631010450) (lf 14631010450)) (node (lf 139650796044462) (lf 1080958476085526572) (lf 139650796044462) (lf 139650796044462)) (node (lf 7181459523) (lf 8043744303011894837332) (lf 7181459523) (lf 7181459523)) (node (lf 3326231) (lf 111063023042628) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427555) (lf 8634085116382599184408) (lf 127005338427555) (lf 127005338427555)) (node (lf 114362968260748) (lf 1035944469373550644) (lf 114362968260748) (lf 114362968260748)) (node (lf 1630363545429098538) (lf 6124994647185017716744) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 83571943735320) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 131951865233436) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 16175194321) (lf 101164465553420) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 14630469643) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 15301640232) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 125358687682646) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204310388959) (lf 8191102056431446442020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375612447) (lf 1008889885857480728) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150469) (lf 128654404042796) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108474425509) (lf 9372062998708729348180) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 1071978769453793374) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 954848888546983964) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448519) (lf 1117012562409111604) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929871) (lf 8560036922513145774088) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9731940489) (lf 10470088732) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 8855419025868775440412) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672326) (lf 117660227125306) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 17046683659) (lf 1253401) (lf 1253401)) (node (lf 16644513944) (lf 1117010363385823272) (lf 16644513944) (lf 16644513944)) (node (lf 105785658223678075989245982) (lf 131956428636256) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837687255184) (lf 1008889885857579032) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15503777987) (lf 8412724198492798189612) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 9372026971011221946454) (lf 128108608643271) (lf 128108608643271)) (lf 3359031))) (node (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 129204361715875) (lf 10469408796) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396644407632502292496) (lf 1144042956669141044) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361574202983892762670) (lf 8781650052977196253192) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1035922479140667432) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 8265123232001670463546) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 828753600967917590) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 1008926169741606923) (lf 10268893321) (lf 10268893321)) (node (lf 1423169371576303644) (lf 1053968763756265512) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15101321425) (lf 139654083887216) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 1044936280029069354) (lf 3260685) (lf 3260685))) (node (node (lf 15235080355) (lf 123155503644696) (lf 15235080355) (lf 15235080355)) (node (lf 127557309087880) (lf 1026920777309929524) (lf 127557309087880) (lf 127557309087880)) (node (lf 8781695141208057757862) (lf 8486529217773582450784) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8412679151501408124952) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995074) (lf 16107044916) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136904835916005) (lf 9150666050922397696102) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453732493) (lf 3539321) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 8264979100320919928860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 136351656640566) (lf 5704933395) (lf 5704933395)) (node (lf 9372022478413690945710) (lf 7453205258689818394636) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86321931657349) (lf 12482723851) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512780695877238806) (lf 963872580610506792) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2039961) (lf 139651667968076) (lf 2039961) (lf 2039961)) (node (lf 16712016057) (lf 828759099197227040) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 85772107743256) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 8264961094718503436332) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 8265123246295321624660) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 130854232637508) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 8855464059666025971736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1008923970718318644) (lf 1695823) (lf 1695823)) (node (lf 131407411962059) (lf 8559964864919107715080) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 113261375783046) (lf 10200743943) (lf 113261375783046) (lf 113261375783046)) (node (lf 11879702699) (lf 8486457122796149047324) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 8486511180285328752694) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175145137) (lf 7453340366678639755276) (lf 16175145137) (lf 16175145137))) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 16643981352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 136353804124246) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089209) (lf 7305703376888051138596) (lf 2089209) (lf 2089209))) (node (node (lf 1318945) (lf 1116976278524985368) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 8043699245025388494892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369781412) (lf 8855419057754612645974) (lf 15369781412) (lf 15369781412)) (node (lf 3326251) (lf 8560289160376162697290) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1116978477548240924) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1080987063388209204) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 101164197117960) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715081) (lf 327687) (lf 10805715081) (lf 10805715081)) (node (lf 62125695639569) (lf 9371954881531346681884) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967038163) (lf 126456320278586) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 936849887495585812) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 1144026463994478603) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 1117012562409111592) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699612367) (lf 128658162139236) (lf 140202699612367) (lf 140202699612367)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1116976278525083672) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 8855464070661142249516) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 8634085152666482901082) (lf 131407277777063) (lf 131407277777063)) (lf 3391803))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 1026906483658752028) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027448525) (lf 102266795671606) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 6051198665889813790732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 425995) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 426024) (lf 3691405347) (lf 3691405347)) (node (lf 15101255893) (lf 8486529196882861523002) (lf 15101255893) (lf 15101255893)) (node (lf 16712130743) (lf 855785094336987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876937) (lf 1080983764853276683) (lf 10268876937) (lf 10268876937)) (node (lf 69823216672815) (lf 1080992560946429992) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843409) (lf 8412679180088710447180) (lf 1843409) (lf 1843409)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 12482723892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 8855473106447699329120) (lf 1908841) (lf 1908841)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p42187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f12406c7ef10194506022900e80eb010c03a513f891210d289ec0ef02b204fa89dc1a3039144e61048fe2a26f0174196814c8f070b2c34f40b18f0602c27fac0451fe944d6074913388ae02fa882c0e90f23116405f41698f4a021203ac16900e91e0602880b100a21e044488791220a04fa898c6a708f144be03c90a8a25b1fec3b2475780a201ec3ab9112a257222c43051298746100a844d0890161418e1599062a24f03a4892480991462022892c2bf017d1df602880b10efa22843b28069000a43e2891c2eb017d155e3918556a11702c484581408fff02c43be8781114222443b287ff00ce001c1e45121866e0e6a88fc0db22392dfe5bc8b7f0cc62e1288ec05d058202fa88dc56d08f5446618c87aca22f02dc179510da21a108288ac02f01091ee63b487b8a1ff033422490fea227110402883a30795444602883caa217442c058510f903211e2886c023017d442e3c0876900d11e1e3c380b0a2131c8c1c4510780a205740a044038c62100a882c3150479440e2b78feca2031da440e50ff84b21d560288754a1fb1d5c1e750d382ba434a87dc77d016143e610e822c9117229444586d2a1ef1b0417950f580a209240198064a1e71da43e250f182ba032c12682ad0f5943be028803500cd41be2b7847a8f5b014484988430f5a08ac007800520dd424e028876d0f2a424a844d08904611fae43c87eaa0ef005405890770ea11ef642187bca1db016c274814e8fef22443fb50eb843243a60f682a2900b1fbc40247a58f4a02c2873c049053643960f682148eff1dfc0584fed816211ec7f6877ca1c742b40e3508183d64202870c0510186020403390df8ed21dd286ec4a121b714ec29350d98a7637ea82ac05d20a9435e1618396a1831274260426380f2098a670d0c119c143561b58ce08fbf22943ef50d380a2032c0d981c7027e42343ce50d18e3e0d5a867c8230fde1dea866c7bd10861de2865c0db053a0bb2850c0db053a4282864c2c104791ec644387b0a18f1c7c1a9504d893a41323afc75f105941561609054a18b404c2b950c38dca1c4a860c36b183942fe4558837914a20da85ec57320261c5244bc899112d1e163c280b0a17720cc42888b0904f229441350b98dde151439450b78c063f8a0d7c0d9035d229e45488a7208d42d606f816f00e942ce22d80be8eb3035c3ac50b180b60ca40a647b591421ed2857c1e50b9a08ca3d4c8910f5142b63ce876991221da2855c15d038d42a602980b121160512853c0e70b020772852c7b70f860b8a3b9c8a30ee5417682e82e2a14716c4834c6d320d2214a850c0490131425e45187b6a11342243d4505980aa425a3d2c77d11421dc23acc04101311d5e40280b10eb21e1a3a7c7a50f5a1d3c3ab87651006416284fc78101611d56058877d0f021d3c3aa87650ffe416682c8068a13b02c41e58781213722443ff50998f5a210c401509783ca08b284ac3a309aa0f42849c065000604fa3e1c8a30f85424622a80bea11f422c0585087a10e02c2846c8910f21422e3c8908991221e02843c783200a04fa3e3c7570f8d416600383ca835f06bc82c478d91421e32842c0530066032c0ae908380ca416e058905b0ec94206166805d064e08f283fc7fb0f3541f680482e0a0d741ac3d2507b91421e9283cc05900e91fee45087faa0ef228c3bf50758f360722839c0d120e3071c058905b0f351e4e3c988790f5541be09f806520db1e34835c8a10ec941a64548888a0cf1d5c3d65065915621b6452886c843b1eb405887570f09085e10b801b0439418e0f2822aa0c303ec0ce505f85c2417605887c120b722843be5059808e026282bc05d059a41560f5823c910b017416681eb047d1d763ae88849faf3f5c3885053803a414601482149fb711ac21a47dd8dca3f6a3b0c7610fb9413e0fa81f70dc14136261904b905a1c543afc75f11391d8e3b188a6a093023421e50478dca1ca2822c8950f9b22943e647638ec6224c38a5043872e410605e8568a07f1b9438a503da00200aa81dc5730936212c81cc829098540de37887288faf22a43eb50358942149a819c49d098540c609b831ca05f0be4112831a911b22343694829913220a23ccc75f0f3140b64128835915220d2815c8351152224a3adc75b0fb60c72814c6d3107222644465027904a20be454882e8f9f22643e750258dee408e09b84d8a0430b2413e501f858e09fa80ec3bb002a1fcc450874ca037103c21a50198e4a1aac45388a910fd405e38890158ae2404e44b88991095404624d84c09b1f118c6c7500f80b2038403a4fe981ee04926c8c3a51fd1363e27285629b1711741d284209b0f361c6c586010c1a36426c5cd930c06363a6c3cd8b1b12181c6c3500d824a009410c500b85c640263d288a10f811f9645087e4a00f2004802c8790f25400e05d802aa00307bc0f886e09fff117c2104ffd82de07527fdc467017d3fe622c85629fef037c0b781d69feb037c02c818300e920fe450883e9fe703941794ff188ee3fbe3fd8fed914220627f5c2c50d393fa622e84189fcf07cc13e4fe587f618e27f1c7130b623f8644a8855914a21527efc3fb0a553f762f78fca9fb71c4c7ecc7271faf224c7eac8a9114d3f4e37487149fa3040c0cb4fcf8dd61c527e6c4ad095e00aa7e5c1f3058e09127e4c53b094214927e3c22504b5) (q (ReplayFast.packedGroup 6 0x183c6344b0b8c2618345854c6798f22c3c3088c66a4a7492c2a29251904a493e7ea8724a49b16242d8524b8936130a924c85f10a5490e24d9242a147162485152478a8a42e42b99245909e22c2921d0b9098620a4456412f81ea0652094c12f003204a2920c6550e4d48fe233869ca47b037424b523b8b5e48e642b886ea46f205421852358a7e15ca919c82710aa16bc36684c08a5b153429652318936209c260522f8956132a916c6270b71481e04b9206a4571c2c27e52298e160d0a90ed21d2445489e2a28572a44b21ac31d52238caa18e2910c59b0c8d487e2078536a43b21a4407521b909215c290cc53f0a51485e44e8714a07340e441c521585920e5a909c7e31035484644a8714a41f048c265520d8b3e1674015520b88d615c2904c4c3020a481e0d8843d037e11ac2ba5205895614da891c2e92245480e0e980bea40309cc32451ff8b3616ea8fec27306d147ee40a883aa3f307b413f51f780f601dc8f751f580f601e48f351f38c761c448f8c89710dd47be238842ea3db43748f5c83923d3225c38a51e78b1618ea8f2c49d0a55478e381873ca3c30154401909b20ce427c005822ca3bf036405f51dd80320852895d12b0ba1476e0258218a30b039c8c251d98ee61ff28ebc3a323ab0f2c8e9d12d00d146d623184f1236a14c40e98562a3a3039c3c851cf80a6135445190070289473601b8053018a472c448878d0ee1472e0d08080a3930abc1c151c7806a033412c8068a38b168432351c3855e1e143f68382a38300d41e591bfa25a019a760cec90b9a3b0287bc2c321ed0106020809aa37b0b1435d845b0d3105be07d816ea377156c8dcc4b10a6d46de07d8194a36b14c47e851b38d461714338421b8dc24004015859d043546c60da90e2a35f13a40aa51ad81ea06a40ca51ab819200ec2158084a35306540cc81030a6d429614381e321491f0e2d487c2a34f009c07b80f907c246962f285eb0dc1468e35d82f2874f0ea41d386e0a34320141e4519fa12e099a8ced06b0459466e43888390a49466624e8524a1eb078487a906b045543de07490f6a32f1afc1795195888a21428c9c2c305d94646017842b00ce463e86f8082a31b19ec325518b8b3616e28c4c05b017d45668ac847aa30f1d2417951858afa076a8c1c2c3220946061cf83c8a2ff19ec05f517d81e605528a6c05b229945ee116917980260f2a8b7c46722dd0cee19d83330dc145de15685c70d4a19c27fdc2d11ff545d62cd864ca2e716842fc5171a15a07228b7c73b22c9433601780c3219945b62158082a2d700a410c516990a21e1c3b2880500d2001c1e4500ba01608b28b3c4d5028941d64289074a21f2144887516585a21a728b1c8670ce5458618a8392a2bf13342e183e0a2bb1da4034515b808a41e28acc56d03b9455e2e49155873e0f2a8a9c0f3029945462c48fe2a27b0b4489bc465017d429615590a504c944d61688733072d44c640c8476a2531cec1688398a22b0d641c950cd8102433413247b98f7201a2888c2d10e660e620bdc0df02f6441e0219078a1ff213c2b850f9a1f2053a87dc19f03b143e63858340868f15ec0ee433f867e1b641a35099a1320f2a3c0c05d0f0105a603b8168a1e3015487c508980aa4222870c0d5226142be03d90fe8eaf11243ab474f80ae1d3a842c1b3210942560678476a0df1114837500d855e0b9a201c07b080522a603d91288aaf114c2ab48a580ae42ba451c44b2129228603b90e09133012c8064891836644f2447c05f226922360d99106911306cc87848878886444243ec077222921ee025821480d30144034406580a20192035c05100d5019e028806680db0144036422b80aa08aa042c0770109099603c8264879b015c1e643cb80ae0f2a040c0770101100603d84008793015c1e443d180ae0f421e7c057079d08be02a822e84670154119422d80aa08b2118c0550461051602981448283014c0a0414380a6050a09fc053027d0ffe03d83fe810701dc041408780ee021a43cc4710859099e03c826680eb016c03a487582e244da438c8991119218e44c88629063226441847db91321f6a42bc89910ad20464528810802b224400a478b91221e2a428c8a121f51d36450874c900f228443a47f19142201a3eac7f10fa91ece3f887b2909f2144427483d90a220f2419c851106520b6428882c902f214440b486b910e21c2432c88710c92056443881490b3221c42c47e191521f82434c8a910d5217e454885e8fdf1fbc43e48458fde21a2421c7ef1089208e3f788228ff31fbc3fc475390861d4a433c84310f5210642188668feb21e4420479f90f21e7a3a8c8a30ea11f8e45187f48f47228c3d146d3911e1b4a3f0c8890da50dde3f083768ea71f8c1bb40158ea600523a8c75100291d363a68014a1c7032c02890e2a0c70154831514f81ae010483c50c980ba43226c7c57b1b1d3fa60258fe89fbb01747ee423d80ba08f2122c05d0489090602e8240847f017411f424380ba090a0a6c05b0299054e02d815282ab016c0aa415180b605420a7c05b029d3f2e02e8fcaa29b0b44859514b8f3a071a85ac05b008242d28a4c05b02e205328a3c59d075d438e87180648f87169c01542d38d1e0b4a0b7c05b02de05323dbc7c30f6d3fe62be8ff887c3017c1f05145a11a1fa2849d0930fdb210c3f651438a8a) (ReplayFast.packedGroup 6 0x17ca9d9c0e105e54ec602c80d71ff54ebe0f082b90455010606b8040a75b16940154fd78dca3f5c39253ab874210941ff501f83e6407a9d4c1030a6a06729d3c2ef057e0a929d2c03f0b5a0ef29d1c45f0a66159a858c0fb2161461e2d3840d0c8d1a5e072918703b90cf602d833d066a413c37083ad00551a5634a80bd0d2d4e8613982a0a73f1b5436d904f058208fa7f6c2af01aa1aa47f652ff8dce162497f8712a64b1734992539d836a3c0a9cdc7630e494e669408710a72f148c2b153958cf217da9c9c533032d4e460d980d121154e3e10a85bea71b098c3de92a4a7170c5492f53898dae1b7c1a45387837613540a05217893620ce37484d71066485a9c1c1a127054e1603c81e50ea14e0e0628082a7031c2c1a4537f8b724df636d84caa6f749fc3555379863222229bbc70709f94dd61498084a6e716642dc537191361c5a9b7c6bf1ce94db60f0822aa6d7017c02d86db0daa13f29b4c75f09814d9e0f290f0a0b30acc82c50f5849243d29b2c31507313c0e45390c29ceb02e405982f29c6339d42148e3083d31c1478141e783d2079c3f053638e221f844494e5b9002426c802909f0012050272bce5b1cad4d86359869ca6bf16642df511990121e9a2fdc2b9223117de2fd86d50bed4d36059934ca6bb06cc73d535b9e02057479153598ebe40429abc78d027d4d5625484caa6a71b943925351881e191a9a7c09708794d360c381dca6970e8c1ff534982b215ca9a3c84f0ae54d16059815703ba3b4a8eac013000a47529a1c03500ce47061de90698fc61d9a769c05b00b23b4a7ded1d901053dbe17c8f6e9eaf0e7c8e04f3591fa082449f4e5380be017402c8e531e6a094c7ab4fbba1e60b8a7b7c589249a1bd48344f6d8fc60eea769cecd1da638cc02d80591ddf056471c4ed380b63b3402c8e429d9b3b4c0ae815f1d993b4e7688ecf82b63bb2722c2330f26051271ec15d1e5138d639f80bb0a1615a49a1851500b2055c059805b003e005c71a8e3d03ba3bbc0af812b1d9d38d639f80bb0a1615a49a185151da602ec2b481570166016400f801703ba39140ac812b1c693b4e0ab80b3003e005c0ad815d03ba04ac7694f6b9f763db47b585c51edd3eee9a28fbb0b8e3ef29a2c5c90b9a3f129a1c51f1181493e9278846a6831c9487fd0ff1161396e1238e5aa6674ccc81251a3817202cc8d1533f852e0bb299ec36b12393c0e02e805b071a0c041a44e6180be016c02c8f031cc20574792533b80ba01647288f5504a63cca99cc24d04923cf299bc5990bf14cd600b802104314cce4178846a04f126c998902720494cc6088924aa65f1dac40083c9000e019a996c6430c8a17ca8e4c1b523914cae15690f08e9f1d3c116532989da05dc0a7532783c24c9615d822ca64711dc990d15d10394c7e220842507fe0eec98ec7f710154c6e2f192a2a6331a242d085f2a2430b3489053178562031c84f5315a09e08f2884c1bd057a4422989c05303761e12988c4b3261f0eb4370416782ce053a986c5331b214c2e1598232a61303fc27a8154825f06b4097530783720512982c40723754c0e0d880f5033930d6230863f075a106a55ec86b1075268661a93031342044455e5303821604545094c3593b229fc0868c34a603017405f52ff912a21542d752fd8dce1c4297dc4a925f31c2c37052f78d9e0c4a822c58b0b5d1b2e30686cb10b216c436386cf0e26411418946cb8fa2226c18986cb0e254bd629f92f50d9a1b2431a90650e494bd629f925525cd1f4e10483130fa21f4c42c882d0b621b3426152f38d9a12fc2d952f1881e10ea977c59925a94bb640b885aa5d7166c1368648a5d315fc21e523b8b1648ec31a52e78a7e1492972c6530b2218d2971c09705454b8616a86aca5bf07fc2d852dd844a3d9a96dc105062546768ce8068a5b3209441784d8a5af14ec96852d58c4216e2969c2931d514b4609b8f06a59f0fec7e452cd8e06158a965c6510e4d4b263088fe2a58f0dec3ee52c58b1616c2961c3fb0c694b0630785b0a57f0fec29250318dee40c295ec3fb0c75475e22491d6a5731bac95c475b8eb622b295dc76106394ae618e889f8e2a1d863b0889ea56f14fc29352b5805e019c86f887ca5671d7c26152b1858e07cc11f52afa1de4ab6836813ea5570b0495152a983f207ec37052a79f9214ec41b88490ae54a9603c82ab0f094a8e0f5823ea54315ec2b4529f81d2125a94ec5cd079d4a6e03d844b10a14a6612c8f66a52f0ae40de909e813b036c14c809ca52b0d940ca52938dda1c9a948c0e5017d4a3e15f8297251b07b413e515b81be456a453c8a711254a2e2c58fe2a513127429352878c1a16d4942cfe10e254a0e2c585b2a5031ab493fc75d113546fe8df83c8a17f42fc293527d81ce036474851d38886474c1e7527b862a061c1a650a58c6242923dfc7ef0f7d49e6025812aa4ef17bc1225275a20211e2939c2c9017d49c6080819ca117014c845526f8b4649b638486e0a4d702dc05a873b0d3549a604782a28f6f0aac17087b704c5499e15581e3050e0992932c4510b8a0f2a931c6a705cd498607d8154a11f06cc8478142a4bf0d941648392a4bb0d94810525b8c6e49661bc925784be0da292ac83d116220ec43586550c6a1b1c39242f581b60272177c2f5016a0bba633c09703612c2e6338b0b1622))) (q (ReplayFast.packedGroup 6 0x115470a8ad6a8d35214611461f8c3e1664a484ad78e8e1cfc12f83f9291a525ca16941b290a522c56b837315c93cde30f93729c3b21b444086aa9c2b18a41fb85c1008a51a26f7c6ed0cb61c926e9c58b25812b5e2c5863b06e621cca408ad6999b4fd435682470ba12e066f78b811c3a38546e98ccd0a76089479b54958b0a4894a4a843308420eb4a4d949d8e3616e2a4dc421003a09bc1358219054e526607482f2a92b10f40479494a92f305c6118c1f25ea3052a4acd8b08420074a49c71b28d12b8e56a8ae314b614fc1048f4aa9231bec2f9548f9ade196c6b3548d956a3072a45d2f529130dcc556548786e62adaa42c3731575520e112831e9c2b2e041048e149bff19543318dfe9b2f14fc2a28d96934f045408889a6a6230eac01386fd09fa4c44180814ca8ab19543318c6ca44b16149129454a90320f4a3fc49d25cd516660a8c11182e3084611849d25ce1b94a2c547d896a1b82912c46109064894a3dc299087940b624e902d23c951e655894778c222952a3acabb14aa162c3729138a05b40b426052258e8a0fe436287410e92189c9124dc58a9a3712a39c6e50e221f7444a8663106e310c7e48c50a45712d40a5922aa8e348cc44a546f8a9a3c0aa36c1150222267aa31c53f1e05489612f922528c551ae1b98ab0a8d30fdc28f9078a8cf0dcc5444c4598a631749538c44a8cb0354887541f95620454a0f5463a8023062a2ad4550532517a89cc6112271517e244843ca8ab161421083ad04de5154153945f0b72518635e843ca8bf516c210545d821a4132a2dc01d04315016a028c10a8ab161421083ad04be0fe414d85bf28aa1d043a49225956a0dcca168aad15762ac49129218a8b340ac3895457906a4792a2ac25f183a506ca02cc1518324794912c58b244a20ea2c2d4050b0a102c04b8191031e505ca25825f07f2515415381ff03da0a0ca2282c90596084c86a836b28ae1cfc39e8ce50e0a1c041a7862b163631fc9fd8cdea8af339c6718b1b28b23372a2ac407012e0644a299454a3e7412c26345858816101c0c8818f23e6515c0f694450096319c2c2934ea8af514c04b82a7057e0a0c901801b18ce147409551f3a8960644203840b031e14d4a2b91f30592497c14187052551515e04b8c1d28ae516c1535457a8ae1d2aa2dc25f07f207fc0f694450426308c60f8aff18325166911858b0c1e50baa2bc2bf05061c6495451f3812e30748f99457054d47ce39f825f07f207b414194450596084c8f191f2a8af514c04b9455a24a03a421e5453804202e4141545180960a9aa27cc11289b0dac66a544b89124d3a453c8a70e2918f62c886630c79512632a860d1fad511e0f685bea88b0a0c05c802aa88718942fa54418caa1f72a1fc48b08791d8e372876321714ffe2c593ff1f9d47ce60c8c21183e304c2c5860d0dd247caa1ecc23248f305c53b8c132486068c923543b842616fa772c4890c4e0fda770cedb1dca1c8c7705439912e430aa1bcaed022a36d2a1ac65b252550b61b98aaea11f014c8475405a80a50b2567c373159d50ce37286630b22475431e542da85a508aa18d1f125f950be91c85b0a85b10f4203940b09165032a15c6e51fc550a638c86e0a84f0afc1795425912a1c42a11ca9527f950860e189f8a83f3b7c768856f1dc1507610c82a6a8373044a0cc3731551502ea0588fca82b0fbca0a541783e60b1c141541587c617da67ac36b19e9504e606836f150926761b5899ca80b101c2058095011e5012a08ca7d281f0dcc1b58a9e94fb301c1b78a7ca81b09ac05f4a9986d60dcc54c5405a80a2a5413580bf28170dcc46b4a9586e60dac54a4ab586e62ad2a04c2cb0d355016a02819327f9501e37286eb17f9501647e802b04de4ff2a00cc212802500e3088afea803308460e8c191846430c2c593ffa3e218ea9feca7706de2ffa991c0cf26454bfe30192fea65f033c997531f87424c7a98bc077262d4fee30592dca4c70354931529780aa4a5a929c6ef24a5474e06791d2a39f06ec8e751b388a246ca8d3c465234d4dd622390e08eaf033c3ab403980724dd2767c15f1d9d4e1602a9384a5eb195497a529d88a24a728b6c0c922d94fe61619290a39700dc8e553f7894214b28c8c0c9232141be069906ea01b03448064403889a100a454c4491151155e0de8556914b0adc45248a380ae228a450c02f11414eae22093aaa70700dc9c1532981f64ca29fac601249949de16792769123014c448487d818621f29cfc5d9273d3f9e1638fe6a7df4fbc04d53f3a45e10729f8c5cd0e9d4fbe00e8047245e107a9f6c0b5016e09fc014841aa7d7119c16580bea7d311c42b853e786d6247a9f2c37111ed25c603d89711f9225f29f1d3310ebf1d7c7e953e183d608f29efc30106814b0610492c0a7bb215c2d853dba3d63f229ecc6c70c754f5e302820724994f561608242a7a7009400c82188fff1ffc000800d237d4f460f58240a79f214400683c8a79b10648ba51d5a3e21c52117d1d5045d4f2e384834527931b742fc53c78d6249fc38b53c5819a1d3a9e1d06d00cd027e06e809ea783118416586430d311d3e8ea874ea77f119c39d8566a617079498553bd86d6274a096c04b02594eee66a836f155133fe306860719fd3eb67d68fb90c623dda9dcc3b525054ede37986e90dde38829dac7090b32) (q (ReplayFast.packedGroup 6 0x29b61b88a6c834f53a40d394f329dd53d61b88bb6a9e70dc40c88a62a9df064453b54e9834e538e1b9948386ea2e22a3bc3ad271d50ce31385baa7fb012404d41a78e8a069a97ecf750731069e0d39432a48f082459f41a78e82069a317c60325f9069e0d381910c5e1d24557462f8e9253ac0d3c191291a069c9fe81910ada51dc7ba8535281a491c55d8ab914ee2954372871511263f543eb94e315120d3c17c862f15560e641b486d909fa537c098948315653dd605a80bd05d2106c151801d013518be7ea86e5093615143f093530c5e3dd2a71cab90dca0c041b4853506f242e43938aab0ca2198ca718ab2a48f069ca3b93fd281a0644a74837318462bfc9238bed069e189c97785c118364f449fd5247a9de22b429a8897248e430ca78c60b183553be372830106d214d41bc92470e4e53b63318c1aa9d70dcc60b5477832252340c89477294953a61b98c20a8ef4ff40c8947706e6308c60c8c0f0b160ed4a0194e6a8ef2ac455d8aa70b160ed4a3b94e78b5e3f8486154e58dd23502923c3010e120da43708379186a491ca71c70909fa0cdc31185f6834f1d040d34ac586e62b120d3c745034d50ce0c8941a834f069ca1954b58c4e16e42e083ad042600aaa19c1912919069e0d3943304be06441fc94df06e62ae455985910dce52d2a70c5990c3a16eaa19c1a704be0fe46118c212866306ca6fc5990c3a16e2a6ec20924994bce97984c0a9b7115420d54d780fa0a9a0d3c1912836069c12f93fd03220fe4a46837315622a9c8f3886f10ae4ee4a67c20914a952ce1da9010834f0fe49fe819104be506c6078c1914ee30741da91e710de21cc4148817098e069c218543d8e0e17caa0fc30124dd50763088a50a81b0e9422e841aa7fb064453dc74914f549a624e849b1b752b8e24e936294f71d142c28a7b1b16065c013830908420da405e874106f20e64915941b287a50b41fc943d06e6521455c94a1155929ee2c28a7b0816101c0c98ae300b2017c7724ae3a2462b8c10882a094f7506ca058a7a9dc310cc36182a297030d3c0c54a7b8b0a101c3a48b81032614d43a2840b224629ec57182a1054602d40f781ff025a10cc0ed836907160b441a786c5200217fc371948d285a0dcca0f928b15712e062c2840b080e1d04a4681930e8a502c611912314f62b8c15082a303de10cc1b4837905a21b142ff8c210fba198c3118c1a95c7448c0158a7d812a0a8a53dd12324d202fa486d4c11219276e38186e08c7b225441b8fc88c731c1c2fe42698c7231743a094cf0c7a505ca6b94af1b16097c1fc85010a22145c244940d087a04940a784990dae1b6c36f8fcd053617f41348397069229ec4ed4a379f9228aa4edc35713b628dc5c08ee115c6042c4fe4a7b952a29f460c91e714f6308c439883d25cd317631c94b327f9311608e802a9507025c13794d7269e1b0ca0e49db98ba2a0c4ed81c31889535e00e809528e7108422a843ca8a751cc60b5421a8422ac2a28c01d012a1084241843ca02715cc8098710a7fb09bc31c94af27fa3f3431c9445a7fa535a704c5451b7528de56d8e09146e042c77053fd8032065a31cc4ab0816101c31c945327fa025c0c7920f28a251129fed3fd0c722a529fec63927f9536607a8124a9af503407a84caa8a307b413482a7017e03a49a74639880e102c0c8940b0c7150362658517024918e60c9826f09565034015808f087a132c07494508b0b161431c94cf03395356387874aa9a70dac67154d1857e0a0aa67c025004e0a0ca66c0bd0841486e41b921aa997009c00e812aa993127404b94c7a4121c5a676c36b19d953161b58cdaa9870dac67254c186d6339aa5fc36b19b152f63a28d70a97700940ce46398c721614a5954b9a5de34a2a5bc2f9062515fe2bf934ea96709aca5994af804652ba826c111209952d68ea863aa9674d3c22a94b1891602faa57c0bb0841518604b934f28c211542dc83ad084148961c69224a95b06340155209912a2274413884f241152ae24e947f107220dc4148849241152a641e88b10e4940e6a3f9039106e041442492068c7318e4a114c0588d61aaa53dcc0506de29ea9b1c5910dce4d8a912c7050e79216e416885a8c7b1184165863c9c2b2af42954ad78e0217f255ac3ad0b7107ee0fd81ed0b7518f61418029084118e62c2825f07f2489456b8e150c72506ca4094a50c7a2ad4a4292230dca4752a53c6e723aa4b92a50c6e523d747aca3f463da94a307461192230dca21bc44b8c150c7a306c2cc94a0a94b522c61054a38c0e37bca1c88aca92f181c97e463da92e18f2a50c7110bfe16e2a4ac343205303ec0cb463987f21d0ca46949506e650b4a0d8ab9155a127431c94a10e7a478c37187050e022aac5448ab31f920be42c89028a9430e3454486eb0e2a2254a4fc83723c918e612f83f90ca24f0431c859910de225c2dc85ff0e2d526e0ff85be8da31b442615495a91a506c137826b1b16097c1fc9495183d40ae8158fcea92b3054a4b92e50c7218ec60d86510b0e5252a4bc873107a4792a4ac7010bfa1cf41c6823c9c2b2b5c91285851c29522e1b98ab8a90f18343565481a90e307a576c37315d940e6a3f849d2071385612f83f91c2a2ad41b98ab715722ac42c5860d0c7621bc44b8716a80b225438b4e1587f2501460e4ad7a44a16146c59495016e) (ReplayFast.packedGroup 6 0x1414a5554318e124ffe2d286e0a6ab1414a4552118416082457d4ee1808e036c04c4a838a9a14fc6e445058e8214141348a83083e0eac014841d08c211546c583f91dc2308ca188c1b283e188ca9786c49dc33b8428282691506107c0138029295e52d460c4ee18a0a09a4541841f075a0eac014841d08c202f46c583f928ee09fc60c8c232862545c60d4a838e8209a45418025005210842418ee1269e065a770c269150600a42108483034e14143a492111dc20c1c61180290842118405e8d8b087a4ffca3a86d70db64d5460d5401a03e0da2770cc231dc230629aac5fd26aa407c9ed53ff87f250c29aac6db0dae4ffa770c0290842120c18383f929be50042cf843d06d216e40d683790bfe4d54a294a8384d253fca22809728c210f45418ee0a88b069c13494af29fe51447e69444aa5f43242fb552781ea065aa7fc1a704d252bc9088489299a3f34a4154cd812610f2a41c43d28eb06b42655211a90614163a08504955b1c5444a8371106e2ec45d78fc9175914163a48269155a107c1d683ab083a118405e8d8b034e0fe4a3a858b0a0a53343729431242200a443691e704be545c41b8d471f92140469c54cda99a1b8c37586e106023282a66d139168151d61348aad083e0eb420e846108aa52bc6c583f9299a51d4013802929fe1b9438a8897004e00a41fc94b509823512a7fd4b51ac953366ad8d510c3a53fc2dc5475a8ee53ca556c741155a069c134837328ea31746c583f90b0a50c4244843d2a32188ca1cc3f70a2e453a282c58b1ab61b942824aad8e921d040d3837304d22ab4a1c8c5d98ba3b849a75439a9e60fe4a6f8585248e516429f83712a422ed2556caad15622aec557853f29be2acca8a8a55115a182ca1c5401a8ee533462953ff847217f26e1c54d1b854fce9e98196a7df1b741b451d5840e2c4a134c191294a09a49f7819107f2537c3a08ab315761b9c8ea53ef86e609a41fc874118461b94a6f8c1b23ab4754a7752c98e0e1b827f4c20516c509a6134819129c209a40c8948284d309a40c894a48a0b44e459a42698a0a069c3a0819104d23fa496452fd86020e2c1b452c9880e1d0447e8c231832448c372858b054207fc9648afe8a0b0644282948b0a0a06443a08fe9a90a1b94a35858b06e644e452a4f7588c21b12282cc21034e06443a48741184650341fc93ef1832305c5f6858b28024ffc7ba92fd06d21b6436e8307293e194423086b92a4e4fcc15085451fd214146095401a862306a9ffc3f904be4ffa9f7c301034e06443a08c23032612ac1fc88fd183250c460d8709283e1b8420d85a5016e00ac9f7952d054a097ca00552d895654ae02584ca898320e490c41a7898234ac3a281a6aa4b0c0437f86e098a7314c13f41a78e82069aa91c53f2a41069e3a481a6a7b70e641b441a78982548c0d393db09125492a94d0152185549e31a906526a55496260941b06e24d3c5d55285a50a41129edcd8b07f2107420f80bd08c200a41d583ad1a4634c46978d250dca14fca908d29283e527c38393db1a4150c6a7786032861548e2608c10aa4353bc832951489831d04260551f89363702a8ed4e12905546e105820915e1520ea418a76a9c30dcca704a6d86e629b231ec63d0e2154661b88bb4aa2f507c1cc83690db2527e11e85fc89831d1426053118a1e4c42260c749098131de08884c298a7167ca234be7979e0dc46294a7b98ee0dc45f344c1834e13041fc8d491aaa35cca508d7089831d143a481a7098229ec6c594770842118420f84830c3a40e41fc949f1a9a545c6ac549f87f251fca8c8d4306e22f64a4f88952186182c5795519a942491aa3fcc15182e51fc29f94a1107a31bc4589514aa2f51fc29f883d116235aca8ac6630dda1c92a7fc5ff21862254a7f8d5294f7130453d81a72a2d29eea8a8a7aaa2f52bc20f8029004e52d2a8ac1a728c1544e17c888b242154461da9232a9cf12742c586e528fe14fc41c883b107a21c443588b105ee479c92c9046a3d70dc45ea44c18982069c8f554ab86e22eeaa2cc371176147ae1fc903923d6491c1b88bb129422eea923c371175d47ae60c94592806308281ccc230b0b0dc45de44c1834e54442c284c1289629ea260c3f9098235646b18d4d28fe20e442b8d1d248e4ee2260d0391a8612746a884c11a2540e637291eb1a8a162c68883b529ce18445994585aa22069c1fc951314f6161462b903918c1161637281a707f229ec2c28097054a07fca8b94ab18b654545845517989e2c1ca8ac58b2591544e1fc951518d230bca898c56aa2b545462d8c292a263132a8ac6e52a2a162c8f58c27076a539c3088b06aa2b1b948f58c4eaa23069ca8a8d79034e29ec04b8d5b1aca353c5a0849d2a2154561fc8d651a9e347ca89c49d0981544630894c689830ed4260882b10b2205443593b90862479c0ff807d04be0a924e7cba1179204dc4e7550f8dfa1b824f0c10d13c15436746950b89aa3a4aa84c8411005541e1048afcaa0b15143924a7f86ea29faa81c85f112542de2c486e7216d540617c86f50fc153fe43694eea9fb0c04a7dc709068953e629a86e0a9ef2eec1b88c20a9e70dc45d954eda9da308a976c43125da16ca539c37114e553861b88a62a61f0eac987461d8c3a53842fb86c5276a4152a3bc029003a51daa77c5910cc618d2a74c3711755)))) (q (q (ReplayFast.packedGroup 6 0x10d41fc8f5125de17fc3a0809917822b8c38b8895106e479460a4ae387f22b8c38b82f9112a21b49404bcf8dba167c1b494ad0e6a4daa5e0d4e918212b8ea7a8371175e2b8c5da4b058dd61b9c6544aad803a024c905498d85b6187a4c4d0e5042a26161838368930714fc80c497585f21bac18d421b831a06442cf859d200630b4a5641a7918e1d2c04c8191034e159c9d184590869069e0c681a7087610d404986bd0b72170436d86dd0daa4dac10d48c78322231a4b2c459080e10d248bd35506d124062a29026918f026446385bd12ea23f448048cb81ce4122463c09912ea1d0497785bd24162404049808d003e52bc0f48917086a11ac4b2812b03ba0d4476988c70a0a232a4b2c05b00b216f4905834f03562592480d20b1202024c36c872f04ea0da24bac0990aca242c3a54965835a062a48bc98d131225944ba8985122e260c24e82f90c0e4d8a480d20b1202024c5e794ac9217069c89f49098dca1bac3738cca920f053c19f427598a602e413a94ac9203063425d45bd805200742ce938e8133240439f80988a0b437429d921a81330644280809912021d042828907182e2ab4480874117d614144ea8bc10996048c08e8741160a17fc30389091216306c2de8701200200ac1eb85f3075e1a4420e4b058e22225460e8837182630547e483fb181d241e48087410a0a02645f58c17120e2ab663a8c5718f230bc5568c48920f12644ea8bf3288e22544838b0497e71c44a23889493bf1644329863693ab1bac3748bf08133140404c890117d6145c1a8850509321b6c2578f0f0b7205442ff83ef086a0fe462c8c5513aa277c5fd92d11891275660986e90e2222544498837105e3f2426c8bf3026e275262acc130a7630525fccc4718aa277496b8bf898b3141460b4901832214544804c3d987a316429d8c4a987b151429f8c3c920314044804c2d8ace4daa5e0cbf920562f025e2cc270a7630925e0cc47185a31549678c729213016402f80b301762422485c59f0b3a16645e0900307c201644854b059fa6311a485c0b31213125c1fb49078c263f4c5824905857e036c17849038c26182c63649018e96159428294df178a189c2dc86db0b3e1674265841f023a048c01590030172240c485890112122414483869f0a7e198c1fd8fc0a88f20dc60e8c0f1fbe30525e2cc6f1789507e0c6814f1f854dee05b8562a6ab0c1c184802aa683167c0fe450583221412940cc9d19364b9464c50ff8e2a213637586e91921141628294590e8243fc426850325012136282874121fe2faca2c8501109a52aa87fd0ff0133132c0918098a5030dc4a7a8baf17522ee45568bac909b4a04375884ca503324c6468c91193a326c556c471250121361b894f5155a21345d7528187f62efa87fc50509521b6c24c8beb28b216e439f90fea41751cc21d517d88aa108287fc5ff25de53d4a558717112a20dc87f82f926c6546287fcc9321ba32425f5c301071a1c141b490ff04fe2fac95450ff871a0c041b48fc3017a0b2c91284e90ac5414615f827ea02b0ebc0154fc386020e34382940106913c3e36f873506d2314c05e856297d71b7c36d838d288e0da204cc099035a10ea04cd355013216fc82884208a0b06442824bd18caa4d4a5e7c3070b3e1b825e6c3fb25e914162828584977f14ec90d8fc8939f1bbc9a0497ba6f6430a423c5910cc6496c9494505a48e25eca2c85050a7e2efc1b894f5108e273a426c3fb1751211e21a8bcd08d62124426884710da1d747ea8bb90caa1c9439586ab0d8e0de42ff86370b72097c9f74bcda41610d25dfc745295525ee2829459179a25ec5f58371179e2f445df865508e252d42a290ff26a52fae1b894f5139f2ea41fd949c92f71414a2c8bcd086a10ec235809317d6507c4bd837117a125ee3728655139e146435585ff0b7216644bd8bc097d71b9429f8be5a02a1c525e6cbc529be53d45e6924697a715146994bcd8a7e0dc45d48bb507f654825e2c43508761af42dc86db28e92f0636d859f0b3a311426549cfa3d2220a30fd2812185146632d86070d5514169d194f518de0fe40c88d8b28b20dc45e985032916107420f845508c20eac1d6861f0996549428c917d0a0a2fac5ea8bc9139e2f0429d84711e1d14165f28bc50a0a2f325f2c53f25ea54845f24bd386e22ef41b89459032253d4637949f17a62f4432a9453083a2efc22a846108e23f0c2a294b58a022f12a29c3f928a616e42ff90c3112a21b4a7792ef1799527e1fc949da5ea2ee2a45d4532939520e2a28fd6a8ef15343925461a0020852a29c6db26a93d46180838d06d101fe238807f085d3bd677a84d51ea1514641c88312049507e1b88bce8133132c05b8455087a011c0d68098a6ab132c1d6842101ea1154a41819698df1d2413494bd04d235543a0826918de35241348d7307f21b9438a8897098138260a684fc98df0644a4682698e8a09a262ec53f1c112bce105820915e514162a2952084d31d243a0826918ba107c1d683ab0052107423080bd0a0a362c1fc935518ae318463e853f2a4231bca6f941f293e31a45fd86d90e0e31247e4883b107a21ac45891e724b240da9aac2690a0a317420f83ab003a107422a80b71b16069c1fc9355099604846a68d7928a23564a918d6aa8a3188ca22d07907ed31762828c2126aa511462e81a6a88b) (q (ReplayFast.packedGroup 6 0x128481154f3a9e653da1fec6ef07fa1c92a7ac6ef0de232ca043c773010d53ce3a3809895f30dc457c50bf8dde153425090bf0e49539e05b856a9b3b12742508d9ca893123c24080bea75b1d0c04c4abd957a3f7a04cc09929e54dc631a8abd0a51491e354905ca177168c9d6502d893a2dae2a6954481330264701472b8c222daa1fed0bb09b1026604c94f507f902661fe872b0132162c372913915fb0dc45784099813214041fe8afd0e560dc413a8bac85131954144490b893a55122c2c89511262274413882f109e1612453c0d3221d0ff660e92470a022bf439583fd013119a637288a687fb14fca2486e5182223ec47f8c1f29ce40b41fe8c0f1216212445585710ae6411c39281b501a619a4887490b9822127441b890aa48f2bf43958275182547569b885b097370abc06a905e95fb2bf40c8924695fb064460a4a7b871a1c14a0040998e56026453d91d515fa2e6c7f051d5aa260dc48ea8fe0aa2718441b88b129217122448584350a722e5e1fc852495fb184457e4b8782ae0d52146c2f90de221c204cc28d01322ecc04c828d06e230624ead0cf08ed0a364ea819117821cac146954f0e062e1c3818bb7175e552424e8f5104be544c44a87170e822e563068bb8970f2e345ca849d2aa22e1c7a8825f2a26225438b860d0e822e5aaa8c58b0dd63f3c44a888b05ee0da412f9512aa9f0e345c49549976e2ebc5ce858b093a507a146cbc10e562754aa4828c85131834144428d86e20644a9d849d0e0630741468f5104be544c44a87172a9b1834aa5428d983a0644a9d849d0e062fb4375954b0c1a1c449458895051a544aaa4c3710e560e34aa4954b8e82307aaa4cbed0dd63074306928b040e2bfa9b8c85926e10a26144888110aa21b4962828d2a693f867f08716aa2720dc43685272a6a52be29c86510e794e36155938ca83f1baca8949d59c0606445e0872b0e8227527e1c89521fd27564ea838d0e0a507c7e18179280127564ea8371175a2edc5dc86e90c1a52bcaa3c3112515275660f89d518263054306849b0a761c44aa2c895106e149aaa1c4950d891cae39594f69fc33f849625369876a4da2a57c715112a209c92584c3093a34ca941d4af250554f65eb837118b554de05887f50aa15006180940127bd541e37784a10a9a42fc3945459812606c2701d459182d1cae39594592a0d37fe6ff8e031c15541e3958c16a85f0be437b88708fa7183c3e9521b97360dc48ea4b9baa0e2e6a395c09929de1d14a99953d0a1e54dca9e81910e56271c5d78b890a062eac0889033104a20d4463472baa860644a9e95372a7614fca17865524360dc45f683010e560a24307837115fd486e29f921b115620dc463554386e23072a17c50317810a262c586ad05120a44a179534aa83162ca9fd2c1138154f63a281912a6e54f4a99d533183d54f65e9953f175a2ebca9e8bb6aa7f2f4ca9d837118263074a9ec6ef21ba1954a54553b86e23052a9cc6ef0caa493e92785729b7f14fc2a28dbea28714fc8a14a1b8a7e151450d4bd38a7e2f4aa9bc73f207154d62c5863692cb25942b449ab840e26aaa99c371177154c62c886f50ca654be11285d0aa47006c012812aa96311fca585517a3ca53fe55e8634a26f017c89b54f3813253ba216c3fb085953bea798c18a05b0fec1da902ca97b491c60a54b5a9ea30724dec20913795146250853b28a24372a57c83510a50e9e1d383e0a95711c4282485b876a430442d85b4a46f48dc41d54a1808e04aaa4fc2cf26294b6624d92d8a93b13548e951ed816e15a204cc19101313f667ec871484eb1ba48f6409984ea0262a45c4670ac551fe07f8150a6674ccc2b8538f81ce07729a4c2db165d3f6e1eb85f29f830fe47ed487f89660f541d74585a4964d2426c40998132161460e40998132161460a45bd85b62cca10dc6ad11024e3c43f40998132161460b40998b0a3f0455680990c5216e410d85bd187a38d27e0c0990b0a3f043a28c1ea8e7117c20e545389661b82a23c6550c3d4f661fc8434a71f21b47ea8846a70303143b991caa5af15146f742758e7e09d22c2c2750e7e1612936c4a10a7640922c2c19124da516413a83710b0a53d45d792d717520fec97a874517714b5e47a8aad0b7a16e2968c4710d5d4ade1938368a5030fec972526d8c5209d2701c6531c05496e5d882db16691cae440887f10da3f54392872b0d8e496a90dc6550de21c928f4c45f083509d60c8809984ea026460a50518a3249fca4b41a7913621942e8409984ea30840d382750132307460783fb0e82307ca53902ba5de306a787c5390ae1026613a8c17183a02640d3827518223c3c60f8fc198462f346074f0f9846303c1fd94df28fd32a6088903284eb09d4a554c73a87a0b3c11e427584ea491a571c1ed20a109d60d3827528b20dc45718c7319523c3c41c91e90dd62e72787c37129ea0fec7e48b9d175a1bac826850d138d32a61b88ba898eb1d343f983bc98e70dc424e8f5104be53d45d483fb1fbe20e441d91e910d64f6262cc3db2879315617c831c98a705249c04c2d893a3f7a5f9c47117d719543554bcf8b3249b2571c58506e25164a7a8ba9175e26261fd94a0918f127495b45bd8b3e1674a564275813253a20d3c19129ee231c0d385bd155a482c13a8bcf0b7e16e410a8021011a26241c780bf08fe) (ReplayFast.packedGroup 6 0x1c42ae8c4d51119573e18091fcab9b54d40ff825f05414d669ac903eab97017c02e805b0e1256c436e83489ca70b540ff82471ca533362c488ab115a22bc42a88630eba33329bed37d0b7d5726900827327dd571e32d86e725ca164431b85190c3e112c2e881e52b8d2636309898cab8f03549c6532f8d720a9a992c5ef2add498e1589262a37f05648df40c7812e10ea01cc0c70071472e06291ca82cf03cc0b3508780a6421a8e1c1b52385396e0298e5aa133173484c9324a37f06ccac5488d82ba4cbc802888d0022000c8df55c5808a40f2ae1c8550b6957061629290ab7f14fc81b55bd816a02dc34d55bb82960d12adcd57328f90f7e1ef8681287956de2ce85b8ab6b1b7436a8342ab6717b437051bba37602faad8c7090bf156be2cf82110b7507ee0fd8282ab5b19e43418282ab5702d40ee4d97836203d493c4a839506365c6f155a99eb6092472e55a78b3e50caa29c4b3075d4ede38594529b074edc6c155a5854a0a9c17482829ddf14fcaa24ecd9d9a390c7778e32ab4712b426555a18cf21922969c4e703b93dc67b892d31e7552eea5d827c9eeb120c7ba559faae64be2acec4590ad1566e1b58cd6ab331b0c21c52f989624be2176c0bd05d9565e15f82c50c910bb605b82eca2db00ec8b6559583da0a02ac9c0fb0299477601291dcab2320d490c558f883e3c462ce85be9de33c442b78ef0ab1b0024428558b81de0502ac4c2c90505561e3188264ab0b0eac20c5583829e0d1261dc59b1875556e36f86dd2ab556063288648aaff0d040bc8348aafb0b3411f557b85a21a7aa8fc40b086943e620b92209b4343e419f4d9d9b3a547c6d052bb8dca4aec81f55798e1255cc37055718062019aa60d57116294ce6a608e4b26723ccaabbc3452aeb03fc37044e7816a0e5a26fc4df09cd51f6385947c89cf139c8005573860655caaa8c3250dc12f7627784e30dc12f5605a80b70d3d2f265ee8bd50a762f22a60d551298130ee61d8648aae70c140154e7386d633da71fce3f09aa39caab8c37b163555be167823e9fb31b947ec539b8dca4e6a6e0cce506f6327a6cbc5451b8128a66cb8a28a9db53b460e555184a6091c72854f59cd23e141268f669b3f1c2c25a83050dc12d765ae8afe9b33025c21c4a299b3215346cf4a1b943628a42a68a1ca9e728cc29d8a26a9833d5499c8e588fff015c3ff54aba9863082a3ac1d10e9550a66a6853f1ab11f6ea608c2281f31f6c45640f781ee03e437053ad820250a29b0c6e529e93f1e05b81dc9e6f0c141a041cf839e02fa700c7d11eaa094472c4c3b8b3630ec2dc4deb92a237a6470860b128530ee61d8de91e6e537c3a54de98b3619342309361187619f4a3a4d098e3e3e62630cb69044a380261dc59b0c9a11843a48c3b25de1a7262fc05b072e0cfa61dc59b0c9a11843a48c3b0046317c1098211017234246304dd1982a15346094dcf86ae241a6c1c6e71ba1342620b87b098c31064013819c98bf025c971840f058a0bcc0e9930298770a94150808b18630b141794bf986d634225aec36b16351f4612782591ca11f2e5f6837b17fd1ec60c7802a804706442cd82730c9216e43598c5f0b3609cc324864d08c230c420c83ab0b722fe42df8027004600a45ae83f929e61a3c34393ad1bd208f404582f705460b5494f80e50bfe07fc0d8873f020a0d3c6c18c3b0a02318418987d10f961ec441a852b094232cc5ab8fc71b9d31866178c4918f252ac6304c3b820a07fc93c850d1b3a14ac41c87cf10520c4c2618c3a9b07360c5af8de3197637c46f58471044a3d8aa79cc5f0b3616e4a3ac71b0e95317e6188b5d0b3609cc32487470e8635346bc86510a0e42fc69f4c318b3609cc3268649012e50ec971840d054a0b1435c821105e602cca564b5d8b3609cc324864d08c20fe432884190046009c1d585bf0b7207fc2ff8bf916ba1d0c3a494f305ee317c16a829d058a480c0d881050e2e22543e68837062630c427f955128ea4fdc6095475989632e6250852a986349e4aa8850923ca30c49fb8d3098bf09cc2cd86490c9a118420c83ab0b722fe45ae874307f20a8ca3a8cb918bd53ce8888368997317fc38b8895106e47942838d3127ee348262fc5ff0e2e225441385070a3a348c4fa8d33266230525fcc02304e60c047a8926f06d20e2c8b280bf0d6a022c1514b5d8b3609cc32485b90d66166c139864d0c92118420c85bf0e1e0d3c2dc85ff03fe0eac013802307f21944a79808b05460b5407294d50d0e1c5c44a889b0f9a20dc3ae8b5d1bd20bdc3568cb90996145c2808105029a158c1898bf918bd37a61b48d9b8e721b8265cc1b124f214346cd4b5d8e2e226c3ae87b10d5a32e45ae8fc71bd1366e29591e51b3555466a790c311361d743568d4aa9e71c3c2cd82730c921934230874b275b1a3c05f428981321d241444bbdaaa24902144d4b529e60a249d6858b177a2e24372913915e155b61bc9240aad70fe421c4289a75a40e41448371183d55a6a398268aacf326c4fe81371a755596301860d18d9144e2898356aac7097cab15283a5063f7aab1c3f90c7555861ab833eaabf02d41cc555d86ae0d12aadc3af26a955662c58634a0471534811555792121c426cdc4a11b3555561618398aaa71d2404c5551a4b254d2aa7c7090be955263088b3caa27127424d8d32a047))) (q (ReplayFast.packedGroup 6 0x194c9a292e4ac5b16843438648ac57022c153510b85aa442ab14c3ab0a5e1082a12c3452aee4bec0a75233a4665092b13c6870be5570606f81d6ab7356e40154e5788ce57023b0c37b0dd6182c72b876121855786233845f23893d6638086870be93ce625895849caf0894af04e4d9e72395c7264f399e7209341248f409e733ce41298f589c77014402980571c7558962b781ca8163014406682ab0161588eb02825305c12b863068ae0ac4314fc9a950178dd214ec80b531d8742100498e83bca57f128495f55a18b425682b0fc6b527814066300865b0dda4062246c48d0869587633c91c4ac373e2c2e48f5aa8c30ae411853f188160eba93fcd6d19be0dec64c51c188a24fc28b9c035074210a48e08e11818601a2707c2cb050531a65c18f4d1f0a091c7b34b83970609541258f5497073cf41278f3296f71a6c8b9869c96232db47088b73170618045bd4afb96e62c441058afa96f308141038c6896e349fc3584b6d9c1e2de45b8860716d92de6301860d16f1383e30586110c26383a70bc04528c13846b0d8e170c123842b0dc6050c1e387ab02c0332c09586612c806cac2f00cc033561585a21a6ab09c243047e0cbc8275611804a0492b07c02f0101583680091daac171a2c13b8648ac134aa413e560786ca46a2856c1b302ba42b2879c1f30bbe08fa170d0f305c158161298064ac070e8c22483caac0300bc03355ff85560b9aaadc7f90ef54e9e02285b904312b663a293a705e52a36aad836894b32a3452c822515b157f60f982c7047957ee9f08045016a41e2afcc0e105820bcaafbc0fb029d57d6021812aabe7037c0ee55f188ba0e941f055ef8b8e4c9c3d788450c2d57b68f083cb2bd7003400990f0abd327cc0e18aaaabcf356c50181c31575579616291171fd5578e22984470ae11c9622986768cc3014c02a831e8a9319842a48724abb703cc0a855cd859e090aae3c827266145463739150a78b03347dd8068a78714ec2b9475f8ebe40429d2c44108f14d1621286aaa67b16842fa4b9b888a06f45cd523d882e14da8b3c6552215457632a86e50b22430c3ee8fd7131a225444d81bd10da21943ae86370b9e015c1ad95c6a217162c42c886b2b9a16c270ece1d0c694266219923ca04b212445585710d461c92797c05b01f600aa78dc5cd0b8e3e92786c2ad27893be642a88270b6a0c442624ee784f209ac04c4ed781ce4242769c1ad032d39c6028910a9cc310949d24e5588920e8c1e44e3d81f64e4a71ac1bb22cd317e06e84550866026c00e84189703166c32448cf919e24ba4b4c73f0b09259e39f8352919f161439f88cf118123e60668068919f161439088cf026e0c5449c80b300ba016c02c81dd06a23b4c47e8eed1c723bdc08282f9038207147808951006a3f4c95c836b112a0ae43e6838506261fa4124915c919f161447e89130b9707a499e458591fa172c5c0892f127223e446789551fa615149cd86510b09233e2e58b81125e233c387835691f323e42e58b81125e233c3878357119e02ec2b4893902ae06040c389550a8a577402e805b00b215149cd89691df23c6c72a89671dad25a602f805b0b9a39c47978f0d1dce259e065889100624f0a474c76b00cd16162a286e90b0a017c02e851711d225a42fe85990b0e44e44b348f9862a172c5c0892f119e1c3c1a748cf817615a447c891312723f4c4498fd512aa01742a288cf217123e605c805d00b623e462f4dcf8b4248025c0c92f12a224e471a854512a91d6e377875b217123e61808344919f576c7b245cb8b9624e44a88e350df21bf44aa8545125d172e00f80170e1e233c46085cb125e1c2c280835102564d122e5c5cb127214ec47c8934919f172c46788f991fa502c1b581911239233e49c89350a76233a2e5c9390dc61b540278715112a224c44e88371faa213c47c85cb062a1c2438288fd116a250c4aa95150cd24e6c4a48651057a19ac32383f91f9224d420789230ae215cc23981b5121f02c43f595e2917703bc25284d8845308a42e845cb91f2172c49c86e31176145c49448bb8e1e1c5444a882700b6016492590bd020a22ea47cc5cb119f143449748bb837e2e022e5c70f00ba007c2e5866906f222ec3858dce917722ec46080b303ba1c3c00f801706a23b4c0958501125d22ee46085cb0e4202cc0ee870f0176016c02c84cd0ad222ec1a888bd9e0e38f473348bb899a172c387805d003e19a41bc8dce8b97172c4aa8703125d172e2e5870512a9172e45d89550166077446087010dc61c3c38a8893105e1f5c44a87cd06a2016c02c801f002e39847698105024a23f42e5836b0e6e22f40c8890e917b0be409b902506263c2c18f8e390946092422881e1213122ee26680b303ba1c3c05d805b0ac62554380870506a2172c47c8f07026e22ea2e5c05f00ba016c02c8f071f463d947338f2909a2057446785cb1179578e1b58382a0ff0fe43234e778c86106a2c2c49b112a224c44e8585104e3f54417884f24964044823935309ae15c42b98115073e06d422880d3038e41fc1e54e7180be016473885cd1ced03c607880ef0985172e2e5941eabc30bf418d55df8936135aaeec6512735576e02d83191e0d42b606581c7215a019aaecc53f1215575e381805f00b65756258855d09f9574e306948724ff49fc389489f85f2227c18f52b3a566) (q (ReplayFast.packedGroup 6 0x207484f93a521e61aa474a56a1836e06cc7498e7b01f65a7e0bb90eca1e70aa415582ad05623a0c74090f31d2d5a7602b8e8501aa094c01980690eca1fec83d969d1d020ab40f0884504563a5c18a846708c23a4c747929b1caa06ec26692611cf55a7674280d504a600cc034876d0f8e1d943fd968d0b865a6474b846708c23a4c7478e55099a135473d969b82e657dab4cce8504a6035415886a725620b8cb4ac2871d05542e06f927d1c52094c0199696aa13055473d521383e607ac1524e619ff6542a30ac39f08861854b4a85ad1d0a035435495090b923a04167969908c23a3c9d292131cc15a6606f8059017d5a5e0678068aa1354241e556958c2a0b1406f86b905e51856745839f030a3a5c3e485c524ca1a8c742880322822104b2686150e1e0d5c743569381aa1aa423d5691850e091c1714877a2ee3a040f580d510ee426c433845100ae5a342e192b125463a0c16692a51d1206e473d82412d1f0cb4743568da366221aa84d5090c2d1efe15b82650f7e19c2b45c45f2c515a26afe9687864e3a1a9b3c07926cd5a1618a9683a4be3a0ab3fc24f049a3a54714917707e63a428bbc7c91d2a2114858c3f51c51362e0c48e86908b035415d824d23811f162998d8a8cdf028c2e3824f20b21ebc3f7866f0c5a18c474790b11b1519be1bc86a50b8e093c15691770cde114c39087c503ca3a0c164884526ca08c23e2c6a50b8e093c156822d0f521f1417348458f5e21143348618acc3171cb3e9660a163093c858846b2cfe49f473e81b72d0559fe22e805f0b8e093c9398e8320b241ec3b28e8b238e0f9c71450b18d4a171c05682ad1d221f24746805f08ba0e94b3f96851d1242c49398e8320b21ebc41187ef21c219c4211862d08355a160de96838a663a4ab3fc3a508ba1a946c88421084618b423c917710ce2082858ce910f923a3422e805f0d4a0ab42e380ad0a663a4c0dd81b71cf639f407d90b1252a3a0c82c87af10461fbc23d854b0ce942c605a81cf21623a1a3bece910b860ab4b3e806105aa1df42218447088a3a3474b8e9300be11f473e80eb1ff63a249bc967f1cf559f6000800b233911f6231805f08fa59f405f568180f611043be567d8bba3a5406f8e290bde3a0412785c32cfa3a24b3f8e7b06323a2ca30906b238d59fe1eb83db049e17942e1805f233e0c54a30907b0eca58640348157005a053c07f9578acfb0f6c23186938e764a8223ec5dd1d2a17bc740824f055a170c16586930d163a0c03c81e520b243c43d7882308c60f6c2b4856d0afa3a44354844108fa3a3c211940cacf701b4714519f82aa4c2407e91a483a7108c8cf8e89037239ec71e81d30e624e8a8cfc45f014602ac39d916f2af60e5c350862d0c860d6423c8e83233e206ab3cc7210ad1498eb3a8e86a3670e7c7454feda5623a0a3e4c2b10d4e035422180570f92498c12c824f04aa38a47438e811cfe3fd48408e7d1d1206d4b3c9265073a00341d187871fda443c74787ef0ade108c8d98e930c5a47a2b3cc7c924c6095473f82591c523a1c7fa8e7d049e3a048408e89036a1a9c06a82b105ca0a1422180571006426c433909f236601e4316901f1d051f262e282b10d4e035422187c50f821f2484d8807104649941e791b30cea438423d839d0746151431684231d1e47a4749567782f23a1ab3ac1792b2559ce8948e96ace317341cf845107a159be04581b089ef2e8c1b68bfe89d7325c1bd8cdc89c313ac27086e089e313c427b904e9b8337046bc50ab819642aa50cc50d06ad269e4d38a1889f713ec370566d894253fa5d1c37106d62e8ab35cd231a1a4afc69053bda77a279a9add35b1cbd3ba6b358ee908523a42b35c42b084a3a3a990c0cf26424e92b34c15d0285599e1cf9264a64b119499285ef00520f82b32c01b01354ad606192b4acc731bc23453a5884a4e92592cb0d06d62c92b30c2bb04a21df2b2fd0cf08f1597695892ab05494cf633c933cacb7422c72d94f580220f22700ca871e9a3d9c1248e68950f2a1c128824b1c952a1e79982571ca1278670094f4934f269c4f08a869c9f393c4d7564f83fe4e82727cb3503862952726c1010329391e7268e4f2c9e391c7268e4f2c9e3922b2ccaff2a362cda727ce4d04aa095c1258e4e9c8f093c72352c989524b22b2bc4710ae9595624e810d098553fe1fd94ff0a49594e36c86dd0be5186e017861b1c2221143b756519e42057477f564f84a2096412b8f30a7931b649e4564d9cfe16b4745564ba1360f2ab13c7010b42589ab24c6551319591e0148027061550be25083fb285e21bc31a53ff8e024ffab22c0270329590e53b8ab725822952b20c2c3017d58feb1e826f122d58f60c9802aac77166c0138273240245d42308193083158e613993a1054a036c04d56378b3e08442df5635812e4d3c0c8920b07de56da7f4c3b520892796204843493a311848b2499b93a2279408a899a97af03bc0dd8140971f14cc2b14b099612316c1038b8e95e72bcc7f48bd6a25b44b472a515186224542b19c76500c953ce896806aa6e31fec3f94fe58b1254026d8c0cf21dd36be23385f29b5736ac6da86011b613696303860d1b4928e66d486031b5d286e50d94f3147138569b883fb1fca1b3470a537187f64dc231cc3db0c7158c62d08648aa5f1bd4a97562f9ece3c2418c8f92a68b) (ReplayFast.packedGroup 6 0x5c3e833930aae1b0fac74656ff819e034cb7f570b87d638a2b84d09f22af426c8ab57079c52455e1fa8e9522ae3a2ab82c5c92d8d5c0e1f78e94acc3094415d9660a5534aa4141570181a20334b7fce7d030638a2b7ed6871d115bee2f1823eadf3033cb7bc4451ce15bd62279604ade70bc474256f18f2e2014b0256ef88a2111cb668e8caddb0f8c746560589aa0f3aac6c00d1d060f442e192b084ff38a412c8e89055e032c9f08e7f0066588c14282871d0607cc7ee8fcb04fe3a342e1864323ae3a3a9ffd6051cfd4abe74590ef255e56343b25309abfa01e47415093819609648498386a5430a5c178513d862a08f2337c05f017e49cc16682c31d063a04742807903ca44f4066866f2655421615d8251087e118c22b845d0cea3a4c7488e8f019e5a042a5847a89f7009416681f703ea07ac19b91891cfe05540a6843f0066095c2668157210a3a3498484faa10b1714a7983ce9cc3033c738413983e63a0c03c81eb1cfe39ecb7682cd09aa3a4c26681df0b8601847308e9708a24a849ff8e8f02723a4493e80e91cfa3a141299084a7ff02dc0f981f50b4a58a49ff853329cd58a63249628a54339fc73d84d51d26077c010801b017e116422f8e911d1e04e47148d8b20f104e61d180570066444c3ab87fd02721d42730c1f31d0607ac73f8021254217bc1078e611d194a860f98e8303d639fc266802900425bac74684d51d26119c7fd873b22364a84b5a80eaaddb07cc74181eb1cfe13340148021056e3a5cb748ffb1d26135474685ef2dd711941f056e9856e3a5c1558e85041e446ab73d6a31d125b9cb448e82ad470abc15e96a2adcf0aac15b96a39d0a3a5c074845b2239585e18a806100ae110c06796170eca1da483d96e702f239ec1178e81064e4ac47448daf1d0508be12885c9045d585e06781572c3201b4b0b8e8504a239fc74081eb2d455b9e0ab84431c52033cb2656e5abfa3a0ab71c157027e06cc0c38e7cad47033c1608157088608fcb26c5c31eae3a2a6d7c1b92d71050e73d81831cfa474c07082c1062a017411f85c30e12593483c815707e20fac7458e911d1a0e7c22183cb100240140a1813f09aa03b4749802b0b4636bcb61564d8e1239ec0c18e7d23a63a5400e802d008a593474383271d120fc40c48e8b1d2a3a440c18e7d01a6014c07083eb1d1a110c1cf96a30ffa200484d87e30fea5ae41de8e8308463ba499691e9083e3a4c291856f09aa1542b70c1572bed5ac616092ab04865ac473f4ff5ad2e095c73f8e87065a415256cc0e52311185622083a10801060e1fa8e9501be185474381831fea39fc12a8e8515b20d5ab6fc6a9274918561fa8e95030a0fc48ad8e9107d639fc74686151d1544f62e485c71d1a44f474b56b38b865b6c74882c71d060b0474282cf1d2e014c15492a52d72219c84d96b30cea1a9474a85e32dbb0f3c74656b3817a1c8439196b31d255b6e1638e8300f20b0474282cf1d2e014c15480bd01aa111c35387870fde19c433a86310e421c8c7478e930a6615aa007c1b900a60c64722909f21521ea400782329c8b00240058e44a1fb13342e183db1d1a015c87e54658d4e5192b6bce9708a2114c74696a189ca3a4a8e9c1b3036a467e73d87a3866e3a22107c0790bde3a3402b85df1d2a030405b80b5041e38a407180df2d863a4473e8e8508861aa4155828704aa5a8482e420f83c607fc2ef8e95018200cc12b80690eca1d9c8cf87a31d0a0a1cb26820ea33f03a4748919f0886111c74685ef1d2d467e0728e7d01d23a44060878d0ff600cc2e18079233e3a348e98887099a0044b6b80ab056a0adc7448e970bce17b4b6c8e7b02ba135409f8e93062a44a2b6cc33702aa55d607e9574adaf014484288511cf606d4744833724c1467e0748e9100665a5c2e181ff0eca1db483d8841233e3a042f785e31d2e3a5412b86a32c9a185a8cfc1e305660924116506b81c238a401980e91d2203040578441088611142238e8f1d1a3a4c74b84f92be2467c2f783152d623a04115906b00d1446e0708e2901ca39f40748e91018202d4b6b8e8122365b6411f506da0da59a288dc0c101c238a40748e9101ca39f4b6b8e81016a446c74696db047d446e0728e7d01c238a40ae81b300f201440748e91018202dc44684d52c2e133474987650ede1da442888232d720adc7448e9722de1cec350911b0ad15b6e06080e11c5203a474880e51cfa5b5c74081f503ee00a405b84e107c15b662208443088a3a3c7468e9309e257c2b6bc07902ba06cc159824921ea42142fd8315088a111c74496731d255b560ab815d2da7053473d511585560a1c88a8262ad3b133426a950882df06ec0db8e7b1cfa05bcb4e8e28ada31fecb438fdd1f963a342e183cead9f13e47495103888a440ab66c3e31d215b2e74390811cfd5b264008803200a419c0a0800f04595b1e1fa8e94ad8b170c2e4869d0d6a3a52b61c05901c202fab60c6a105dd5afe1ac96bd833e0652b5dc1b5055e2142b5cc079056a427ab5bc1711d0d11f605380ad0886110422284471d1a3a3c7498e972be2395c23e8e84a24f0ab41598e85224e3a0ab5ac45b0e765ace2bb8568ad630924b57ce87065a3a02b56c0652d5700d474556a983725a9e74396a5865a39eab51c3cb24ca170c2e48e971d0255bc00d9078a1e7035402b844100f6))))) (q (q (q (ReplayFast.packedGroup 6 0x39f2b8fc3651d055986337831501f639ec01280bd087e118c22b8465048a3a4c7488e971d0206ecb7f9660ade3057473e566187d638a4b3096788cdf03ec73d805301fe19bc21f846308ba115c2328e931d1e3a4474b81bb00f65bfc3c3882307d23a2c74a86a32749457e8538e7c8cdf19bc802876b07d638a4b908e8122be3a141f496f11d15448622384451d2e3a4c89087c4a2bf00948af82c12e3d5c861f58e290cde40143b5879520ce03fc48c97211d0a029c8af572181fe23bc128967987d23a52477c8ef00d1246612688f911df0014115466f81f639ec01388ef1d12246405180ad037606cc8af8e931cfa3a140c18101020638a4b908e81049a13941f09679234a3a4493e8e9707ca19bc74a5679a2be3a1407f802707c2170c8d282311d2e1ebc35388230fde11ec33a856d2cf15c861669720923323bc74480fb1cf603fc0768027003e051409f84cd07d60f8471485c302ba0f8c1f48e7d1d0e3a2c7488e9527f200d4b7f847d1d0a5c8c35482591d0239c42f783270d8a2462477c0fb1cf603fc0768027003e06e4983813f099a0f842e183eb1c5205741f183e91cfa3a2c7488e9508fa00d4b7f915f2e463a1474086a904b217bc73886c511dd5c8e128967d2111457e07d8e7b00a603fc07680272e460b0416182bf1d023a2474181b900f2457c84f96ff2d991e4e3c9930aae4703ec73d80ff01da007c05f96c3018203947148e7d02ba06cc09f908711d3401400088e8ae43007c05f80fb1cf600940dd81b31d2639f48da8101041e08fab8fd3ff1d2e17bc11f571d8582009489e515fa11a1ea40a2915f26155c6e854831504815bc68e38e94aceb17bc74b84472d9951f60c191c11c5149de1948e86a1ef0fc4748496784a243dc74a4641849e094474296c31c5117c600f80c12dfe02fc22d8e90841f17a42f886e081ff0aa40128967047a49dc74b86411d1a083c4b380af01da0c5418296750b86179c3438689224e51f407f84b91cf615ac74996f11c6959d64b382a92ba3009411f527792ce0aa4012823d057a57447445121804e009493b85ef0c7e0c14b3a464192ce4484b7e8305041e259c01382bd056a3a5c74185ef0c8259d6a3e96eaaba35a1c4b3512192ce0aa4012823c841f259c1548025047a259c1078e97057a5bf21cdd1210289083e4b382a901da0094107846508ce11847468e931d1e0e6c122831501f639ec26a8e352243401c72a439b92ce009c00c801f07364d5408191268737083c34885c308c23a3c2338e9308ca3a344b382a901da00941418e83056a3a241cd9121062a473c73d420f92ce0aa400f8025017e57441418e83056a3a2411f820f2d955746154801f12ce009c00c802526aa040cad9c23f224f179cad949679d020ae41598e891d060d9474082ad1d0a0aa4b3a96c31c520ae4744801f27f239f48938e9105663a0c15d8e97015e02940138025050619041c99215060a51f439d89670d0e3a4c07f96eb1cf6574474656759d020ae474482a92cea0e5c1598e8305720d94744567585763a5c1598e8305723a2415480250d1a0d94141512785763a5c22d912692cf1ce432086e089f70ca41548967073113860de967506523a220fac4fb03ea07dc27044fb80520f84af896eb016e118c7478e9700f65c6c74083e903e63a0c15b81eb1cfe3a4cb7f8e9507d638a412b80332dee06ec0de8e7b09f63a22b8dc07b08c63a4cb7f81df00aa0aec1f48e950d46421471481831cfa5c660db9102a10b171c15d8251045a1ebc41187ef21095c463188e82ad6318ac5888e94a7ff111c2288e91111e3a32849c7211cfa06cc18a80c11d0a0b3c030815d01d63a1c1938e892d46424c1c38e950fd2177c3b492a327fd438e0ae81b301da000cb5e90e2acd306e43b480532dfe5ae474187650ff604c4004801110a20ae41578e811d0a59a471492b10b8617bc4438e8cacd307cc95895fd0bbe050a7f6c1b900a65bfc0ae939f2c521d943b487fb0f1a59a409f84cd001200442ac8e97264a3a3422188872d72170c7f65629adfe019a9cfc1b900a65bfc0008007000600cc09f8e7f0f2e423495588050b86221c74685ef1d2e156622382bd213d0c9674481bd036a3a4c73e80e51d1206e473d80fb036a39f4b3a8171064a053c0ee83690ab2067247cc24d11f1446e2e197108bab3a342ea85c52d8d1756746839f08860f2c84d881d20de1a8cb63433d9d163a341cf844300ae5bfc22f85d51d2e5ac473e833d00b20384b61911d224a0b0c7408e831d1217340da964b2d710cf622f85d51d2e5ac473e8e8d1d1611ac71483f72e32170c2e68e8125560b0488e939f1cfe013495893d5047e3a0c012911b2c520cf473d571988865bfc7ab815702ba39ecb8bc4e92bed5ac674684431d165bfc0c180e51c5244742bd8e810b9a3d5c9c2c15703b9175622f8e8d1d1611ac16296c307ee1ad42ea8ff31cf9175635a845f058a5b0c71484432dfe4e142e18f5702ae057473d805b09d243b40a98019004e03fc2ea9578a70b00d41cf844300ae5bfc9e0916f1d063a2403c81b5056a39c484f877f0ed243bc0ab815d1cf65ac48768e8101da4e12b8ad6ff08d63a3c774844108ed1a16168805901c20bcc1cc8685017d42ce16290b2ae2705cc8535587856e561ab88c5cd25623a0282ec079050e417272dce5b0791) (q (ReplayFast.packedGroup 6 0x3ec73d8053059a3a240dc8787101a1a14428879b0f0a1fb405e838721fa5aca1e8c0a11d26050c1638e83059e3a5c03c80ff05823a14b8080fb1cf6014c1668e8903721e1c406868510a21e6c3c287ed017a03b401283d11cfa5c6c1c3c1b9099a158c2b5856d0e42073409b83868d0b175c74685230a6622a474743d182860b1c741807901fe0b04742970101f639ec02982cd1d1206e43c3880d059e3a5c05e80a11d26175c74683d1099a15ec45185631d1e148c45443d182860b04742970101f639ec1668e8903720b1c741807901fe03b4012971a8287050c2eb8e8d01f639ec07680252ba2170c1e78801200a08f418a93072df9050e1e880a11d26175c74680fb1cf603fc01284cd0d0a04d43c08e97028638a40ae8e7d0af6228c74787930ead1e060818101004a56ca342c3d101423a4c19c8103020203ec73d80ff01da00943428e29030639f40d981431d2e449caf58245062a421a0a1c1030bae3a3407d80270032007c012823d047e55e42ec8e9502861f24742468581f639ec26683d101423a4c19c80ff01da0094342878103723a2401295fe8d27119c34948a388be2e3a342c0a11d26009c03d80011d1e019c22f853308321dbc2b18423104617c62b6847687a30284749833901f639ec07f80ed003e009474891d108b239f405f81b301c638a40ae83d1099a15dc2b185331d1e01ec3c043d18bae3a3407f87fe8673007c06096ff017e116474840a1804a028474085f1059a44f40508e810be20b3407d8e7b0376175c74684d50206040407f80ed004a38d43cb88050d0a42a403c807b001a3a0c74783d106ca170ca0b82450c8a0ce43704685804a228a2f8c0a11d02009474485f10d0a5c0474282c11147473c3c9c5c3047d1a1674486850bae3a3407680fb1cf617c471a8797100a42340508e8103761354080805301fe009485496b9001a3a0c1e882c70b8657ac1228e97068648a4382872312e51a162eb8e8d01da03ec73d85f11c6a1e5c402908d01423a040dd84d500a603fc34290a92d725632342c1032e023a1416096130b86473a2f8c0a11d025c747429701062a03ec73d81bb0bae3a3426a853902060094120823d26ee5aca050c0fb1cf617c418c80a11d1117c68638e850bae3a342f88e970b9a1e4c07d8e7b0376135407f80ed239e391485440a1814239f48638e850bae3a342f88e970b9a1e4c07d8e7b01fe03b400f83151d0e497c1cc8e830e7e01e434280c12dfe032c05f8e911c5212149d94685837613545c3908a8143431c74285d71d1a17c474b85cd0f2603ec73d81bb09aa03fc342807901423914741800f062a3a241b283928d0b431c74285d71d1a17c474b85cd0f2603ec73d88a30d0a473c18a831907263a223c9c5d71d1a03ec73d80ed057e0b0c7418e8906321e4c71a48a38be23a5c8638e850bae3a3407d8e7b01da0d640c688a305863a2418c9109228a38d2451c1831c52431c74280e50bae3a342f88e970b9a03ec73d81bb09aa03fc00f86852dfe473c74883191dae3a247478967114607540ab96c88d0b175c74690c71d0a03ec73d81bb09aa03fc076908b02ae1a5a2f8d0c71d0a03ec73d81bb0bae3a3426a80ff01da0b142f895eb211642a43428157062a0c6473e8e8901ca0e4c0c681d4abd7009c012807900f63a0caf58e8e8d0b431c74282c50be203ec73d81bb0bae3a3426a80ff01da422c854815d062a0c6471486851d11431e07d8e7b0376175c746805301fe5c048638e29030639f4b958e972e12009403c807b1d063a3cb93972d8c86383ab95d70101f639ec0dd85d71d1a135407f97298b9a59fc8f057278bae3a3407d8e7b01da0d641b28e89063238d48a291c8a18f5c0407d8e7b0376175c74684d501fe009c012824d23c217342e48e971d2a431c03c807b1d063a3c16595eb88c2190c14181930841431e07d8e7b01fe06ec74385d71d1a1354076908b2152055c18a90c6a3c34784af583d0ad8f093412796c71c515c963c2878720ce20148bcd1790465473e2eb8e8d01f639ec076801f01825bfc05f8e9108b2115474991cf1d1d5c8622c85770ac557feb43823ca54b1ceca73445788ae3a42474c1010cdf040c10745d787d638a447485c30cde0c5407d8e7b01fe007c9528e8106323a242eb80a3037606cc0998e931cfa118c92f93f91d063a140f2824d045a41ec890c76500d9175e07d8e7b0cde4a9474083191d120fac714912111d2170c18a80ff004e006400f95ff07320e4c38093552e42094474a85d702061b82b90c0fb1cf619bc18c8e8901fe23a42e1912107d638a4aff83152e423a144478e912dfe4d9e9b39682ae4323a407f97012242170c1f58e29049a4d9c74180fb1cf619bc18c938b1d1157fe16182c91d0a3a0cb80824d26cd4a961f58e29224223a4337831501f639ec02980250bde178c86495fd047a3a5c74a8e851d060b34352970104b23a240dc92a50f8e57fa890c66f062a03ec73d83e31d22110422384451d1e3a5c74991211d020c64b30d1291d11460e07d8e7b003e460a474c8e92d99460e8c180e91d12447418c8e8091d3009cb3083e111d25a82b85c6a10d4e45bc74b527b806a5bfc99084791d1e108c98648e9adfe03ec73d81bb088a5c2c013966107c2133407d8e7b01fe03b493d814111d2422a93dc66f01f639ec0ae8e8724f6) (ReplayFast.packedGroup 6 0x3a1c277c315065a0c9c73d8fed1d110f4618a814c872711ac12682ad2e0201442e1967d10a21df422383879d2a177474b43398b3616fa13fc179029e053427184ef2aa1098e00784cd044305cc0a7421d819639f410e81871d0d0876b7f8e910196457a0a2ce292e023a1416282c1057e3a5c7408e830b8e094482c87af100a051474691b324c9051671497011d0a0b047408251058a3a5c2e382bf1d0641643d587f50fd60b0c74480cb1cfa0514b5b81d3801e053c0a684cd09f20c5474991090aae0d64291819c828b032c73e96ff1d2239ec0a28157214d0516b808e8505823a041618e89063209441628e970b8e0afc741905920f61d943d59005014604fc001806a82870b04aff413d854e497207fc3a3089a1fec1e585cd1d02170c72a84cd00ae1fc43da807b001e03fc74188a90c62148c09e8e85058208fc0ef826706b2067209ec7b5001e5c0493388512d7639fc0dc81bd1cfa4a8c73d8e93017a053c81481d10ac503fe1d1844d0ff6446c1e540a7836e4a6a050c0e92165018e73e8e2902ba029c05680af00c601740508e811d0a03fc744896722520c543d640ff814e02b402e8e81017210fc2fd864126de3a52031c063058a4412050c05d01423a02031ce7d1c523a14031843f017e0284740813d0286424c2bb8e7d1c52018c07f41439c52018c0ae80a7015e09fc9f08e951cfe177cb118fcb2d2903fe21f80fe827b39f471480a11d0210fc031873b0aee03fe2b493a31d1e112474685ef09e208fa050c88926f20c54b304063859e0b4474093791d11003e01385d71d1a0404081800f087e1144227844908863a5c7498e8f1d2214cc210863f0dc21cdc2bb93a2801f03ec73d80ff01da007c0508e9300c6003c09e8e972bd6119c05f81431d2249f488280e31cfa3a14714815d2721050e0a181451cf9050e10e800f027a3a5caf580a11d260ce403181431d02175c74680fb1cf6014c07f801f0306395c7148e8522d2074c401880520ce1dbc48c813300d9074e2eb8e8d02863a0400f813d1d2e02847498e571d0a08740c18e291e1a170c07d8e7b01fe014c031800f067257ac8b48467017e009c72a83c91d1e004c29981d30831087609e8e9702863a040508e93003e051473e81831cae38a41268e84828b003c09e8e972bd60284749833900c6050c74085d71d1a03ec73d805301fe06cc446909f22ae38a209ec0a11d26003c19c80630bae3a3407d8e7b01fe03b400c801f027a3a148828e91028a39f40d9888d1c525b0c070845f20f23a3c0ab807b211505160a2800f01423a4c00f813d1d0a018c0a18e8101fe175c74685cd03064a440728e2908be0bb4179929d04923a3c35088031cfe219c14b97110ce1051600780a11d26175c74681431d02173419c806301f639ec07f91e1036651f473e413d8bae3a340a18e810b9a0284749800f0672018c07d8e7b01fe007cb3f91e1036639f40c191d11c522114748400f80c6050c74085d71d1a03ec73d80ff028a04f474b85cd001e3a2416182c91d0a3a0cb3f90590f5e2014b388e8a828b02f403181431d02028474985d71d1a03ec73d80ed01465bfcb808e911d0a460c16282bf028a3a5c74187950b9a5c3a09ec06302863a0407d8e7b01fe03b416882cb1d123a0c0dc8319225d018e0a18e8101423a4c2eb8e8d099a018cb7f970106723a4474280bd0aee460c16282bf0ac63a5c74185cd2616446434240638bae3a3407d8e7b099a050c74080a11d2603b400f8063036606e409e8e7d1d12060c2bd86931c52228c74b8e8f0b9a0e8c10e91d11d2221144438e8510024a448028fc72dc63a1a10ec57b016a02f42b1818f03b5018e0a18e810bae3a340318e89043a0b0c16482d11d0a3a0c74b807903ca1734b3f932a843b133410e95eb070e3a5a10ec0fb1cf6050c740821d062a018c74485d71d1a0284749805301fe1e1c3bf87ef212e0f443c082212d8e3a148948e9724be0e4c1cc8e8306b21c841318675050a5b023c0c1431d0203fc9b343d1862a1734b39421d80c63a242eb8e8d099a050c74080a11d26007c10e83d11d2e57ac23396b50d261cec7fd87812d8a5c1407540638bae3a3407d8e7b099a050c740805301fe03b418c821d07a23a5caf5909f0efe421c84d87690f521e042e483c51d2a018c111c8ef2161018e0a18e810bae3a3407d8e7b00a603b4111875100c65c1a3c0c0fb1cf603fc029909f0f52426c0a18e810bae45e474643d1843a050c74085d71d1a03ec73d805301fe1734b9283878bae3a340a18e810b9a19440508e93004e007c03c807b128a3a0c747845f0a66108405f94e70c8a2b5a10ec1431d02028474985d71d1a009c05e821d00f201ec7418e8f059614cc2108e970ad619142e68ad71289087610e8e85016a050c74080fb1cf6014c07f80ed0032427c84387a902ae0e1c74b82cb1d06418c12690791c510e1e2eb8e8d01fe1734b3f8230843b050c74085d71d1a03ec73d805301fe0b1415f8e971d06173403c821d2615050e0508e9301f639ec02980ff028602f416382cd05820b3c7418e891d0a3a5c03c81b92e021e1c4068685070e39f41e884cd0af6158a1e8c3d10b8603ec73d805302860b04742970101fe0b1c7418079059a3a240dc909f2136175cb6e438782860f440508e93058e3a0c1678e9700f203fc1608e852e02))) (q (ReplayFast.packedGroup 6 0x38a40a2805d1d02094447581831c52051402e8e8104a2074c10e805b1cf602e40c18e29067a22da10ec70900be01742ff93c900b60d142fb8e8d030638a4b0b91a31d21074e0a281d301720e643a082f283a7060c714805d1d02094402f8e8d00b6087473d85ff001e3a24ae582b903721d3c2fd844302ae5b548af8e90828b060c714814504a2095c1ae8e811cfe44741609055087e087474583d91d1a3d5c0ab85d70d2d05161178e970bfe060c71485ed0d223a042fb82bb099e449405f8e83028a0b0c82c8e890f5641ec3f587f50eca01b40ab81d31cf606e418c96ef2e451a462f6822f1d2e060c714911d087e0f647468e451d22115422c96e71d1e3a4c3aa90551cfe08743484755830638a41d19265100a1dbc03d82c1170e098c3aa806b0196055c34bc6971cf939160c18e291d1623be1e88035111f20143b796968bdb060c71485ed1d021df416092ab1cfe0f2c3488e8d111e259c7484803a09e08fa348c1831c5200cc21f800f23ae01a4747876508be1fec74983cf2c0a5a9cb4e45ed845e3a5c0c184cf224a02fc741814520b241ec3b281831c525aac03444cf8576060c71480bd087e0f2c3a78e8d111e118c22e8e911d263a3c3519681210a06f40f28e891d060d9494781e11cfd0f2e0c1821d1c5108be0c18e2901420b1474880bf2dfe10fc232846108ce3a347478e93222601ec401909b20ce08bc1ae91d7006639fc9558e81252e41647448e8306ca4a3a1aec1831c52094412b8e81255639fa117c0a11d22060c71484611d1e11947469113100a1dbc4019067213601ec2338e93087e5bfc1628691045e3a041318ff500ce39ec0ab833d8d2e5bc2131c1832d5638a2117c1831c524a5c11793651d11060e02c833d1d2e39140c182631d0a0b147868681017d098e87b81831c8a170c1f58e8d067a3a5c1ae8e9500b2110c3549009059e02fc23082631d1e20741d1964a830739142e183eb1d1a0cf474b835d1d2a060c73e8059001e02d407080e31d0a3a4422188ef1d02133c12a8e7f1d0e01149f081eb0646474c0159127073a0eac74583cb1d1e426c87944cf9c8a0cf474b88ef1d0217b42f3835d1d2a038474280e31d221aa41f58e8d0886170c0c18e7d1fda39ec2679693103a208484d87c7079e403426696d91d113fb61ae8e9501c23a140718e9107d63a342218e450b863fb4b49881d21360f447454fed9c8a0cf474b88ef1d02179c0718e9101c23a1406080b70b860fac746835d1d2a060c73e856d0ade3a4c7f682ab055e3a0c74495fd0e764efc19892f90ad13fb60d9844300ae3fb43fd8851001a0f2a7f6c6a90f820b9a477c3eb1d1a0d7474a80e31d22110c0708e85018202dc05a8e450b86060c73e8641055a3fbc4774e4587d63a341ae8e95030639f47228e810b923fb405a80b70182038407186411d0a3a4447782ad08863fbe267935d2bd93fb61f58e8d06ba3a547228e810b920cf474b81831cfa01647f690091d0a028416284d31d2202fc747844308ce0e8c74983cb1fde41ba804ce8107d60cf474b835d1d2a01641279009017e116c1118e90a0130d7474a824f07d63a342e4833d1d2e060c73e82cb05a23a0c7449059201240327f6c3eb1d1a0d7474a8e451d0217243508f0d1d0a093c59c4f0d867a30c474b4e45867a3a5c1ae8e95030639f402c82cf2b9a4ac4ab792a323a63a0c73f8e45017e116c74892131e1a1a8435496f29e1b060c73e833d1d2e116c74884671d265bfc03c83eb1d1a015c88182ab05da3a12722c07907d63a3402b835d1d2a030407080e31d0a3a44155828704aa110c9234d8b80560e946c58e8a867b0d7474a833d0b8a5c322eac28705c50cf687b83eb1d1a0d7474a87c91d0a1a8cb7f81831cfa3a2c1e885d521363a4c40e833d1b174e9474747818f020652477c2ad08861724b49881d21361ea48bd47a389d23a4a319c4ed1d19134e23082c52d85133e0c18e7d001e15bcb4f8e9287a3110c8aa435d9b1643447434263830639f422184671d260fd42b796931d29088e7468e81055a015cb7f843f001e45dc74b846108ce3a3c749807b0746098caf6878510a2427c2e490670eca426c74a83c92d3a0c541114263801e06dc0dd8e7d1cf6060c1318e291caa200c40290670ede01b4477815707a105be16a8e9708c23a3c2338e93074601ec0ef80572dfe10fc007821f03d607cc73f8e8305560a1c0b7905d0f0a427c9c686a90f7a426c93383c9079618ccb4e84d3099e13548958e7b06ba1e8a0b7cb8702dd2e3e74286a92e02119422e8e971d1e08fc0f581f31cfe3a0c12a90a4970f06ec0de919e92cf4aac73f803312ce119422e8e971d1e07d474a82570d464c8474541f583ea5bea4b3c4f9260122a6b7f82cd058e0b3c7448e831d2e06e403c8558901b118c2728e8b2be20fa401a8e8f1d2a1df474282590d524c823bec4f9223913be743877d1d0a0b0415a80790bae032c18a805d065a13bc73d8e91101a423c882888f2a192036074843f22391df62eb91d301960c54743832d1cf61df43f4d6ab00cd1df63b2877d0fca1e061ac91c88efb003c3b5879f2d7a42aa342c5d723a60c5474297012d0e3a243428e87065a39ecb5690e325591a162eb83152e020d648e487e90ed25ab22ebc15d2d4d13e627c93d48aaf46bc74944f981ca39f40748e9109e3) (q (ReplayFast.packedGroup 6 0x1eac83d90050eca4c1c00188f884c305bc1338e908447060c714814501fe3a04156824d2e0247020c3ce7b028a03fc74082ad030638a4126970100a2061c74b85cd08a25ca44a290f12112214400281372c65061e0b78e91028a03fc74082ad030638a412697030b9242bc74781871d06416483d8765238e3a2a0c3c6b7278105be1e1814501fe3a0415681831c520934b8088450446110c74b874f0b86172474a816f1d060b2c05f805b1cf6061c459805110a2427c73891690eca1ea4002806d026e08aa0c3c1b904c23a220b7c0ff1d02060c7148145049a0ab422197010e9e172474a85c3108a3a5c1e1822302de3a24168818704c2462473d426183763a4c359916e830f03fc74081e500f2110c0c18e29028a0ab4126970100a2003c428909f22d21d943d484cd00da08ac0ab8137030d05be07f8e8103ca01e422181831c520514156824d2e020144007816f10a2427c8b487650f521334036822b02ae0c640c3c14f1cf505be22181831c52051407f8e81055a0934b80800f037239ec0b7822b0f5e41ec3b288f900da001c0ab814f099a46820b7c1b91cf60c5493140ff82de0b3c74b814501fe3a443538447058e3a0c03c82cd1d120aa402e9701030638a400782e11cfe07ac0c382611d1a098c749880d0b860f6c11d81551cf606e4b6d4263830638a4028800f037a5bdc428802d1032362a130c4472e02060c7148e450b864f4413182f0830f060c714814504b23a541f48e8d1d16060c71481451d0e096474a970102de0aa41678e97058e3a0c1668e8905c239fc07f8e910d4e111c03c8051073e09849e884ef065a39f473d81870372214440c915884c3060c7148051001e170c2ec888704fe426c4548e7a81ff05bc0a281831c52133c1638e8300f20b3474482cf1d2e0aa4b8081831c5209843528e9507ca3a347458451073e00d40348e710eca06f40da87fb01fe3a4c73e83c91d1e099e2be84cd1145098615482cf1d2e0b1c74182cd1d12098405e9701030638a41cd82670eca1f04036900d02ae457a133c0792e02060c71480510f6a1fc440388512d7619cc0de8e7d0e420df4749857d0ace099c9d185230026100c747439b859e3a5c1668e89030638a4228844d08a63a347478e9307ca3a5474591c70eda1f1c8068e7d0afa5b5c4514261830638a4b80807900a2003c31686311d1e3a2c01a80690eca1db43fd87c707360b8c806828504c23a1c73e88751cf606e4428845108a63a34749940d0afa4614244809916510e6e35286570ca63a541f291551d190b860198253050e0b8403442f1ad5239c20b7c05d02de3a448488e8f07360bc474644cf84b25c0a1cdc16f1d22017489942f182de3a4402e82f10f223a4a192c42308010bc60b78e9100ba5c0c0a281831c5202fc22d8e970b8a0ac485781d389c23a1a0b7c05d028a0b540c18e2903a63a5412c80bf05e22e3c74687c91d2e05bc2338461048a3a4c7478315170e5a9c26a839b1caa000c44742f19d2a0bc41ec8e8c85e3170c21f81831c52051435497010f923a5c23384611d263a3c889909b100a20743b7969320de58642b693851cf9074e0a281831c52074c746844305e2170c2ef85e10bb23a5c15886a7064a133c1298e7f1d0e21dc84093e1065a19d43388e89064639ec31687230dc206e474987571d1e117c297910c899f060c714835dad565a5a192c1831c521d943fd968c85e3074c746814505aa060c71492a31cfe00cc12996970eda1f1cb4c823f02de4c020fac2ab0ba9074e2f181f4828b060c7148e85028a3a541ae85ed1d22074c74082c10bc6259a0e9c5ed1d223a141ae805f05e2074c2238e97058a02fa0e9ce8503a6133c74182b30bda3a44b7f81831c5201441928079213e1ea4985831505e23a1c1ae805f001e02fc1618e89063239ec0bc814c864b0bc42678e871d0a0d7402f964106490bc62678e8303ca0acc0c18e291d0e17b474896ff1d0a0d740e98051017a10fc231845d08ca3a4c7478e9705e2138627081bb1cf50bc631880790f0e1e143f787bd0ce2561c350828505e1133e0c18e290d22092473f84cf1d091a462f68e912dfe3a141ae805f03a63a1c3aa91250d2210fc231845d08ca39fc7498e8f1d2e078403d93270576419c3be90f08eab3a1c2f68e912dfe3a141ae805f03a6060c71480511d0601e415990590f52419c3aa80bf087e118c3c28e930efb13849898e7a8eab3a0c03c96ff030638a402882c505863a5c74483250ab11a462f68e911d0a0d7402f81831c524494348845d0d423a2c7478697806a4c822f6ce85028a3a541f2835d828a5c0c7468e910886060c71496ff06ba074c0a28e9500a2003c88e8e810bda1a5c74182f3043a3a1c1618e971d120c94b5c909b0f520f3c45284cd062a0c64a8446979cea4492348c2bf254117b60a286bf1d29133e15f933e88af57f482a82a4879713c473e435d828a02f48cb8e94845f11ac774932107425a5c32987650fe210020e9c1d31d02051474a821d1d2e17341178e8c867b5b5473e422f828a59e210ec6b51861074e2e182c1260259741764145830638a400781450b860d740e98e810efa4aac1e58e7f0066087474685c51d2e01a423084670eca3a3c74987fb1caa3a1c26a96a52d39087616081831c52259c22b41d3828a171c2e48e971d1a0b1489b41458306) (ReplayFast.packedGroup 6 0x3a240dc81831c52014400280c1029221443b280b527c205bc73f414980263a240038e7b000a02d403c800100163a0c0a48e7f03da3a2c11781d30eca41ec11893e11d0108c618c822a845f001405a81831c52093411e8e8083a7001406081831c52003c167806524fa0cf20a4c013000e39ec74481831c52094c0a48e81063223720a4d30900273a240098e8102923a2a0c3c57b114505be0c18e2904a600140608068829305240048001062a001c73d81b9000a03040c18e2902de3a140728e7d02ba4ab4033416f829201ec74780791d06002418a80071cf606e400281831c52003c0b7927d1cfa057409f90d30f2a067c3f6878082df0b5418a80071cf6001406080b7030638a423580eb02de1fec3c6813f02ae3a1c191832f03a61db43b787c71046061c74a82590d525a4c23c82e30ada108c14281d927da3f9c0c886452b0a1b820c3c1f3000a02d495896fb030d074e00280b5030638a416791c704a63a549588e7f2636061a0b7c1831c52001405b87651032471c74a92b11d0e177c2ec870906463a5c37090e10a6a108cac24149862a001c73d81b9000a030405a81831c520144428909f0eca1e6c84d816f02923a1474582cf238e094c74a8e7f26364a8c0c3ce8d0b860f420b7c0071cf606e400280c1030638a4028800f1d2249f40748e7d1d0a470cb5f90aa829300140c18e2901ca0f2a009c315000e39ec74481b9000a03040c18e2900a2004c9574145800a001c73d80c1030638a4004813f200a3a2c07fc76b21dd004e18a80071cf63a240dc80050182060c714815d1cfa49f40728e85049a3a2c01a82cf1ce21d94005907b0455001e00280c1030638a4028800f01fe133400380e51cfa05bc3fd814500265b542eb8e871d020ca42768e891d1a06d415c93ce828b001400380e91d2203fc22184452d9e3a32009c1d31d02060c71480131d0e092473f82511d2a00140608e8b21de1dbc41181448027074c74080ff030e052418a816f20f61f94002800701ca39f40748e910182060c7148051002622e483187691d0608bc1ac92771d1206d4a3082b90ab20e242e188511d2e1c845ea84410c863a3a117c1d31d0205bc83d8187062a418c741883f000a001c0728e7d01d23a4407f84cd0182060c714928f1cfe078487a93af20d602ac15d8e891d2e139c39d87211d26088e2b7855483a75a3c0c3c00701fe00140c18e2903a63a0427c8707030d074e07f863302de1fec002800701ca39f40748e9101fe133406081831c52003c221929d1caa0f3c74b8e8f0b86172474a961f1d060acc3ff81b70aad061e0b787fb000a001c07f84cd016a060c71484f920aa170c73f9315219213d40ef8e8d20d60f3a0b7c005000e03fc0c18e2902de3a0427c870709c6413c86496af02df20643b281831c52004c12882491d2a39fc7438145800a001c0728e7d01d23a4407f80c1016e003c27684e90e3e09fc7468e930b6e110c2b7847720de3a2c21186a12e2a5ac41d685a10835004e002800701ca39f40748e9101fe133406081831c5213b42748e8d1d26110c0db806d028a055c15c8e8709f63a22003c0ff0c663a140b78e81055a060c714824d01fe133400387650ff641ec0c38261045a004c1e6418781fe133400387650ff63a140b78e81055a060c7148005049a41ec0078e9101d6110c1e4801304560c548a48e86800f003c00396770299001e742816f1d0203fc26683150f460ab40c18e29049a00142278145036e39f493e96971232001c8d087ae828b001406081831c5201448f08261028a3a420b7c00f2cee5a3c0a64145a2d20004b4b40ff801e099a002c16f1d1a0b84002846303a63a4a002c2e1000a39ec0dd81b31d2639f407f8157068d03fe0b78e8d030638a40a280ff1d02093417080051cf606e4744805f03763a4c7fd8e9704463a4435392731d060bc41569701065a1d943b6907b0f8e416417196910b860a1473f905307c1001617882231d22061c0b78e8d00be051407f8e81055a060c714824d001e05540a7831502ae0cb43b2907b20c608ac1188e83000a170caf880bf1d1e3a2c165822f1d2d0cb60c18e29028a03fc740824d2e0201b2178c2e102de3a341788e7b03765a82178c16f0c650b861118e91030e05bc746805f028a03fc74082ad030638a41269701001e0b847418e8b006a0b3c738967d0eca01ec00585c320f63a3caf8822b08ba0c549398e89063239ec286814c85c3061c0a280ff1d020ab40c18e292e02014403c909f030638a40a280ff1d0209341118e910ed20d72167c0352d2d0b1e0d98e7c844705bcb76418782de3a340c38e93088a5b320c3c16f1d1a139474596cd030638a401a80ad02de3a340a280ff1d02093422096971d1e1d941c995f082df003c0b780ad030e088c2668267acee053a131c315001e055c09996d282df05bc74881831c520514b8080ff1d020ab412682610e9d088e0c3805b04c611241118e8e84c705bc748814501fe3a0415681831c520934b8091e104c31724b81422382de3a44848816f1d22051407f8e81055a060c714824d2e02470474b97030596172474190590f5e41ec4028765079a001c47c418782de3a440a280ff1d020ab40c18e29049a5c0473d8e87030e170c1118e972e061d3c857844f1d1e3a4c031857d04c2098c744934d1ff5098e126831928c2)))) (q (q (ReplayFast.packedGroup 6 0x8bc13182310a9a377c2c5941f189908c681f8893105e126c371866909b20c5c445858b2a8a377a117c49b19ee33a42a6852504570fe4063418383a61c1c11594b309360644674818319fa162ca0f8c068457064467841f586f60bf409b92ba83c70dc461981e306e205bc3838c3f1852126c81f81f516d631320fac28503060db404c8c0683c7209c3838371187e52cc61941d38e1208bc384822b197a05bc0fa90c3112a20dc413889b0e0e32ac0e98ca72966328c0f18cc10462512c66141e38e121c1c6558ca70936060c0f180c683a71c241158cbd02de07d4861889510da1c1c65589390daa1b6436b84cb024604745fa836b190e098c660826704be09bc8f3802b07f2074a133c36903220de4a378cb684c7373c139865106d20de47ec4261ac620a8432892e08463511c16a9166845f2e7c1b88bf484571b5496a41f58e124bbc65e8611162d078e65b83f90a59060e38387010dae060c90f41d387ae0eba0c1d5e10ad105be3808d5a82931cac6fd414584e619320a1c32b0e5e0e6209ec40f0c9904e67e684ca815f1b7436a8340815311140de885080c70b4405f401382ae04a4766400f81ea3b4a005c9e314060dec4f3400981a64652003c6950d3a1184326400588124712001c009062a018c74080071cf6000c002800b20aa39fcb7496e48017002418a80631d02001c73d81831c52004c73e815d000602bc00280c11d0a0aac0058e831d1a59347e5400980c63a040098003000a003c0048e8505560abc74180a91d1100260318e810006001c73d800500123a2409c8e832dd239fc0f581428273002474480632d123a02054c1f30151002600280e91d22018c7408009000e39ec0c18e29002639f40ae8003015e02ac06082bd273e3a5c03287652cd24d5a054d2952cde4972031c01300060ae474482b31d06003c0d892948013000c00280b7016a060c71480091d020ab415d82b30c8209247428e971d063a5473f86b5052e0bba004c0131cfa000c05781831c52002474482af2d463a1474884f102dd002600180af0011004e001800501ca3a141578e8905563a0c1588e97055a3a0405780071cf6002c74680130eca5b4426684d50d263a4a009c00501ca3a1400182af1d120ab4740950b2d95002e00182af1d120aac74182b11d2e0ab474096871fb9000e00280b30006002c746801324fa11f422296a08027060c009800501d6000c00596ec8027004c001800b1d1a02b40038e7b000a030405b80b5030638a407480e527fe3a4473e8e97088a018c0ae8e931d0244a474485fb0c8259e2009c00300163a3405680071cf6001406080b7016a060c714831500263a04054844708823a5c74783a50272039473e815d0f5a190474a85dd07c23a2c266906d21dd04e6001831500263a0405484451d2611ac0058e8d000a02cc0c180eb09ca11f2054c0071cf600140c18e291d2249f40748e7d11123a12009c005030638a40098e7f00c63a4493e80e91cfa3a14129868480c7002c74681831c5211142238e931d2e17bc4064013800a02d40058e8d03d659d411f400b800e39ec0028183088611442278e9124fa3a5c0318e928007004c0058e8100060026b4380071cf6001406080b5030638a411e824320ae39fc12982571d0a3a5407480e50bc63a4473e8e8d02722232001c00b1d02004c00181571d0e0c9c1a64003800e39ec00182c70006099c3b687c70eca1fec3da80071cf606ec749801300163a04004822f1d0a001493e80a90662051474681491cfe074c74181f30279074e00280c124ce07d431686a10d4e49ac74b4149800a49f405a81eb1d161e4c1e84145800a49f40038e7b03763a4c0c18e29101a46d410740a9800a099c3b287b50026002c7408009045e3a1405a925f1d065b2c0f191148007004c0058e810012001c73d80050182060c71480512106000c01990871cfe0c540e94009800e39ec00280c1016a060c7148079015200040048e8300ca0d943b2878d22c204fa005c145000e39ec00281831c5205240ae8e7d24fa002c3b2835c8017004c0c18e29000e39ec0a48145000a0304028907b0016214413181bb20c63a4c74183650e6a139a005c07900163a0c9c5822a829308c474281450026001c73d8005016a060c7148261029206ec0d98e931cfa49f413387650ede41ec411827f1d1a211474b91290e760c541cb90632e3d09fe00280071cf606cc73e927d03763a4c0a28013030638a4745927b0d521a9c1c3970a84cf001406081832cf505260a28149000909860038e7b000a03040c18e2900f202a4741938b0f5908c60a28013000e39ec00280c1030638a40728e7d03661eb418a822f00f25a0a117c0071cf600140728e7d0366052606081831c5201444289120828b004c0038e7b000a03040c18e2900a2093474280e51cfa05740d9814510a21d943f44145800e39ec00280e51cfa06cc0c18e2902ba01e4b4281448027001c73d80050182060c71480511d1206e40a48e8501ca39f40ae80131d020c64957401382923a140098e8902df060c71490551cfe00cc00280071cf6039473e815d01d23a440dc80c100a257f474196b90ed258a20a4c0050182060c7148051000e39ec74481b90292427c3d488510eca05bc7408319123105be00981831c5205bc0198e7f03a707ac00280b5047905be00980071cf6) (q (ReplayFast.packedGroup 6 0x593a132c1e5056609926efc5a904e219226eec2730545375e6ff8e049b8718849da4dbd88c239da6dcc0d52dbd368e48c91d92355029e22080d3014e44c26d0c3631c99318e06682591f76471a61fcc630a9a30fa6c5cdc31bf518d621286349b07525c8f889de9afb31bc9024cfd866e091253cc13714f127767dc8f1b1ecd269617189a5022a277267cc44728c933de1ca8f8e80cb00c4065815f00c933c61778f808f1301e4155909e8f0f1e243c34ceba30200d4a794c5b8c4e316a674c2731701330e36c86dd0be9330604b920a996f103c8e24cb5ab2e5262655c4710d61329e373860b0e25328e2308418990f08fc95882c1053d316e62d85b898f309b43254c758d16471262dd20d042617021f2c3e50b71269e4d38ed098a33c2477985ad1e01313e36e8692988b3e3c7be86a71f2931060e18ab0986734a43318d2a9863303c1b98aa6981b33ac5518115181930a615c82b51ea5301e331939a98070d5c3494aeb86e62baa275c4eb1ac92fe6a09836b06e62a8a5fac0fd02a92e3e1bd90b8971b0dec81b4b8798820dac6794b6b96d6300c1b78a7896d70dcc1b58a9a96531d046674b178dd61b9465a4abda6c21bdc6684a85950637d23abc6ed0ead0f7e31183de94fb1bbca8240b180f202c24f4c0cd2c31275e126929892cf11249a54615884a185248cc4432301241614c890486571c1c19544f7850a13da47cc5a11eb123ae2d2960a91bb030cb0048b9805e384245bc45521312236387888c916706a4a9348a980b25712452c3052aed227e1d29310911f1bbc811488d8dca360a444c303286109a6316826890ef0224a1f4875809640f21b0c28b2c1d0b2602981b90f09060e02d81ed01e6012c01582c9204247e41b091530306053a425c03304ae5a5a422c5331ffd0b2e165864323f12036242868107b21872403c123023a42ea166c2cd04851ffe1da92328fdf15c47e085248fd351c438b47e5893648223efc2d508d61ac22cad5b70b721b6c2cf84cb241e3112113c5890b2a31d200ac1b3073e00f43ce879b2136423400a885107a2224411385950cbe17423a9c7530f091f261b38a7d26a91d6e09b875a8f8343147e94233857608ca3dec49b0dd21c5485e889511262274413882f109e492c80884d9117615c401e81b302b2045c069878b22951ed6039808b01d51d6e1bd82fd0eb51ebe40283d08f5b4ac41b447ab847207f23d4c65b199a37ba3d1c2fd20611e566cb82a68f271624a974791848a3f2c1b447898f12387c3318e228f13195432d8e1a8f0f388471386531c491e0eb288e5c8f033cb4785815d1cd5102e205843a8efb36840a647578b22198c2e84755836e4e72327c53723521b5c36d92250e7a497c327474f8d0e471239dc59b24591cae326864705961a7238fc0e503b91b2630495308d6b09ec0fe469386860d1416688028d233c5c77b815d1ca1091616682448d0b0fec55e86348cfb07fc85b467585fa222a339c55d0962487a338c44308f1190601d83bb2ab6020a319c5870d8e4b2c32445fb815e17d22f6d0eb042d17863e1864c8bb32fe463c45d7824640522acc49b0dd24aca2abc2d10e76119c1cb8191031a06c42b593bf0aae005c27f812b05a21cec1cb8191277e119c284856a8aaf0b4439d839703224efc2ab874922dd155e168873b072e06449df912908ce15ac0d883650602155c2d092fb0c9a1564a24843c8bab110c44645b7836607222acc4190a12532a2abc2d10e760e5c0c893bf08ce1d24b0a45558dba16e2296c5df2b9913ee73784271cd913e603e828b1ee113d631391fe89e3094c8d843bf84ae16b40359069077d13be15c82491cc11386b1d8023032d133e3c1957b06d111f6023809a880720c442593c287bb14fc92743cd950638321e5c02904fa0a041659186877316a409e43ad8c1a1f721cdc6ef2a0a0ff492988b102b24d1a1c9c27305490e2623886aa870f0eb420f437d90aa1f3497b85b086bf313c5838b8d27ae31421aed61d2b42364499643478cf2373a19ec67d22fd0cbe1da85ae865b1d0c3728d4e8657168c1ee85f286531b24261431787b64cda178c027003a0492171c2e3021a044454242e39586042c61c42e19e0a3b7c0ad8e64858f14ec6eb427f9b7a15146ee42639bc236fc6f9422f8dae1b7c1a141e3aade19220c1c5a7276d05be1fd92550a5104ee0c1816f207e074c09d81911a85074e2508b6a82771c1c09d822f19e104ee09d81d302de1b8c36b85c303c6098c4f481371fa6225444e87cd0f32132c082816102c6301c06582f9113e0c4c95d82b903c20924019919c84c7145c09d41f5882e191a0f1c13b02de074c0fa836b0a2e275a09dc27f0276064413181e319f109fe0c1813b02de098c13f903e84c7098c36a85b884c705bc2ff90c3030604ec13181910c4209fe6d1902d1bb5098e09d8cdb0c42078e1b58c5a83071c1c69a413b8276225437187148277074c0b7819f0dc61f7c41381e31a4a060c17e837b04c6126c0fa903f25763f6444588930276162c2c787d706360aec1b5924b26b20ee408b87890f6a09941af426383061c1c117c36b187d060e380870703c6349441386fb030608bc5e382631b71099e1fc8d9884c743041da8d7d04634d3c244874a845f209c0c1816f093640fc1178b6b179508be24d8827296620dc0e9816f0db2) (ReplayFast.packedGroup 6 0x54b1f4e95802a55e2749c0152c793a4600a920c922f005448b4a8d802a2a32747c0151dad395e00a8e568f6300543d841cf802a073a746c01523753a2e00a94ac9d130054acf4e85802a5122740c0152ae5394e00a94b09c7f00549aa4e37802a4492716c0152521384e00a93f89bd700548914de9802a477a653c0152405301600a8ffa94ff005488240bf802a02fa015c0150055286600a8fcc92d310945f24955abee0d0a4a8c687244925362e59200929314ec3e04943802a319c9a78ed7018d24fe30688fc92731b341974935841218147b7492f818e0fe42954929812e0a92491c75d22161ab248ec3fb2475244e2388fa891fb5444a024089802a064c90f840f06ca17843258ffb0922022421c48f584e64fbc0a248e1808e132a467c365081e04f432585a122dd230690f81910db6103cb03813c916b005425c923d00551f0e18481248b9700543e145858d0e373a27dc0190339089e1b28198843b0394a1341e98472553a0d3c0f3029d04ceaba814e817313ec71640b3873e0eea03fc4250a49017e7218e670ade399202ec133037a4ae202dc4430791016630386e70ca64e62027c53b27d1008604b82a6802f028c0334015802a25443a381a6802b23f402f8943009e253400a80b90166017402d8059002e008438788e105e601fc3158ca72672226c449821510ca3f541b5891d043a244c19f81e906f250d44aa421d91fa0dac48e804f129a1b244a480232815017e02f807e834f142c4b4407f809e005405c80b300ba016447082f313c1017e02780b90166005c010862111c20bcc10c801500ba016499c404f809e250c311805f002e0084a6f821880bf005402e80591c022382027c01500be017402781a700fe3d1c79985cd1e9d01fe03f86271e6a23820d3c0170042384c03fc5c314fe1c3c6f58015009e017c02e89dc809f29fc02d801500ba01fc1bc833f009e244a078c589034d01fe328807f122603c447e85cb14fe1f744aa40f18b8637a453f407f94fe013e00a80b300ba23849fd82250c4e087499a933a802b00544a6874511fa16144aa85cb069d005600a88e0803f194c355401580fe3a0403f89510c2603c400f80150a2e0d5a00ac93912a224bc3748713112620bc44d8865112a209c45a804f1252148424d92b3217a40440ab8be509b2135c45d81b301a611bc00a81a3038d03c603f8a18803f007c4a8807f8b0a1cfc4aa401f8a7216144aa805f00ba007c4a1870100fe03c4310893f11c223044a482270ca22b5c9b5892f1e6a38a2460c05f00ba1684327c68715ad089e00f894301e2188449f88e10b0a2554380807f0e1e162c1138a19125d089e02e805b00b21ba47f1939904a6091c72984d51c6d03c600f89430b0a2554380807f0a72017c02e805b00b217dc99b85f90ca224fc2c3936b125e1ba471f8fe32732094c470407f80be01742ff860d266e24fa00fc58512aa007c3a18938803f03c432989490cbe114c32886e70c0e1c4c44a88270a72007c0ab850d125e14ec2a3893500fe02ee9a886db243d01fe389889d109e2254408858512aa22d4059804f002e248cb2b847116e2034416a88510f36071c0cf836f0136193c48e8ddd07f201fc47a401f8ada14e446780b303ba23042c289550176017c02d870326d6007c27e8f390c8d03c6373858512aa03c449795d70a02143449a89291182413447e40f18b8603c437386070e26226c3ae82271d0a24e2113c6a1017202ec34c83890a76248c49a8c05203503c637386070e26226c3ae8865112a209c45a805b009e3a24286892f1d0a24e41c485171252492c808803d269a03c478983ef1de103c680884d501e2173c2c982269d1316144aa874311821b9c303871311361d7444a88270a7202cc49c81dd0712248c00f892f0a7624d446b84ab240a487c1fc94a71291235e3878520803f16144aa801f23c6575c280936b126a24a48199655020a235c633819d06ca192404c45859d0a16144978e878a162862742c7471d013a0e2c486010b5d3a0628e83568b0b1c84266858494ff1d144a84a6d94da29fc5c84e7f8dc20d9cb044e7d8dba1b6436f85f9293e594a73dd2b127bd39de32986358c6a1aaa73ac10d24952c2611289748b77167c0f585ba95e7109c43e4adf95e62c22564cad11592153456f4c4da39a3c9a61fcc3d187e3132738c2871d4139be79586a91e3d1ebe3d788909cdb10ac01d839f07a24dc41de47af8f5e1e5a72dd65b001a396a735c52f08be5612713c6471c4d384e3138218814f15bc0534de588a20f3a6d4c60b1cd91e3e3c787e3077936267098de51b5230b46c44b178dd22c5a710c441084e11dc86780849c3f4edcadc4dc383d6370c1fa8e211c3e07ac022805927a2051c10c920d274d38861fa8dc31c424f440f5957d031239aa736cd0506d631b2735d5b5274d38861fa8e209cc3015c228909c9c8b12846914e1b9c36158a714c6e92515389ea0b82a29c4b1b8425cc4b9096e00aa710c1eb1c3f011410c8599274d23a61eb88e90055370e0229079016a4a8c0f58dc30bbe179c9d34dc39b860fb470f4dc3abf6011483c80b5254607ac6e182189c3f011483c80b5254607ac2f493a6810f021c40d4e1b8e8615aa708cd612a9235d2706c4470d4e11ea702c62923150ca641383289beb051423092009be7012410c4de185aa))) (q (q (ReplayFast.packedGroup 6 0x3040e7819f02ae3f649cd8f97037a153c56f8e4702f23bd423d8e25103a207c01687690f3e019c0e48e409c8f3d1c79d8f15211a3d22474c5ff0d8a447c2ff81b1023e3b5c47485f2833719bc7ee8e73026208e411d87090bfe066cad0867906ba09f4a3d86c4833719bc0cc819b0cde04c4a0b8e730e123f742ff8e470d020f6436282ed12524f4c80f4e47833604c4739823b209202fa279ce472735066e33781311fba39cc3a487410e1217fc27990a9210a08e4a0b8df305d6066c00c93d301365692854c68107b211a41c385f2a10b3f743a0832b1ce61d2433784f3026208ec3da501f8bfe17cc27d8ed68cdf39cc098823b1fba0cac2868709060219bc80f85ff0b4219e4b0e85f30a6a083a80fc5ff18de11a405f8073203e4c941fb501f8bfe407c362466f860239cc0988fdd0656143438485ff210a42a42d086790be619bc5c550a998de10d2842ce731fba17fc384835d065604c411c823b210942962f98ed7211301c41fb508598de11a43a485ff017e01cc82c8197003223a41fb50598f6a0262234c68107b211a23dac1cf017e37ac3da4e739fba1214098823b212d04fe5ac90831ce604fc827c545282139ce7cb94109c8f30fc2a685451ce522ee2a28d42827f1c54449882f112a209ca0d924b0936404445d84d709b204fc803966697170f5c25d820e82633f743a090591c8e04c41bc8fdd0bfe435c84286c482630cac38485ff026201c48278175868205d41a441319fba17fc0988b8b0d72330a5c5c32b0e1255fa098cfdd065614343a08b590bfe1c54449882f0e124cf472390590d8a1a0c841813111124aa45c5504fa7920f5c7404e479fba17fc3a490590e821c2499e8c6f21120de41c58e470322413c328909d9fb251a2827d33d0e8217d436d904e9c8f0cac2ff8fdd205a17a40398e4707ed42665a986111b59391e84c843507ae17fc7ee8709267a0cac81685e900e60de4180850d20ce19445ac85ff234a12ec9e98e470e2a3f6444a8a9d16a62d2c5ba8827296542662ff8fdd0e124cf481686c520cf37ac833951ca1131c24180957f065542163289088a0b33f7424a85ff205a0f8c2fb8e1f8d0602fa5c5cdf3042e391c2adcba315fd13ce81c8ba309ee52d46078e03182a26245c5432b8e123f7438785ff20b20cac27984850d020f6436285f30e821484274855b017a02dc1768fc71fba121438785ff06ae56d41cb944500320d940cb80911b2e0a92279d0590e1e13cc29049a78786083c24c908489e70cac29c8fdd0bfe0f6c27983012ca61d04328939b0fb513ce1ed8e1f0656416438485ff134e17cc27987090e1e0d5c1a193bf0962449a279c4f3224d407e1b48deb203d269e1958e1f04763f7484c85ff0bce1b1427485a10a724164384870f06ae0d0c1bc86690e825b0c716839720ce04a400995e7134d426670f823b1fba425e24a80be9c3f0cac82c8fdd1c3e424e3a085689c3f17fc384870f07b64f24274955c86574164387832b0a4117a61c580be86573f7482c87090bfe0f6c9158e1f065612141ef8681205a3cd47e386c50b4a17a476b82ed236e02446cb95a4a117107c04a920a86570f6c384908b0656424636f833509f90cae8458fdd1c3e0cac387835704761d0489384e3072e48a2846c1bd00ae01e415a9102a1133f643ed432ba11608e411d8fdd07b648ac2ff832b0056422405f508b9fba0f6c91585ff2792422a70fc3db0e1217fc70f84850d023cd4b314e1f86020f6c915870f0bfe0d5c845823b047242342f380bf092a387c847c06f07ed423611d83db0e1217fca1e85a10bd20cdc05f84950d8a37aca00508b8e1e0d5c38485ff0bee56c41a286831dae4624844c06f092a0fda5acc6e516b1421e54a906ca10b421430888331a6d42164198b30a1072cc43088d36a1032d043088d64a0db2bfc3088c1896b31ba454ecdcd0c222d6254dca9b0a9a2a72835cf0502ba3992834c30112a937ce1508df30545062e0e7811f0315419e6f58098a0c713b49e4505d9bd654722f4c6db0bd213f282cc7491fb9415e43a84caa09f14dc81ecc6f072d40b634083d90bed38463068e10a04b119c16280bea04715143de4fdd9fba18343878e10a0371b7c9078e80a02b047443a4d0398d60dac68144dba0520d22098c70909321b6c36f95b106920f0c09884da8bf71c2416182c50bf53fee1808ffaa0130c041c68ffbabee0d227fac2392b613f767ee8d609fdf0de43b14fed8a8a492c41390249fcb047409c4fdd8c262cda7e6cd650ec634da7ddc2af01513ea61b98c189f3303cc1a248a5914a560a7cbc54527353dbe1bc86329eb319544914f398d121a2c05f4f358d124c6422e91c49e5b12848cd4f1b854640046f94f13826e3c22786c85310d254d277fc4a11fc93b6e77f8e5d1f223e3c76d8f8b0062527275cce5d256a3ad275bc7010d0e1cf22b0c561017d38c67868e31084e109475b4e319f2e10ac75c40b9817238c4212842b1c5d3c3675d8fa908523e623efc7df269d3bc615082a51dd3036c1794015802a4faa712c0151c4923a600a88e88973005425c4e1f802a387a43ac01510e9316e00a8c5a900f00544034595802a16523e4c0150f91178600a85e08baf00542eb4ed7802a42ea19ec01506793b4e00a9090814300540504063802a018a09cc01502713a8600a96409d2f) (ReplayFast.packedGroup 6 0x209c3e686d1062533ee0988df716f92bde1b88af6961f2c343038b0e96fb33ec59e4b658b724dfc5adc6d50dba1b6c0d386929377171c4dd4b4f96fa2ddc5a28b5b16ca26245a742ed804e00741764c039c8e08fa5b0cc0316c233ee3038b389883184c3058d689807184c6d44b61961e0dcc52e4ae9816a02f424b49c195d227043058ded1b66517452349c196a62704a2e8b6095d329843058ae882631d240984b2580322d8c2ff95b70b721b6c36a90569643047426541e3a562078a176c5ff03333a442dc4131826217fc0cc8e7305da48b4adb86db0daa405426542ed82620bb4590870f0a421c3c0988df7164206642ff85550e160d5c592814b18b6300a590c1310bfe462c28681991bee04c46018c5b031e06343ed8d8b06d63104590860b19f531066c5888d1881362e61f94ed273531061b5871511263f5486a8bd32a2a337a601c0990ab62e8ca7842ed8bfe462a0cccdf702621c3c0cc82ed245a1b6c36a8c031882132a601c5ff0aaa300a176c1990e1e14846fb81990e1e04c42ff85550e160d5c592814b18b654720ccc5170e1e37dc09881991ce6143405e92a31b1617fc2aa85b923161b6c36a859d05da316c0a3834906f20e5c0c9888d0e2a224c7ea889510da20dca34948d1862211c334827f185a506a176c48505da385c3628e93add60fda739cb630261391e16082a096b308fcab792ea833304c4a8e8c5b028e009c00c85ff0e1e37dc6c585550b72462c2e086db0daa2d6420d850d1c8e0d24abd81991bd6550c2f44e47ac26391c05a809a8333066482185369c8f4ac495582a29c27566c6094df7a5de04c26c5cd8b245a1b5436d85ff0b824bbc2aa8c031c2637dc2904e138bfe4dfc2ca8c409bef48b42ce86d50db6052c27688a91dc9362e91684890bfe1704977850d1b162d640c48ee51bb757c421a4d8b8a1a48b42cf859d09124bbc0a38177005610de77280492be210da620c0f3024a012c5b14c07a3d231ba5c5d3fd05452d6636e8b5896c717fc2e04b598daa2c961a28b25068512462488483017d2c962dd957c953b02dc0ed49b79aca35746038d5e8f5b0c043d68c52826304c44da8131134d1ebe30186111649179638a889d109e269c3d785e5188215d24dacd5d0c162cda4d3c6030c222ce24aac54517c917962f28b628f5f26e43058a3a8bcf362c6ed45e58c1637da279ca190dc111a672e82571e850f763848341068608ec8c4420f936a0f744db41ab94c20dcc589414989561b82098c1310a2e3f7409881490d061a04384820f08d206ac27982390bce0cc42ff80bf0dc2423c50c44f383563f74098870f0a020524341820f06f219fc32883570bfe56c49e585a50b46053c1cb80191d1642720d5cfdd0e1204c4387850102921a04341820f0cfe0d5c1eb93250bca13cc273918903560d12279c3012849083e3878fdd026214040a4867f0e120d5c10790690ca24c9423484f321061a043418749047256b435080bf0f5e030491791ad0fb6085c7ec939b1f2e2b7c72344f39fba1c24098870f0a0205243a4835720d219fc328908309e642023d7cdeb1be511a67ee86b70291083e387813106ae1c242ff834127be4f241eb81aba036421a0a4cfdd026214042ff820f08d21b140d587490e820de429c866921ae159454e81490322579c3e0446989260cde2429092841f3f7438783570262140438485ff0e82083c05e848507b23cd4234965318de0e5c4aa420f8e1e3f7409885010e820d5c38485ff03561ebc11d8b590e92083c2f985a11fba1d042ff86c520ce0e5a107c70f1fba17fc3628e13026214041ab87af06620cdc10784ab07d613244d38ecd14352d660d58fdd02621c242ff84950bd20f8c2f990870db623a640384ca8f5f1c242ff8cc30cdf57dc1a241ab8e1e04c428083570e1217fc0d5854faca625520d5c13107ae1c24387850106ae06ac83490868657286474a41aba0362552098c1310a723f74195850d0b860c543a081ab0ca21d245ac871521064e6c47488951126227484c8149104e20bc42785730936492c80884d90f5e15c20d5cfdd065614343a0866f047204c438485ff0a9e02dc24283d90e923cd436285f30aca0bb42d181ab1716421c2ff90891d252e2e0c78b8b01223b5a0d5c2390bfe076c0d58191064e56922a7c32b02623f74286854e971706c40c7811f1dad19be2ff8fdd02620cac286866e91d34e6c8419217213119be816854f8e92424a193cdc307ed04fe2429096826304c409f90871fba062e33c85a12402547209fcfdd1ce604c48438c6f08d23f743a08e73026204fca3483790bfe3f64328905d0d8904c6098813f066e0c9c198823904763f74195850d0e1217fc2a785a11e6a19e42f9820f02062e2c45a80710315153e739813f026208ec7ee87410a9e40f4234454f9ce63f7419587410e9204c409f823b20b20e5a0cdd231115504fe7ee8e73026208e411d87090bfe19bc09f8f352b4219e413e81799bd61b1209fcfdd0e8219bc195850d16b21d2438a8893105e055c18a817928361f6c841813f0936413c33481b909b105e60cd8e7306561c247ee85ff031e05e434083d9214905e6195819b031e19bc09894171fba39cc3a48239047614343a087090d42073c05f87b5018201cc10b88e90ca2179c992908321023f649cd8f9715be391c1918217017e)) (q (ReplayFast.packedGroup 6 0x18c40aa8f8d23d2145c83c812f08d23b6a0d5c1ab0d021a0c3da932e835717fc3a086c505d206ac21fd5fd047a0e644c242439f1e0a143508f7d153a1a7c06a8f5b03be0ab4121420f8bfe1b145d282e905d60f6405f415182a24bbc84341fb85d23e547a192ef0bfe006c21f90c92b4a3e342fb8095281906ae8168dea82a301bc3a482370e820544280913f1dca04ea0a8c5ff0ab604c40a882eb1c4e37aa0a8c55b046e01bc9778741026217fc3628683153a06ac0a8913f0a2e31bc44c968b099505469e985ff0d8a19443a4813102a207ec2f6802904de4ff4aaf891682a34f4c3878131069e17fc022804b2a5a140428b89e102a106ae098855b046e17fc3628683153a1a0403787490e1e0d3c3a082a705422e0c13781ab011e02fa0d5c6510bfe06ac0fd8a1906124694a1c41ab80821c3c098834f0032011c2808517245e054658b81ab03b2393c0a88ecd041d08de2ad813125de1b0c35b9415153a57f411b8df2887f006c14190c91f123dcc7ad85ad0c62092c5b74243849e402a0fdc517024a04e2037c06f03f6512c2ad413b908a31ba043cc5d0bcd01be0fd819f0ab60a1435081310e1e17fc121834f00de04ec62d95af0032009c0c7841f101a02f421f874107323a2c3938b63219626ec7c78f8d1d6a109c064808708f11c9e2ad85ff048601bc09d81fb18b6009c09887412b5e0064745890904821c3c393480d8e82156c121806f027637ac2ad85ff0e1e04c448481fb18b60634ad782410e4f0d3c36286510e4e0f9609883950c1649fc7ad824f1ef904ee4da806f8ab6090c0378c5b101a009c20d8deb0ab6316c2ff95af101a07ec362868302760f943dac08b017d04ee01380191d1501be03786b9027501be09d86830d02156c387824303f617fc3a487b5017e022c15385ed00de3cea54ed5fd047a0f7e0f582a08277156c3a0870f026217fc121834f03f61d2436282e913820f6481683991cfa2e94afe823d06d2169465783df0be63d0c7c4813b0b5a3f324e0c5ff0d8a37ac2ad47278e2a224c7ea87270fb5090e36185ff0ab6090cad7813103f6316c0c7849329be09043a0818d02620e54387834f0bfe0f8c1f889e1169e586c4ddd03d0fb512164c28df2848726d43618495090a156c0fd8e1f04851a7e7078df2848717fc35081310e1e0d3c34f82430e820a144dd8caf072a3df472e8f950562318c7c449bb890a125424989bb043207aca0a49bb803637cc77380be8d3f04c415095fd28290f9e1b58cde84870f9c6e185f683f7156c2ff81fb092a0bac05b80b50e821b1434f94df188107ee4dd80bd138217fc0fd8a9d0b821d2479790cb04853cbe2428f7508692a764da89c1826226ec05e85ff0e820e64977868107b240b4b2995fd06d2421a0fdc7490262156c2ff89bb03f6407c62d80190136389c121c1310ab61d042428a9d18b6009c00c80bd04860e643508b63052e245c13fd4690e1e04c41a7903d1fb219a47908eb51eb63e3c069807700aa0aecb8c41fb8ab6407c62d80190136009c2ff95af026226ec05e8e2704861d0448484850e1e1d2436282a3153a19441a781fb03263cbc13f850d20f227044f080131c9e083a13fd4690262242438a88931faa4e6c79a860b04fd407e2ad85ff137604c44da8e27890a02f4340902d0d8a08f4b32845693771d044dd4c41a8f20dcc83649bb826226ec58b855b1882316c80f8749209e389c1bc94690262156c38a88931faa1c3c1a78c5b004e0f842ff95af04823f64394819304fe171c2e28f5e9c4f009c00c8e27122d413ea348131162e17fc2ad87490e2a224c7ea870f069e0e5462d802707c256bc1208019207a3f64394961b0ca214e413f84b91bd61b1424494db0a6d40f6098927f0c16530280fd4df1881389e13580be87cb166480f86831c4e0f9280fc1fb054531064da855b0bfe421c6f580bf0d0609ac36282a1054612249fe49bb8e82156c098870f0bfe407c62d95af00324bbc48482410e9214341a9907903b231046f589e12b26064c72780131382083c4dd8f16988304c4387835303b2316c00c92ef20f231048db8012a03f156c4da813107b617fc6f580bf0d0650f42fb85a52bfa37ca6e2c3e3075d2e9e3018a1e964b1b9c5d34a6da45a2c9436d8b211d21156e3a4855a84ff09fc29f8dc48ab729b4aa9855a94db1d2453649b5934e26d2536ca6d0c162a067238a4f949e0dc45284a6d94da2a022adca6d0ab6182c5404e098962063c7044a6d8e9237b45364ba58d8a41542fb4b91974a30241b68b9087cb16642fb83e50d8932be6579080a02b012c0154caf8262530430884ea94db537c53643178e0e0c5a536ccaf14da18445784f3b87ee0f6c2904caf86e229b41ba941c974f1ba43758cae97172e2c1504a81974e2a0279ad35317a62cd277ac91705460ba41cc4ee5886a547c2b28c6e830306042654e7395fe0dcc52a4e4786ea2bc2393d4c10e4d2e961b583711749385e5c091750d1a1062601d2b1180537de0478438826337dc0988b7c9bdb02645d1cba309ee2e226d4c049009606c2620c9af0c1627ea587c02b1d224eda481c903161d2df66208b7c9b172ab410a41318e8204c267dc1110da1302e2c385b897270c044234a8197260db41ba8c0b01322a025d3c37106d60dcc5d3809914dd04c60988cfb1bee3102368c715112a) (ReplayFast.packedGroup 6 0x213c44987d711361d741aa820d0c56170c28081651a0233341c493e90ca2195429c82290e021cf43a9837905fa0dac406831c84531bac388889510aa19941148d648ea71c043a94d0187de4d3a666cd151ba6303a3a9c1650dd61c4444e884f11261f5c44d875d112a204442a9657199a0e249f491f70382071416c86510cae14e439e83791a0223ec3a94d0185f2374c8188d3699f3355c6a88dd3182d333665581659a7a35840b28c1e841b1404ac98f09026e34f469b8dd3182507863758711112a2154332889b0eba21b444989af167a238c59b8aff0b164b148228b17041a2e6c5968e7703c132be7ff8c6e98e751b4a0d4c41933e0dcc4e9405d8e923104037805d0c4e1c3c1aa81d91e56393c53692ef0e1e0d549e893fb041d31063a48c4098c7048c08e8e9098832b84387805d188201bc5368c5d06aa1d0431383950a4207ec9e895932c5d31763138a6d18b656bc1098fe498830174603c18d18b52fd61128c1a929326bc57f904d1665128e1268f7c893f094c9e24201826e4984776405d80de1bac388889510da209c42a870f06aa01740d591f5258a4114251803f099a14040948ba515fe29dc4e988fb1822080408683b309863b8c24f83ef07d21d4476f8edd0ffa016a251c06f0dd61c4444a805d15ce209c42a92c51292128c5eaca7713a639d460849498e921bac02e8ae700de1c4444a8855258a2e9453b8727182e0dbc809894917fe14e46be8c14974b0dcca67405d80de1bac388889510aa199402e8ba516de14046934ba58dd61c4444a88550cca21b42c592c503fe1e9c5cdc58b0dd614044db9139181e1ffc60849b7965e1ffc5964665a9de4b1426ed51b2cb2081c5c4405d8e920172252cc13181e52cc60844a384120c44597924b16610176037805d13e6274c4fc8165135d0176387835500de1d04ac9805d0b86128c69b82291a69128e09b86231e1108a63758711112620bc7ea889510da21548fa92c5208a2c5c01f81e11826308c60781370a8a29f485c83b109ba0af43e081c5038239820f0c58b0fae1bac17c941f227219840f08b3080bb01bc02e8b391a72357460d8165841238a202ec06f0dd61c4444e884f113621942c884a305f2199425290130aea01740b28d370a8a35920b2c6eb0e2222743cc822922a2033c0b24665966a44e46a844a58dd601bc0e281c1045234dc6b28545136d128e57f94ed2a5d08a644a8855258a411401f886d23ea226c43282290b22224c10495010406237c59884a50946199483b47df8fbe00825a7c655288e51045e88b9b0d55285e9f484710712595c0db86b12bc60ac45a749a59a1a0fec69142e3934a0b8c50b4b9d93fe41346a54b8385fa2ffa5b7c06f0dd61c4444a882713f230640d58111206611a40c88d4496c7194c1c44b4f838a417a58bd28b0b162bf60ff87a695cf304c333c373155519962c88665078e173a114c5910cce08a2572d4211aa12b866f6951c8bf70b042fd4abd8db24242558c0d51c192a763748abc8f531bb43d4436181860d82111c4450445226606988988bab032c2ea4a6d8c4e170218bc621062d07a62d281e893cf0ccc5fa45d78992175a277c03309dd0efe01983be93830ac467c49bb8c1e33323d4c60f0f5113c601984f089f30b5427c490981a25aea004c1b70011088e0db822285770aec8e04899836e5892422c60b22b92036609813713a51efe1b88b9c8f4f24a4ab180c68e4f29dc4e981c3182d1a7e4cf8375138d1a6e4cf836f13cd17b670785f68bcf430c7ac889a89e71c0476b84f283c312940f045e5871e02fa2d1ce451a41125657e8afe80df01bc5be92ef0929165ea8c8c1a8ab738dc1b444b79a0a180c68043e587ca337224ac06f1fb9124ea698c1e88d3337422bc36b183110fe04c8b9087cb0dbc558422d8caa29f20f0c7d7026e40c418f81e1057208b43d387510b2e128c3f042f58b460f5c25b93f084ff26548fa899284870a7417a4237846e181c570423795ce180c572420f98360dcc55941fb87b656bc2cc8c73062d077e306948083573ea4558415188b61a6a037c06f0356054453689b483571d0409881510ab617fc0d5806f0d4207ec62d85112b6e56bc28b85c1003209040ec81df05d2432c107839504fd083e14b80191de9077eadb86c517aa140483c8e9283571d04361820f09121254098870f069e077c9fe815127a2124c037855b050a1a841f290870a2e084c0ec8e4f20f23c7c74e8e431e2e3c8c01d81aa841f1b0c2ad8489092a2e2c135813e83f705444da41df82620544484849308d601bc2ff85c10a2e17920d5c2ad278905462ad823725de1d042e181310e1e0d3c0ef868302a232bc1ca81fa82a3077c341865100de156c97781ab0262054428085ff046e1d0421f86b9041e4444121420fa99a083a121c5ed04320a6c4c2420f8e922c5c387834f003a0244022952d180e278438a88931faa38c479a8b4a83bf06ac2ad82370262083a0d5c1510ab608dc3878131069e4bbc3a085c3035632bc1ca81df0d0607ee35c824283bf04c42ad82370e8205440d583950e1e0d3c9778caf1e861a847ca81df1eb6092caf785ad1f11077e098855b0bfe08dc3a0806f02a206ac1ca870f069e4bbc6578f8f1f2a111c36281fb05d60ba428085c3050a1a84afe823d08ae24a47b980250052077c4e087bf07b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d424d806f182e0be49b192ef1aa5013e252804f00de1bac3328711113a213c02e8675240e2b82027c4a50cca01bc3758711111e013c60982f906d6335c0c8951326c61d4a027c49b25de1ef417c804f26c6345a3dec49b033e1ef460d853b26c630540c88164809f4bbc3758711113a213c17c836b283e4d8c2c38cdf245a06446b4804f1a8d223e44a88371a4230441b58cd50322348c29d966a8ceb01bc37587111136219444a8827020a047c08d8ae10cea492c6098e9129361b4233ace9118b616e46968b2f0c421b2469444a58cca129403786eb0e22225443688551a4a34d46a887ff0936162c9628d130cea07fc66d87a7051112963758665094a01bc5708711112a21b458b80971a4e34dc24d94c68cef30449258c12894b199403786eb0e22225441b84a51a6e345423481910ced12963758711112a209c42a858b258a1294188836b283e1f9c6908cd509420644691480d894a30623f3c711112a209c3ff924b1a1d1efe29d87ee8cef4b3c6a246658a2e017226cc37118250dde609837117590ae6a758aae82cb0be45c1405d80ba326c02e89fd02ca0174a46416580ba52d40b2805d0572357c60e86eb21aa0dac1bb8d2b209a06446a44377967601bc3758711113a213c449882f0fae226c3ae96351a320ddc3a184ff032235cc69d888f1a910dde6b7894b128e01bc3878d550e96595c23893e907121c840e081c50d62114c16c87850fda219c1c28b090ced0ae602e82b918390c7636694c6857301740b28d6f1296251c59d806f0dd61c44449882f0fae225441387cd10aa0be4960820906d61b342c6858f296e31dc082810f020e34ac3a884cb245e1f9c2548d492ace34ec18f831d09b2074c15c81bd0709059602e81651abe307460390d482cb017403786eb0e22307459d88950f9a1bac17c913904120c4c3668105022234ac3a48741245e35546b98eef1a91017602e89e302ca0174114c7bf17d905960b2805d041b519c5f6416580ba01bc58a820d0e2e224c7ea889b0eba327448a891117da05943a18ca128821954a238bd1055e06f435582df088a243a0b2c05d00de08340b28c970e2e226c3ae8c9517da32741b58c7f2c6a3234238801f25de3262106c05d00de059464b8c5d17da323c38b8111112a0ca436881ff14d9059658a8bed0b1608248ea416383862ec202ec05d02c6059403786eb0e22226c4328e730d924bbc107405d80ba52040b1c163041a271c1b889d2841b058c106806f0dd61c4444d8865135e1b244fd88c3117e067c0b288931faa1d743878355045215b43a18a0328821954a238bd1037a0dfc35582df088a41d431085831e5508a60b188c3117e26bc106819f00de1bac388889d109e226c3ae89f704521ac435582d905be195c2ba8be5036e41c2114c46b08e24d3c4f7420d82c601744ff416391ae083402e81632a6608a4332820d02c62bfc114c6eb06e22eac8268ba303222eba0b1c8d700de1d0c0b18229050a067c375871111263f5444d875d11fe2bfc47d8c2328821954a238bd106f60dfc35582df01520dda114c16300ba307a0b1c05d02ca235c106806f101a08a428386eb0e22226c43286c9129222743cc8893105e1f5c44a87cd26be07fc1b58cfb02c633524a4cd2927c634e20b1c74302c652dc08881911a4234c44478d2284531bac38888931faa226c3ae822891af2524106816500ba01bc46b8ae0936f0b6c5d648d78dd61c4444d8865183e2bfc36488d703f6306a4a4c9b7041a05940378ae10dd61c4444d8865112a209c4a486c9142e235a58dc021043a24a250bc1fb07ce064450b41fb8c4207ea50bcd291952351a4a4cb2f12920dac0c88b1a936f0174106880d8dd634b45ce8191092519965c496490e86308a106c5110419058e17c86eb03fe0c440b1813726be34e2114c8df11c62bfc1b88b4f0e862d02106c20d02ca01bc37587111136219433286c920562b8403786eb0e22226c43286650d9222743cc88930fae22543e6822925de0f9a114c229101a52dc082937c901b0be41888163026e14043a9d2ef1a71199603786eb0e222274427889b0eba2cd457f88e311be2b841b8836b142e2c6cb1a8b2c841b017460f849302ca017459e806f0dd61c4444a87cd06e22ee4387889d0f32224c3eb8355041a08a60ff8211042652dc74581052b45083617c85012b2634f409b8ef30622058e0b18249063d05960b2866504190596332806f0dd61c4444a8855258a08a40b28827174a2f542838c128ccb14440b2422982ca08a4288820c845301bc0b286eb0e22225442a92c503fe162c43686650f4e08a41048c0f2a22144460842298dd614444db4201854a534415341658e1e01bc1aa805d02ca1d4c3758711112a2154114870f00de0d5402e81650ea61bac388889510aa080440648ef95ca2684768480d82520764a4081ab19f2162cb218dd3038630440868ed0840301bc02e816504011d4e0ec8e4f1e5618ac1fa83ef07d2170c7218f271e4623bc792420183b21c3c3758711112a21541aa81ab1ce6162cb218cf9038614041008ae683c339a4784815b1dc5059602e806f0dd61c4444a885503c20594114c9f913fe374c4e9416580de01740b2806f0dd61c4444a88550cca21b446b820d162e2e6a106cb6f1a4d05963758711112a21540f08cf90cca0a140cf870f113a) (q (ReplayFast.packedGroup 6 0x3a362df859f0daa1b740388e911c4f051c71340718122047c0384dbf9b7e300a730cba319cb0ce46c18ded19ca1c3c2838e611d2616fc1ab88bf0b063a32749c1d1031a16fc748811f1d1938860648e209cc30c047304e8d836206340488e909cc340e438b88931faa225443694b5108e165a70fc65120fd360ea118e1f1cc20ce46f6948d1b06083a73ec1131ea139ee1ab8c4e9cef1c141c68e7b1ea139d632892249cc31d0470f4e279c4e0d22722cf0328d1360e7a8825f1b065202714c0af1c4f562486b82a09c3f37b419c8ce50e2e2254449886d1faa5234a3494231726083a70dc6471cd61cf2707d1ad245d318e36d8c63099538361378f111d15313e36d8c4e9c170dac1b889c48f570c0c3d549079e6e241a026c04d005536ce11a80068c9f166c6d9864e96cf2d9c2388b469c1316fc631937c9bdb0ce40274d7d91361d7444a88111af9379e23392209b8f3d0c7ad82471ef935f643c838907f235f26dfd2b1046a3bc26d9c5dd1b2248826bec651244105e626781789a0b0b0c1794cffa8ea06c267cd2b1256d33962ff91ff00dd3336ad48f42978738048078c6896a736cc6d68bc316a5332633c95a12c3a57f46c885f697874f5c5e14cc7a93214d46cc4ca99ca610f25b7ce911c4907f60fe86e085032dbc14041fd83fa286264dd14f22820a8a169c38f04f20b4a644c409017d29a6af88a6899073c349624a69add6192a533ca6b14d2405c5334c819a3a35c41fd8d4c98bb188c362468d8d1e1a3405f42438092090a605cb37165a23f45974be58ca60fec2388e1c97ab1a1cafe96308b77090429685ba957317fc8c5806e8e0f1c1c1ed8e0886df2ae41b78ce497773a1421c49db8962276a5dcd30f08752e76168839697370ebc0154b83876a4a0a5b7c27d204202f43478e1b0e792d7e324864b0b4e10625adc1ad07252d5eb1c804707252c6619e8648875f12e41d743cb8b960f2c01545e18056105c2f041f58b9607d40154b17803e3f04a534b098b121742332c6ab08d6199257eccc90c0e331a25bccff096d2b8e33c85a118b129365268bba955f172c0a44a179402285c55c45eda82e17b21b6c36d17750dee646837b19a52a16206848708690db61b68ce4950702f41cc44b38966543a1e5c3cb12911a7605a80b70d390ebe20b83ae87a70e941e9872a947328e46da4a4d86ea2ae250bc1c31ab128563008a4c941743646f34949881a19324a3c45f0c9510462088e8c927339a4795815d1e110f3654183cd150a14ec6ec490f8db21b7c46bc3e909f9230e206917486333c147c783191ec522fe2cc8b5a8d6326fc3588b188a5b57f42968b808823104405f488f911e171c2e48fa6911f3d7c2e28f6890b73ec47ce842b1d79001e0038648901b1f9c7f580070b4e400a3f3c5cb0c911f967998ea3051e3d4a3e0ca23145e153452547bd942a28f4517885b14151ede14b8ae28ebf00c401780028ea3032c0e646319f8a3dec3188fbe858f13547d34263858e098a358c13716ad19de5a483fb16bd098e6e38e0b0a9a098a163cdbf058e098a33ad57d0689199ea8187128ccb21b49ec95588cb30c04b228e808caf49bc76b8e94894b008449482bf2551017668983b51a49013e0278c9b094a017432b804f00de2b8464a8bed191e0dac1b98c7f15120644a648c9280bb01740278657041a2b8409080c7269e568c917917c8caf013c64a820d00de013c02e8717112a20dc6468bed06d631fc0c88c9307f63f242868c9086ff320c64488fd1901013e1bf804f29690dfe1bf804f2919150e49c8ef886ff0174286837e870311c41c4965727d21ac4af182b1036e41ca1bfc04f1a760dfc2528d5486ff013c1bf8d6f1296251c0cf86eb00ba055c0378711113622743ae884f0702346404b87e50cca34aa239d37d2c6e084c09c4381acae11c49f48389036e1ac42a182b120e50dfe02e850d009e34ec3a4804f0dd601740378d550e220dfc68c809707021f9469543818dd601bc388889d109e04843a08c671ae606fc913437f809e01bc6aa894b128e067c02e815706fe1d046b9437f8dd61c4444e884f11263f542a290b914fa54a42b9838106fe578c23990708b47127449743b38b162bf496242ffa9123052134cc0f06d6334a0d1d4bf1829013e027850d00b905966f5962b017d01c6038804c8227097c6c1404f894a013a084d5130b4501667298434809f013c375805d00de0594389889b10ca1d74084866525de044c53b8c171826304460f8c1b09360dd400f8d8300b21b249b1836f08ea0bfc3db411385f2506c1078373101a4d8a084c6eb00de1c4c44e884f112a226c28b867715c21f9c53b8c17182623fc47d8c191822307c089875f0212162c24d83b31116068c17f89230f8215d43a886590cae151c23a877e82cb013c02e806f04d2189c28b86eb0e22225438786671826304433a951d05ee0594a6f95af0f22083c1a792dd15fd199e37582f9283219d43334269809e1bac03787bd0912199438888950cee1f9c53b8c1718260dbc0d18bff0f8214e413484348fcf1f9ca354677904e06ac2c5867705f20dcc445941b101b126c55547bd809e1bac02e806f0a2e1c4444a8827101a223c3de81aa911f1bacaa3946a8fcf215418892c48f7b1f9ca0c46758936302c445404f809e129628e805c809f1294332804f1a4a) (ReplayFast.packedGroup 6 0xd3c38b8893112a0f840cf856514e23ed47a58adf07ea404c35f8e671f0613c41af4ad5881a10d2538cc3f06e229c45e448eb96160dc457a43e18316013c4758ba107c22f1c2c180970a22365a475c3e115aa160c4754ad5890e0f82475cad507c2062c475809325d123ae5ea83e10316013c54285fd086a10245d18e8b11d602fa5ecd33909292f562d5870f178e0d5417783e10ada062c211819f0c563e147958fb10af203547da844508ee207c3cf8898978f14741f04adb84e224a21f0c70f0b5638441f04ac7881a00aa1f0c04f03161c3c2d58adb158e025c9788ba115764f4c04b83510846067c5e384bd0a021d2c063934f08120f843438bd528290f8631583e11d7a3e747d283f1073e39a45e5c0c30c812f1e6cb819d0e3e37725d0c09712520084136949908792e7e1f38c1a972f1684343962d0e0257f42fa4adb83162b1c04b804f25e21c3c38b8ac7009e2b6c5cb85850e952e5e44d875d031616ac24987df15f34f4c0ce4adb8e1e062c5638097050a0d3c0ab84230b5618ac75e8adb256a39a256dc17f030a319a563cba315b6013c2d0818b0bfa2b1a56dc5ab042e0bbc387834f0c563e147a68495052208245c44ad7823e063456444c7876a4bcc26348b5831e22d243fc40d0b4e21fa2fec48b209117d62fe83e90be92b56308860d0e1e16ac57c8b0a95a7102422d843487a70f5c1e94ad1957621d2566d4cb24152b268c3864904f600aa563cf391585047e08f945894e3450c5384ac38c92191c7738c88957700a4a2d4a9b8d1a57224b2c1ff06f218cc2d8420d913a213c44d875d112a20448fb838083bf2a6c745418b841a062c0ef467d8a2225920c5d423009e062c1068603041d083602785b5041a5474a118585075a19f410743ad84e60e4c04a808f1292245c2f2868d0812192a106c5b5009e2aeca1183ad04191f2613993a10726252404a8917150637b21d6d4690dd61c4c44d875d2a3a52041398949157e0eb4356837905aa1f248fe4abfaa3a194432d8dcf041d2aee3a0951d0e922aec2da8abf284650b40278ac106f251a4781853f29112b0613989492b9247f435c87c8957f501c38988931faa508ca348c17009e30545ca8bec9577013c2da951d0112508a550c40f260a2a8421c808f017e0cf463c4aa18d6e31e42484a9f84e64f6a54dc27b122d02ee29c80ba94df1b943758a6f280d2a462078c75238a3ce47298df687b71684343962d07b657f456b4a7197b22e7c5e38eff179529be1b88ba094d702549784a678ca2373a532d6211c3e4b9a044c40f028a23d436d808892cb103c2808965240916d62d585b490cf09cc6e7868b27b51c96433872494bb009c0cb45b5986229741b9940314ba0dcc02785b514ba0ae40ff8c23216e538ca118585183516d652e82b903fe013c1b990c3216e306c44a889b29c6508c42a875d068e373c2da94810ca20ed41c4941b0a22305a52eca5d057207fc0278abb216e2acca8e85852845297637282b903fe297403790c31fc62254366858b10aa1f3441b8c1d152216d4a5b8543020a2b0491785010a222b545668adb202e10949734a5d857207fc85b8a650c1a184452e8ab32a3a0d1ca114a65857207fc85b86e50e42430c7f188951136224c2c386cd0d9e21543e688370eba3f542da83b514ee0dac1b88313020a299491785110a0229ac5378a710e42430c44a883714d622744278a671536051490083f90ca24b9c7cb8ac695372fe454d93e894df2a845378ad3028a0fe49734a718c463322535ca9f14d62b445648b97028929961b8858714ca2afc54c827324020d1c319865115860de4a43836905aa07bc6f942b980e206ac6188e2928460c04a8e813114e22b9c3748e7b28362d5ca46858b1d260ae49428711076e225444e883710da213c75094691ea2097c86e863b05fe0fe498f8f0f24093a864498fd5112a21b42a281d3217254a498f837924ae479a749c1311cf61444a0d4e8d8a9a59b273dc6e90ffd29c6714813111fa1404a0d44c5876a1312533ca6b14ce11c45384e618b423a52714ce2918611e4e32d87929c53013ca8e9423274209cc5ab82d528360ed497f820f2c5a58c41a394690ca2520437295d295fb04c457e47938c0a1e4a35ac5a90d69389e01196348f5716943d54ae38c462b8a54ec4cd153925262d3894887bb0c141ee45d7823a175a706c60322a1382600e908a919f034cb8c48c18e0a4022044c089119e23026f6c0db1d41294e1b9836b14a529861b98a609b070dcc1b58aa496af58e45ab8019245e065a672c1451bea10622a1c8550a852f7e10495c2933b0dcc4ce4b95ab7e58841bc86512b9118d632a863495eb2e5457a861317bd150e1da854296a70ed42da435f906e21547818b53251247ac1af44f5ac8e4c3a179c38d20d101c69af807082971d0c570414786022e8a038cd831c12052c6c18e291bda1c3c67284f50e0a0ce42df8dbf0dba167c038835705e60d02038c5bf0b3e1b7419c870500e23a440a3834905e70e44ac482a50542022c1794ce59b0638a46f6870f09ea3d44706807118070d5c73b44f58e1e33943a5814b8e8233946c184f51c52316cad394331bda1c3c60386d50dba300c71386d51cf6052c2904e2999ca0ce4570469382961a4a672c7430e920ce46c18ded0e1e339473085bf0b3e36fc74683571c51))) (q (ReplayFast.packedGroup 6 0x297a0a4c14913fd2ab60fa89fa857f387c3298d7480432c6c63380f5012e008449486830816389c0ce4021978e2c6c63380f5012e0084341840b018e4c3c1b3927080432c6c63380f515b6008455689d08043008415f8b1b18ce03d45e3944b15b6064466392a8978f1b542df8b1b18ce03d404b868308160674a258bc71b9b09ac6454bc78db22c6c63380f5012e24a49718683269e102ca4c8ef503392c6e58d8d0123152b6e5e3859b28761a0c56d802a9637512c6e68b1b0d06063c6604e1f809e35c26e6cd012b6d230e01188c29717565c5c54d9ba7a61ae436194cd129933461ab8bc8999309ac1514c8b9ca64d3a5fdce531b3117860c985e097c3189c2ca4bb38f1e56825ccc6ef0caa51da163cfb7058e3c2a275cdc1039e13aa5bcc6f50dda33424e7c545139d18be2508e1e81e31b9c078862e96e7006cb084557a762155a590c6a308f12bee2918564879f46041e78f9f0b9a3d72559c37501052a4e5498afa842b36a410a4a9f82462862549ca9316f248445cc4a9396e62de45f04a0b832206344e883391559274674885be9187166ca1d808904e648040a288c3122e38fc4e888671fa23982378c4a10a9a466a07cc6f1063603e481b48919cfa013a444cad705a1216e1808cf91ff520c655d8ce48d9f1b3c960480780de50aa1a8c06f288d0c8619083508ebf084c74b468384260844015434d869a1bfc1ab46818ebe019a036c0cb00d919fe33f922d0c4e16742cd94db07ed19fe39d940c8bbf05746d844e780ae01ec224909e893f0ab4123936c86bb06c4143c0f52be90a0e26e9659183208145d941f59566070c6a94149956e070c6ab409d813a17fc03781310b425684b0e867902924cf42f981f3074a07d40e7835c83eb12ac9078b210055052604e806f0cf256840a48123023a0a0c0c881f504e22e8a141c09d00de17fc09881cf1991052636b84ca813b027402787090a2e1d040a4870f099648bc25487490aca57dc1ab86231f6a3c247718a1b187e05640ad83111e5639a48ad8f4c82cb30741048b3a82930474091809d009e13240a48889100e00ac3118fda829302740278123023a13244d3870f02420d5c33f86810d0616ac0a4802915760a0c14384e702ca127c28081a6893f0cfc2ef84dd1e990a1e09081230d4241e435c86231cd23e747bb8f4d1f0a00d41558287093d05262648123100e3a5204ec5a12b420274384885b04f60c043708149143220c424494cc90b70274b0e885b1122105c418489190b61c242d0901b029220c242dc6232c3a10342d0867926a207a427d832a813b188c3a095a10cf21c3cafe81cf15c6505466486c517aa145c0c895f7013a0d541ca962f10b63232418c62306ba1c2466440879416021c6e6478f842e1d2439d80992b2916be2d78a930322322a395c373152516be1b98bfa885b162c7ef8685107220ec42b88150b5e1a8c21644d78b3648b4977872b15a648820cdc49b0dda151453e819b07fa22ac45688b1104e20c4427924b09ae15cc01e8891078a1e3a1cdc54509360e6a168c0890b3633a4139943b1292245c71f82d1153e3f446cd4c8b99160dac5fd45d38c0a16242e94f4381ba1d0424b4f3b88563fc41e84db3912a224c41b8fd514c9078e9588db303c53cde0948ed09e6b110421290949e5f0d8c9384f198f1a1fec26a844f29ea4e1a788c03500ce36c40658f189417021c5054d05938e0b6c4ff4a1dabd228724dbc9b71a79080610082a101b63412787c0bd222d3c3638f81b0853f57f49ea829e9df34c3c20c4ef585860da2178c2f1024a3a047cc4eef9c9616b472f4ee5abe606c215dce671e523d947db8fa301960aea5e4c6d717913b767af844f1ec93b6e09887dc989f1b546274ea184de1eaa10ec2a5043a0a9a749d2b12afa0da273dc6db0b3a1a4e3858e810d2600aa714c6db28762862182c70b0609387e29d94fe9c3b166c6f691fe886f189c24492ef14da48b4adb91dd0db61b5474888a9086d2c5e388889b0eba2c5a708c59b000d37de2b892451bdd37b60f581e2901b565c4064c89962218ac7a04c798e1256847f3933c96174d3c063846b161508ae1158e1c938724a401082bf29324d3a4d4cd3d248635da442d583110a053c1a1420b841626a2271c4e3067526a64d4820913850c1618295ba98eb0bc4ad14c5da61e107a5fcc09325e12f66092922e97ab048c9174bc98db61b7c4524b9ba45e048c08e85cb17352f1e20680c68337066c53e4b0b87f22efa57acd95076a36da1afc70506bd2b5e180838d23f926ae90f9351027a47b400a420b841626aa179c70505e529c6aec8c1494df1b94a7249a78602195a26ec5ab09b921fe79c86488f5f515460e46b58fce193423080628ccb09c445a44f184de26121f0c6550cc90d7e1c693de839f0f8424481cf269e062a0e7c3e109120f843a4804f07c2073c3a0818b06be269cad086791dce461ca66839903bd0d7e02785ff0f5e1684ad086790d8a4d4415f94ba839f0f843a481cf0316013c1f087411746533456a81df2abe464c1af867918b90d7e0c5804f03be16ac10b870f069e557c166907923262f620e7c18b009e0f845d18741039e53341af41cf8b42568433c961d15ae3b9c20481ce86bf062c28b81570b56085c027835f10fe3a2c0ef8e3f059a1ad21afc18b03221c3c53785ab042e) (q (ReplayFast.packedGroup 6 0x55440e881b213620243b982231ec20e8c2138e5507fe13542918ef706ca4182111c0691ec63d6401c8f3303da0d94b96415580d23d8c060847708f65a4c21184270d423d9c0aa8f6081f701a47b18445018202ac40e8f72815701840df80691ec6426c3b488dd02ae1a440af8ed5034e1334053c9191eb902167b480851eaa038472880e51e2e015c0348f63014e03ec837881d10321da4055883f11ba19b411181570d22057c2668e3e81f701a47b184450182197c79d8f5c8157426c3b48de52dea23742668ef702ae057c71f40a79e2e06dc03b80691ec611140608009213e1d9484d83ce810b01dc02b80691ec6111406082b10d4e2ac4467881b10323c5c3b988510152037c0dd8f5b1ca23bdc01780fb010900060328f5f00ae3d940348f6301b603647aa8f1700023d8403d80a71ed20ac435388ce814f3d841d180d91e2e036c7aa80d71ca2015c0348f631eca19447ae8445006a3cd42129323103a206c05387d104a61fdc40482ab077a320c30a400d859e3942000c0d91e2e06dc06d8f5500ae01a47b18445018200043b2876f0ed21fec4118789001a11dc5588f53073a108c6de8f688003036478b81b701b63d5402b80691ec61114060800108ee11ecb498ab108461a847b38f6902aa3d4c3c480ab213600320aacdbd2782176c98740ab873e3d72006c0691ec6036c7aa8ab11ed211140608477084630d423d86a101b23c5c0db80d71ca202dc1e48887099a13542e18ef727821a747a9872101621fd42a985232b0a106437080270e0a0552000c0d91e2e035c728805700d23d8c22280c1103a206484d80ab0012000400681570d220f2426695f68157036c7aa80d71ca201a47b180b7055e0ac41558f5b1ed23d4c32180ab083600a41ce930f2e5a221c39c85c3099d02ae06d8f5505563d4c1588f6901ae3944034884b1ec501960348f631eca11144ed80651ec20e940558ea301ae036c7288f5505620aac2ee8f691ea620746de87691097023c16582cf9eba4ce416740ab9eca276c0328f6100d23d8c22280ab0eea1dec3b488230bba3d5407280e11e2e394446e822702be3b52055cf6513b601947b083a50156394407080df1eaa3c5c15882ab1ed23d4c6de842300724e0c7998ed501ea07b480a40ab80ca3d8405580691ec6111406089d71eaa039478b884b1daa057c0d08f7ba2e223724ebc3a505620aac2ee8f691ea620746de8769084622e416b887c909701a47b184450182089c3b788231ee5089e030822711b901960348f63088a3dec40e881b0ed21fdc404877300ca3d5406d80e501c23a8c78b8e51084e4e0c46e8ed5044f055c34884ed034d01960348f63055e0ac41558f5b1ea601947518f5d275645b4291819f044d060e4eb88b880cb3d4c16a80691ec6035c06c8e511e2e3e547b389e113d2212c03281570d223ccc76a829b03053e560348f630bfe3d7401a8425059e0e8430a83bd04a6320a7bdc0691ec6030423b8f0b884a3d724edc0691ec63d942228ad91d46035c06d80d91ca23d544ed85dd1ec23cd47ae49db9ca23c5c0348f63018200040ab8f8d0d2117760348f63018211dc21185dc8003014440e88190ed2002400080668bbb36440348f63018211ec55896930d423da47b385dd186a57c44ed869c95b301a47b18f65088a030403b8ad91dee014c0dd88511ee92b6603b80691ec63d9422280c1016e02d47858f1701be2b6472880511ef602a47ad80fb1ca200bc7aa80691ec603047ca88dd0ece1dcc042cf5901093e560ab8f8d89da57da7c2ce51005e01447aa807700d23d8c22280c1016a109c710847726460a14145881926723d4c054928d06ca3d6a785c07700d23d8c7b284451ef63c2c0044f7b80d23d8c0608f7590323dce23b8f5988563d72785c0511deb0fac728436180a63bda0a0ced502823d82073c1771ded01a606080dd01c63a8c728802f00d2039c0334141833e03d49c940e985963d4a073c3611ed2039c78b80dd1d4603a47aa8e3d1dea3b541f181409deb1d9c3b98295239538f60db81b503663d947ad8ef709d25ad20a0cf5f0ed61e7c3b2878d00d20d847b480e31ca201440738f1701ba3a8c0748f55018238f42248edd1ec23bd426684e91dee05040769393033e071a77ac577114538f63b287fb00ee24247ad8e3d099a5ad47b28f191dee3a560b681a680d3038c72880dd1d4600bc0738f1701d23d540ab869102be3b540d384cd09da13a47af8edd00d21d943fd8e3da3023d72034c0c100d20fbc4eb436181c6394406e8ea3005e039c78b80c11c7a3d941b080671cfb055c348815f09d238fa1b0ce3d06c23d9271ecf5d01d23d540718e5100a2037475180e71e2e114c0db93170ed2471c226c3ef1ecd0f3e7288f1711ba055c348815f1daa069c26684ed079e3d7a1b0c7670ee61d947ae80e91eaa0ac40718e5100a20374751802f00ee039c78b80c1089a24244288f5b03663bdc07d808508523d842998e3d20c2067c1b083651ea5021604280830516067c94a8f52889b11442268f5f1ec2122c9864e3f834e3b52713c4e91ded387e9c18ed4998f3c5c728869102be454c76a422b8b16025c21e846b04551c1e2868706978f025c9784b1b8d2a3ee256dc1311e05270e2d881ff1385295e108821316dd199615382a1012219924d8ca571606042c4d84a5f86e6) (ReplayFast.packedGroup 6 0x30a40068f65037a01a47b180c1051605a472880df1e2e15bc0a681a1039a3b540ab80430f8505a60348f63001a3d9422280c100a200bc7ac8168815301a47b1800d1eca000406080a91d4601dc1558f1701be03947288f5500a200bc16780091ebe0b5c77b806505ca02047ad8fbb0ee10b960728f5501be39440008da100ca06a4450815b1da90b5e07e84ed044102160428f60859f03040348f63001a3d9422280a9052a3a8a155c0a91d4601a47b1800d1eca1114060856f052b3d740c1c42b13aa45b20a6c00d1eca06dc0348f630ade01dc22280c10f361e8441f88230aa641bc23b87210e461a842138f692b7a3d843218c2915b2214402b8f5e815301a47b1800d1eca111400080c101ae036c06c8e511eaa3c5c028856f036e05040a68f5b055e22643cd883f0152154449d84cd0a3a57da0a6c0fd036e279c19984cd029a15440ab88430f4207220a0c0691ec600347b280d91e2e15bc06b8e5101823bdc34885b70f3a1da4075cf111eb900367ae80690306003414a8e511e221d943f880eb00023d8c0808197272605020dac5232755003607581831e2e000406b8ea3001a068476a8e4d008605fc3e1400d81d600046d080691ec6035c7518f5d22da1ddc3cf80eb000200340c18f17036a1b7436c80c100e62aac0e38133120e3bdc09b8a8883970fac7af40eb833e3d74000800d03063c5c0da86dd0db21b7c0348f63018202d40e58e51052a014478891910ed23a8c06d80eb011602347aa8e7f261a3d4c7b084410f11072e0cf8f5d000200340c18f17036a1b7436c80691ec6030407080d71eaa3a8c01d842b22da01943bb87790ef61e7c3e3882326ea3da42ab8f5b055e072c0e382e502ae11bc099836102d106d60da81b31eb6279c77b42958306003400086dd0db2055c09986908307060c7ae42278e7e14820c1c0b5016e37a475180691ec610ac7168f5501be3944006806510fa1dc43f8857b26f6228c0a0c523044d019600086dd0db21b7c05a828505160192006c0691ec613347ae8141001a39446d887650ff624640c14227a7563d820a0c141001b00340c1c4e51ebd00367ae80d71d4600ec0348f630856133448c87fd10121dcc006414189d213347ae80691ec639442728f5f12321ff43b98157016e02d43488de91d4610ac16740659cfe3d4a006c0d71d46037c78b93831daa03040418141033e148ca934001800201a47b180c100ca3d7c02b844303063a8c00680e101be3d5478b8f5d085600ec1138f5b07ea3d9c3548671103a206c84d88090ee624641e88141099a223c29192a4844f037c78b80e11eaa01dc0348f6301820abc0da910f0d52029e1fa8f66801b060c75180691ec601947af8001016e02d472882271e2e38b4155800d1eba07fc05b80b51e2e38b47aa80691ec6110c05385ff005e03041cf829511ba055c16787750ef6426c3fb882312320f441de937508f21bcc584924927e90b3e2bd802f018243ec04142cb899a246214ac7670ee60a5443e400d9eaa3ccc00690df00710aae0c180fb1d45089e7518e5100d23d8c0df80e904463d720a0c0c12706020c4b38140844706948c8418380ca000406b80d901d23d74075c0d91e2e036c7aa80d71ca201a47b18f5f0886015c06080b7016a00d47ab80670b861d943b787690fe2208c07586a10d4e3da48b786991eb618b40da96b90c2a3d4c3218f6081d701a47b187fb1232133422180c1274a11ec7b0856d114503a678b8e7d1ca10196000853900d23d8c2728f5d07d23d9c0328ea301ae036c06c8e5113c23d5478b91c70d521db434b87c710823d8480695f10b86185c30c85ad026201bc0e786690b6a3ccc47c8b8501162eca032c0b700020fa47b38f5d09ca01a47b180c1085601947aa80e501c2394407581551ed203a4af883a71ec21cdc9d286a11fd505562238b2081d33d740348f63085601f400080c1234a03a47b0844108ee15b4298937a81d73c5c40e881b0ed21dcc1138e1e81d310f4735406580023d740348f63085601f405b83e91ece139416a86a907d6394407589e1014e15ec2b18697088e3d847b495f10a5e4692000c0691ec602dc05a8f65088a00042b78f1701be37a40728e511d463d540048f5f00ca0fa4053c0691ec603047b381830d5249d2032c001016a02dc0348f631eca15bc78b8de91eb23a8a004c0b5016e01a47b18f650ade3c5c6f48ea31eb200247b080b5016e01a47b1856f1e2e37a4751807701be394402880e51eaa1114032828505260a2c7998f53059647e47b4862d05621a9c4e093750a96458c4104065816a02dc0348f630ade3c5c6f48ea301be3944017805101ca3d5422280c110fa1dd43bd909b0ed2208c45c847905b205a42a380a6801301a47b1856f1e2e03947aa80b5016e37a475180df1ca211141d1842700122bcc3ba877121361fc472a853b07fd00260348f63084e030405a828505260a2c7998f5323f218b4200880b0fe21da440c88b905b611e2000c0691ec63d9422280651ebe000475180091e2e037c0728e511eaa00bc0428f61084e3e1471082d72645021606f8e51005e03947aa808500d23d8c22280c101f611dc991881b26721dcc43e8285051603a207dc0691eb23d8a004c07700ae01a47b18445018203ec0048f7481f702140348f63088a03ec72880e11eaa0abc1558f5b1ea6)))) (q (q (ReplayFast.packedGroup 6 0xe403086bd092d018600488dd0ece1dcc0618f5d0076108c55992b4807303d403080a7007204b4700403981b202a422a8f5d014e04b47b38ea3001223743b3877300023ccc2d680df08464ad401c87e51c6e3d5206fc49705721a8430d40a99eba036405380011ec202a407980751ca20fbc0b68f6701d6049c023804b01be3a8a075cf5d000202a403a8e51006a3d84004819f035a3a8c46e80c30852463a054c0d907de3bdc0548f6081bf3ccc70085ad22e502a67ae80d900120fc41f18e511ebe112407580a901be33aa075c0d907c63d7c1f88e5100a63d7405384cd09aa3d9422c80eb033e03ec78b817d044e15a207dc035215903ae06c845907c63d7c2248f5d07e2394401a8f67074201ec00080e10eca1fec3f896030b86223cb5a8f5b01d63c5c4848f55237a1aec3168325092d03ae0be81d481c33944004806b11ba278470090a11d45036e0db8009103e1e7c3a840d99ec6002406c850d02fa05fc0b68f171ca23bdc06d8f5f1eba36c43b287f101c203a47b240e1801236c43b788230ed61e7c069856f088a16dc84a819f01c103a623188a31ec206d42b140df9d46278470081ad2141036e06c816d1dee05f478b8f6302fe39442ea84d51eca143400480011eba088c75181ad114610d423e40d99ec6000406c80db01bd03860008423085611f475140df814e04a206dc0091eba067c8c880c1835a3a8a058ca07141e180c50440a7814e3d8c25e800109923d7428b85010162108c06080d9a20e394206bc6031429030600480cf006a36c43b3876f0fc6208c05983bb07823d7c1ce83a107d23d847b395f102aa16b47b48f33234e17ac43a40b19eba029c7b184bd001203047af839f01ae03647288035016236c206cc5170002441a06bcf5d0002035a060c5150a2e3d7425e800900020fac1f48e511ece033c01a8db10ece1dbc3f188230182035e2158ea3035a11f2060c009141e0f040aa806f0c0618347b48a090cf22832058cf6d0ecd029e7ae80c1014e145c28083ef0a2a3d9c05880d92316035a06ccf61001201bc5078a4908520fec7518a31240a157c7a140d79ece1d0447c8b10816302c4ace92048183029c004800108aa125c1f885170a020fbc1f185150cfe3d9c7af80c129b64e5405587412bee3bdc26a85691ec903061f88e51001212f47ae80a7000211541f78f6707c63d7c1cf83bf1e66012c24b867f22d502c6004856514363d92054d12d11b9029e21180a701523c5a055ca21174e2892054c4bd07e239447ae80cb006a00241f180671ebe1d9c3f180b2814f108c25e80090a023d740b38ef707e20fbc1f18e511ece3d7c01a80b30fe61fe43fd8f190ede599c7b289e91ed2395c7aa4085850a020e14582931ea61e3c799408182f63c5a036c511025100260048f1702ae00040ee80090b063c5a034cc292df10196064965f0105010e1108ef6801f111c2228f691cae3d92004c15700020024728800f1dee05648838ed4805f10ac320400f8012394405381570012394400783f11ec5003e06995f7099a4ca4b8b8f5f1eba3d9476e89190ade426c40e969320de11dc7aa86a3084a3da42698f60801b453c7514009837e055c03086911f1a01840df80e91dba00247b281b702be3b5434880f3019601440ab80012b2657dc3be84cd001e3a8c03b800d033e070c8148195252a148c2f48f532a6e154415b87f51ed2207c8a684611ec63d842138476801f04bc0d6800f0bd24c1423e400dabee13347af802f001a3d847ae8e5508523ef2006c0772bee133402880011eba46043fe909b0ee6427c8b682a91da63d8a004c061037e03a47b281b702be3b5434880f3019601440ab80010dbe1b6436e80091d4601dc017800d06660c041818f5b1eba3e347af8edd00ca41848db95f72372067c2088ed3099a010c43a8f630fca368a032c2a90266427c266909b2301010e03b827d2e5a0a147b48081057a1e92006c061037e02aa004c061037e057c76a8157198e0c04097400180021b640048f1700863a8c06b8e5100ca067c006815702be331c76a804705e100360218ea301ae394406d8f55001a3d940048f17036e01a47b1856f018202c47a9808505364ce403680a90ed502c60db856f088a02c4054c79f0399021600086dd0db21b7c05a8e7e80cb010c75180d71ca2002403480650f3a1da4075800100863a8c06b8e5101b63d540348f63001a3d9422280091e2e06dc032879f01623d4c0fc814101fa02d40ab815f198e3b54180804704fa022c0924065801a3d940048f1700d222647b14043801a3d940048f1700d23d8c2b78445018203ec23b881f0f3e22640328ed50086067ca93406580d23d8c0068f6500123c5c2b784450182068414a4009816e02d46f480e51d463d5403280090eea02d405b8de91d4601a47b191ab1eb900260548ed5016a02dc6f48ea301be39440068f650002426c3b488dd02b63bdc07e822105ae13347af80091caa0212054c8b30087148c054819f00d23d8c0068f65088a00040808da1032a3d6c1b38301037a3d4c0218ea301ae036c06c8e511eaa3c5c058856f0f3e1d44055c157198d010e00080a9033e36847ad8101032a0d9c6148f53001a3d940de80691ec6111406080431eaa03940708f171ca215bc0288ad92d7202ac7af4043800202a40cf8101032a0d9c7a98da11eb6) (q (ReplayFast.packedGroup 6 0x11240048db1019e1d943b78f570fe2208c30a93ab00a24e92021c03b1daa3bdc077800d1ec23d7c22480371e2e0024000842300863d8c7ae83f11ca201947b284590afa125c00b84cd066d005e01e918110022014802876f002e562a021c00d1e163d8201bc03700863d8c2b7800d1ec200240298f5f1eba01d477a40539eba00347b083a3006e010c7b1856f01a6112c004842500ea11dc728881d00a6426c02d4043806e06dc0068f6100763b540048f5d007a010c1f883e31ca23d7c06580670ed2139a021c04300c1014e04180368087029401d8ed51eba00f40068f61006e112c00480670eca0f8c7af8f571e323bdc1f780431ece3d54050888e8087000415782b11eb645347b440379eca00dc7af800d1ec200ec76a8053008613342748e55013e3bda029c03b1daa3d7401e800d1ec200dc7af83a3089200242b685770a3614747b180d3084a01d423b8e51103a0fd484d87f71ece0f441de85c30b56035c24680b0808700347b080371ebe112402b807b001200047ae804308b20fc41f78e511ece032c7ab90ef111e1d9471e8851055202fa021cf5d001a3d8401b8f5f074611240048f6301a6109402183f51ca236c47ab87650ede1fc441193ab080219c4028c5230ca615943988f6880873d740068f611ec610940698f5f1ece010c338881d1036426c40483d12756223c291948a8087000435486a31eaa40947b44037801a3d8400484e51eba0f8c7b183eb1ca201d46d8856d0eca1fc4074400d80763b540068f17006e3a8c0d0801107c600dc751800d1e2e00ec76a81a100223d7401e80090136108c0424037806e10cc7b1800d1e2e01447b2856f088a010c7af80d3084611dc1f580db1ca101460218f5f09ca01b2021c04300a200dc2198f630886003478b80d30012000405f82a90af2228c26684e91dee06cc72d4043806e10cc7b18f5d0886003478b80d308463d942b78477103a036c84d80431ca1014601b84331ec6110c0068f1701a6108c004845f080e3d9402881b70ade072423b819f10323c648148ef6806f00dc7b1800d1e2e3d7401d8ed500a6020426684e509d23d7c77b84432302027e80391be8103014c2bc88a280a7003478b80371ec6034c01d8ed500123d940db856f227601467ae80090f3a1da46d88e51039600247ae879d0ed236c4728909b1eca010e0418918806f003478b83e30135003601d8ed51eba00f4004800100a63a8c0068455086616041f184971ebe0fc41f780571ca23d9c01b82a90d6e3da4a0a888f2cce11444a28f5701463944004909b100a427c3b780cd00d63d541218a86806f3a3c006c0011ec600dc7af845d001a02fa007c5230841003600080091ec6027c00680371ebe1174af883e91ece010c77b8f5d1ca236c43b687c70ed2033c02882a9001e3d544f086a905cd003e000800f058638dc7ad8daf1ea5010e110817302a6462404083dd0bd2146c39f92d2806f027c053809f008600247ae800d1ca236c43b2878d270e00da021c03b1daa03b40778042813f3d74004809f0eca36c4728800d830a003204fc4cd1eba1fec3c689191ebe139404f8f64801b0034029cf5d00a613340548185015a3d7c1f88f630022032421589190886067c84d881d0be25702056c3eb0153014c03e8f5d0012394406180a909ca3d9404f900501fd02a672884cd1eba00ec76a80091ebe1a043b287fb0f1a46040568edd2b16389a029cf5d00763b54004969b1dee03bc0c38f6500a60f8c7af8edd00c9014eb4d8ef7030e3d940dd803b1daa03bc02980771eba00f400480011ec60044064819f015211147af845d017e0fac1f482a920b60382054c44300cb4e1c26a8797100a460201bc1871ec900be896806680233d8c7ae916d0eea1e2c84d80092322394401d8ed5006e004425f802f022e072c8b687750fee426c3b8842b00ee015c032839f12320f441de874d0de6080c30082fb214500be01d8ed501de3bdc0bb93292bee0b2c7af4011a2da1dd43c580c9006e00bc008811880cb110c2158064814f5a6c77b409f80763b5400484cd09da2f5c77b409b80c23d7c22a803b1daa002400080cb01521d943b587fb0f3e029c0cf81a11d46026c62f809f003a14cc7ae841b1eca3b741cf8f1907923bdc26691b724c23b4c13992fc814f115400480011eba030424b83ef1ece599c7b486bb1c7a029a060c0090ada15dc0e481b71ec902a6065803b1daa00c40048066814f3d5406881c68107133426a80832bee3bda041c4d501cd02062fd813113c226fa03acdb122023cd2036c4632be21f1429983e911f215aa01dc03900761474036403b81823d7401d80c3018a0204728403b833e00e42b680751dee00ec1f883eb1ec63d7c22181828077067c2b680091ca246447b185811e2e00ec2db40758072067c2b68009000203cc0b690ed1eca01d472891911ec6160478b81b71ef500ee3ce876911b900e600480d91eba02a401c819f0106108c2198ea30076021603088dd0186463a041c039033e036405484550012000424b80a71d46020c1f986c11ca23d5404288a081073d9c06c80a908aa000424b80a71d4600e40cf8f5d00120f8c7af839f07e2394446e88a10eca0a143fd92651ed21aec0418f54814f06b401cc0a901b2000401c843308f900e606c803900c30fc472840399d46036405484550002) (ReplayFast.packedGroup 6 0x49c288850100ce0de40a04067825e145c4e983710e02049c2d086870bea087c09686e90e22227442788930fae14544ba89e300ce0d5c3a78eb71f2614e422f83ef07ea4fa4622911f1d7105063a788a31d6d04be28b86130c1a2ae44dc412d824e01b42808517144e274c1b889c90b0a4ef2093c5010a2e01bc0938a2313a604b451092ef143e3f8410489b2825b145c2808127144601bca4b8653294e226c1fc875d003e0e2423584351409049e28b86e9024e04b409789fd0a2e01bc388889b0eba274c288836b0d560dcc235814d13de145c0a0414d93a60dc44e280990d3d05069a78b17134504be28b812713fa194c4fd412d80de1ba438889d313fa226c3ae83890ca60dcc466820c824f01bc3748711112a01b428085150a2e4bbc0938a4b1482274c42a9540824f274c096812721a904b64e9806f0dd21c4444a812706d6274c42a89eb1ba626b2093c04f02330d5c179406d8a2e1c84372806d02321c444498fd5024e04b4097822d25ae4bbc521412f8a02145c5028a2325de2c5c510412d824e1b9408c871111263f54390806d0a2e462c310812d0b36520c96b865114124d4403a8a2c825b1c8428885010a2e2814510867d1436528a093c5010a2e27cc09386e502321c444498fd50e4201b428b822d025a04bc917810513a626f4365412f8e42145c33e89ee825b1b9408c871111263f54a41865125ae08b42a28127112a20dc390806d0a22140428b856513de43745178a2d0b42145c8c381cf0e1217d411c832b025a0fbca66843d012a1a7a096c7091f6a17cc19183c30dc2126441941278dca046438888931faa225441b872100da140428b8a07143e520c11692d70ca228f451d91c50cfa0fe451b41198e4201b437285010a2e01bc303860d1572281c51d867d0b4228ac38a8db30942287a036c6e50a22140428b847100da04643068955143d046623886e50e2254a444a889b113a14e450d854510221d74427920511922314b2b83f9085e06941c0406d88e241442808517157254a40368545144603fc51041179c16274a087d2b11ea1042e917952d29b103fe310918a81fb4bc4035922e81f7565c77440ef842e0ae2075d2bf183903a618084da81cf414c87293cc81c3128c72e40df8e16033206dc88f13b9032606481912a39036690d8b7517c6081463540438416010a06bca931e9903361a08c5306ad03260c980d701b237ac15080c90d0656dc35e951e81931d243a080d7019a031406480d91bd60a8404a856909be086206cc741019a031404a80c9090602f406b80970e8a036432c836906f214e406d81312949036e72294a481b30e64a8f8e9681af03340628095032609bc135802b0922547a066c5330191032e15382a1012a09bc01540c9811231bc89f40c58872566466484908187195411540c1abb651fc26540b18b5e32ea056c5452a7102a679c8dce814f4b6499840a5821a042c5f740a3a1f23a22050c59b028a0844109963b082e00aa04fc5391169026e24e8db2810b145c5ec4083983a01bc9424081891e412203ac6e91572405c7e0863c80db19544bd406b808e03d40d6812480d308940004067871a4ef2032c6e70cce1742031c3c50b26173a019c0cd24ce00cc3dc401180222dfa02dc0910545014e1098b0e80770bbc10b95330506016c1b880611e7a0d5c1778217050654cc02d94f7007653bc1b8806123aa1b1c2c78053250d018616d8afe80a7055c79e8c891e824f1c9cc8053069d016e141953329de53dc01d805b00c2055c85b8bb517122b842d08ba306e653845d888f30e2e475444a889d041a1b3441b884f1752073c0c88baf0fde36cc29c89512071018602d94f7007654cca778283092a085c17783571e9a3cf468288f317122ec447b86cb02221c5c8ea810f020e22542c7858d07de570c7a484712039016e141803b29ee085c2888717112a12541778bc10a0e14741ab8f3d136e3414ae38b8880a70c5402981891c91014e2e18447019e3d5c6d88f3f0eca178c83d82331e61010e4e589d9040a26e201dc8eb29ed00de7798e4b02ba3c52006c00d14d900c63738b78801b00340228198801b1434006402f9b823c82008c65b0caa2dda006cdc31d0e0c148c58027062e0114285914f20f202dc071843d0836453c0278d6b005e38c45a48225194900261098ae0800300ec76a802f1ca200c400880371e2e00347b0807b001200041f183e91ec63d9c7ae80cf1b6201d421283a126861d943b785ad0fe2208c799861527564e946dc81550c5a148c3078f551ed21edc6c7846500c63d947ad854100d100be1f58011802200dc78b97130085004601780371e2e067c0088ea31ec6010c02d80cf00a5016e0068f6100a23d7c72a88050ede00bc01b8f17033e0044751804300763b54004957100a742d4728402f80a2010c7af80371e2e00347b0803b1daa002402d8f6300a63fdc7288031019e00ba029c0371e2e010c000856d1ffa016c7b180531ca1016e01b8f170b0200dc78b8043000205cc0eb4053801a3d8400480751eb9014626680371e2e5a6c021c0371e2e0004021818503aa067c8a78ea307e20042021c03b1daa394401880431dee03bc0068f611ebe0e8c22480371e2e00247ae8065002e3d94266857b00a23d8c7fc852312ce202c84d87690fee580c03583bd0c0a1132028c00d1ec2))) (q (q (ReplayFast.packedGroup 6 0x304c13a8c1483130a44142903903120dd41b88c17050a304c8118bc08313081c1488371182e0dd41428a77184630440c48ba3032229c2103c207050a0a5430681cf06e22f0447e8c0e840f013c57181cf0b560c9430190b7040e302a192c5ab1a52345c4da88fc852b2cf430881cf1a5a23f468d429186e2553419182950e2e2274427889b0eba1c841ba828515c223fc47d862d064a303c3a08c1f07120e049f48cab2cae0ac4af181c1038a0a443c290b70e490c961428ba30e2e2274427889b0eba073c3828741071a3d4460f827b031a0cac235832486571aaca578570864b10d421e8093158d0c8e142951c862f3b6477e815b1cb10c1e167821885f7013ca5542f186aa07647958a1703162b92176cf1b05410b9e52e891685cb43a4153402f872a00ba16fd4a505af062c0d542cf80520b2e2d482ca83e308640f882cb84e20332161c04f06dd08067918f2b0b5a3c520a3cd711af23204a904119aa560862066c6491946193202fcae50c1e0522004c009067229b49af850d0e7e0d5c02f8ae10b7e36fc057405f801229b419c838d174658dcac482008013017c1c680092c6e2e8a004c50d00be002408c918b25de1cfc39a80cc8233166c27140cd8e0a243c08c40098e7e017c1c8850d019a0b0c16582cf0012367c3828b0f028e00aa167cc8b1b150b2e38284b10aba0cec46b85b88587017c1c69422828f1b7c19983d528a651cc27e405f8a1a017c39f80cd8b362b842cc859f04260d5c73d405f80be084c39f850d06ae051c5ee922880bf1cfc38280cd00524edc1ea94530602414c02f92ef16b20cd455e95d528e6072e010942280bf1cfc06683d528a6414c2dc81cb276e0c049168705062e0b0c286873d06ae0fbc1fa85010ca24f0400094cb0596508c04581dd29561c5c44d875d289e124c9de8b5d0d5a0934719805f0222305a165c2a3058a3fcc0d8942285871cfc274850d2ac103366cf87051d0200ac0f580cc856f4d8454e8dd884bb09743028609147d097651d860f1489096eafe93d5054101361378905009902964cd80a51516044453a41b9844a0be437a858904124b04429885d0fae217c3d987d506360c7c2e885d304b60974a5b81b9057a197416f815b1cb5066e2a28def0cb637dc455847110aa066c18893f4855728e46d28daa855317941b4429f835204a20b1c9c702c6298a14ac371182d0a4e2cd86491c221a745c5428b983a01bc96242839bfe37f213ec18d1292172c48b91110c91094e1b9899e8487217c2e9422b8456274a119c177118508ae10489ae844f15a490f42239a5a2cbc30790c3112a224c42a88371faa3044a27941b258206442c386cd14ca348a110c9b1021a0444528421d8dd21c4444e884f11263f54913948325ae15143aa866d0cd6229c2b8407f8942153480c8def1156215441b807f1d05082e1b98afe840b08740d841f98dd63152031c6f300c500ce129803283af18b41a841d58dd218f20e6d3d1053d072e1768aba83930c540e741c78b4a3fd2002c6890009070e9b98b6483771bbc7f641b58dae386a0d2c029075d068632788f883330c8c67c41958b4e0f4a0c4c1312185061e1838df2830b531460b418398c233120bfc591258505f62f495ce82f720dc2d14177804222220b9c73f163505b61a7806882d304c438b416785d233220aac0a10671053668289ae828317a42ad412f86ae22fa096c31f0fae214a093c65b0c0e187a08cc3570ce9045e6398a7681d719544e7406798ae019c62440ab8a2a353408b851500a2140428b80ab01d60464a5540eb9a7e100c07541178a2a30843a080510a22140428a85170156045c50b8d751a7e128429d8b0b1a3a11c4a618bbf2666320456b8c9e822f1454a7b40eb9a7e49b464f40ab8a2a14446ac406d8d1a2532033c0eb185d014628b85151402145c02889ff00ce2ae428b806d13f2180c04e89fa80db019c55c81310a2e062c4fc406780ce144428085150a2e02ac0368627245a4bbc36e86d50b3e045c5f081d906ae3a4c8048ffb1e560de4af387631439045e28b93bc80db145c03689f8815701b428b804f0e7627e2036c5010a2e01b40e785b5013a1c5c44989d30156278c4f989fb1dfe27d2055c191277901b628b806d015644fc08b89d318ea26740648cae822f02ac244806d0a22145c9a78099022d02ae03687170a02145c09393bd0e8227cc0558a02824f1c5c44a8855057207fc96289fc80db145c0368741140501b603387170a02145c390806d227e19f41fc89f3112a20dc7e489f480db1c5c28b806d277a140428b89f30157074c0c889f480db224c7ea82b903fe1a6c180869f0dca47f413983790c663f8a033c5170a2227da028c5170a2227dc28085150a2e049c033806d025e04b4055859b0b7237b41f489fb06ae4ef40a089f300a2278c11289ae82830d5c1af40ab8156225442a89f927ea27ea096c12f0a2e145403689d300ce049c28080710156225444d875d0282183409641418a2e01c44fc412d86d621549fa8371025a27b2055c7171fa602aa097c1ff00e2145c4fc851713a6082428b89ae825b27349d083ad05aa32ac504406d80ce01b428b8a47292e225442a812d14821624a9f89d2825b01b428b8067148e525c3038501144e234409389d3025a28441b9820c825b19f403a8a3280cf1a8428885150e96) (ReplayFast.packedGroup 6 0x20c219ac01506661cfc19a83379f8e06c219ac01500ee01ec03c8ead06ca3afc139827f0e8a0cda199c27f002a01ec03b807906663ab41b282731d7e1d1419a873f066f01dc03d80791d5a50242b38ec91d8e1c8c0ca8998866b00543a2807b00ee09fc45980791d5a0634135826f04e60d9c05b873f066a3a2c0918f0f0f290cd603b807b003a0cd476b83a9128a1a54760823f1d490cd603d807711663a7c259814f0aca3a6c7638a1b02ba441c717433384fe0054199873f08be0cd420f889f04fe1d14132c93b04ca249219ac3930046104c02581f0866710741c982cf0046476a192c2a5054649e4786419580f6263c4c0895f032a47dc281880f28ae25b20e0c07b0382256497a895c84ff064403fc91f06d623fa00ac73f0e8a01fc13f893b031e00540c880970665005604580910b96191c3268271002a22d213fc7450e7e025c03d807704fe24ec192880f129e47bc4924325926e20d403d9219121909fe03f87450e7e024404b807b031a0b2c13f85390ace119c2b2850302de2494192833503822654a9089450c4a31620e0c07b00ee47bc0e0880f2b2225f219ac07b00ee26644c0896d23de47ec944432580f23b5c7488945064a26644c089970ca63852192c07b2a4226544c88471203105be4ad89871316263c0b789768597172c0a2427f80fe1d1439f807b00f209fc4c3898b131e25dc911865510e642fc41e896f23ca140c692427f812e01ec03b892504ca140c13f8999130225b48f791fb23c909fe13f897d038225fa13fc18d012201ec03c92190a7e20ec7bc881510d60a6c8fb89d104fd065603d8077133226044b991ef23f6437203fc7450e7e025c9d1807f127624940ca841f004e067444f826592ae253c03d807723de0704407883512e106564928191064901fe0ca873f2746024403f8535116a1c64800407f8e7e065414d8c3b03fe4e8c3a281ad0122025c132890d0e7e4e8c165807f12810b2e8308d910dfa4ea427e407f859e364414d8745116e01fc4a286fb2c621a2434587450e7e1c6c1938b7a80ff07fc09c807f1249099604b82cf035a022c048818d015200ac4a28139113e2504492895700ff01ec03b858925da0ed44b5896100fe258a111c08b0122025c0c8818d04e64e8405482cf0b9620320cac2230e7e4e8c3a2808b0122025c132873f0e8a22dc0ca949284cb099415082cb116a3c3c20c42cb8116025c1658ddf082a3ce47f54265812209c4322802b02064eb2111c73f27461d140d6809712762494192892500f601dc0c8841f2b1e0c8c44f8223101e47dc2188d2d076a264a111c83510d2088c132897086672494192c94f129607044864323899648bc256841e856b3a9c76585cd1d850aae08689d284cb47d44bc422380f647947e48960844308844d741c180f601dc03c921d23dd042613988f52222192a04fc6db095e12ac25682cf19ca13ec015405d80ba042404f81cf0316070413481f9832209d468841c18316088c0b08cd5032209d4691416186d6304204fc05d0212073c68982231a49017602e90ff039e062404f8d1317520584134409f80ba43fc44987d7112a20dc084804f0316062404f8bb1192a145c4fb8137182e07e41b5837919b623d40c883f91972350a04fc18b0212062404f819102c209d45d741618316064444981090a2e09d464989f503161c3c027851706aa0174930827303220d6441787d7021221343168189026e49b477d8c1505f207e418f8379056a099447a95c90f76228c32887eb1e0e3e5c2a38384813f042402e804f031605845ff8ba3113a213c449882f0fae3f54387851706aa49845f693bd171e04dc93687a30fb630541ad874117aa3bec60f8271013e4fa20b0c89d0f32224c41787d7112a1f34084805d109a1c3c1b58c7f123e145c17c8355277a4984818813724da0de418f8cd9043e0aac78483f5245e0fbc71c810506320c4c0b0846d038213ba155c36b0316180c30683e7013a338a084c05d0316042469981911c25080e1b58c12821301740e78d0f0a46080c690810926d243fa101c05d1a6a32440c48bad009e3f3c609889306d63f5466b8203172a3502101c05d009e073c0c48bad0a2e27cc69a8d0f19223f3c44e884f109a304c1b58cd7055607040e2889b0eba0be4449892d126216143a08d391a7a162430192ff216e4fa41c487e1076e0ec4101853d0cbe129c83b42abacae48d469e87411a81088e374904b2965017628082ab00ba013c1118d3111fa180c3068d6d15c635da111c04f0646349411183230dca013c5718d290b12180c0e785ab182244e460543238dca0aac02783b525fe24fc81f889523e6215441384c70622307c5718c1a855701740e7818b0b56347c6898c8d0a02343481f88931faa0a54669837b171a56fc29c8d110e0e345c301876118150a560c895d91a21081e3328da9116901760e7804f07b61404103805d25fe354a103c04f040e1d0428083db052a0c8c1b58741055623f4301860d1ad10aae02785ab0e1e2c1469682ab19aa34a423890b71bc22dc2191d56511fa304214ac1cf181e073c64685010e1e16ac02783db039e1d046c3818b0dd61c4c44a882706d634346698d17032234447069032840f073c0c48ba9009e0f6c2cb860311fa14045e0418989ee0c8c0c48501040d0a46308860d1679081e1b88191182e)) (q (ReplayFast.packedGroup 6 0xab61db838284c31cfc69786e70e7e34bc03b84111a5a04c49cc826100ee30442088d2d06d6335456b88911a55019603b8315082234b42c486011822101c69781690dce42dc89c837111361d741998065290e1aac06a849f055a41f2199c3331a6230442088d2d00ee0dc45d586531a562b5ca264407880e0cce2088d2d0b56170c390842f08420ccc597442f882234b4376865b252626ec5974421882234b432d8601084210bc3554421882234b432d860108421ab4217c88110aa304413f8b2e884311140de8077062a249c15780d5073a1fb40b08382880f1cfc69843618042506a130d3491755090e2088d2d18220dc45d5836b19aa506c6e781910ca2260c6914077882234b412182611a5e1cfc69883610ca2195432d8d2b1a52166c5c095fd00ed0d861308d2f0486142c690873f1a621d1c6928b2f191e29f445688632972104469686c91c0a34aa130c243009e30441b58cd508422f02121cd27037234bc02782431a620d8469485a1082234b43068c8f0dd61c4c44d875d0316073c608837117560dac66a819104e6339455d826086c31044696860d191e1bac389889b10ca1e4c5974243837234bc1b08d2683731cfc3a38d31191e3044692851f0a1627c46908373080e1d6c554819119a904b617c86010dea08940dc820904fe428c096885309a2090a214c651083f373c69544118e822f043a48d311a4a104429f8d2318220dac66a8191283110463a28d2f1a6210446948b2f0c163f5c781865118660de4ae4944e8837106c20f4427a89e1086011941a883f107c3a28d2e883f104485b8d288837082460844118e8230442088d2b289e0d1ca7444118c5a34c460892ef1a4e162c3a28411100e34ba208c209165d101e69094511a45100e5fa8bec88032fc41128c4287cf12b48a340efa5de1c3c1f392ef032203ba1ffc74900750f9e064803a87bb414c8ee84ba87b738a41088ea087a737d40a2823329f23be21e8c6df05ee4b6c26541cb83962e8a1e7c6870b320c041c681b5179d0f2660b816902621c3ca11819f11f608340ab8520845b08b45f98c24878708cca1143c18e1e00ea1dfc21300e10ede3f6839c875f2cac591818915dd08760048c128007000c10e43ab800640721d4c003169d0e0600183808593000c16443a5800624221d1c0030efd0e860018850873b000c3c243998006417a0b1ca1702c60624572425ba7a2096a1c3ca830ad108166a7820506eb1d046a542059a9e3054a5e8375040a1d0c0d1807104225224011804f0e0a00241c68f51060209ac14d92ef047e39dc8048385869205c60b58171036108166a794bd06ea1d0c6a28c1500ba0dec1028ad719b1081666c805d0c1a1a847a8830104de0e14a44818d1a22352447e88911a46351c279809102463f840ff8204870b3d441358c8b29110dee1b58c1486eb353c39f8d4c86c31d0c02e435f8b7a2eba1adc4f508310a3e7b884f9051e3cf20ddc11103750d2e1a58f870d523eca1a5c6a30d4a3e0215fc34b0e021be46b586090e0a1b541a780692bfa4f44ae6864906a20afc7dc43518b7e18aa1a5c6f915d90cee37c836e866f0dac6428069163d0cd67da85c91f450cce6938d310f5234a2096d3f5044a04b2191c37315b90ad613985e085270ed491b8c2c84ff1814a6e426580424b8c6cd892884c70de4834421b8c12086a0e0c3cd1ed635aa0cac40915a6191a03fc15509c101ee1378e2880f309cc1198292800723fc9f2826304fe07044a7800300f601e41328895112621b47ea82b512ae488c4a5807f2b9e0de476d943503290ad6132889510da20dc13f81c1129e000c03d807f06022b5c7a8819112962244137893723ea25148f28941125638a45e7427f91fe4f94001804f04fe250415a837311b10ad601193e684ff000c48a86eb0382253c03d818b0c1a1c4c44a883700fe064449b91e50a5624ac2508501126107063a481c1056a250413f88fe856b07fc03880028383000c15a894b00de0c8c4a08333112a20dc03f81c111b201ec5f0892b23ca064449b4333800601bc38b4323a58a48e48fa42b59276070446c8003056a250402e818911ee23fc1b5891f06021d040c891fd12ae24dc1bc853f15b50ad647f81c111b20dac48f802327c909fe10488e284cb000c7e7871702622452001c00304c723640e0c37311fd065653389448007254c3a3800282df0444692400380064f9447f40778df6510a00ad5f101b5000e03f801500ee01e400183650e3a3aa2001c4f1002a09fc001816f00420654773892925c6086416295c91c110656645800282df01ec03b80791d5a09ac5fd4003802a01dc03d826500f23ab4139827f000614e43a2873f0ace05bc22c89251d8a11c44a7400384ca01ec03b80151d8e01e475682730e7e000c3a2850f04fe098c0ca81c11275099613f82b504e651cc20f8c6f113e09fc39f8264856b000c13f801506460ad419d873f28e6107c637889f04c90ad679782b50e7e2a0a191c07700f20d2c75442b5883a3be46ee86ff0df25552001c73f066a0ccc13f801500063cbc15a841d1df2377437f9554856b005419b4003802a09fc19a93a31b2201dc199800306760e1c20f841d06460eac23089572a4a227c1a8836718ba1bec4a28fcb056a286c5148111187d0d4603b80791d623abc3918eaa86770e4c01195c9186a) (ReplayFast.packedGroup 6 0x1863718701025a0afc38a828f0e0a1c0c08a8c17009e03440308c0e81a31a844814061913a213c9f49657036e226c3ae8895104e20441c48cab0ca2578c15880d1244223ec60983f90746492c8f7806127010456147812d0dc61c0415f871511261f5c44a88270e0a013c38182fb098631dc08a8ab9060a0dac1b8830f03f20c24330820d030a01fc5d841f99a262a9c0fc8cd2861324441068c94860b34d4687892d04190bee03881ff093634e43688607097e34d46be8d0e857f1c0caa582bf09361d0469e42bf825a0afc38287031f86209c26181150e82352c55b836b0322338a15fc7030e820bec6ab42ad9a2a34dc29d89691f910a3e382812d00ba1c0c37182ad051e0afc38a8895113a20dc4278d51093a0c2215fc12d055a0a3c24e87030dc61d0460f8715112a209c2618115057e0bee13a8d3c851f1c14027828f06e90ab6382812d009e0a3c02e87030dc60ab438a8895113a20dc42782fb24d20c14184c7bf1a6d0c16382812d00ba351217dc2ad0e0a04b4027828f084618b402e87030dc62ae43888895104e20dc18283092496404401e82fb202e3f24237931c861334cc55c8711112a20dc24e8c1315560dc44978bac860b225441b837305f6437460942fb8e420812156c12d0e0a305c1568373057f1be40968705009e1c0436a918b0a5a0d3c000818514b217f43968ac2855b01746a8428f8daa1b5c9a88737243d07d61b68099149904b637c8c210df21c046b587050e0604b414782ad1b9233145b4837117b60afc6c2836b19b601fc0fa8e070322194c2c8942f1bc50afe37c802106450ab615686f929ed0ab614786f90e0a0ab415f86f929850afe15f828f025a1be43808d6b0e0a1c0c371807f032236746b886530b220bec17c8871111621bc43092e50d9219da17dccb3197618bc65242bf851e1a8409686f9057e53dc010823306750afe37c82bf06e629cc04c836c857f0a3c09687050df20084156c72b03ea297a147c6f9051e1d046da428f825a1be43808d6b0e0a1c0c37186d90e822cf46678dd505f2126c14782ad1c461644438888b0da621bc3ec882d205e130c1b88379286e2fa41b481910042097c6f892bd1b250ab637c8705199e2cf43808d6b0b7605b2147c6f90bb107d635082be825b04b437c8d62825b04b40fa86f90e0235ac38189351b3a0a3c0c88ac509362b3a147c6f90e0235ac49a828f093633b2147c6f90e0633d2096c12d0df21c14594412d8df21c1464f86f90e0235ac09681f58df22cfa0edc0ab0a41005600a922083833dc41478e711d65035e10b80d682f3003417d413f801a508a017ca17005d0036184800d0e921d0409f8459055a159a09fc6270e824dcc0bc8745001a119c23186272b5e04fc9b98e93064a0d5c06d8d6b009e1c2c18290ed068904fe19287490c4e1d04006856503b60ccc09f81c10ad2119c3a2818f06ae036c6b5806f1e5614840fa805086671d0400683090c4e56bc3a485692b3a118c233861d1d25076e3a491ed0aca063c0ed4325801a1d043a4850d0aca0ab60c98c5a838317dc2338568827f1d242318568801b189cad7813f001a16e436d859d0b3229b41098e870d25003631395af001a4dcc120400d8c4e170409f8741055a1d14027834f0c4e00340e043098612316a156c62705d20a5c2aa93da827f189c09f85b88383278459f413f8daa167409f8c070b321b6c36e836904d6200c0e087452949070602780e90ebe01c209fc7410e8a04fc54186dd0b32316c0c694a5041e05a209fc6dd0b321b5436d8c6f0e82189cad78749099e0e9c3a285371bd61b140e0838b027d07060278791038109860b495568487100c57f413b819204ec637930f080a4b349d1420f91263f5444a886d041e51a4423948c84370dcc552418f831e316a0b0c0651a524bbc089c4111a5a044c686807701d634bc0b4889b0eba22544368131178201946948d272836086c69283890ca230441b58cd502c2373c6988d2b1ea2064412f89a523cd086e60884111a5a01dc0758d2f02d2226c3ae8131062a249c1b5944f0e8634c40b0861f0d563b6c7eb82af01aa11140de82ac82c32f040328d29082234b43288655083d044e5e0811306c2349a089cc1106d63354a0d84111a5a01dc0758d2f02d2226c3ae889510aa04c45e080651a524d3c3ef846b03fe1aac962842881d7506c5e08b2f00ca34a43a384111a5a03ac977816119aa349c307851f0e7e025c69880c31a562e8413993d3064903ae686873f1a62104469680651a521d1c6928471165e142c9778d211a4e1bbc075860f048634aa032cbc1082234b408986531a5601942138d268227513c5e080770602044c69786ff04c234c420880651a4e34b41999293115622b44368863076e34ac1ce821a876f166c1e9439d85aa019469381131a5e098469884110b8634b431689df0d2a097c1508b2f0c121d5c126851f0c52326c73c433380ee0c041bc91fd1a560e741578332873b1044696807706020984698821b84362cba199c077062a0d642088d2d04c234c4180837923fa34ac2c8836904be18dc43588af1bde06f41c187ed10da220449382dd0d56182459742dd81aa11141ce411384c234c403b8315082234b449381691db6226c1bc875d289e0d6418082dd175647f41b481131a550b76a5181bd024e146415782dd088a))))) (q (q (q (ReplayFast.packedGroup 6 0x52c6a68169112a21b442a8131024e0bfc04e83b302263fa4688414b82962f9c0a58d4d024e1d2439d8baf031235120a5c14b1a9a049c2808d491a661d246a1876306f23054ae794be8297052c6a6813102d2049c17f837b0e9235146a48cd902c2350c06588fd0529052e09382ff180e068a093c1271a9208146a58d4d024e013c0b488931faa226c3ae831500de1b94a238bd124822fac60a836b055e06f449983830fda0b72093c2291a96351409381a11a9a052c0e7805d0c1a0cb43a187131a9e226c4328c9316661e4c0df82370b4219449638cd9106205e2093cd4d1a8a18346a6814b1a8a017419693990ca200ec3a18d4f024e08de6a38dcf0345052e0a58d4504530bfca5e80230345052e2d5803b02960bfc0ff8ba1040a1c840ba8d4d02d22254098822904123052114cb071686150c5a6414b982a16ac01d8d4d02d2224c7ea889510aa04c4a5f85b1029609ccae78f6f1a9d00f601e81050a2e132c9de809f0846041a073c59b22ea0334209801d01ce0ce210ec3010bd20da413c80be840f11fc4f241f9805209ec70b41f1a7420eb413983930f924bf477441ed860252520dfcc930f26351a0d0c35f1a9504f62d4802504f604f40cb4199862a0b5a0bcc04f0f920e4c11182b881ab03540e28574825f140428b812f245d05d6288874a80f70c043828f5100f61b82083c111020e0eaa0b5c26d2b2e0a8a08fc0970815043e24e828c81a3022c04895cf0bd237d40c685ca80b3195402c40cb84e6099202cc86f115a2ef202ac627231605e2026c74900b900263a1800901a2013402a85ab009e05a444a886d10aa01bca468fe900b230c2026c04d023d0156004941a809b034402780550e1e0134065838d0602043c06f40cb8012508a026c74301a22b84004806101a21d04027805528460e341808e7706d20664804826f01d205d41a4819302d6295c5b782b9003a0134065411f801206aa068c0090e1e047c068414b8e1e2b5c3a0803a823f002404980092846047c5c0800900e2052c1df82d101421ccc173414b8012547208fc00904e65472080d0211fce4e2202ad2ef00121c3c02a80d181260b7a02ac00900aa0ae40ff804f00de05a444a8855291a4b140d5405580121d0c02a804f02d22254436805995c252340d594231ea209ac12f91e707f2016202ac00900aa024e068951c811b08241b58c0d06f9015638782df001300243a08055008a013c387803b05de462c29682d3011a0634049827d21ca2742049c0931951023602a819100121d0402a80450e1e00ec1a7804f231614b400081a10452165c1128494808b013c316819f0e1e0a14011819104e616140368ddd054a4aac3158b6d069e2aec7bb8ebd00020acc0f290cd1cd2011413e81f080db022c048818d00d901563a1800900ba11a402a80090e862e8c02783bf00e2084445a87310aba228c9104055820200240278ba300420b3c046823d03421c3c1a780010e861d040cf807700aa01c40ff811f030a090c3758715113a213c44d875d112a1f3417c831316fa124c13481110701047e5f6811586d631fa080c74300120174234408d8012013c03080bd0d1e023408a811f0b362e04910827705020d6ca668ac7096a0404370411f8012013c347808d022a1d041e04115817a09b49a78b5e811b002402787410e862ba45d1802104da2be449440098e820024387811515ae00ec0048f510e863b9c0c88ad706020e3438780610b3639fc0468071079e4a8c06f83dc811b166c180838d00c2282c0ca80bf011a232c5dc8d97023e077a08ac1150396513c08a8743029607fc0b4889b0eba04c45d187df0925052e0b4889510aa04c40c28469174616c404b831c822b09a4a278743022a0614004813100c223f42348169113a213c44d875d0262124c23893e92cae0e24655832b0a7206fc32882d507222e0494681ed0536081c981411580e204b2004c741022a052c010800902ae067c0fc8743092609a411b83c9099a08720fcc38d03f108de0b4836b113a213c44d875d02620614249826912360e020fcc115029601c410880090e8601847a8830125de39dc773829b047e0e1208ac14b02d22274427889b0eba225441b81310e8601843a081151ea20e340c8825f03f208dc6c48d51065611c468a42378e86058411b8169112a21b441b8131182e307447e8c272a6a4a24328853923c62f1211bc169112a209c09887210a86081468c903306223f820fcc74302961d0408a8f511dce322a096c4690262513c47e826880131d0c57087410e1e002409692ef180504b60b08743026205a444a800903223d4412f838d113a213c44d875d10da20dc0308721025a305c60f8c1d065611c4102817b251230ac29c8e752a6904b64138855040a1274819817b18ee0c444fc92c50f7900260048115892605a444d875d0262513c234893f022a07fc3ef8268822b05a444a885502620a2c96290d480131c3c3a180090a41034656b942280c31d0c38280770e0a04b402e8061183204b4382805d00c23544096870500ba0a3c03086e30e2a225441b88270e06034415690c081a304b4382805d00c20dcc1b5870301a236ec679819115950346096870500ba01841b982bf0dc61c541478d1506d61a8439093e3040a034408a837f03222a3a08ac8930fae0be4330820c81a31c0425b8191046d) (q (ReplayFast.packedGroup 6 0x34da05fc0c118262b9c1b58cd702ae4bbc69c8c1302d2224c7ea889510da1c3c1b88bad00460d5c69d82f3017d030606a80c11a6d035642681cf00ea343c01987ff02c100ce387803281831c3c0388b3102ae0d5464892ef037234e2019cc131a7e2b9c0ab8511031201745d68169026222540608d3b00660df41b5810519ae09cc0688f0d0545030669f851100ba05a444a8855026201ac96240bf97263502059d3e9071232ac22982b101a902ae0bc959a80eb04c4306805d0e9234f2035c0331825011e0238d3f00d6183c3a28d3c80d701ac69a820906d6335c41b8855258a0dc469d8bad068e09cc2d085851a7a19346a092c107f21b341b992e7026a2aaa035c0470e8e34fa023c20906d6335c42a85ab0c224b141b88d3b175a0d1c13985851b9e34f46a08a6f0ca21f749cc837905aa1212019c209166100be28a8501005e0134023806b0a2202ac03a8032815701ac023836e806714440358047006603cc1b7406b8a2200bc023806b099612bc0ce406b8a2e011c01780330a0202cc2b280ab00d602fa055c0b30a0202ac01992ef18c616fc38681ef09921b8205fc395018102ce3a080bf0156048c08e85cb01ae025c059934e81af011c5d140bf806600bc05580291982013c0fa40ab805e02fc055406b80d60f3205fc097008e048c08e83cb153e00cc18580fd072a025c02380fd0066035c3708c63017e0db207ec517005e00cc280804f03b5035e04b80330a02011c38692ef017e4bbc01785010aca00cc28b8047079a03061aa84eb1f2101ae02e8086808f00bc023851100d617f401984cb2b461b6c25780c10272035c04b809903be444456440d7a416077c13d86b4818317f428b81dd28b101ae0238511005e0474091806b153e00ac06080970132103456a85cb1b8903060238511005e01ac055c123023a00cca2f843b158e1d2c02780aa80d7048c0198029035a482c13d827c808f14440178501008e1594019806b079a145c1aa8a1703b23ca2058c199192d01ae019805d005e0134280806b227e0fe4027873b0a2e06645728cbd254e32b2035c74b008f00bc02680330a021d0c023805d009e01ac0bb85850e8204240cc8afd07f232f40ea8cac80d71d0c023874100d610f428b8033009e01741f183ef23160bc4b1380b080d700cc3a185010eb2145c02880c106aa07640358ecc8163066457e4047815600be023802f03224bbc01982de805f02c4023802f0066013c38082f5245e144425580d7023a21d425281f481af02c401982c2805f02c428885170066035c0ba80c91c1e00ba079c05d07c9035e28882310a22064402392ef016200cc0fa80bf80ba2e42023c0470163145c07e404781620fbc023402f809e0d5401740b1a45e145c0358517016210f40808595021502c6019851706a6517c28095930a462c44784804f0d6235ac06b81cd00d202c2019c517006614541ab80f2806702fc01984890a2a00ea080c3ef0b8103ce01985170a020fbc0e140bf8066122424385170a0212f421183f10a2a0f8c1f78357038602fc080819f012e031c3a5870501e62c447348f9d1f4a3af41cf8bca81e7071c07680f325c504061ab80bf284503ce99685ec81db17eca4c40bf85e61d2a059ccb505c901d60c2807516d500ce019843d0a2e0254059806b027102ce28b8033087a140428880510a2a4d3c5b98025229e0d5c0ec814f1d9900ce0198047a45e145c035843c806700cc2888ae0806714540598435081a145c21e914f0066132c0238e61040a0fdc05f87e70c9203cc1ab8c4e817f103426580471cc21444103863f0dc21c1405f86b306a102fe2808217086e1d2a019c4c90a2e10f42808033009204e40f58cd0806710f436d80b30c9210d42068207081216fc05f85170c5a10f48a780b30a2207640b1803b06ae1ae401940bf8db61b5c2fe94cd027207f411a80be80673c7478a8e4300663c7a059c0b3099612bc36b8515086a102428b850101da04e443b812502020d5c8344101829e0402092c5e9204103b60f98cd0816710d43228643087a103410384090a2e453c02384c90a2a144473086e1040a0fdc11480b2807f00d401f8e408167140428b81a71dc2011c9588051035e453c25e842321ce04942df80ed069a058c99c935b01663c92114c5010e0a159495881af0a2e453c2fe821d21ce16fc1a886bf069a4ce41d782bb06d630fa103c6df11c23a02102c50107c6376a059ce43006a3bb418a80b30fe61fe43c6876f1c6a5a5c45e97211e4d069e0d3814f095e132a0e2d5cf04e605f46028946837f1c3c004874a83734f4403441b7813601320d1c11106521b420d0c6e50dd632820a5cecd277904d60c8804c81ab4fa4b2b80d5036e0e62075c4151bcd029e0448154809b0134285814b014e08140268d331a8630546498545034227d481385150371029e026851f13ea081405388bb1a65029e6998205009a350c60a80a70a2a03aa053c6ef062a0e6c99880a702220dac41381352486212415e85732bc60e0c0e287ed0591068628f804c82f309ccae780d112ca0a920a5c7470099049e103821c822703441c9404d809a353c3a08126809b01340938d4d0226013c39d8d44809b3534089804d024d044ea9d81a3024e2ebc0a5862d001a044a062c0970189044e1808d4d02d2224c7ea889510da052c4238d471a8a) (ReplayFast.packedGroup 6 0x1743a48290806704c40b088fd006605840468083011f0064134408382ea05a44498fd5112a20dc42a81310032573c13983791db618cc328864b07f24794026819125be0ae2019c019006605a40b08083112e09a41808d191a36023402cc6e500b1020e0b4889510aa04c419786c701050236004803302c200646bb893f1a3d020e0b4889502620ed42a18082806704c40b4889510aa00cc0ff801902c22d4c0988169112a215496288931faa05d42d5812d1862023c0bc8d1880671d2400c82b90b5604b41ac808f02d204c42d58161181600cc046408f801205840198d1e811b106c689829519a500ce09888fc8033023c04681750032025401981cf0b560394139813d0432035a072c0332845023e0468175003200cc0e785ab011e508c139813d1be5023e0478299284605f4204918c811b039401981cf02d2225442a813101750066a2f8019023e00cc0178009039e04c4046817481774b14a46408da8d2179ca464019a8be05d401780090e1e00cc0e792e9003229ac044816b031202ea00cc17500664ba42d5804d00324fcc1c94019805e00cc00c81cf02d222540988141011a2cf20a0c009112a21545298d831532503c96085870135047e0198019039e05a444a885502622cf410492c515d503960198ba5003100ce0ba802f001200cc387944b0a3a1d2a019c02f0032073c0b48895026205d40198097023e0394082837d03fe2d6c0c88acc81cb0c04017809702d2225441b8c67032201340bb80e502c205040ee91e5090255aa0bbcdcd25c5047e0178019039e05a444a8131277a047c1be811102c1047e0e78169112a21b40988175006600bc00c836b10aa05dc37283b3277a07fc104892902f62c74826804d17f2047c13887b082ef00640e78169112a05d4019836b277a00bc004886d104e21540988cef022240cc1d9804d178e341a019c019039e065c0178177037e0dcc0b48895104e05844cf924b0a0e00ca0cbc02f18e600620bbc02f02ee1d2400c8c730032073c0b48895026205d4387837d03fe508c1398393068e25241ab8095027a02247e886930a4105ee1048b2682ef00640e78169112a2154098948d174a4b1205dca9102ed012e5358e248033073c0bd804b017600620c4c6730e9502ee0c4804b02f6073c0ba80bb081e03240b587412c3a2a8453581778cb212e490f89ab044e46dc82186d5017a200c1a440bb839e012c0c4817502f605dc2808009182e02eca344177839e05ec025818902ea1d040268c1702d2225441b8177017702ec1bc95cf284506263a4804b02f600640e7416b84e20ee200cc0192845012e0bd81cf02d2225442a813102ea16ac04b81890e922e844e1858702d64d3c4a19499009643aa0c4c1750e1e0604118417b839e30740ba813102f6307c2f38c23030300bc004417b8e8205ec0e78169112a215414581ff10da30740ba858b0f4e0604064942283031c3c60b816902620134a11830128d2083caec94630a7e1c24a0d83792a8a07b424c818106ad05ee0e78169112a215414581ff10da30740ba858b02621e9c44d817b0e92307a0bdc7430eba0f84a344177a1ba312a00ccc1f02d2226c3ae889510aa04c40ba827325fa022456b8949032e3f4400c8e61000e161c2d881ff05420b54a438abf28d102ee0b488931faa04c476d904728c6194405d41278102049a0bac1750b561c3c1ff417582ea002481c951d17822e8c02e8e0302d2576409a41758a221404a8e8ba306ee04d413a8e0282c71d24a99403d8b560c5402e81c90dd61c3c3a4803b007a0dac60f816303fe4a1c60783b50a22513a0b1c31500ba013c3a4870f06d6307c17e86eb0c221c4c44987d7113621941a7839518461f2c96387930636194460d821f02c658c201ec31500ba1d2467186eb0c220c54387805d009e1d24389889510aa00ec0e48cd312362ffc5ef92c10a8608241d8858f289e00f436541639b8e333413693b2817702ec02640c5827603120a7c18d04e60b2c0a2864b00b61684af2412f80da0e4a092c53b0099042e2388505009a04060c881aa81fb00bc69340d580de3f5a061cd2d0602030c06a8e930a2a1444079874b01d31c1403d838d18c603a2079c12f00f61d2a06bd2fd1de10356180821104de36fc9a040c386020f6c5e7404780ea1d145738c1306d6335c0608d3701ae34ec2c58d3d0186343c59880470c1e374c440885310d203546a08655032218d448e804c81af0ddc06180750e8e34d41018cd704e606441678c13018234dc69e83770186343c5988df3008e183c16a8881195503061bb80c115ce008c70940c195ce34ec69e80c31a1e01d40608d351c2606440268bcd0e7e3502061c377018634dc0108ae681872cc460980d51a8201d41b5837106e6011c66b8bad1556220404b87470e8a34d469e860f0186064469d8bd304e637743d482d51a721ab4328963081ab1cfc03a40c18e8e01d2055c51100b901d669f803313e6145c5738d3f018234dc03a8c1302c200246a0837121862eb444a889310aa21b42a18fd51a1e073c1d980ab1a75030669f803313e603046a085170011030659884d9175a02fe6098d3f06d60dcc66b8aab180e008c69e8d3b108a1d4a023c855008e09fc69c403395ce030405f8d37006605847098169112a04c4a888d0f032201340bd85fd024e0a22019c0bf0066))) (q (ReplayFast.packedGroup 6 0x35ea03dc04f0602031202ec003087d006602e80190e8601ae0018d5080bb1d043a1804f00120234977805d00f60064387806b0309023602e951c80f700bc15c405d8032013c004870f00b2318c03d80990a2629ea02cc743030900663a08009003215b4027805925de1c3c017807100d60174249406b84220c040798e9301d10176027816911361d740378ce100ba0dac6078b631835017666f8b6319a5016600480030e82306402c836b19b901666b085011a6e12f408580fd1a29007e00181aa8037000c23440198ada2b82008c49500322d7400d8011014e008c02682752316189c3108079001214040604011803e2d7400c800d167a01bc14280110036002458988f106e6016438b8021113622745a5875d109e02cc106401f96ba00640068b3d00de006c2b6870f005e140400f8b6716aa013c80b80f30099007e5ae8019001a2cf4037801b25de00bc38b889b0eba0174238801f167101760088b5d169622445a2401180322d7400d805d050a01ac04680a700de00348618b3d1136224c3ae8fd500220e2404783a911ca00bc473408f96a200bc5a3401180ba2d7400c808d014e00343908010811b006402e872116ba006c026853f010a003406a8011a5de0042042c04d0a7e5774674406b803201745ae801b207e01ac2cd80a7036d01ae042801900d601c40ff801b207e2274427889b0eba01743728b5d00de003459e808d11da30745a38cfb07010236372801b207e224c7ea805d16ba00640068b3d0a9201ac037889b0eba0a145f98bd117d649040eb88e50a9611d41578398810b00640358071003640fc44d875d00ba2d741b9808316020134050806f001a30745f98b3c80d7006c81f88931faa226c3ae805d050a2d74035837311b6020c02680c901122cf403783a91839020eaec903e80d7006c81f8895106e020c00c805d0042234c81f88931faa226c3ae828516ba03240448b3d00de0ea452d405d8036017481f8895106e01ac041c8c7009901ae7238b5d0322293a02ec0191c8e2d7400d856d00ba2944581809903222f840268b3d0a7e528c07f8b0c80bb00645ae801b0ada2a0404c81910e76013459e918b0a7e1884a518af680b30024530401b841629540018b37166a1d2459e801b092a0a143a18b5d004605a44498fd511361d7409888df16820ea459d40338e761d2a00dc04f0032125457f8b5d06e6008c52a4019966e000e0ba80190066006c36d84ad0956000c0418059026205a444a88550032000c15c81ff0175000e02e81ff003605d401980030dae006425586df013e317402c813109521b6c15082a500ba024450c81fd0f5636fc3a087490d7e1ae42b2806b183a30fc318406b80b2006c098849904120c3459c93631675000e12f805d000601640b48033003612ac02681750032027c44a886d112612a424c806b0b160592035d2bd183a0c3402386e90fc1017600d8033095205d400c809f00b205a444a883710aa04c4255804d09324b14288804721b6355202cc0ab0065006e019801b015500f615080fb0549006e019850100ba006400d82b9010a0484387835700d60bcc02c808d0412047409189a7111a000c0c8804d007a0c340238b410b160fec378408d8066140402e801900360ae404281210e1e0d5c03582f302d2225441b8897000630742888c170322013461e83fb257e1304625406b8066006400d82b9010a0474091805d00b214040b4889d109e224c7ea889b0eba225443688550262000c0468c1d208a14440c2806b011e1c143a08c1f268a11c41c48b9f0656194476b8657066217d2047cc1d006600643ed822d14fa124c04e94ec811b08245ae4085899600ca02ec033099600cc28881750036006415c811302d20614019870f024604742e5812106ae017444d875d0262000c2d58b5d010a2e7c046808f00722f0c123824907ea1afc72c408f843e4ac4ac080f0811b2d7431584931b7e32ac16a8c68810b01740ba801b00320ae40898b5d041205a40c280330a02048c08e85cb113a213c001809d1cc2124c1eb81a5182604949f4405d82ea006c00c82b9022600cc0b4889510aa04c4001870f249a145c1ab8511030a3d341f78b9f1e9202742388492803705a444a8855026200cc00c81750b561c3c0ff8abb0b62161c02c805d00360864a96808399ca508a02ed3d30a02132c28b920f02322b441ab83071bbe07ac38281912bee2e7419f4059826205a444a88550066132c145810506f9006e00d8025010a0b3a01ec16911263074186803d21aa1b9c2c481911a761f84250804c807b43544d38d668007023c00c803302ea1404001860d007a013c0b48301112a226c44b8855106e0174962805903fe0ae468f8191009a248c32892250a7240d4687407791d21b8202ec0191a3200f600180330a2205d4350870f00ba2b5c3a54003806600640ba8077011e000c0c582b9026205a428081ff112a21549628d1b0e92347c6878d191a263fbcae740038032346c019850100ee00643a4809d008e00f468f8d171a262484001407780321d0468d403d806604c40554033806601743a48291011a01dc019818b02ea013c02e80090032347c0d090c3112a20dc01e81910212303c02683f9209a46642a689ef0a12343a01ec077003200cc6468009007a2cb203bc03300ee00cc1da80830fd1023601980768107) (q (ReplayFast.packedGroup 6 0x1d043a1802b069e00bc12d80010a2e027c907802d007601c455c8595042201ac239889507d220dc0c28b9b0bae01341fc8fc9173e0cdc200403b8c562f0c08c8ddf0e5a4002016c59b0b5218ac016402b82d2225441b87cd0e0a007c00c80090a02006c017809f241e00ac2cd80710b2a1b840ff805920360f441f481a507ce01341fc8fc9182500ae004801f0e820064017809f241e1c3c28b83570e0a04c43a18501000a0044315805100560bb49588271005b08645e1402b8e3e403cafb89388037007c00c803d0e82006c56b80448037017400c801f007a00243a0800500221c3c01d82ef0b361d0c0388ab90a02145c2ca8ded0322414c8ee806b2bee01441ab88c103f2033401583ef07d20fd492e889b112638ec0008b2510f60854873802d241e219412183171f8e12640da89b700360934ac281e70ca2018c7198e5f0172041a02ec181007b007c00c803d00e20174011819100de039c13d8583042901be2cd81950102121c974821d299a439c13e405d8e1e0064019803c80ab57f412082cd130900f602e803d003e0064139805500de0ba417593db0dba2c62037c27325c64e8402d8191060d01563878005000618ac01e825b00220d3c6ae93fb192d00f600f8005003201543a4806f032209cc06892fd1bba063401e406f8e1e0ffc02ac0190006001400f8169112a20dc02e819104e6034402692fd1bba063401e8deb0cf637d44a6864b0db6483c1fc91e50a5236b4027c53f1a4900f600395e51e1e52642e594cd16bd007e00f80190e760064a8e8005003e013c288800900f22a5401e404f809e007c01e80192a3a0154280942302aa01341b9942d04ea2aaa035c169164a1c4a02ac04f057207fc00f803d00325474002800900f20154035826106d6336c10d83730dca235454b8aa319f60832035c0192a3a001400f800900f22d8202ac0192a3a001400f800900f24eea027c019003e54742cd922d078500f601e80031831012e32d83890a0e305a01ec0190e7600f400c951d000a01e4a11403d807a024c00c403d800600f4a1180190b36012ca8e80050e1e05546728145009a0fe455a805500f217fc002804b05724f44008870f001214041a787430002305c0ea84008097547400280190022000c01780090096013c6328bf718d602243b08c08809f0064207802f0012135a025d51d0032012c02787490466072a027cc17000a006402585bb005e0024008870f009e2ff40b68c70809f0134a8e8019010a020c002801117de30043b08c368097000c01ec19917ed006e5da82db1ad100160278019000a006c0378dcf0d1600f41a392ef000607c443393d30dbe1b645688943016100f600c806f0b420d1c139803d00064bbc55d810119c900f601e8018803700645cb8005800a0c040374005a5de006c1e0804b0036001497780190e921c242d086e10e8212640b480870c4603bc63c404b800a00642d087090dc212640b48895106e4bbc001802f0012012c33c961d0e9232dc1fc806b0099012e00d92ef0781006e046802f0032012c04680050b421c243708a850036040c25d408d80321684384806f00f71b846fa8145011e5612037c00325de11a2025c019000a168438486e1093205a4977804b00de0024043807b011e02340c2408fa9f20512046c00525de000c0468545170d023600492ef0006340a03dc01900964bbc0b485a10e121b8424c800500de00240438535113a213c4498fd5000601ea043c89d109e224c7ea8895106e000c02680870a4a0fe403dd61d238a19449a98dfb1b1a4fa470c406f8b421c2404f86e080d7021c292404b80320014977802f0b421c24370849902d2225441b80030012012c02680870a4d012e2d0801b82d6012a002c01900d6006c00285a125f24b246cf806f04e60672037c01900121c3cad0874a8037168405a826d10fd001600c801b00d6168496492ef0e9200140018469035607c40688ca70a3a365a035c0190b424bbc96492f90e121b8424c870f00d60ffc001953c80d700642d0804d001205a497780031b66359200dc01b009f4bbc02e401b8032168497c92c9276e00642d08ce525de04b200cc06b0032013c00d806f15c2003401087db04d206146708be1289e26240c7804c80df01ac027801b027e2b82035c01929aa013e037804f00d6006c00c802128d1013e00c804f00d651a40c887da809f013c00d806b0e9200649778d1f009a05a444a886d1aee35b49408d7280df01ac00c903880d701aca11804f003601ac03790c300320c04977820e80d701ac00d8749009e01c40ff86e500f6307c1b5851d19c6030c67d89fe80f7006c3a492ef00f6006c03885110a0e1474046914f22b60d72046c01b00d61c3c1ab804f00e2084c2c1808d01ea04aa046c01b00e201bc86188931faa1b9400c81b121ce57dc76693bd060206441b4956d0f8101ee03790c311263f5406a8bd1291d01ae00d87490022058c03592ef2c92523c4c6406b976e058c00d8011108a4bbc5da401b803e00640018d650dca006c027816911263f5444d875d062a000c03780111abe24f46b081d717d649045e882d9037a0b743f683830006115a00dc7490035017600194ee8037013c00c805d003601ac03d8169011e023409a408f80063592046c897000614fc0e984c1121602342808d7f07f6372a046cda707f6) (ReplayFast.packedGroup 6 0x224031811127ea027c04981d12cde02a201cc223072500c6016828d0065008e2508046803718dc95e8076801b04d43a5807f009600340168019000601ac018803b0b16008c41c883b10d64af412f8369007a006c1808089021e00ca018c53f001a0d1c47a95c92b9e024c1fc8651006252a490c402387f648649fb8c2d00de1404692401f8056007c04680668043016c4a64019804600846038019026a010401c802d00764bbc0498083009e012a020d2ef0081014e03186550059010609a8019180e008c01d80210126020c0258591005a3a34020804709fe0582027c3fb0082013ca9040198e86301c0108023026a014c02e80191ea2489412f808726be024a043c6510076164431b806300d621cc0258087102e0fec16a94d723dd00661a7801880b3058428080468033017460381350e860084011803b00b23c3c150935f01263f2c00c405980ba022c02c82a6811704d4029805d01161ed202ccc07026a008c01080590e8600ec94f804b07f6018c489806a81171d0c05a8ee7071e0a8415482c50db21cf202ec13500a61d0c01080230076084402e80bd1dce4bf402c834f0022022c0198093048201a202ed2ef00b9022e1a7804b00d60fec7d5853b03f6011a02ec211012608fc045834f002201a40194019869e004400c806900b9022e38283011ea20e3473b834901be230414d817080330d3c0008093012a16440438069049e2f9400c408187f6018c0449199107601ac40a887880fb12740444053804600ec60380a100a602f405b808125de024a029c02300760284010807d180e014c048808b0e864bbc04980811dce0e3c9cb8a8d07aa245a029c0a10046008403e87430076301c029809a81430084025409b87f6026a029d6370e860d3c050830126be0634029939681430d3c1ab838d0f5a4e5a04dd6371c622ba494f849725de08fc7bf80e30002398c1268010810f02140bf886d1102018c968806a810314e42b08081010b194c03140818b2259b4023407f8e8a0034560874100fe4e8c637407f812e122421c407d88be016203bc0450caa00aa03acf0502b23c9a033c49d0859019629184ba80b3148c20e404d90b641a200bc15b002d01262358266808316441fd951680732f843a5401b8e821d2400d40278aba0132006c741001a009c3a48058804f0034280874906ca00343a0802f2b42024c013807f0006162401c8ddd07260bac6f592ab03fe071458c833d0b4e192c53483f9082a013404285291ed620e42ff93dc80730d94006802f004e0c041c580d116ae010414e80490072064c15a8aaf0fce07ac0a186b300cd00e6006802f004e03445ab807f27e5009e3a48365001a1d040178a832abe019401c81910212009c20c4039a7fa2d5a013d5a12be20e1c38680930052009c00e84ad082e4c3c12287e70a2e132c04286b306420cd401c40658e820d940b38080801b1d040388365001a019415081132aa900361b28065054a01f403a803b001a000c03b804d0112012c1fd829281030d8c9ed4077832201c2032c74100ea0d943a4837900ee1cec01695a10126000c2c481ff0dda012c03283b50b6601c442981911faa0204394407780e2064403a81ff00760034001804d0112012c24e8b8280eb03241b2874900e24b8c79786c3019604ec6cc406793c2004202cc0710037140400d808f0192159463780c68037023c280801b013a00ec05080030b1600b401e8033008e0be40c8804d010e1bc200dc5010036023c0c880850136188c049401b811e028401d80030b1601d4280830103220134ab480850aca128400d802d0096021c04d86ef1d1a466c0498651061e1c240f48eeb153e01da00dc04d0076019c00d8059107620f437783fb10d622c439492590c7501d6280807481432f8409f40038006358a04fc0031401027600182b68137000c0a340678006019a04ac0030305024e0018d6a811f000ca55408d80062bd2044c0031a5d021e0018c80810b000c1e6408380061e1a040c003285101e600194f680e3000ca52406f80063722035c0031ab1018e0018d7480bb000c6524059800630ba028c0031b01012e0018d1c808b000c6c9403d8006308201dc0031ae100ce0018c9e805b000c6bc402b8006365200fc0031b6d006e0018c7c8033000c667401180062cfa004c0031b6900161b292148007000c288801900121c3c019802c8007000c00d944e800700ec001816911361d74098802d0056007c0108071042200641df8009003600140088c0f173e1f6ca518539116a012c6e84011800605a444a802d00e207fc00d801103464ef2008c01b000605a444a87cd003e00b4015807103fe00640048c3b053600ec350813104220efc008870f19fe041408d83130ab21f6c17b8b0f017d00ee00d803b0e92124a01dc019005a166c01d922d183d00ee016801b0032166c004836b007648b4685403b800605a4015802d0036007c03881850262084400c859b077e002404d804d116a14e40758fd70ad219440514003803200b42cd800500e237b4387834f000200440018225003604542014003803200ac016859b000a007c0388ded0e1e0d3c000800918760a6c14b801b072a0044001927f01c23df475a824f1f260fcc1f68f891f1e39b47c5402d8006006c234402b80362e8a004c01b1746007c004801b000a0064008870f0a02)))) (q (q (ReplayFast.packedGroup 6 0x136a48800280971bfc00140498c4a000a022c6290005010602f8e4e80731c74001401193a6043453c80a48013000c02280091e920044314801f13a626bc10489f8802f07dc0f14011800601147d8804b003600247a4825504ae092c7c08e652bf20002004c0030e8a000c02280090e8e189428f92ef1f62142c4d780412bee14549e982851e0a49e476f801107d6399412c82511f02000414e90550e3e3aec18a8c4c8023000c3128327000618949778abb27a6011428f89af1f621bec00085f904a21b6c4548e648013000c39f80030a16000c004851f2bed002600180091f6218a47828011003e0124001862927a614541f4803907ea49e47d08e651dbe113c26a80168093000c02480451f5e146c57d81351881007e28f80028023000c28f80030dfe4f4c02280111109002600180450bfe142c00f86ff0a3e26bcafb825d189e00242aa86e0803f000c285874724c24f44000804d1f0257947878fb32aaa15a42e38319003e3eba026c003008a093c025c51f135d010600180450e8a0102024c045001633da022c003008a39940248f2702be41ac76f850b1d290126001850b2dc2000c022815705c2145414f40458006055c0228515009201d41438ede8093000c28596e0808b055c00795f280830534678403d8e36000a01dd0dd026900861718020805b20ac42c802c801b196c006402f842e00dc01788bc8073000c1f78d08806705bc60b40318e7e000a017c0d90a7e2b7a016c6cf0fa500860ec81491e6d005600185ff0e7e008401180270a1600b46b486051ac200542e0802b27a200bc0348cb08057000c37f802a802b000c2ff873f187231ec63686050a163584623839b0ca21ebc70e8014805b000c2858003004e008c010873f005a307c023802f82c235dc4808c9c805b307c00186fb0e7e00ae0b0811106d626a41318ce2804f1454001402380061454001850b0c12008439f80231a72306c3048161037635b2011c0030a16183c39f92ef1832183c69b860f02c206ec6b240219aae18243078d5325de354200fcd39197e1514665401d8352076200dc74500050066285800280230c049de400f8e8e000a006c6ef24a2492a001c00300e1002636d85b8800f0f7c6f94003811e01e40038741001a1d0c0078f5104de097c09a80090032000c00d8651244a14e40118011012206b409c40118032000c0038741001200343828301026a3d4412f800f0e86006c32892250a72008c280826f031a0e34008801d09e6145c0264011801a001c7a8826f1d16003c12f813500121d0400c80030e86006c32892250a72008c2808123272e06c428b8fc6801f001c0068dcd1ea10036004862d000e1d04006838f0022025c397813506ca0d8c9718bb91e1e526400784388023001c3a18007001200f43a08019002204d4001804b07f6018c0358161093a0ed443c881310ae20a49dc83110989004600c8003001200f42808135005601ac29d8046801b00640018009000e1d04006825f04d600843a18011004e007c29c802d004604d2016c539001200f400c80030a0200ac09a4027801a097c1358021052e004400387410e860064004862d007a1c043818093026a006c043802c803f003412f826b00420044003801f0e79004600387410032000c004858b007a00bc03080270e7a194431b886f00c6215c008402794fe4d3a010c1770012001c01e80190006007c0108027026a00b63a0802d0e7a1c040428092805b000c29c802b8b1600cc025804705f20fec37b8f2c804f1d04280874323c614e40138023809605841da80808043006400180090b16003412f863710de215c003803d0e82018c008cdd30021007e006825f0ca2006e00387430032000c004858b0c6e21cc41e813500d6012c86e8c2d00b1003600c8369030e261486480070e860da436e86d90dbe04d400c8009001a1d047748ef11fe658340d8400d8c5a1d0405e82c50e7a0d3c9cb863901262c443158fad0f8a036a004c0070e820064142819f007616140978ad704e601b4588825b0c5637741a780011eee3af415981e5219a39a49d9914100e60e3c54d4007801a1d240c6801b000a0d8c004803b0072007c1c580d11bba3fcc6d485cb000e1c24093807a803f555488880208013003400d800506f204d400c8003001255549718023003e13fc04e804b07f600b432a924120ca556200fc58b003d008e006874900c50026316801b06c6003400281350e920e2c01184ff0e1600c40158009093a0122018c749012e4b8c5dc8bbb1e1e003a015c00d004613fc00c80030b1604d400fc01f0caa012c1fd95170111008e023801b06f204d4a83802c8037003401884ff026a008c006803109fe04d43a480190006006c1b489850dbe0bdc180809d0afe00ac01d8119007100ae2c5887110723f7c025401b801a13fc09a87490032000c12f82730076162c020801b10e621ac41e88af1fbe01440158b990089010613580971d0a10f2018c135006247f41b4803b04d60104024c0190006162c09a800d0e92022402986852a2e012c1fc8e851b31010624e8160806304d403e800d06ce04d43a480311072010401d814f07f247940b04041910620e47ef804b25c60b5403180530a5601243574031803200f41808003008200ec2c580308083215c3e7800d003200f417b8749000600e40ff8313020a) (q (ReplayFast.packedGroup 5 0xac63d4017801601142aa801b0096166c0f188a4801b05846b786630735000e0138011008e006c001800d002e05841cd8655291d005e013800b062a274c4fd81610cb6066c9294003940600040228011008e006c00b8c7100a230743298003002a2d0200bc02702c20dac9988825106a339c01d94848023016c6ad8c17008e000400d800b00960114006869500ba000c2aa85c10b72167c00892ab06960f8c1b58cdb20d233f4ace82c68023002c025866e801b0144000cd370002009c00d8d5d0a7235940058315001a358496b88ab104e30640088a130336492a008d33102c100060008d650a8a3542000cd65004e006c6ae8001001b349451a8033001a37e2000cd5d00223e8c1e383c500ae006c00083f507de399c0048f9b006a005c7d58d6125ae196c23888b11f6e0ef442795e508c245943f98f831f220e942b94017806a033c1e383c5084a0ef43f987f70ff21fc440e876f12ce185423c8db10942194c056815d07f900066ae80111f46006c19a8fb50002171400b8fb6802357c41f18fab00123e6c21284351a29002e00c801f02a6003c008800b0036008c00f802700924bbc59a802d00aa017c4f08e010e3e0a746cb405fabfa001c16090551de101566ab82ef042e2b7c92d8f3c805b453c1438ee48047002c00d8023162a2fb464e801f0032009c4f1804702c24bbc99881110059008e011802702c1008e0058011001e008c00d801f003201244d789ff008e00c49778a0313f2151430793bd1f6a2bec09a40238046002c00d800f02ae006402a8047006200544808b408047002c0078023003e274a011caff0036307c01180558032012478980468017003c00f8019004e017c036804702c201ac00589d315fe306c03180690eb601545ff400b80d60be481389af13f6019c03482250e42015400580f880d732644f18bed0de60dac9988c7f104a01547ea882f0002577c2e68a7d00d5017e007805f00db305c6a98b35192a0dac034805519b5017e00c805f00da00c45a0406d804e007c00c804702c2019c035c031194100b60168c9680cf018c03380311405019e17c86f7026e571c3ec8031063e08946b640638062308a02fc545008d004601380108087085c021814d1e79004600780111ce6006c00f804503b204a401092ef00be3b8c76886091559017e00f805e8023003c00d803d003e0064094802100c201044d0860f18e63c240088c108083076477180411da1018609481d90442393c768405f98e6045c155816080bb0a0c32d8dd680b7006c6ab40178d2a573400b956e80b3410491f4053868a0cfc1808396800705cc00140519c0a000a027d5250005) (ReplayFast.packedGroup 4 0x6c005830129320f8c02492ef003e000c025804d02a201ec09a802f0085000e001801f004e00b2001c0010036007c9778019004e01241f881d9004204a4004800d00221c9caf3942d18e63b8c3518002802339bc8a08200801b04a40ec88ee8003006400f800b009600042d580272bee00340088abb27a6221493c86df060222a40a54011abee002c627800d0096006c013800100220fd41f783e90012005c7768f231c863c54792803f04560e7c2218ecf00263b340cf80f729423a74215916d0eea1dec84d87f7104624641dd909509aa40ea00bc001004e002c025801b2bee003400883ef00120fd462780231e023bcc26e822b00263b34680952301ee528464380171d31008e0008027003657dc006801107de002406983f507d238ec0d9802313a626bc1048f471e8a392c22185d50bbe3d5c26a876514063d2c1d080590cda3d3a011c0270016012c00d801107de00241fa8c4f02ba004c766935b006e548c07b84dd294234046438e2b002f2f24215804f04d100462d58c510402005c0ae8159002200b41438040802f16ac4e989af041209747a640119dde39a2006c00b009656acafb805303b2009c627823f004a00a418183430dc24b4c03281348007011c92981608003004402380010036000c6b4801713fe006c0058027001a))) (q (q (ReplayFast.packedGroup 3 0x2bc2004c005003e002c000801b02a208ec004400d8002001c2458f38800f00f4002801f0002001c004c00b00960cfc1a080af20c604ca003c0010006001a002c01f0016000c000801900920024afb800d29fa0014003c5ef07ed001600580010032012400f95f7001a53f497780110e3e001400340138696005459e4007ac62001c04c40118016000400c8049003e57dc00694fd04720e2c01392ef00360014b1880991be6035c7748d96801b002c1cb91350476330ca7d4009800200240058397226a08eca0a4009803e002c000801925de006c025838b1ca6429cafb959d2932002436d85a10132001417640098002) (ReplayFast.packedGroup 2 0x1400f80192bee0d0cb2983d90036000c8348009001a15a449c8781117a1e0c00a87231681003638f801d277a004c0f0400980920064005804b07c6153a003c005003e002c00180010036012c003845b25de0064013804901da00242d0868b001a4e3c24b813301ba08bc3ca8d97008639fc49c81c1002a)) (q (ReplayFast.packedGroup 1 0x140018001003607649778027009204a4030800700820054734815f1e55001e4e98253000b001400f800b0096006483493bd0002001c024800b0096) (ReplayFast.packedGroup 0 0xe4018800f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42187 : (runProg 6 (evenMask 217) (s42187,get4 s42187 0) p42187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h77 h79 h84 h90 h96 h98 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s42187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z868,(R (R Z4836 u32 32) u96 96),Z868,Z868⟩,⟨Z1894,(R Z5330 u90 90),Z1894,Z1894⟩,⟨Z2667,Z5845,Z2667,Z2667⟩⟩,⟨⟨Z268,Z3827,Z268,Z268⟩,⟨(R Z1074 u69 69),(R Z4947 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2058,Z5420,Z2058,Z2058⟩,⟨Z2857,Z6888,Z2857,Z2857⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4270 u90 90),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1274 121),(R (R Z5077 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5574,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u121 Z3055 121),(R (R Z7249 u28 28) u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z588 108),Z4647,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1572,(R Z5189 u84 84),Z1572,Z1572⟩,⟨(R u108 Z2498 108),Z5723,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z4871,Z919,Z919⟩,⟨(R Z1923 u69 69),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u100 Z2695 100),Z5868,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4974,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5442 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z6949 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z479,(R (R Z4425 u32 32) u96 96),Z479,Z479⟩,⟨Z1368,(R Z5108 u84 84),Z1368,Z1368⟩,⟨(R u108 Z2291 108),(R (R Z5608 u32 32) u96 96),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3211,(R Z7444 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z663,Z4745,Z663,Z663⟩,⟨(R u1 Z1666 1),Z5221,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z5766,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3475,(R Z7749 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z4893,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5384 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2758,Z6779,Z2758,Z2758⟩⟩,⟨⟨Z334,(R (R Z3998 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5017,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5490,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z2923,Z7016,Z2923,Z2923⟩⟩,⟨⟨Z515,(R (R Z4447 u32 32) u96 96),Z515,Z515⟩,⟨Z1389,(R (R (R Z5126 u32 32) u84 84) u96 96),Z1389,Z1389⟩,⟨Z2405,(R (R Z5624 u32 32) u96 96),Z2405,Z2405⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7520,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z765,(R Z4767 u84 84),Z765,Z765⟩,⟨(R Z1738 u36 36),Z5267,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z5794,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3545,Z7841,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨Z1032,(R Z4920 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5401 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2833,(R Z6841 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u32 32),Z5042,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2217 108),(R (R Z5517 u32 32) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7134 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4555,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1484,(R Z5171 u84 84),Z1484,Z1484⟩,⟨Z2444,(R (R Z5640 u32 32) u96 96),Z2444,Z2444⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4798 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z5301,Z1817,Z1817⟩,⟨Z2648,Z5820,Z2648,Z2648⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z4854,Z879,Z879⟩,⟨Z1900,(R Z5334 u90 90),Z1900,Z1900⟩,⟨Z2673,Z5849,Z2673,Z2673⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨(R u30 Z1078 30),(R (R Z4953 u32 32) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2068 100),Z5425,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2863,Z6892,Z2863,Z2863⟩⟩,⟨⟨Z447,(R Z4298 u90 90),Z447,Z447⟩,⟨(R u121 Z1280 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2275 108),Z5584,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3059 121),(R Z7255 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z592 108),Z4662,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1579,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z5740,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3412,(R (R Z7733 u28 28) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4876,Z935,Z935⟩,⟨Z1931,(R Z5366 u90 90),Z1931,Z1931⟩,⟨(R u100 Z2706 100),Z6713,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z308 7),Z3881,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R Z4981 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5468,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2897,(R Z6972 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4430 u32 32) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1373,(R Z5112 u84 84),Z1373,Z1373⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R Z5612 u32 32) u96 96),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u77 Z679 77),(R Z4751 u84 84),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u65 Z1701 65),(R (R Z5236 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z5776,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z7754 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z4899,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5388 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6795,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5022,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),Z5496,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z529,(R (R Z4454 u32 32) u96 96),Z529,Z529⟩,⟨Z1393,(R Z5146 u84 84),Z1393,Z1393⟩,⟨Z2409,(R (R Z5628 u32 32) u96 96),Z2409,Z2409⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7526 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z780,Z4775,Z780,Z780⟩,⟨(R Z1787 u36 36),Z5284,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2623,Z5800,Z2623,Z2623⟩,Z3551⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3800,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1050,Z4929,Z1050,Z1050⟩,⟨Z2024,(R Z5406 u90 90),Z2024,Z2024⟩,⟨Z2840,(R Z6846 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z370 71),(R Z4150 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z5050,Z1212,Z1212⟩,⟨(R u108 Z2222 108),Z5535,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z574,Z4570,Z574,Z574⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5176 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2452 u79 79),(R (R Z5644 u32 32) u96 96),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z827 1),Z4819,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5310,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2655,Z5829,Z2655,Z2655⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4858,Z897,Z897⟩,⟨Z1908,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1908,Z1908⟩,⟨Z2681,Z5855,Z2681,Z2681⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u30 Z1087 30),Z4962,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2072,(R (R Z5434 u32 32) u96 96),Z2072,Z2072⟩,⟨Z2868,Z6896,Z2868,Z2868⟩⟩,⟨⟨Z456,(R (R Z4317 u32 32) u96 96),Z456,Z456⟩,⟨(R u30 Z1305 30),(R (R Z5086 u84 84) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5600 u32 32) u96 96),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7286,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u77 Z635 77),Z4679,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1597,(R Z5202 u90 90),Z1597,Z1597⟩,⟨(R u57 Z2518 57),Z5745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3425,(R Z7738 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,Z4881,Z942,Z942⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5373 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z6726,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z3885,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z4985 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z5478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6981,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4435 u32 32) u96 96),Z493,Z493⟩,⟨Z1378,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1378,Z1378⟩,⟨(R u77 Z2334 77),(R (R Z5616 u32 32) u96 96),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u128 Z3245 128),Z7490,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4758 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1718,(R (R Z5240 u32 32) u96 96),Z1718,Z1718⟩,⟨(R (R Z2582 u54 54) u58 58),Z5781,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3512,(R Z7761 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R Z4905 u84 84) u90 90),Z980,Z980⟩,⟨(R u7 Z1996 7),(R Z5392 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4045,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5029,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z5508,Z2204,Z2204⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z543,(R (R Z4462 u32 32) u96 96),Z543,Z543⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5153 u84 84),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2423,(R (R Z5632 u32 32) u96 96),Z2423,Z2423⟩,⟨Z3319,Z7547,Z3319,Z3319⟩⟩,⟨⟨Z797,(R Z4784 u90 90),Z797,Z797⟩,⟨Z1791,Z5289,Z1791,Z1791⟩,⟨Z2635,Z5810,Z2635,Z2635⟩,Z3568⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3806,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1056,Z4934,Z1056,Z1056⟩,⟨Z2044,(R Z5411 u90 90),Z2044,Z2044⟩,⟨Z2848,Z6866,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),(R Z4185 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1231 u84 84),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2226,Z5552,Z2226,Z2226⟩,⟨(R u57 Z3031 57),Z7201,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z578,Z4607,Z578,Z578⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5180 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5648 u32 32) u96 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4828 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5318 u90 90),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2659,Z5835,Z2659,Z2659⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4867,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2691 u36 36),Z5861,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1105,Z4969,Z1105,Z1105⟩,⟨Z2083,(R (R Z5438 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2874,(R Z6907 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z462,Z4359,Z462,Z462⟩,⟨Z1358,(R Z5100 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2284 108),(R (R Z5604 u32 32) u96 96),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u128 (R u108 Z3103 108) 128),Z7418,(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R (R u77 (R Z649 u69 69) 77) u79 79),Z4727,(R (R u77 (R Z649 u69 69) 77) u79 79),(R (R u77 (R Z649 u69 69) 77) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5206 u90 90),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 Z2535 121),Z5754,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3437,(R (R Z7743 u28 28) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z4888,Z958,Z958⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5379 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3979 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z4989 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z5485,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2913 128),(R Z6995 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z506,(R (R Z4442 u32 32) u96 96),Z506,Z506⟩,⟨Z1385,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1385,Z1385⟩,⟨Z2401,(R (R Z5620 u32 32) u96 96),Z2401,Z2401⟩,⟨Z3255,Z7499,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),(R Z4762 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R (R Z5244 u32 32) u96 96),Z1732,Z1732⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z5789,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3521,(R Z7768 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z4914 u84 84),Z989,Z989⟩,⟨(R u71 Z2012 71),(R Z5396 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2829,(R Z6829 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4071 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1189,Z5037,Z1189,Z1189⟩,⟨(R Z2212 u44 44),(R (R Z5513 u32 32) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,Z4523,Z547,Z547⟩,⟨Z1447,(R Z5164 u84 84),Z1447,Z1447⟩,⟨Z2428,(R (R Z5636 u32 32) u96 96),Z2428,Z2428⟩,⟨Z3328,Z7586,Z3328,Z3328⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z4793 u90 90),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u100 Z1797 100),Z5293,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2643,Z5816,Z2643,Z2643⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R Z4943 u90 90),Z1064,Z1064⟩,⟨(R Z2053 u36 36),(R Z5415 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2852,Z6883,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z422 65),(R Z4254 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5070 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z5566,Z2233,Z2233⟩,⟨(R u121 Z3045 121),Z7224,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4627,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1553,(R Z5184 u84 84),Z1553,Z1553⟩,⟨(R u128 (R u108 Z2486 108) 128),(R (R Z5652 u32 32) u96 96),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,⟨Z3378,Z7675,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4832 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5324 u90 90),Z1871,Z1871⟩,⟨Z2663,Z5840,Z2663,Z2663⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R Z4837 u32 32) u96 96),Z873,Z873⟩,⟨Z1897,(R Z5331 u90 90),Z1897,Z1897⟩,⟨Z2668,Z5846,Z2668,Z2668⟩⟩,⟨⟨Z269,Z3828,Z269,Z269⟩,⟨(R Z1075 u69 69),(R Z4948 u90 90),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2059,Z5421,Z2059,Z2059⟩,⟨Z2858,Z6889,Z2858,Z2858⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4282 u90 90),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1276 121),(R (R Z5078 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2271 108),Z5576,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3056 121),(R Z7250 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z589,Z4654,Z589,Z589⟩,⟨(R Z1574 u32 32),(R Z5190 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u128 (R u108 Z2499 108) 128),Z5730,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,⟨Z3386,(R Z7694 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4872,Z921,Z921⟩,⟨Z1924,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1924,Z1924⟩,⟨(R u100 Z2698 100),Z5869,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4976,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),Z5457,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2884,(R Z6961 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z484,(R (R Z4426 u32 32) u96 96),Z484,Z484⟩,⟨Z1369,(R Z5109 u84 84),Z1369,Z1369⟩,⟨Z2295,(R (R Z5609 u32 32) u96 96),Z2295,Z2295⟩,⟨Z3231,(R (R Z7445 u28 28) u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u30 Z664 30),Z4746,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1672 1),(R (R Z5222 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z5768,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,(R Z7751 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z4894,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5385 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2761,(R Z6783 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3999 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5018,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5491,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z2924 128),Z7019,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z518,(R (R Z4450 u32 32) u96 96),Z518,Z518⟩,⟨Z1390,(R Z5140 u84 84),Z1390,Z1390⟩,⟨Z2406,(R (R Z5625 u32 32) u96 96),Z2406,Z2406⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7522 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z771,(R Z4768 u90 90),Z771,Z771⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨Z2613,Z5796,Z2613,Z2613⟩,⟨Z3546,Z7847,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z155,Z3787,Z155,Z155⟩,⟨Z1044,(R (R Z4924 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5402 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,(R Z6842 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,Z5043,Z1205,Z1205⟩,⟨(R u108 Z2219 108),(R (R Z5518 u32 32) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,(R Z7135 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4559,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u77 Z1485 77),(R Z5172 u84 84),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2449 u79 79),(R (R Z5641 u32 32) u96 96),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4800 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5302,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2649,Z5821,Z2649,Z2649⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z4855,Z882,Z882⟩,⟨Z1902,(R Z5335 u90 90),Z1902,Z1902⟩,⟨Z2675,Z5851,Z2675,Z2675⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1079,Z4956,Z1079,Z1079⟩,⟨(R u100 Z2069 100),Z5429,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2864,(R Z6893 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z452,(R Z4310 u90 90),Z452,Z452⟩,⟨(R Z1282 u90 90),(R (R Z5082 u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5585,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u121 Z3060 121),(R Z7256 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z593,Z4663,Z593,Z593⟩,⟨Z1590,(R Z5198 u90 90),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z5741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3415,(R Z7734 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z938,Z4877,Z938,Z938⟩,⟨Z1937,(R Z5367 u90 90),Z1937,Z1937⟩,⟨(R Z2714 u84 84),(R Z6721 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z314 7),Z3882,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z4982 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5474,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6973,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4431 u32 32) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1374,(R Z5113 u84 84),Z1374,Z1374⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R Z5613 u32 32) u96 96),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7451 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u77 Z680 77),(R (R Z4752 u84 84) u90 90),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u65 Z1703 65),(R (R Z5237 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5777,Z2560,Z2560⟩,⟨Z3503,(R Z7756 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,Z4900,Z974,Z974⟩,⟨(R u7 Z1992 7),(R Z5389 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6796 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5023,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5502,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z7035,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z535,(R (R Z4455 u32 32) u96 96),Z535,Z535⟩,⟨Z1430,(R Z5147 u84 84),Z1430,Z1430⟩,⟨Z2411,(R (R Z5629 u32 32) u96 96),Z2411,Z2411⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7528 u28 28),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R Z782 u32 32),Z4778,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1788 u36 36),Z5285,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2629,Z5803,Z2629,Z2629⟩,Z3563⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3801,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1051,Z4930,Z1051,Z1051⟩,⟨Z2030,(R Z5407 u90 90),Z2030,Z2030⟩,⟨Z2842,(R Z6847 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z386,(R Z4170 u84 84),Z386,Z386⟩,⟨Z1224,Z5051,Z1224,Z1224⟩,⟨(R u108 Z2223 108),Z5548,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3022 57),Z7160,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,Z4579,Z575,Z575⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5177 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2453 u79 79),(R (R Z5645 u32 32) u96 96),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3355,Z7615,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4820,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5311,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2656,Z5830,Z2656,Z2656⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z4862,Z909,Z909⟩,⟨Z1909,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1909,Z1909⟩,⟨Z2684,Z5857,Z2684,Z2684⟩⟩,⟨⟨Z291,Z3858,Z291,Z291⟩,⟨Z1088,Z4964,Z1088,Z1088⟩,⟨(R u100 Z2073 100),(R (R Z5435 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2869,Z6898,Z2869,Z2869⟩⟩,⟨⟨Z458,(R (R Z4318 u32 32) u96 96),Z458,Z458⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5087 u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2281 108),(R (R Z5601 u32 32) u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7292,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u77 Z644 77),Z4683,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5203 u90 90),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2521 57),Z5750,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3427,(R Z7739 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z4882,Z943,Z943⟩,⟨Z1954,(R Z5375 u90 90),Z1954,Z1954⟩,⟨Z2738,(R Z6738 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),(R Z3903 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z4986 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5479,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2909 128),(R Z6982 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z499,(R (R Z4437 u32 32) u96 96),Z499,Z499⟩,⟨Z1379,(R (R (R Z5119 u32 32) u84 84) u96 96),Z1379,Z1379⟩,⟨(R u77 Z2336 77),(R (R Z5617 u32 32) u96 96),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u128 Z3246 128),(R Z7491 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4759 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R (R Z5241 u32 32) u96 96),Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),Z5782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3515,(R Z7762 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z4907 u84 84),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5393 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z6811,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),(R Z4049 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,Z5031,Z1177,Z1177⟩,⟨Z2206,(R (R Z5510 u32 32) u96 96),Z2206,Z2206⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7079,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4463 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5156 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2425,(R (R Z5633 u32 32) u96 96),Z2425,Z2425⟩,⟨Z3321,(R Z7568 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z799,(R (R (R Z4786 u32 32) u90 90) u96 96),Z799,Z799⟩,⟨(R u100 Z1792 100),Z5290,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2637,Z5813,Z2637,Z2637⟩,Z3569⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3808,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1058,Z4935,Z1058,Z1058⟩,⟨Z2045,(R Z5412 u90 90),Z2045,Z2045⟩,⟨Z2849,Z6867,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4201 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5066 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2228,Z5553,Z2228,Z2228⟩,⟨(R u57 Z3032 57),(R Z7205 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z579 108),Z4619,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5181 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5649 u32 32) u96 96),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3373,(R Z7643 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4829 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1863 100),(R Z5319 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2660,Z5836,Z2660,Z2660⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4868,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u69 69),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2692 u36 36),Z5864,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R Z295 u69 69),Z3862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1108,Z4970,Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R (R Z5439 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2875,Z6911,Z2875,Z2875⟩⟩,⟨⟨Z467,(R (R Z4369 u32 32) u96 96),Z467,Z467⟩,⟨(R Z1363 u28 28),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5605 u32 32) u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u128 (R u108 Z3114 108) 128),Z7420,(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z4736,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R Z1605 u79 79),(R Z5207 u90 90),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 Z2538 121),Z5758,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,(R (R Z7745 u28 28) u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z4889,Z961,Z961⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5380 u90 90),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6757,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3986 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z4990 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z5486,Z2131,Z2131⟩,⟨Z2914,(R Z6996 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z509,(R (R Z4443 u32 32) u96 96),Z509,Z509⟩,⟨Z1386,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1386,Z1386⟩,⟨Z2402,(R (R Z5621 u32 32) u96 96),Z2402,Z2402⟩,⟨Z3257,(R Z7502 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z723 7),(R Z4763 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),(R (R Z5245 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5790,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3522,Z7830,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R Z4917 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2013 71),(R Z5397 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2830,Z6837,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4125 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,Z5038,Z1195,Z1195⟩,⟨(R Z2213 u44 44),(R (R Z5514 u32 32) u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2961 121),(R Z7128 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,Z4527,Z548,Z548⟩,⟨(R u30 Z1449 30),(R Z5167 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2438,(R (R Z5637 u32 32) u96 96),Z2438,Z2438⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4795 u90 90),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1799 100),Z5296,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2644,Z5817,Z2644,Z2644⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z4944 u90 90),Z1067,Z1067⟩,⟨(R Z2055 u36 36),(R Z5416 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2854,Z6884,Z2854,Z2854⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1244 57),(R Z5071 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2235,Z5567,Z2235,Z2235⟩,⟨(R u121 Z3046 121),(R Z7228 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z583,Z4630,Z583,Z583⟩,⟨Z1566,(R Z5185 u84 84),Z1566,Z1566⟩,⟨(R u108 Z2487 108),Z5711,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3380,Z7685,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4833 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5325 u90 90),Z1879,Z1879⟩,⟨Z2664,Z5842,Z2664,Z2664⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z4850,Z875,Z875⟩,⟨Z1898,(R Z5332 u90 90),Z1898,Z1898⟩,⟨Z2670,Z5847,Z2670,Z2670⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨Z1076,(R Z4949 u90 90),Z1076,Z1076⟩,⟨(R u100 Z2062 100),Z5422,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨Z440,(R Z4286 u90 90),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5079 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2272 108),Z5578,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3057 121),(R Z7252 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z590 108),Z4658,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1577 u32 32),(R Z5191 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u128 Z2500 128),Z5736,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3388,(R Z7695 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4874,Z926,Z926⟩,⟨Z1925,(R Z5364 u90 90),Z1925,Z1925⟩,⟨(R u100 Z2700 100),Z5871,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4978,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z5462,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2885,Z6965,Z2885,Z2885⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4427 u32 32) u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1370,(R Z5110 u84 84),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5610 u32 32) u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),Z4748,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1698 65),Z5229,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z5774,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,(R Z7752 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z4895,Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z5386 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2764,Z6790,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z336 7),Z4013,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5019,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5492,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2927 u118 118),Z7022,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z519,(R (R Z4451 u32 32) u96 96),Z519,Z519⟩,⟨Z1391,(R Z5143 u84 84),Z1391,Z1391⟩,⟨Z2407,(R (R Z5626 u32 32) u96 96),Z2407,Z2407⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7523 u28 28) u98 98),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z776,Z4770,Z776,Z776⟩,⟨Z1779,Z5277,Z1779,Z1779⟩,⟨Z2619,Z5797,Z2619,Z2619⟩,⟨Z3547,Z7852,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3789,Z162,Z162⟩,⟨Z1046,Z4927,Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z5403 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2837,(R Z6843 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z368 71),(R Z4145 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u32 32),Z5044,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 Z2220 108),(R (R Z5519 u32 32) u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3019 57),(R Z7136 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4562,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u77 Z1487 77),(R Z5173 u84 84),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2450 u79 79),(R (R Z5642 u32 32) u96 96),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),Z4803,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1850 100),Z5304,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2651,Z5825,Z2651,Z2651⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z884,Z4856,Z884,Z884⟩,⟨Z1903,(R Z5337 u90 90),Z1903,Z1903⟩,⟨Z2677,Z5852,Z2677,Z2677⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R u30 Z1081 30),Z4959,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2070,(R (R Z5432 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2865,Z6894,Z2865,Z2865⟩⟩,⟨⟨Z453,(R Z4311 u90 90),Z453,Z453⟩,⟨(R u30 Z1293 30),(R (R Z5083 u84 84) u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5598 u32 32) u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3069,Z7275,Z3069,Z3069⟩⟩,⟨⟨(R u77 Z631 77),Z4666,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1592,(R Z5200 u90 90),Z1592,Z1592⟩,⟨(R u57 Z2515 57),Z5742,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3422,(R Z7735 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z940,Z4878,Z940,Z940⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5370 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2719,(R Z6723 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z4983 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5475,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6976,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4433 u32 32) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1375,Z1375⟩,⟨(R (R Z2321 u13 13) u61 61),(R (R Z5614 u32 32) u96 96),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R u128 Z3242 128),(R Z7452 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u77 Z683 77),(R Z4754 u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u65 Z1704 65),(R (R Z5238 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z5778,Z2576,Z2576⟩,⟨Z3505,(R Z7757 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3761,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z976,Z4901,Z976,Z976⟩,⟨(R u7 Z1993 7),(R Z5390 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6804,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4029,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5025,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z5505,Z2189,Z2189⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4458 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5149 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2413,(R (R Z5630 u32 32) u96 96),Z2413,Z2413⟩,⟨Z3317,(R Z7529 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z783 u32 32),Z4779,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1789 u36 36),Z5287,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2632,Z5806,Z2632,Z2632⟩,Z3564⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3803,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1053,Z4931,Z1053,Z1053⟩,⟨Z2032,(R Z5409 u90 90),Z2032,Z2032⟩,⟨Z2843,(R Z6857 u98 98),Z2843,Z2843⟩⟩,⟨⟨Z387,(R Z4173 u84 84),Z387,Z387⟩,⟨(R (R Z1229 u84 84) u96 96),Z5054,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2224 108),Z5549,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3029 57),(R Z7192 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 Z576 108),Z4587,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5178 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2454,(R (R Z5646 u32 32) u96 96),Z2454,Z2454⟩,⟨Z3357,Z7630,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z4821,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1854 100),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2657,Z5831,Z2657,Z2657⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4864,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1911,Z1911⟩,⟨(R Z2687 u36 36),Z5859,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z292,Z3859,Z292,Z292⟩,⟨(R u30 Z1090 30),(R (R Z4966 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2075 100),(R (R Z5436 u32 32) u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2872,Z6899,Z2872,Z2872⟩⟩,⟨⟨Z459,(R (R Z4319 u32 32) u96 96),Z459,Z459⟩,⟨Z1341,(R (R (R Z5089 u32 32) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5602 u32 32) u96 96),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u77 (R Z646 u69 69) 77) u79 79),Z4711,(R (R u77 (R Z646 u69 69) 77) u79 79),(R (R u77 (R Z646 u69 69) 77) u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5204 u90 90),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 Z2522 57),Z5752,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3428,(R Z7740 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z4883,Z954,Z954⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5376 u90 90),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6745,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3923 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z4987 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z5480,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R Z6992 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z500,(R (R Z4438 u32 32) u96 96),Z500,Z500⟩,⟨Z1381,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1381,Z1381⟩,⟨(R u77 Z2339 77),(R (R Z5618 u32 32) u96 96),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u128 Z3247 128),Z7494,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4760 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R Z5242 u32 32) u96 96),Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),Z5786,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3517,(R Z7766 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R (R Z4908 u32 32) u84 84) u96 96),Z983,Z983⟩,⟨(R u71 Z2007 71),(R Z5394 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2827,Z6815,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z344 7),Z4065,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5032,Z1182,Z1182⟩,⟨Z2207,(R (R Z5511 u32 32) u96 96),Z2207,Z2207⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4466 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5161 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2426,(R (R Z5634 u32 32) u96 96),Z2426,Z2426⟩,⟨Z3322,(R Z7578 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4791 u90 90),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u100 Z1793 100),Z5291,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2640,Z5814,Z2640,Z2640⟩,Z3570⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3818,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1060,(R Z4937 u90 90),Z1060,Z1060⟩,⟨Z2050,(R Z5413 u90 90),Z2050,Z2050⟩,⟨Z2850,Z6869,Z2850,Z2850⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4202 u32 32) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5067 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2230,Z5557,Z2230,Z2230⟩,⟨(R u57 Z3033 57),Z7210,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z580,Z4622,Z580,Z580⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5182 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5650 u32 32) u96 96),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3375,(R Z7649 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4830 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5320 u90 90),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2661,Z5837,Z2661,Z2661⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4869,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u69 69),(R (R (R Z5348 u32 32) u90 90) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2693,Z5865,Z2693,Z2693⟩⟩,⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,Z4971,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z5440 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2876,(R Z6936 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z473,(R (R Z4370 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1364 u28 28),(R Z5105 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5606 u32 32) u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u128 (R u108 Z3116 108) 128),(R Z7424 u28 28),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨(R (R u77 (R Z651 u69 69) 77) u79 79),Z4737,(R (R u77 (R Z651 u69 69) 77) u79 79),(R (R u77 (R Z651 u69 69) 77) u79 79)⟩,⟨Z1659,(R (R Z5209 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z5759,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,(R (R Z7746 u28 28) u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4890,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5382 u90 90),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R Z2745 u61 61),Z6761,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3990,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5015,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5488,Z2136,Z2136⟩,⟨(R u128 Z2921 128),(R Z6999 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z512,(R (R Z4445 u32 32) u96 96),Z512,Z512⟩,⟨Z1387,(R (R (R Z5124 u32 32) u84 84) u96 96),Z1387,Z1387⟩,⟨Z2403,(R (R Z5622 u32 32) u96 96),Z2403,Z2403⟩,⟨(R Z3263 u125 125),(R Z7512 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4764 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),(R (R Z5246 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2610 u98 98) u122 122),Z5791,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3524,Z7831,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R Z4918 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2016 71),(R Z5399 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2831,(R Z6839 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z364 71),(R Z4131 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,Z5040,Z1198,Z1198⟩,⟨(R Z2214 u44 44),(R (R Z5515 u32 32) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z2962 121),(R Z7130 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4539,Z551,Z551⟩,⟨Z1458,(R Z5169 u84 84),Z1458,Z1458⟩,⟨Z2439,(R (R Z5638 u32 32) u96 96),Z2439,Z2439⟩,⟨Z3335,(R (R Z7589 u28 28) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4796 u90 90),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1805,Z5297,Z1805,Z1805⟩,⟨Z2645,Z5818,Z2645,Z2645⟩,Z3579⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R Z1070 u69 69),(R Z4945 u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2056 u36 36),(R Z5417 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2855,Z6886,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5072 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z5568,Z2241,Z2241⟩,⟨(R u121 Z3047 121),(R Z7238 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u108 Z585 108),Z4635,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1569,(R Z5186 u84 84),Z1569,Z1569⟩,⟨Z2489,Z5718,Z2489,Z2489⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z859,(R (R Z4834 u32 32) u96 96),Z859,Z859⟩,⟨Z1885,(R Z5326 u90 90),Z1885,Z1885⟩,⟨Z2665,Z5843,Z2665,Z2665⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z4853,Z877,Z877⟩,⟨Z1899,(R Z5333 u90 90),Z1899,Z1899⟩,⟨Z2671,Z5848,Z2671,Z2671⟩⟩,⟨⟨Z271,Z3830,Z271,Z271⟩,⟨Z1077,(R Z4951 u90 90),Z1077,Z1077⟩,⟨(R u100 Z2067 100),Z5424,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2862,(R Z6891 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z443,(R Z4294 u90 90),Z443,Z443⟩,⟨(R u121 Z1279 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5583,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u121 Z3058 121),(R Z7254 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4659,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1578 u32 32),(R Z5193 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2507,Z5738,Z2507,Z2507⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4875,Z932,Z932⟩,⟨Z1928,(R Z5365 u90 90),Z1928,Z1928⟩,⟨(R u100 Z2704 100),Z5872,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z306 7),Z3880,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4980 u32 32) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z5466,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2888,Z6968,Z2888,Z2888⟩⟩,⟨⟨Z488,(R (R Z4429 u32 32) u96 96),Z488,Z488⟩,⟨Z1372,(R Z5111 u84 84),Z1372,Z1372⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R Z5611 u32 32) u96 96),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),Z4750,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1700 65),Z5230,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z5775,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z4897,Z971,Z971⟩,⟨(R u7 Z1987 7),(R Z5387 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6793,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5021,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5494,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z7024,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z522,(R (R Z4453 u32 32) u96 96),Z522,Z522⟩,⟨Z1392,(R Z5144 u84 84),Z1392,Z1392⟩,⟨Z2408,(R (R Z5627 u32 32) u96 96),Z2408,Z2408⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7524 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4771 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1782,Z5278,Z1782,Z1782⟩,⟨Z2620,Z5799,Z2620,Z2620⟩,Z3550⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1049,Z4928,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5405 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,(R Z6845 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z369 71),(R Z4149 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u32 32),Z5048,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2221 108),(R (R Z5520 u32 32) u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3020 57),Z7155,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,Z4566,Z573,Z573⟩,⟨(R u77 Z1490 77),(R Z5174 u84 84),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R Z2451 u79 79),(R (R Z5643 u32 32) u96 96),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3352,(R Z7595 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4813 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1851 100),Z5309,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,Z5827,Z2652,Z2652⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z4857,Z887,Z887⟩,⟨Z1905,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1905,Z1905⟩,⟨Z2679,Z5854,Z2679,Z2679⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨Z1082,Z4960,Z1082,Z1082⟩,⟨Z2071,(R (R Z5433 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2866,Z6895,Z2866,Z2866⟩⟩,⟨⟨Z454,Z4314,Z454,Z454⟩,⟨(R u30 Z1294 30),(R (R Z5085 u84 84) u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 Z2278 108),(R (R Z5599 u32 32) u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3071,Z7284,Z3071,Z3071⟩⟩,⟨⟨(R u77 Z632 77),Z4671,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1594,(R Z5201 u90 90),Z1594,Z1594⟩,⟨(R u57 Z2516 57),Z5744,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3424,(R Z7736 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4879,Z941,Z941⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5371 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2732,Z6725,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z4984 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5476,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6979,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4434 u32 32) u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1376,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1376,Z1376⟩,⟨Z2332,(R (R Z5615 u32 32) u96 96),Z2332,Z2332⟩,⟨(R u128 Z3244 128),Z7471,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z689,(R (R (R Z4755 u32 32) u84 84) u96 96),Z689,Z689⟩,⟨(R Z1706 u98 98),(R (R Z5239 u32 32) u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5780,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3506,(R Z7760 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z977,(R Z4904 u84 84),Z977,Z977⟩,⟨(R u7 Z1995 7),(R Z5391 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2771 u125 125),Z6807,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4030,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5027,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z5506,Z2200,Z2200⟩,⟨(R u57 Z2946 57),Z7050,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4459 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5152 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2418,(R (R Z5631 u32 32) u96 96),Z2418,Z2418⟩,⟨Z3318,(R Z7530 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z795,Z4783,Z795,Z795⟩,⟨(R Z1790 u36 36),Z5288,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2634,Z5809,Z2634,Z2634⟩,Z3566⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3805,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1054,Z4932,Z1054,Z1054⟩,⟨Z2038,(R Z5410 u90 90),Z2038,Z2038⟩,⟨Z2847,(R Z6858 u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z389 1),(R Z4179 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5059 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2225 108),Z5550,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3030 57),Z7199,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z577,Z4595,Z577,Z577⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5179 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2463,(R (R Z5647 u32 32) u96 96),Z2463,Z2463⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4827 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5317 u90 90),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2658,Z5834,Z2658,Z2658⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4865,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1914,Z1914⟩,⟨(R Z2689 u36 36),Z5860,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1103,Z4968,Z1103,Z1103⟩,⟨Z2080,(R (R Z5437 u32 32) u96 96),Z2080,Z2080⟩,⟨Z2873,Z6900,Z2873,Z2873⟩⟩,⟨⟨Z461,Z4342,Z461,Z461⟩,⟨Z1353,(R Z5095 u84 84),Z1353,Z1353⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z5603 u32 32) u96 96),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7413 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u77 (R Z647 u69 69) 77) u79 79),Z4719,(R (R u77 (R Z647 u69 69) 77) u79 79),(R (R u77 (R Z647 u69 69) 77) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5205 u90 90),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 Z2524 57),Z5753,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3430,(R (R Z7742 u28 28) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z956,Z4885,Z956,Z956⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5377 u90 90),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6751,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3978 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R Z4988 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2912 128),(R (R Z6993 u28 28) u98 98),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z503,(R (R Z4439 u32 32) u96 96),Z503,Z503⟩,⟨Z1384,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5619 u32 32) u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3254,Z7498,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z714 7),(R Z4761 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1731,(R (R Z5243 u32 32) u96 96),Z1731,Z1731⟩,⟨Z2590,Z5788,Z2590,Z2590⟩,⟨Z3519,(R Z7767 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4911 u84 84),Z986,Z986⟩,⟨(R u71 Z2010 71),(R Z5395 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2828,Z6816,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4070 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,Z5033,Z1183,Z1183⟩,⟨(R Z2210 u44 44),(R (R Z5512 u32 32) u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,(R (R Z4467 u32 32) u96 96),Z546,Z546⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5163 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2427,(R (R Z5635 u32 32) u96 96),Z2427,Z2427⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩,⟨⟨(R Z806 u79 79),(R Z4792 u90 90),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1794 100),Z5292,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2642,Z5815,Z2642,Z2642⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,(R (R (R Z4939 u32 32) u90 90) u96 96),Z1062,Z1062⟩,⟨(R Z2052 u36 36),(R Z5414 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2851,Z6882,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4203 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5068 u84 84),Z1235,Z1235⟩,⟨Z2232,Z5559,Z2232,Z2232⟩,⟨(R u57 Z3034 57),(R Z7217 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z581 108),Z4623,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5183 u84 84),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u108 Z2485 108),(R (R Z5651 u32 32) u96 96),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3376,(R Z7650 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4831 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5321 u90 90),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2662,Z5838,Z2662,Z2662⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z4870,Z917,Z917⟩,⟨(R Z1922 u69 69),(R (R (R Z5349 u32 32) u90 90) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2694,Z5866,Z2694,Z2694⟩⟩,⟨⟨(R Z297 u69 69),Z3864,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),Z4972,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R (R Z5441 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2877,Z6940,Z2877,Z2877⟩⟩,⟨⟨Z477,(R (R Z4371 u32 32) u96 96),Z477,Z477⟩,⟨(R Z1365 u28 28),(R Z5106 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5607 u32 32) u96 96),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3117 108),(R Z7434 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z652,(R (R Z4738 u32 32) u96 96),Z652,Z652⟩,⟨(R u1 Z1663 1),Z5215,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z5761,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,(R (R Z7747 u28 28) u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z4891,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5383 u90 90),Z1977,Z1977⟩,⟨Z2757,Z6762,Z2757,Z2757⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z3997 u32 32) u96 96),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1158 71),Z5016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z5489,Z2145,Z2145⟩,⟨(R u128 Z2922 128),Z7003,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z514,(R (R Z4446 u32 32) u96 96),Z514,Z514⟩,⟨Z1388,(R (R (R Z5125 u32 32) u84 84) u96 96),Z1388,Z1388⟩,⟨Z2404,(R (R Z5623 u32 32) u96 96),Z2404,Z2404⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7515,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z758,(R Z4766 u84 84),Z758,Z758⟩,⟨(R Z1736 u36 36),Z5260,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z5793,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3525,Z7840,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4919 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5400 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,(R (R Z6840 u28 28) u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨(R u108 Z2216 108),(R (R Z5516 u32 32) u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2963 121),(R Z7132 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,Z4551,Z557,Z557⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z5170 u84 84),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨Z2441,(R (R Z5639 u32 32) u96 96),Z2441,Z2441⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z4797 u90 90),Z811,Z811⟩,⟨Z1808,Z5300,Z1808,Z1808⟩,⟨Z2646,Z5819,Z2646,Z2646⟩,Z3591⟩⟩,⟨⟨⟨Z267,Z3826,Z267,Z267⟩,⟨(R Z1072 u69 69),(R Z4946 u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2057 100),(R (R Z5418 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2856,Z6887,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2269 108),Z5572,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3048 121),(R Z7248 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z587 108),Z4639,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1571,(R Z5187 u84 84),Z1571,Z1571⟩,⟨(R u128 (R u108 Z2497 108) 128),Z5719,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z864,(R (R Z4835 u32 32) u96 96),Z864,Z864⟩,⟨Z1893,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1893,Z1893⟩,⟨Z2666,Z5844,Z2666,Z2666⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42187 ok42187)
