import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s39402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 7010555475006696325162) (lf 90117)) (node (lf 2617548835) (lf 774704900767711256) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8043699260418551283784) (lf 1613893) (lf 1613893)) (node (lf 1576312102422429726) (lf 6125012663782550487052) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 109960827576454) (lf 3408193) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055131685) (lf 1080990361923141656) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 119861129461846) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407277777123) (lf 792718200033984532) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879456905) (lf 3408249) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880016) (lf 125354795368476) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1695945) (lf 792708304429285384) (lf 1695945) (lf 1695945)) (node (lf 16175177901) (lf 1044923084546768918) (lf 16175177901) (lf 16175177901))) (node (node (lf 120407194820755) (lf 837769595577647158) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155389082) (lf 8855337975369133785142) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061571270) (lf 828759097586614280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 7010555469509138186272) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597573) (lf 3326231) (lf 1044942877501194288) (lf 1597573)) (node (lf 6778363941) (lf 918828887084204056) (lf 6778363941) (lf 6778363941)) (node (lf 125908377215173) (lf 8855419050058031251528) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 7010501415318493364236) (lf 2105567) (lf 2105567))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 6863008536317934354460) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175202411205714526218) (lf 131956831289446) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870068535266394310) (lf 891800691847462932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 945853788618670227) (lf 85771235328007) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1507506) (lf 7822284272944942678060) (lf 1507506) (lf 1507506)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (node (lf 202317723713644) (lf 855785094336987158) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 85837127663781805736280084) (lf 918844280247222283) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115691405487) (lf 131953610063926) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426767385) (lf 7231979435594699227144) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956054201) (lf 1044943975939096608) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4630585349) (lf 3277089) (lf 972886383511928902) (lf 4630585349)) (node (lf 127005875298467) (lf 963875879145439256) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 9150548943038434689100) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 7453277316283856453644) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3227993) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 8855301932278463594524) (lf 4228243495) (lf 4228243495)) (node (lf 15906480331) (lf 765696606900404250) (lf 15906480331) (lf 15906480331)) (node (lf 9150666052579048063176) (lf 882802288551657492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 84023517546408279781031942) (lf 136348502523928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 8855355984270085161004) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 7969687068957837836296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 6125039693076896153626) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080595991) (lf 1080980467862077524) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 117660227125306) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 7969903241739952013320) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 1044931881579446308) (lf 2105581) (lf 2105581)))) (node (node (node (lf 188423) (lf 3457325) (lf 8781623064364780814404) (lf 188423)) (node (lf 25841543503907) (lf 1080976068271767576) (lf 25841543503907) (lf 25841543503907)) (node (lf 1646665) (lf 8486466160781729382484) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 720658405899026452) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (node (lf 4362477613) (lf 9150503880653881835548) (lf 4362477613) (lf 4362477613)) (node (lf 7449731147) (lf 6051162634893771505672) (lf 7449731147) (lf 7449731147)) (node (lf 130857723052202) (lf 999907975236206612) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 48930482233365) (lf 10469212171) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526455) (lf 126455380754476) (lf 12953526455) (lf 12953526455)) (node (lf 65427317907479) (lf 7969732104954111623176) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023635) (lf 828759098794573850) (lf 2023635) (lf 2023635))) (node (node (lf 8191210140627843104918) (lf 1080989263955099748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 9150503900445091135552) (lf 1597507) (lf 1597507)) (node (lf 6241869853) (lf 891789696731086860) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 1044953872214982698) (lf 155655)) (node (lf 11208532131) (lf 900805692213133336) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070927) (lf 7010456379322219577356) (lf 14967070927) (lf 14967070927))) (node (node (lf 221195) (lf 3522881) (lf 221195) (lf 221195)) (node (lf 90671650296583557193433100) (lf 16643981336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490495625) (lf 126458199326806) (lf 13490495625) (lf 13490495625)) (node (lf 131407277777095) (lf 891797393312530452) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (node (lf 3691405331) (lf 6863008545114027376684) (lf 3691405331) (lf 3691405331)) (node (lf 13758963857) (lf 891787497707831304) (lf 13758963857) (lf 13758963857)) (node (lf 1957999) (lf 1044925283570057238) (lf 1957999) (lf 1957999))) (node (node (lf 8043492070650799079562) (lf 1080963975456096310) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 8043699250522946633782) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 7969786148149640167432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1044931881311010848) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3195163) (lf 8191327243009885143088) (lf 1597575)) (node (lf 11611185285) (lf 1080958476085461016) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 125357748158536) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832836769) (lf 828753600296828940) (lf 14832836769) (lf 14832836769))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 7084387479601361141788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980291) (lf 747672313188892680) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266164902) (lf 891802890870751252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182728842672787832836) (lf 100064886702104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307680295) (lf 9150449846254446313516) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 7453160220494521352200) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 127555698081814) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506572230797) (lf 1117002667811340360) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309487) (lf 7822284280641524072506) (lf 105015911309487) (lf 105015911309487)) (node (lf 12691900403601361141784) (lf 8191210127429340741640) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1153058410315055288) (lf 7305658340891777351716) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 2483200005) (lf 3408169) (lf 7305793463174249873470) (lf 2483200005)) (node (lf 1035927981061849222) (lf 12885426200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 9150566957436944203852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 127555697999884) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3391835) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 7822320292945868685340) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 127554489901094) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465800) (lf 127555160375316) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 819742003734659206) (lf 819740903416971292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 8043735273822407524396) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 6493974564656153624584) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007735) (lf 7231844337501482516506) (lf 1007735) (lf 1007735))) (node (node (lf 6375596055) (lf 14228217940) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 131953878499386) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610379350219) (lf 8781623031379431981064) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018097) (lf 1044939578160955428) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1237127) (lf 3424567) (lf 1044953874094030918) (lf 1237127)) (node (lf 10994520702000933650442) (lf 1026937269984591896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933166948361) (lf 8855419056655101018196) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474179749) (lf 792716001010696212) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 8486457122796149047324) (lf 7583834161) (lf 7583834161)) (node (lf 1695947) (lf 7010393326728413020168) (lf 1695947) (lf 1695947)) (node (lf 7584194661) (lf 127556905418772) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269787) (lf 900814492534374444) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 7084387493895012302902) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748119) (lf 828753600028393480) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 7453367395972985421850) (lf 1728691) (lf 1728691))) (node (node (lf 10625473221738958618640) (lf 15301959780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5570617411) (lf 116561118134336) (lf 5570617411) (lf 5570617411)) (node (lf 1810651) (lf 127552744226828) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 972878686393663536) (lf 286739)) (node (lf 11476983971) (lf 981870486713761816) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 8486457146985404858440) (lf 112713432342723) (lf 112713432342723)) (node (lf 122610245099679) (lf 6051252709085342334988) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1269899) (lf 3227973) (lf 1269899) (lf 1269899)) (node (lf 90673421238057828838834188) (lf 7527046286976412385308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 126458467762266) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 127553683800084) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 7084387488397454164012) (lf 1466515) (lf 1466515)) (node (lf 1974473) (lf 127552475791368) (lf 1974473) (lf 1974473)) (node (lf 1648378493358686254) (lf 7305658333195195957270) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1286173) (lf 12214951990) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 116560447045686) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882133) (lf 855785093397463048) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161204) (lf 127555698163744) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1071984266475061296) (lf 1335443)) (node (lf 1026915284114751620) (lf 1026920777309929496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 131954818023496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248755873) (lf 6494019602851450667020) (lf 17248755873) (lf 17248755873))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 792710508083281932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 792724797103849492) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182981046451145187332) (lf 112159246352408) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65425170161687) (lf 7896107278036934131756) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 8781325793804024987656) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 7305793441184017317910) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 990879889489084556) (lf 954875280517398604) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144299327646) (lf 105565599039546) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14564384969) (lf 7453367386077380771848) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 7010528450110397169700) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 7969885257028256448574) (lf 11074084997)) (node (lf 2617548809) (lf 1026930672914726936) (lf 2617548809) (lf 2617548809)) (node (lf 127008023060679) (lf 9150611993433217990732) (lf 127008023060679) (lf 127008023060679)) (node (lf 55531981545509) (lf 7969876222341210996748) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8486403079600620503068) (lf 12819226795) (lf 12819226795)) (node (lf 14832738445) (lf 855780694075883568) (lf 14832738445) (lf 14832738445)) (node (lf 16040960171) (lf 972881979022753812) (lf 16040960171) (lf 16040960171))) (node (node (lf 7896026205551422750854) (lf 954848891969896476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 118761551708356) (lf 7305631303900850290696) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007715) (lf 6272631660065350516762) (lf 1007715) (lf 1007715))) (node (node (lf 12819112095) (lf 1080981567373705302) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 8043681241621995257920) (lf 141300197695665) (lf 141300197695665)) (node (lf 120410684874907) (lf 720652908340871180) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248952513) (lf 828755801064947750) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677860873) (lf 3391803) (lf 1677860873) (lf 1677860873)) (node (lf 11611234467) (lf 14227767320) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 9150611997831264501844) (lf 13490512069) (lf 13490512069)) (node (lf 1044961022799544484) (lf 909809593067159572) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 9150548916650155622428) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 7969624018563054534664) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 5903651740395191353366) (lf 7315693613) (lf 7315693613))) (node (node (lf 85232590957989897410068490) (lf 963864887317676076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 7527136373262611120182) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 7969741112153366380552) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 1044953871141240858) (lf 958549) (lf 958549))) (node (node (lf 10805829789) (lf 15435874315) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 8855464081656258527296) (lf 14161584323) (lf 14161584323)) (node (lf 1810645) (lf 6051207673089068548108) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 7231979452087373643814) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 1044939578966261808) (lf 1106053)) (node (lf 15235113123) (lf 1116978477548142616) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 9150548940839411433544) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967087265) (lf 7010483400919983849484) (lf 14967087265) (lf 14967087265))) (node (node (lf 42333143965709) (lf 3227975) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 8486276978811053899804) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 792721498568917012) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 6051207670890045292552) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 828759098526138390) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944730714125) (lf 900825483422728203) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 119858981978166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426882073) (lf 972878683709308936) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 7305793446681575456800) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1089541) (lf 3522845) (lf 127556101013566) (lf 1089541)) (node (lf 3691372583) (lf 1035930175722176536) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167501956) (lf 8855392030659290234956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7527136358968959959068) (lf 7449485359) (lf 7449485359)) (node (lf 12249124504285601153092) (lf 127552745070604) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136905372803301) (lf 999890383049900052) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 84022336846697872777953286) (lf 117657073008664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 109962706092076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133264076869) (lf 7010456377123196321800) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177961) (lf 8191246163922941165590) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214846491) (lf 1117004866834595916) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 16711885013) (lf 7453376393276635529224) (lf 16711885013) (lf 16711885013)) (node (lf 893021) (lf 7010555471708161441828) (lf 893021) (lf 893021)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 8191246189211708604484) (lf 13221798021)) (node (lf 162730271342600) (lf 13422362648) (lf 162730271342600) (lf 162730271342600)) (node (lf 8486430125394151096454) (lf 9150666036628746534988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 1044943974596919308) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695883) (lf 3375461) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 7822338307344378200092) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 630578715964833800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040681643) (lf 999906875724562452) (lf 16040681643) (lf 16040681643))) (node (node (lf 18143619768329) (lf 1026906486276390940) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 8855464070661142249516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 6272631650169745866760) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 828753601236353050) (lf 811059) (lf 811059))) (node (node (lf 14966579355) (lf 14362435670) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231119024) (lf 9150485886046581620800) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 990912328639266970) (lf 792710503452540940) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 7231916401692590342182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79174032212100) (lf 3309887) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550791339) (lf 14362001432) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 126458065109076) (lf 14564270279) (lf 14564270279)) (node (lf 61029808365639) (lf 1071939182068416532) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 9150566931048665137180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 720650709317615624) (lf 16040714439) (lf 16040714439)) (node (lf 1941709) (lf 828750302432985110) (lf 1941709) (lf 1941709))) (node (node (lf 102814874558611) (lf 1116987274648551468) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 7896107283534492270646) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 7305676339897124077576) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 7305658338692754096160) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953329821) (lf 16643981319) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 9150666030031676768320) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 7305586270103599759372) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 8191237165519779430438) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 7969786166841337839658) (lf 155653)) (node (lf 2885984291) (lf 819740897712504856) (lf 2885984291) (lf 2885984291)) (node (lf 42336097181763) (lf 8412634141893413404744) (lf 42336097181763) (lf 42336097181763)) (node (lf 1576312102153994270) (lf 6272586616372495335436) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 109960827576452) (lf 3440961) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131661) (lf 1117019159478976536) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 125358687682646) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608643271) (lf 101165404733460) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (node (lf 1080969475564863632) (lf 126454307012636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1974479) (lf 101164196724744) (lf 1974479) (lf 1974479)) (node (lf 15906676941) (lf 6125057705276382412822) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073901723) (lf 918834388870463542) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 9150485880549023481910) (lf 102816283967642) (lf 102816283967642)) (node (lf 8191327264458147414166) (lf 7010555456314998652936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 7231916398394055458848) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1138823) (lf 3490073) (lf 8781532981377116962864) (lf 1138823)) (node (lf 11611185315) (lf 954857684640038936) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853765) (lf 119860189937736) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 7969732107153134878732) (lf 1826977) (lf 1826977))) (node (node (lf 81000834017453136196747268) (lf 3195211) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 7084369465202851627036) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175256455500754599946) (lf 136354877866086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266394278) (lf 972865486348091412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46730922074131) (lf 85770966892568) (lf 46730922074131) (lf 46730922074131)) (node (lf 1458340) (lf 8412580083304722071596) (lf 1458340) (lf 1458340)) (node (lf 14430150867) (lf 7010438362724686807048) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 891813891356016662) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 85837127663781805736280076) (lf 954873077803057159) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115691405471) (lf 136351656640566) (lf 106115691405471) (lf 106115691405471)) (node (lf 12691760790363645214744) (lf 7305766411889671651336) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 136904835801273) (lf 1044953871543894048) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 127556637884486) (lf 1409392645)) (node (lf 127005875364007) (lf 1026926274868150296) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 117661435084876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 7969786150348663422988) (lf 15369789603) (lf 15369789603))) (node (node (lf 385031) (lf 3277145) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 13758980237) (lf 792723702625468452) (lf 13758980237) (lf 13758980237)) (node (lf 1117024664621465828) (lf 891809487940616212) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 100615985488019) (lf 1105944) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974708232082422267924) (lf 8191047997842755108872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175145137) (lf 6272613645666841002010) (lf 16175145137) (lf 16175145137))) (node (node (lf 4228112411) (lf 1117009264881107028) (lf 4228112411) (lf 4228112411)) (node (lf 1441187618913386528) (lf 119859250413626) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105565) (lf 855785095276511268) (lf 2105565) (lf 2105565)))) (node (node (node (lf 319495) (lf 3522861) (lf 1044957172494745668) (lf 319495)) (node (lf 32438747504683) (lf 13690830872) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964805) (lf 9150548947436481200212) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 738672804676943892) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (node (lf 7583703085) (lf 112160655638556) (lf 7583703085) (lf 7583703085)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (node (lf 129757540335786) (lf 127556636950548) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 48929945329673) (lf 10470121500) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151126) (lf 1044925282630533128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 7231916395095520575514) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 1117018060974129252) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 112163071557696) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 909804095509004300) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 882806693175001126) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 855785096081817648) (lf 155659)) (node (lf 11476967587) (lf 918820090991050776) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 112163608428616) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879))) (node (node (lf 352267) (lf 3547567) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651620) (lf 6862963500321660567580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906181) (lf 131955757547606) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407277777063) (lf 909811792090447892) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 1974477) (lf 909801896485748744) (lf 1974477) (lf 1974477)) (node (lf 62129856897071) (lf 6272640665065582018582) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618172539944263818) (lf 1116992772206690358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124061) (lf 8412634131997808754742) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 8191147077034557440008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028512710705334) (lf 855785095008075808) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204363) (lf 3244315) (lf 1044953872617635888) (lf 1204363)) (node (lf 15369347237) (lf 1116987273641295896) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 8855473093253559795784) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810593) (lf 7453232280287582666764) (lf 1810593) (lf 1810593))) (node (node (lf 112710479093893) (lf 3391821) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 7379535384781250838556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698520779) (lf 972852294557827080) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 972867685371379732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980732527781374738436) (lf 102263909990424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 105564659515436) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698602707) (lf 7969669054559328321544) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 7305766419586253045782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682637) (lf 1117002668079775816) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309471) (lf 8412580091001303466042) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564384981) (lf 1044939576281907208) (lf 14564384981) (lf 14564384981)) (node (lf 1121531562716496056) (lf 7969741127546529169444) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 7969876249829001691198) (lf 4630683653)) (node (lf 1035927981531652230) (lf 918844280247222296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986883) (lf 119860458373196) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859779) (lf 7969849200743446724620) (lf 1859779) (lf 1859779))) (node (node (lf 1187979) (lf 3162463) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 7896107269240841109532) (lf 12819243183) (lf 12819243183)) (node (lf 14832738501) (lf 882798993707925546) (lf 14832738501) (lf 14832738501)) (node (lf 1117024664621449416) (lf 104465953177620) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 963857191810515078) (lf 837755301926486044) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669479) (lf 8412670155297269645356) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 828750301493461000) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 7305631313796454940698) (lf 974947) (lf 974947))) (node (node (lf 6375858207) (lf 981902375571374166) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 136351925076026) (lf 106115691323553) (lf 106115691323553)) (node (lf 121510733373595) (lf 1044957168468213768) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 1044942876695887908) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1368199) (lf 3473719) (lf 1044957172628963398) (lf 1368199)) (node (lf 102816082665643) (lf 1035944469373550616) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477229061188665412) (lf 119860995244116) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 130307497435301) (lf 101165136265236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 3309935) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 8855392004271011168284) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695943) (lf 7231754255613330292744) (lf 1695943) (lf 1695943)) (node (lf 7584194637) (lf 999917870841004052) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738724379) (lf 900814488306286603) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 7822257256844736544822) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 7010510420318724866056) (lf 122610110881991) (lf 122610110881991)) (node (lf 135255098540210) (lf 1044942876024799258) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10625612834976808796176) (lf 1080990363466727526) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644359235) (lf 117660629778496) (lf 6644359235) (lf 6644359235)) (node (lf 14832853205) (lf 1071933684510261260) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 127555698294832) (lf 548883)) (node (lf 12013854883) (lf 1026906483658555416) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 8855392028460266979400) (lf 117111478853827) (lf 117111478853827)) (node (lf 1004422578034032798) (lf 6125039685380314759180) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1400971) (lf 3260741) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 7822194192156302082076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270217) (lf 131956025983066) (lf 14564270217) (lf 14564270217)) (node (lf 131407143526599) (lf 738678302235164692) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3422740499) (lf 3391869) (lf 3422740499) (lf 3422740499)) (node (lf 12550856883) (lf 7527109346167288709164) (lf 12550856883) (lf 12550856883)) (node (lf 1646737) (lf 1071931485487005704) (lf 1646737) (lf 1646737)) (node (lf 16175194343) (lf 7969741119849947774998) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143888236565) (lf 12483354682) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 8412679167994082541622) (lf 1564735) (lf 1564735)) (node (lf 48934106603545) (lf 882806691161735176) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988264583256) (lf 7305766425083811184672) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597587) (lf 3391773) (lf 882809992917844030) (lf 1597587)) (node (lf 1368103) (lf 1080963973643681816) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 136352864600136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105505) (lf 7010528436916257636364) (lf 2105505) (lf 2105505))) (node (node (lf 7526974222789667537028) (lf 3424597) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 9150422815860589019164) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 792710508485935116) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 101166210138132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 116557292929048) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 8412616112101741101100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569875) (lf 5903651732698609958920) (lf 14698569875) (lf 14698569875)) (node (lf 17248952559) (lf 7969876227838769135638) (lf 17248952559) (lf 17248952559))) (node (node (lf 120956816408716) (lf 963882479503720524) (lf 120956816408716) (lf 120956816408716)) (node (lf 864796144299262110) (lf 8412616119798322495546) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16711885015) (lf 7969876220142187741192) (lf 16711885015) (lf 16711885015)) (node (lf 1007725) (lf 7969759141945038684196) (lf 1007725) (lf 1007725)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 1044943977952362558) (lf 13221568645)) (node (lf 3288653833) (lf 1035937872303685656) (lf 3288653833) (lf 3288653833)) (node (lf 127008023044291) (lf 125358016593996) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382426180) (lf 1044942875085275148) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8855337961075482624028) (lf 16040452267) (lf 16040452267)) (node (lf 15906480269) (lf 127555160989744) (lf 15906480269) (lf 15906480269)) (node (lf 15906463915) (lf 127556100014100) (lf 15906463915) (lf 15906463915))) (node (node (lf 18143619768341) (lf 954848892238331932) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8412679162496524402732) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960574963908) (lf 7969714090555602108424) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007699) (lf 6493992588950267789338) (lf 1007699) (lf 1007699))) (node (node (lf 14966595743) (lf 1117010364392734806) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 8412616123096857378880) (lf 141300197695649) (lf 141300197695649)) (node (lf 999920078253867210) (lf 738667307118788620) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105537) (lf 7010528451209908797478) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4899086345) (lf 3440955) (lf 4899086345) (lf 4899086345)) (node (lf 12550774955) (lf 1026938369496236056) (lf 12550774955) (lf 12550774955)) (node (lf 119310502125765) (lf 125358553464916) (lf 119310502125765) (lf 119310502125765)) (node (lf 1062975421309026468) (lf 972859988789870612) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 117658213859356) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972619) (lf 1044912088490803208) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 828747003898052630) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421711769747) (lf 981879282806915083) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178115550791936065562) (lf 8855301946572114755638) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415255) (lf 1044926382142177288) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 7305649331493499338784) (lf 2023543) (lf 2023543))) (node (node (lf 12953329823) (lf 1117024658043895920) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 125357211287616) (lf 15235326147) (lf 15235326147)) (node (lf 1810637) (lf 6124994649384040972300) (lf 1810637) (lf 1810637)) (node (lf 3260681) (lf 7969849215037097885734) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 7305793455477668479024) (lf 1138821)) (node (lf 8338730055520019054755) (lf 10469212184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 117661166649416) (lf 125908377182403) (lf 125908377182403)) (node (lf 1827033) (lf 7231844329804901122060) (lf 1827033) (lf 1827033))) (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 8855211860285916020764) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 9150666049822886068324) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 101165807435796) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 102266124582956) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 7231916392896497319958) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888187405) (lf 963875882433953856) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 125356540198966) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426865737) (lf 999900281473581064) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456441) (lf 7969876233336327274528) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 872488965) (lf 3178785) (lf 891820490707484740) (lf 872488965)) (node (lf 6912663591) (lf 12482723864) (lf 6912663591) (lf 6912663591)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 6778806307) (lf 1044928581433901068) (lf 6778806307) (lf 6778806307))) (node (node (lf 139275) (lf 3359063) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939107644646129676) (lf 96765278027796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 127554489204756) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84023517438318590189256710) (lf 125353386082328) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503480342) (lf 7822338316140471222316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48933972254741) (lf 7231817306008113594376) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 1044943975268007958) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214846487) (lf 13690830859) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 112162668904506) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762026697) (lf 7969885227341442498568) (lf 136903762026697) (lf 136903762026697)) (node (lf 892989) (lf 7231916400593078714404) (lf 892989) (lf 892989)))) (node (node (node (lf 882795696314450053) (lf 3326251) (lf 1044943978355015748) (lf 882795696314450053)) (node (lf 162730942447624) (lf 954875276826345496) (lf 162730942447624) (lf 162730942447624)) (node (lf 8486466154191170060422) (lf 131955086458956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382180388) (lf 7969903243938975268876) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1302663) (lf 3391845) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8412634117704157593628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 15235375275) (lf 127556502716436) (lf 15235375275) (lf 15235375275))) (node (node (lf 48930482233367) (lf 1080949681804935196) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925142) (lf 9150611975841031946284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 6493992579054663139336) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119008) (lf 109964048269376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810525) (lf 101164465160204) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7305703377987562766374) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900799099506311300) (lf 3326271) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550758563) (lf 14630469656) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 9150666041026793046100) (lf 15638012103) (lf 15638012103)) (node (lf 61029808136231) (lf 738675003700232212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 3473779) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 119857237147676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040845519) (lf 738665108095533064) (lf 16040845519) (lf 16040845519)) (node (lf 1941677) (lf 7010483406417541988374) (lf 1941677) (lf 1941677))) (node (node (lf 120407060603027) (lf 11543830572) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 8043681236124437119030) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068487) (lf 7453250292487068925960) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 7969741125347505913888) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953329809) (lf 16644104312) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 131954281152576) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 7453160222693544607756) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7969885243834116915238) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 1044931881982099498) (lf 286725)) (node (lf 2886000675) (lf 837755296490422296) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 8486421118188385828936) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913148743045081579550) (lf 6493947545257412608012) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 15435874328) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 8855473100950141190230) (lf 14564270277) (lf 14564270277)) (node (lf 128108608643239) (lf 855768595756695572) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 855758700151996424) (lf 1679561) (lf 1679561)) (node (lf 15906676909) (lf 6272631657866327261206) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868947) (lf 963870384875814966) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 109963377180726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002144061571222) (lf 7231916385199915925512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7305703374689027883040) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204359) (lf 3522841) (lf 7969885249331675054128) (lf 1204359)) (node (lf 125905692565667) (lf 963864884028997656) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 8855464086054305038408) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248805025) (lf 1044925282898968588) (lf 17248805025) (lf 17248805025))) (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 7379517370382741323804) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 136355548954736) (lf 13893214411) (lf 13893214411)) (node (lf 8781695141208057757862) (lf 999887084514967572) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46731190542357) (lf 85771235328024) (lf 46731190542357) (lf 46731190542357)) (node (lf 1507492) (lf 8486367059599694495788) (lf 1507492) (lf 1507492)) (node (lf 14698586323) (lf 7231799291609604079624) (lf 14698586323) (lf 14698586323)) (node (lf 202317723697200) (lf 972878684648833046) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 85837127663780156267462668) (lf 954873077803057163) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691372719) (lf 7379562422871689527354) (lf 106115691372719) (lf 106115691372719)) (node (lf 103972048106303450790821912) (lf 7453340364479616499720) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153058410315186392) (lf 6272640672762163413028) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 127556906319946) (lf 2483134469)) (node (lf 819750800901554310) (lf 1035933474257109016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 8412697194487219961932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 1044931879968833548) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3342681) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 105563585773596) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 792724801734443046) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080992019110461640) (lf 972874282441244692) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145171) (lf 196619) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 112161729380396) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 1044919785072312328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248952497) (lf 828750302701420570) (lf 17248952497) (lf 17248952497))) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 125356808634426) (lf 106115691389105) (lf 106115691389105)) (node (lf 104576584825608357357961242) (lf 8191327221019652587528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1941725) (lf 882806693040783396) (lf 1941725) (lf 1941725)))) (node (node (node (lf 581639) (lf 3359031) (lf 7969903275824812474438) (lf 581639)) (node (lf 90067113590792198824411146) (lf 963886874261880856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 117661971955796) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132933) (lf 747680004065902612) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 7896161312436369653788) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (node (lf 130857051963562) (lf 972888576092618772) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 48930482233353) (lf 837764092583575563) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184567) (lf 131952938975276) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511405016791359471638) (lf 6272640657369000624136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 7969849208440028119066) (lf 1859795) (lf 1859795))) (node (node (lf 35736342732825) (lf 1117018061242564708) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 7896161332227578953792) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 972854491231715340) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 882806693846089776) (lf 286731)) (node (lf 12013838499) (lf 954848888546885656) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 8043735289215570313288) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 7305604284502109274124) (lf 14967038159) (lf 14967038159))) (node (node (lf 614411) (lf 3178821) (lf 614411) (lf 614411)) (node (lf 90673421184014633310388236) (lf 7084324429206577840156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502109321) (lf 136353804124246) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805324288199) (lf 972862187813158932) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 7822239236948668891180) (lf 1532083) (lf 1532083)) (node (lf 1679505) (lf 972852292208459784) (lf 1679505) (lf 1679505)) (node (lf 1648379043718479918) (lf 6494001593950499291158) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 8043618171440365453450) (lf 12214919222) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 1044931879700398088) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 891813892027105312) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3277083) (lf 8781623053369664536624) (lf 1335435)) (node (lf 125905692565637) (lf 11543085080) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 126457259802696) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105561) (lf 7969741114352389636108) (lf 2105561) (lf 2105561))) (node (node (lf 112711552835717) (lf 3490125) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 7822257242551085383708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698537163) (lf 76973665845260) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404901) (lf 999889283538255892) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10182981044251920580612) (lf 109960223064088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 7527172396562072010796) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 8191029983444245594120) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363561) (lf 7969849206241004863510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87971467575436) (lf 13422878792) (lf 87971467575436) (lf 87971467575436)) (node (lf 7084410014100092207262) (lf 8855301948771138011194) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 119311441764553) (lf 8781505937789120135176) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058409375531192) (lf 1044926384021225508) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 8191237178713918963774) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 954873077803057176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 8486529206778466173004) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859747) (lf 7305793435686459179020) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 3211615) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8043681221830785957916) (lf 16040468655) (lf 16040468655)) (node (lf 15906480325) (lf 101166881873968) (lf 15906480325) (lf 15906480325)) (node (lf 16040960227) (lf 118759604551700) (lf 16040960227) (lf 16040960227))) (node (node (lf 963870385950048390) (lf 864776899690758172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 8855392013067104190508) (lf 135802102669463) (lf 135802102669463)) (node (lf 990910679573217476) (lf 7010483398720960593928) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931))) (node (node (lf 10805829787) (lf 1026938371845161046) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 7822320312737077985344) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245066907) (lf 675616911396077580) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018049) (lf 1044953871812329508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1630343) (lf 3522871) (lf 1044953874362466378) (lf 1630343)) (node (lf 11745468587) (lf 1080980466318344216) (lf 11745468587) (lf 11745468587)) (node (lf 12101460469257547055112) (lf 8486529211176512684116) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1062977070778040516) (lf 855766396733407252) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 2214731789) (lf 3342703) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 9150539909450900865052) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (node (lf 7584194605) (lf 127557845057556) (lf 7584194605) (lf 7584194605))) (node (node (lf 85231410240267290920763402) (lf 918828887084204043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 102266795671606) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881943) (lf 7231871349203642138632) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 7969885237237047148570) (lf 991349) (lf 991349))) (node (node (lf 10625612834976808763408) (lf 1117019160485757030) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 119859653066816) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 5682272791614206427148) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 127555698212902) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3326229) (lf 7231979457584931782704) (lf 548899)) (node (lf 15235080355) (lf 1035913683047514136) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 9150539933640156676168) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967087321) (lf 6272613637970259607564) (lf 14967087321) (lf 14967087321))) (node (node (lf 1663115) (lf 3162439) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 8043555121041219354652) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012041) (lf 136354072559706) (lf 15638012041) (lf 15638012041)) (node (lf 131407143526567) (lf 747685501624123412) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 7822257251347178405932) (lf 12282388643) (lf 12282388643)) (node (lf 1974417) (lf 5682272789415183171592) (lf 1974417) (lf 1974417)) (node (lf 16175194319) (lf 1044926383081701398) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888236557) (lf 12482723851) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 8855401025763917086774) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882121) (lf 891813890416492552) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307144792) (lf 7969849211738563002400) (lf 206716307144792) (lf 206716307144792)))) (node (node (node (lf 1597603) (lf 3440925) (lf 891817192172601406) (lf 1597603)) (node (lf 3154436131) (lf 12214255640) (lf 3154436131) (lf 3154436131)) (node (lf 8412670170696942895236) (lf 8412670172889455689804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153043565163249824) (lf 7231889365801174908940) (lf 1153043565163249824) (lf 1153043565163249824))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 102265050841116) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 882782501033508876) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 855775192826560532) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 30238650343447) (lf 116557561364504) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 8855337969871575646252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8043744303020015894674) (lf 6272586614173472079880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 8191237156723686408214) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120957017759884) (lf 981896878281670732) (lf 120957017759884) (lf 120957017759884)) (node (lf 864796144030826654) (lf 8486403096093294919738) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136903762043081) (lf 1044942874816839688) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007709) (lf 1044928583044513828) (lf 1007709) (lf 1007709)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 1044953873557159998) (lf 11074117765)) (node (lf 3288637449) (lf 1080973869248479256) (lf 3288637449) (lf 3288637449)) (node (lf 127008023109831) (lf 8855473095452583051340) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418382426148) (lf 7969885229540465754124) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1302667) (lf 3342687) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 9150485866255372320796) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 104465953628222) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040878283) (lf 891820483057057812) (lf 16040878283) (lf 16040878283))) (node (node (lf 13745439023113) (lf 963856091224653852) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 117659287601196) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960776315076) (lf 1044923083607244808) (lf 120960776315076) (lf 120960776315076)) (node (lf 1007667) (lf 828752501724708890) (lf 1007667) (lf 1007667))) (node (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 8486403099391829803072) (lf 141300197630113) (lf 141300197630113)) (node (lf 999920078253867162) (lf 747674506507747340) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 828759099599880230) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899151881) (lf 3522875) (lf 4899151881) (lf 4899151881)) (node (lf 102816082649251) (lf 1035945568885194776) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595147973) (lf 8855473099850629562452) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070777794724) (lf 999881586956746772) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 8412697168098940895260) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714443) (lf 675614712372822024) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 6125039690877872898070) (lf 1974509) (lf 1974509))) (node (node (lf 102815008792731) (lf 1080958477629521964) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 105565330604086) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 6494019600652427411464) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495))) (node (node (lf 106113677893777) (lf 16107233392) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 8855473088855513284672) (lf 13624729795) (lf 13624729795)) (node (lf 1810589) (lf 6272568601973985820684) (lf 1810589) (lf 1810589)) (node (lf 3326217) (lf 1044939578295173158) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 7969876242132420296752) (lf 1204357)) (node (lf 1351717) (lf 864785690750451736) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 8412697192288196706376) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248805081) (lf 7305631306099873546252) (lf 17248805081) (lf 17248805081))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 9150359765465805717532) (lf 130303739125925) (lf 130303739125925)) (node (lf 50032947060803) (lf 131956697071716) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143297191) (lf 855771894291628052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 12416606373) (lf 7379562415175108132908) (lf 12416606373) (lf 12416606373)) (node (lf 6107603027) (lf 6272568599774962565128) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 7969786155846221561878) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 51129505521677) (lf 12886007872) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732412989545260630046) (lf 8855473083357955145782) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 48933972287513) (lf 127555697967112) (lf 48933972287513) (lf 48933972287513)) (node (lf 136905775325369) (lf 1044942876427452448) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1409359877) (lf 3211553) (lf 972885284000301124) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 900825483422728216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 116561923440716) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023779) (lf 7010555458514021908492) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 3178841) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 8412580074508629049372) (lf 4228243499) (lf 4228243499)) (node (lf 13758980293) (lf 792716006044074006) (lf 13758980293) (lf 13758980293)) (node (lf 136904835899593) (lf 891806189405683732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84023517546404981246148614) (lf 125351036649483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 7896125292435443646508) (lf 105015777091763) (lf 105015777091763)) (node (lf 51132995510293) (lf 7305604282303086018568) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177905) (lf 1044953870872805398) (lf 16175177905) (lf 16175177905))) (node (node (lf 4228128799) (lf 13691347020) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047702576) (lf 8855392020763685584954) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16711885001) (lf 8191246156226359771144) (lf 16711885001) (lf 16711885001)) (node (lf 761917) (lf 7305703376888051138596) (lf 761917) (lf 761917)))) (node (node (node (lf 1105927) (lf 3391789) (lf 8191327254005001420868) (lf 1105927)) (node (lf 162730942431240) (lf 963882476215304216) (lf 162730942431240) (lf 162730942431240)) (node (lf 8486466157489772093574) (lf 136353133035596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474425541) (lf 1044953870201716748) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433735) (lf 3424613) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8486421093999130017820) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248842) (lf 909835981346619412) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 48929945346057) (lf 1116978478555529244) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 125355869110316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 828752500516749320) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 7231889373497756303386) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966579351) (lf 14630469643) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231053472) (lf 7822338327135587500096) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241869909) (lf 855760899175251980) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 7969786164642314584102) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900799099506311300) (lf 3350935) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1080989262411497496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 131955623329876) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219110) (lf 747682203089190932) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187981) (lf 3252619) (lf 1187981) (lf 1187981)) (node (lf 1080961229026328720) (lf 8855464061865049227292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 13893214409) (lf 747672307484491784) (lf 13893214409) (lf 13893214409)) (node (lf 16175177957) (lf 7305631311597431685142) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073885339) (lf 11543085067) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 8412616117599299239990) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976533143) (lf 7969759126551875895304) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 1044926383752790048) (lf 7986667575) (lf 7986667575))) (node (node (lf 864779649745649808) (lf 16643981323) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 136352327729216) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 7969669056758351577100) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1044943976341749798) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 127555698245674) (lf 548869)) (node (lf 6644097059) (lf 864776894657298456) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 828747003226963980) (lf 14967070935) (lf 14967070935))) (node (node (lf 106507) (lf 3506497) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 16107044888) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9150621006130030886998) (lf 15638012101) (lf 15638012101)) (node (lf 135805726957799) (lf 882790193923571732) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1319057) (lf 3473785) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 136349911810076) (lf 3959873587) (lf 3959873587)) (node (lf 16174915785) (lf 882780298318872584) (lf 16174915785) (lf 16174915785)) (node (lf 15906480301) (lf 6493992586751244533782) (lf 15906480301) (lf 15906480301))) (node (node (lf 6862900449933387776138) (lf 1080963975187660854) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575931) (lf 7822338321638029361206) (lf 4362575931) (lf 4362575931)) (node (lf 9076770979996205891734) (lf 7305703361494888349704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 7969786161343779700768) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3162395) (lf 1044943977012838448) (lf 1335431)) (node (lf 15369281699) (lf 1026915279751708696) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 9150611991234194735176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810649) (lf 6494001588452941152268) (lf 1810649) (lf 1810649))) (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 100066027552796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 675614719150833672) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 127554086502420) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46730922074117) (lf 100064618266648) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 7305586267904576503816) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 999900282413105174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521223397517) (lf 963880280748900424) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 7527136375461634375738) (lf 106115691372703) (lf 106115691372703)) (node (lf 12691900403601495359512) (lf 7969849198544423469064) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410315186360) (lf 828753601907441700) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 127557845844056) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1080969471201902616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 8855419052257054507084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 891813890684928012) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 7527172387765978988572) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 792724802137096230) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 999895880608120852) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 118209782210711) (lf 1138712) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 7896161321232462676012) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400518164) (lf 6125039683181291503624) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464107210014896) (lf 7010483408616565243930) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 4228112407) (lf 14227767307) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 126456320278586) (lf 106115691389089) (lf 106115691389089)) (node (lf 104576584816600607743361050) (lf 1044953869933281288) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17181802716) (lf 127555698196516) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1122439) (lf 3408183) (lf 8191327255104513048646) (lf 1122439)) (node (lf 10994466657705893576714) (lf 981901273039798296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 8412697198885266473044) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 765694402843820052) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7600842271574581133446) (lf 3260783) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 8412670146501176623132) (lf 4362477585) (lf 4362477585)) (node (lf 7449862223) (lf 828739306377019400) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 999910174259494932) (lf 1941613) (lf 1941613))) (node (node (lf 10330573015638421454868) (lf 837764098019508268) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711688377) (lf 136350985551916) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748167) (lf 6494001586253917896712) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 87045020344130017658339344) (lf 15301640203) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 8855392024062220468288) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 999876089398591500) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 891813893100847152) (lf 548875)) (node (lf 15235063971) (lf 963856087935844376) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 8412670170690432434248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 7969687071156861091852) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155211) (lf 3195205) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 7379472334386467536924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 125358956118106) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805324288167) (lf 999883785980035092) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 16174915729) (lf 999873890375335944) (lf 16174915729) (lf 16174915729)) (node (lf 13503521126143398363182) (lf 828753600967917590) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043618172539877081226) (lf 12214255627) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362575901) (lf 8043735279319965663286) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603593) (lf 8781442887394336833544) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 972878685319921696) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597579) (lf 3293467) (lf 1044957171152568368) (lf 1597579)) (node (lf 15369281669) (lf 900819985864507416) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 9150666034429723279432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777825) (lf 1044926382410612748) (lf 1777825) (lf 1777825))) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 8412553052910864777244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698504387) (lf 76974068498444) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 765703198936973332) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182981046450943836164) (lf 109960491499544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161703) (lf 7822320301741961707564) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 1044917586049024008) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 1044939577221431318) (lf 16175194345) (lf 16175194345))) (node (node (lf 120957017759898) (lf 13422911560) (lf 120957017759898) (lf 120957017759898)) (node (lf 864796144299327662) (lf 9150449853951027707962) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 136903762043093) (lf 7305793433487435923464) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 6494019616045590200356) (lf 1007707) (lf 1007707)))) (node (node (node (lf 9463472261) (lf 3522857) (lf 1044942878440718398) (lf 9463472261)) (node (lf 3288653861) (lf 963880277192015896) (lf 3288653861) (lf 3288653861)) (node (lf 127007486189767) (lf 8855464088253328293964) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 3244383) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8412616103305648078876) (lf 11745452199) (lf 11745452199)) (node (lf 13758931085) (lf 101166881923120) (lf 13758931085) (lf 13758931085)) (node (lf 16040960203) (lf 122058139484180) (lf 16040960203) (lf 16040960203))) (node (node (lf 963870386419851398) (lf 900805696441352220) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960776315090) (lf 7231844327605877866504) (lf 120960776315090) (lf 120960776315090)) (node (lf 974899) (lf 1044923084815204378) (lf 974899) (lf 974899))) (node (node (lf 10805829783) (lf 1035945571099918422) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 7896107289032050409536) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245001371) (lf 693631310173995020) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105585) (lf 6494019617145101828134) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1117009263874179096) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477229061188648968) (lf 8855464092651374805076) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1062977070778040484) (lf 891795194289242132) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 116558702215196) (lf 132504104607919) (lf 132504104607919)) (node (lf 1958095) (lf 7453115184498247565320) (lf 1958095) (lf 1958095)) (node (lf 7315693645) (lf 127558247759892) (lf 7315693645) (lf 7315693645))) (node (node (lf 85232590831888008332066826) (lf 954857684640038923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665770) (lf 7379562420672666271798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 7969903251635556663322) (lf 958565) (lf 958565))) (node (node (lf 10625612834976674545680) (lf 15436144742) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 13624713411) (lf 8486529200181396406336) (lf 13624713411) (lf 13624713411)) (node (lf 14832853149) (lf 5903633720499123699724) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 7969849220534656024624) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1080949679992307736) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 116561655005256) (lf 117111747289283) (lf 117111747289283)) (node (lf 1827037) (lf 828750301761896460) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8412490002516081475612) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 8855473108646722584676) (lf 128107668906121) (lf 128107668906121)) (node (lf 127008828350631) (lf 765699900402040852) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 8412553061706957799468) (lf 12282388627) (lf 12282388627)) (node (lf 1080977173958426768) (lf 5903633718300100444168) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175194287) (lf 6494019608349008805910) (lf 16175194287) (lf 16175194287))) (node (node (lf 51129505521691) (lf 12483387450) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148527) (lf 117659958689846) (lf 34638576148527) (lf 34638576148527)) (node (lf 48934106505241) (lf 909828288926007304) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956299961) (lf 1044939577892519968) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 972881985465417790) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 900822184887795736) (lf 3691307043) (lf 3691307043)) (node (lf 8412670172895966150788) (lf 8486457149184428113996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980976582794) (lf 3490133) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 7379562406379015110684) (lf 4228259887) (lf 4228259887)) (node (lf 51132458639373) (lf 972854493581082636) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915977) (lf 972868784883023892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 47832447000599) (lf 117656804573208) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 9150485875051465343020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 828747002958528520) (lf 1744981) (lf 1744981)) (node (lf 16175194289) (lf 1044942875756363798) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302559) (lf 1026932874555457612) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 8855337977568157040698) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14564368585) (lf 8781532959386884407304) (lf 14564368585) (lf 14564368585)) (node (lf 1007677) (lf 828759099465662500) (lf 1007677) (lf 1007677)))) (node (node (node (lf 13221601413) (lf 3260715) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 162730942447652) (lf 1117002666804314136) (lf 162730942447652) (lf 162730942447652)) (node (lf 7896134315035445444742) (lf 126457528238156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134604253569890156580) (lf 8191246158425383026700) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1433739) (lf 3514795) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 109961632350236) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 127556100513854) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040878251) (lf 972885277557686292) (lf 16040878251) (lf 16040878251))) (node (node (lf 48929945346069) (lf 981870489734168604) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322647) (lf 119858310889516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 8781370829800298774536) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 6272640667264605274138) (lf 811091) (lf 811091))) (node (node (lf 12819095707) (lf 14362001419) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 8855337980866691924032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 999920078253801626) (lf 765688905285664780) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 7010555472807673069606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 3162431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452195) (lf 1117010363385823256) (lf 11745452195) (lf 11745452195)) (node (lf 110514274869385) (lf 9150621005030519259220) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 127553415331860) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8855419025868775440412) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 693629111150739464) (lf 14966972615) (lf 14966972615)) (node (lf 1941733) (lf 6493974572352735019030) (lf 1941733) (lf 1941733))) (node (node (lf 120407194837147) (lf 1080958476085461003) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 7822320307239519846454) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631447) (lf 7010528434717234380808) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 7231871362397781671968) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805813393) (lf 16107044875) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 126456722931776) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 6493929530858903093260) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 7969876236634862157862) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 8191237171017337569328) (lf 1335429)) (node (lf 6778298403) (lf 900814488306286616) (lf 6778298403) (lf 6778298403)) (node (lf 112713432342661) (lf 8486484168583169130568) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967054497) (lf 7969714092754625363980) (lf 14967054497) (lf 14967054497))) (node (node (lf 81000833945388945089052676) (lf 3490121) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 136354743648356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 882793492458504212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 9059893259) (lf 14161240211) (lf 14161240211)) (node (lf 12349489316) (lf 7527136367765052981292) (lf 12349489316) (lf 12349489316)) (node (lf 5704933443) (lf 6493929528659879837704) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 1044931880639922198) (lf 1974385) (lf 1974385))) (node (node (lf 33537050976269) (lf 12885426187) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691405495) (lf 126456051843126) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526426865689) (lf 1071957875511640072) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185273) (lf 7969885240535582031904) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 127556503666756) (lf 2483101701)) (node (lf 127005338427555) (lf 954868679756480536) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 8412679180088710447180) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876195) (lf 7231916387398939181068) (lf 1876195) (lf 1876195))) (node (node (lf 385041) (lf 3211609) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 8486367050803601473564) (lf 7449468971) (lf 7449468971)) (node (lf 14832738507) (lf 127553416159254) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803273) (lf 855780690384781332) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84023517546408279848181766) (lf 126452897726488) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 8412634126500250615852) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 7453178234893030866952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 6051252716781923729434) (lf 17248952553) (lf 17248952553))) (node (node (lf 6375612447) (lf 963886877550231636) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047702560) (lf 116560715481146) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1117012018962530504) (lf 1044943974328483848) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 14020074998952721350716) (lf 7969786163542802956324) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 73735) (lf 3440941) (lf 1044953873959813188) (lf 73735)) (node (lf 1400875) (lf 1026932871938015256) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8412679184486756958292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474425509) (lf 693636807732150292) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (node (lf 4362477615) (lf 8855355975473992138780) (lf 4362477615) (lf 4362477615)) (node (lf 6375989323) (lf 5903588682303826657288) (lf 6375989323) (lf 6375989323)) (node (lf 130857723248810) (lf 972886377069330452) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 18143619751945) (lf 1116978478823964700) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 8855473077860397006892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 7305649318299359805448) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7969759136447480545306) (lf 2023651) (lf 2023651))) (node (node (lf 14966841503) (lf 14630871130) (lf 14966841503) (lf 14966841503)) (node (lf 1153027619828400288) (lf 8486421113790339317824) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241869901) (lf 882782497342128140) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 1044931881713664038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960357789828) (lf 3375425) (lf 109960357789828) (lf 109960357789828)) (node (lf 1417261) (lf 15301640216) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 136353669906516) (lf 128107668906183) (lf 128107668906183)) (node (lf 13208400238163494748198) (lf 765696601867108372) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10805715081) (lf 3375481) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 9150611967044938924060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1695949) (lf 765686706262409224) (lf 1695949) (lf 1695949)) (node (lf 16175177933) (lf 7969714098252183502870) (lf 16175177933) (lf 16175177933))) (node (node (lf 102815008776339) (lf 11543863340) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155454618) (lf 8486403093894271664182) (lf 104466155454618) (lf 104466155454618)) (node (lf 135804653068439) (lf 8191120055436793167880) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 7305676353091263610912) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 16644137080) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 7822338331533634011208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 6051225687487578062860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293453) (lf 1044953871946547238) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p39402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a242bc6fb055520b642b882ca3b3041c28b487991a621e2454c87d1151209e4868826a3af04340a98138a3ab00cc21b51d38122076440d51d1a3960c8a8e7c20904614736033805100f9201e1968ba08c0323a4468860080f7019c03d40c9900e03228abc04f00ce455a8e5c051217501ee2d8807aa1bb014486e51c9821213ac073481b8212204e27680e68107014c041480591d2204a198c05f0192017c40288fd10360cc409c51c78776079a8e2c61f0b0d470e0459152a38322543f648f791ee222c44483c2a37f20a444b51bd8aae184a8ddc06b08f61a4422e51b987ce128a8dbc109236546d644b88a3921e228a8d9c093058e039a8d8c07514f546be17a80e6a26720ec0f64899819244cc09d480181922004402890d11fa1fb444c8077000e110a8d6c06b0592039a8d4c1c3011246a21cdc3b9073546ae08480e6a35304441969152a34f034c18051a580760282405c80b0191468e02f815902750cc6193824486570cc41959090a3431064339519f85c22fea8bdc15922f5467640080c8a2eb170c3004847a2ea211a8cdc3951475466604b81b4a32f1d0c17e519584fe0be28c9d135105521664698858912323f444851918e6242aa44ec87d1139463e1e287310601463626784309007200c064518ba2de0f0a897c209225d46263f887faa30f044409c426586da0992888c06b2221461616583b2a307022c132518184ae45fe4268906a2fb0e3417083c290e32454438517b80be03c40dd81e7027244d441f485791d2215a8bcc36106b545de42c917591a61ffa8b9c743060145c607d829f05f1453604780fb053e45328b7c8b1110545b610e8322a2d70b2412251698f22459e3df8901122a244a426c8f510991e4e3b6851d0b3e17743c947e78fce22da888c2c92221232648a88c8a2cb11ec28b490385d20ef2458c9051205202640480c890df245445847eb877a1fac437516383f20f728b0c1d7076d457e018801d22bb08c4191480f901e243c3f7407980a201e28a2c4ef01cd449e07b914480f3019c03c511d80d2076c88e485384ce0324893885290a32434428515b8c36161a421c8fd108501e60818078a2b320fc3f8c8fd0fe1455e07b8078a2ab05640f3515380c203248998140a2a32474437514f81c60eda3fcc90f0ff142463ae87bf212223e28a6c0550161452e4878852a29307e41ef514783720654064809f100224343fb5145811e013c05847e1913a03243f0880aa2872014064514191fa226289fc3e70abe112289ec051216944ee04a913989d2039a89bd133019144c689880c8a26b23f440d5133903623f44025131900e435409c4817921a205a88cc0c922321fb2897c2d500d60d0c122512d91d220b2895c471086544a60e081389053243c4144895921a2252893c90f1005062e048818aa24b033c17c47d7819220043eb8845907607a240ec81d11d22112891c1e70252448641e911f921e203a3efc7df108d44761a28148a237123403f418f8122045c0c75119921a200288bc0cf222b03441db511380d60b54888c209048901fe033807e91e71c8c3f2c7e511e54276029909c876302440c743af876203841d7486d81c60eca3f4c7e910d9443e10982150ed5443635b87a48f27150445b87930fcf1f9c484510b82d606823f1c9030fc6220c1de510985ba0ef2883c30b064143ce3c183630f510d963c187cd06ca1ea243fc7c921e51fae3f5887ea20b0ba45ac51038416015411845af8a4616bc2a751018a4643fe2fc854e866f0efc19b90fd90fe219648e8864a1f717b43e350f9826e0cda41ac8351167241445948c7918e247441850f7823a1daa411c7e7104543d648e88c6a1e71acc3d250f1820a0be2877c6bf0f4943b645788bb923a22ea17bc2f705de039a393c7270f8d43ae09b8562a1d30b4413e50e78b7243963e587a4a1c71dc42c7851b0a7d438600e80330861437e2be857502414376033810100f1429e1fa90a68f5b1f2c3d650db8f961f3c3654877921a21da86cc06d08b21e1422b50d791364356474881ca1a71164868c6830d1a1daa867c30d063d433606c80df006d432e3b7865b21931efc46e8905122d0836106820f0ed5160e3c2858300da13c422c50c780da13c422b50c580da1e943bf878108bd430e0338107092601ea860c4fb01cd42fe3af87650b0942f63bf87aaa17703fc85cc06700f142de07f8067091a01ea465c90d119542d6033849500f942ce2de87aca1631c1c3e350af8d961b143bf876aa15b019c080807c891f019c247807ca15704141e78300a1530b3438e50a7812a13c425845898b121d842c150a58c6618ac3e350a38c42185c3e350a18b0a160c3c2909ea13702541f7909aa13f13ac036847107da116284ec0670206122403d509b897a13a4258509989d611f422b50978f7e0ef44898915110142561178227006d424e2fd87c6a1232474488508f842209f2846c76d0f221954845c90111b7245446d50898516421e3df886111ea2462842c707210717cc3e350818ed20c8283fc11f035d41f6280851301cd41ee3b687770b321e4a83cc11f03112eb63b287610d4e1a8416b824495831db43bc879295632b041c3838f15612b06560838b175941de2938529006d41d637682e50e4941ce3d88307072a0e1c1b7507185ca1bb4145506f8476095a3c7c76d0f1d) (ReplayFast.packedGroup 6 0x4b46186837ca59f078c1ee52cd91621e3a965c4ed0a2a039a964c7d30f8d4b1e28e85c6a2c30b441bc9160a58b023427088a0a58717b42ec52c187da11cc22b4dad80ae02ca6c7cdad1b060b146c752bf83a6041c40950d780c2157c48290d702814af6021806101da4aec47e88170fed4aee0cd809ca5730adc1dd8398a56f191436e52b5856e0eec4048879073136b615c82b71b594ace2fa81b4a56301042328445255f470403b501ba55e4094234901aa55f1194233901ca55b013c05952ab83aa045c0c352a98e0e1362953c5cd20f14a9608e830d030d123e0808053091d4a8e0ea8148a543071c1968138a53f19a42198437091617ac2a7529d8a5617a430385d2a53708c41878320a45b0fb42be922ca27f0aec102913ea4671bdc9195299830e062c08f85d2a52f0bf494ac0e50a2d4a4e31687c6a523124c04051ed8c9a47b2349c6930d321daa947c5f90f8d4a361fc83f70ed54a2e1f98430a51313ac22c5071854641c2943c3d10f8d4a161e282cb22e54a0e185831ea503040493fc495010149f617e87d107b545ce0849172a4f713dc22f527988ea116293bc06903b6039a8c4d189013d49d63a087c6a4e707740a452718df21b8a87ed0fd0779211640b8844a4df18fc336526d859a0be2935c2cd0e620bf2934c0e103f9499e04e87fd24cb21040f452638e8a1cf43e352618e6e0c0292fc2bf2285497608285170e7a429292dc6ff0f8d49662fb87c6a4af0ecc1da925586260e0a929c2f906021c0415652518746039a927c7670641493616581df1035492e37f9092a493077c86052478e3a491632286e2a4870f8c22152418e2a039a91fc6fb055947ce0ed806923e548f60a5803308ad48ee0f4809f0ff220f291cc3f3086948de2f187bea46b13ec90450c185b24302919c63f0dc548c640887faa45f1bd4371522d89ee115a915c82702dd483e9078128a2531fc44089135225201da912c0f50336010c9125229821e04a285ac1032169489e2fb854ea44b0a0c89f52238f460da2910c4eb08ad487e18e876a8e7f1cfc39c87c6a43b034406783b2a4370a943e35219a2a2244290bc3ed0861485601a8432a427083411852118276483e40b880ca41b157c0a0520b8a7604aa904c2d90e39481e09d919302dd48161868382a4070dac1d6520187720ed28ffc4f907da11628fed1a5029147ee02890b8a3f322243df51f783a207f28ebc6e911ad472616c83b2a3730fb423a8434a3531be43e351a582320c828d1c6690869467607e84cf0169451e42c8266a27f02748bb8266a25304ac2c7813a87e70fcc1f8876aa1a7015415284d7016941c637c80b4923b0b641da482d833220b248dc57108fe117248cc1592251245e3d186c8905b043c416433180d60cc248ac0ed228d244e03690d28b07160c2c2482d857a20b2132c08b04c9243e04691b88c0b139c302490d858246a2482c4df227d23f60dd91d691eb01b48e448ed8376468a475c087234901de02f80768caf1dbc32b46598ede19620b6c08902d9028604380a08147021c05142678116099a0b7c08902dd05c60448170888b0194222409d810e0272250c08d0941110e032844288930194224444780ca111a11ec0630479050603081408277018409d413d80c204f209fc061027d04e60308138893f023424f409f810e027a2a1c7710a85151e3b885468a8b1dc42a245418ee21502134c08b04d1128e04684a28f231db43c8436f8f620dba2e3c7af0b8d17163d785c486e71ec41b943718f620dc23cac76d0f2914fe3b8853e91d30e34838465b8ede196a329c76f0ca519563b7865490d32414434484b920a212a46ec90511b9235e48a891291572454455485d922a2172419c91510651f6e47e87da918323f4460481191fa2042450c90d23391f5648687d49117243445048899116222243ac88b10e9218e4458862909f222c4274839911620e2412c88b104922de46b88b6915b235c456489f91ae227a41bc8d7106d239647a88e491bf23d446f47dd923a1f7243ec87d11d9235643e88d4918b21f446248d391a623aa468c8e911a1230e47488c2908323a442047d9921e1f62447c90f111d1efe48d87be9227244c3df491192221efa47dc9190f7d23e648b87be8ebb23ec3ae47dd91f21d7200bc7dd002d1f6e3ed80168fb31f6400b47d58faa005a8fac36d03860af41cc51298222018489451ef837247ba8ddc4eb237545ae035916aa1d3024c87450ef8f9243ba84cc06d213112c604a84b08173023c05c40b5811e02d2122c06b04890936035824c849301ac124424780d6091a125c06b049509f6049827ca11f024c847445980da11620a4c0690291053e034814e82a301a40a8408180ce0202059c08f016502c604780b0816f023c05b414d80d205320a5c069029501f6033807ca0f3024483c4189812206220c3c091030d0636048818c88b701b422d445d80da117222bc06d08ad21fe3bf887ea18f0fd486350ad80a242b289ec103227942de02990b6a3e70b648a251f182ca07a28f7c089021e064c0b651ed8c9600da8f5c4cf0a2d218647a8860a3d3134c85251e787a61f1c3818230a3cb1f4c84151e380d2073c0a451e18b6a1e043d2482d8116070c1b6882d02d9477e3e99084a30f070c031832d230d47763348432a3b718a431887c688bf01b422f482d905a)) (q (ReplayFast.packedGroup 6 0x256437486550c6e1b8a4c4c08f01261c149f3495b81ae00b412283cf078a3d6c4c4808f012206b44ad8d659c0638641b68d649bdf023c0498856930316dc2a649679306259c9ec836713fe26047a8894b0ef2035c0478093005a02441228791120e21347ab821d0df60aac16e83c5079e095c70c8d65065a4fc40c981991bdd3d6e047809305e64faa7abc08f012648fa7a8c08f012602440d681b3079e1f1415549839306265a757c08f012217e40d94e158be24e5a702c70f11a620226f6ce93032a374a6bbc095012648ca6b2c08f012237b470c498393061f1413f93e293074f6413f80950036024c0168e15079e42ec4c18d651c0a4ff47a84d6581ae00b4122809301223d5c7ad82531a69260e00d90bb079e4fdc06b802d048a024c9ff89831aee3abc6b282551f9d3abe128824f1ae935de06b802d048a024c7d28faf04a635624c1d3ff07a61f1c00d90bb078e0f3c06b802d048a09fc04780930462479c33386fd1aee3f4c71d808f012602440cc809b27de3abc19689829fa7024c4ad82e3200935de04990011fa6094c6bb53ff878e0f3c13f8095011e006c049802d06da38f471093fda46608c271ec285050238f29fdc2e326531e449948906a7f31da41914e05811e024414282811c09388671082831f713a5e3b691689c2b1f4c3e3827f01ae035406586f505fa0edc1ee4e038126380c70a819503323a5a70ace03011e024c6eb81931c294fde04780910bea07e40d853e3812a006c049802d27c526de04a80930de226da9fac51d0a814fce04a80910bd648629f7d3ef27e20f1c73653f19cbe37340ca8e60a7df399c1b68e5ea1f31df487c50ed8a36164c2a04f538bca1df409b8593024a158c87685409ea3023c04980911bfe3d441418f52a43314942ec4ef1811e02440d94deda4320cb472f8ef1033637b29f6c6810ed5486604780911e8239f40cd8e0099831ec4049809106e6330490c53eb8e020aaa479c8f311f53d0e47d88df0ca5380e04780930122380c7a1819b1cfd4fa615580d701960c029f3c22b05594f9692386e0936f48cc4db53e3a4661b8c11893d18ece0c8a70cc08f0122382670c8e089c973b440cc8e4a9c334f4474e81991c313d1e43888669c1338247a353e1811e02447a28e0703363a0a3f4c7e912154f7e04a80910a56176219bc3870ef20c1c1ca8336a7bb1f9c2a053db8f021ea29ecc02b01aa05229ebc7e511f54bae97588f8a7ab1db43c7890127a7236c46b87510ca93826742819b1c114f460c981951bb9387e0cc8e1ea79f0b3c1088246a79b0824883916aa7970b249e253c980ae02d210bc21704321daa9e3c08b056620229e2c209048d1f5603182010fa949e61f69278a78704141e782f8a78313841f3867b08914efe33d8446a77b044444c53bb811a137c45053b981f60a5c05a53b783ae0de40c353b5820a4ece0e880e6a763426c31385d4a75f1d0c1e782faa75b04149d5c1d301cd4ea627c845ca74f1d0c2758516a74b0b1c14a93a3841609f29d0c6e926894e7e32d939da1161e429cdc52d0af60fe43b5433b80d20cea978c52b25e14e662fa93978b564bea9cac05924714e4e9bb80e701220e0a99ad33506d14e461c682e5212d4e3e39193878fca241a99ac3af061a4cd41d781d103fa16cc1c1817923c60ed40729387271b188c2c452afa55e110a9c5cde502ba37329c4c6e50df212c29c3c7cb03fa17d43e387810b661e9439f847b270b1be428b538384a637529c0c2531d6d4dfe1298f12867701b42c4433386661d3c19d5177850602748bb9182a6fb0704088816ca6f70b2c17c537985960ed2905c04b24154dde04982d101cd4dd637c86dea6e70b5412253718bde06ca9b7c53b0b45203e234853b101e01da9b6c10d0222373a407c80f02554dae2699326a6d304741d8489980c222629b3c10d03324d960e0816d232604ea9b1c059006d4d86101828523054d7e323935d8f0e1daa9adc2f10e0e029c15553598566080c1408266a6af075408b8150a6ab15ac27b845ca65b13c49965137837644dc09f535386f243a29a8c5ab0b6210c29a7c2a3060703ec05a42fb8606034417d534d854a0c8a9a5c5fb015e06d29a4c2cb076d4d1e92683de955b2ab41c78ba8a68b18e432a53438f9a1f1a9a0c7cb267f17c43e3533d8be24b2299dc5f10a994ce63e487a6a66f14ac2ea533583a24cce16883b4a66316e498c532f8dea1f1a996c3f508b110e63e487c6885f10bc0108438a65723ec994c7e50e494c9e07e80b4a64b015c264932387de10c2990c7a50ebe19ba98fc6b925b14c763e587c6a6371d7c3d253198bd614942a7531789564a7298ac86f11b6194c3ab853e8977178c20684baa62714942a9531184560c8a987c6bb0cd94c361868322a6171cbc36e5309845619ba983c7890b154c163c4835aa6071084980c5230aa14bfe2108554a5fb1d94337866d00b20fc421852fb8a46153a97cc27307054bde31f86dca5eb1f4c0fc83daa5e717b425585d2a5e305f42ea52ef8c8600da976c8b712121e3a975c8b30a814ba616883b2a5cf1f443e352e58802194a971c6430c8200da963c5250ba546be17691aea2df177496343bfa2de0efa970c1f703e2039a96fc8b115814b76172828e9063454441852db84e61b7a96cc63f0cdd4b5e8b3878ea5ab09cc1be52d384e6) (q (ReplayFast.packedGroup 6 0x185c3118edf02ba11a476a8eab126e16542c7894112664cc476c8eb900da3a2467d8ea09d57019c0368d0900d239bc30d8edf02ba188c75086170052006470a860708623b642678e8919f706b467d8de09d4b01b47714045808a119c7528eed0c363bba752c461008a1194233918f1d4a037c06d861b1dae3aac775d3190c253b6606f80db019a00940c492b31d731cfc8f54eab80d6468c7554ea5a31e01ac034805d1dd63ae473a8ed90c5e189c3168ea5286e520426684bd24623a3ca2f85d30a925142a40c0df019a00a400c851708661ab44965231822206ec07884b3097a133c7738de709ba0654918518f80d638548c78eb91db251468d182511d59463e70a860700d200a400c86210c36188c76b8e731d4651442188159099e517c6f281ad1d1a33ee0ca8922808b520c0338d0f00ce340ca4084631a22341c8c7806708c2017401480190c0e385431186212136468ca28843119f2342c67d84b3099e517c04684dd19b2011467b548180ce5202a41c0671a1e019c0348cf50c4633e4a3f94818c3634328c7c06700d633f406e80cd05860b0415a8d131a0a463c680547f82b6157449b547d9136450486a9143001604ea48ac63d0cdd01160228914a8f71d943af8586a86b50d46b95479913e2422a3bc6cb0d9218f4339547581ba033439d86cb0e0a0bf2a39c089122951c631c8652a8831e14a2046a98e661f1a352c6a90ebe1a92a37c5f725f551b6823904388ce410a7c7cf2502b23e3aa35d03f08ca410a8d1c0290032468aa15d429285551a60aa8942a463021c01d809f0ff61fdc89a88a1047204e27a5c19b246138367068f4b03323872706c19b03263832a33c06d00d23bf40aa8ea0a8cb12ac36e54638052006437f86fd086551862fc8552a77b07049de545f81b600948498188a8bb17ac3e3545b99ba33e466c819519ed337666e8cdf033234ca66ec19b03263372a2cc665086548c604f92310255515e11d8f0ea8ab1bf433649b78de226daa29c2f307bd3be603480671df1514601480190cca10d2a27c15f1e01513638287c69d573adc1288eaaa897146c29f54278f060d8ca1349eb85d20f0a4c3c987047627aa958c3e32561266e4cd82e913a13ea67d482551fb5512612782511b11511e67d81571a31511668f81571a013dee035806900ce35c478981591ef5510e035806900ce510c68d81631cc9510e035806702ba055c67e544180da01a42918586a87f057449b543d939e08ec4c24ef99d363be4681806900ce50ee0a98d209df301a474d80671a953a6e74d815902be39aa74dce9b02aa3be2a1cc23d103a0502a1bc15502b23a92a1ac24f1b1950ce2f7817d035d498606e80cd24c150c614a82f8a85f17bc3e3542d80da01a40338f231b2a05647c6492d927e24b42208936a85701ac0338d691faa09547d3542984a609447db542780d601a4185835ca84b18f4353542380da019c6ca8253201d125e24b8080a84342e400f8244a83f1b6436d86a0a57306f495c541d8eca1da410d541b86260dfaa0cc5ef0369505e1f184630885505602793eea237014c88d5413804200a4017803520ee1542a08d0cd08b1503e27c8458a81b1914372540b8d224f127becf8904a63df2a04c2cf05321bd417e5407899245de1f784b08b9b0ae4077914282db17341d84005a21e0912001c36d050600140b68003002245da002c82f225a21643fe8265000a0272a02c5c302e10e760e582c5073945de1599176a80707040888140a8030f1c1be43fd87fa1daa9ffc5cf214d4ff615d823ca7e7071c0a05207838204440c98153240d4fbe07b807ca7d70efc3ca53e780d6091c01680e6a7c7240446d8652918f231c0d153e18eea1e3a9edc52327b31e243b553cd8a4e10ca9cbc52b0ba64cb42c553238f8a06ba922c4ab09b1330631e8cc0a3cf19bc3368059264547563c48580a2d30c4419150ed8e0e02bc1555091882a109401b4fd3803a47527e7c6f1071a088417082929f5f015c05c4fa5812a024c9224f6185ba1c8a7adcd691fc611947f24f5791c6213c12b4f5391ba23c24d8c77f13231f343d3419f833e432a4b1cf191faa0cb48054875932e264443a93f712c625643e989b102d63d5c7a987a89eaf18bc9f049b192b226c27a9c0d901ae0254049875f0efe380a4d8c7d31362277c2f4895b012a02442eb85d913b227242fe85191ea6251a7aac5e5024a43b2779c5f30fa646a2660c6b10cd921d643a89fe936f088432d49b58b6a4f6a4bfc77f0f4d256e2d993da90eb26444ad933d12fe4f644ac93f712c60c1c1c4876d0f62023c04886e7136a17840b587bf1982381c779887505060a141b88f611eaa0cb49e68f58936b256c4d8d3f313bd256e4e4897f12b24fdc4da89630bca1de41c4876d0f62256c4d886e722d126c6183877907121db43d88095011e024c04886e30eca18dc2ec89b10136381c0b589de92b702540499233011e00bc00d86f912b526d63e28959012a006c049802d24661b8c3b38231063d26c64db89b1212214744da4f51916e14fa70cc6fd0f8d380e37186e50dea1c724c1c7130e8d259e74d8e83032a376a4acd3d906ce27fc4c1896712b225fa4adc4d90a0a10d24acc9911bde256c06b802d048a0f3c1e282dd13123d444ac86e70ef24ca24acc779012a023c04982ad043a1e4448088db1aca) (ReplayFast.packedGroup 6 0xb941c683c291d7118406f80cd290e42923ffc3671d49100e06e917287332544022806d12763e344e58f850732100c15187ff1f42033400c80b30bea463a3ffc403054601b47d084d1231d100e03680dd019a006405880b50bf63e848c7873b05f90e660369467007a3874075839908061fec04e827f00da01a477e806b1ef2037406682f906c20f14493832d1f25100e03680691dfa04340358f7928ce44d49508f93250a3e821ccc06d1c3a01a477e810d00d63de4a33803d01ba036c0668025032238340c3836b0ffe3e4c0e382c1065a4a8440f825110f23dcc1cc83b905f209fc14a84031efd1ffe01280db030e0dac06e80cd00da0f149db8f7f232a100e035806d1ef2081415d80eb010e118402e80290032460c42a88590fb61ffc12888eb1ee612cc2018fa123ba3e624e5c951127601b403582531ef124ee49d81bb00d201b40df8f3912a201140af84612146185c4e5948f036a248a723d135021a23f411b87da9bf309447de493b92a201146fc883f1c8e24ec0af80f1007a01b4230806b00d2395c788810d225239347fd4e579276057c23080df019a094c72689231cae17d428b87cf27e9395e06e80cd00da4d2c28584cf05fa406a726c6272921391e4a8804502be4acc4e589229bf32544022815f01e207a44e5c0db03220094036804512a224ec70681890bd2066c723815f08c2272ca318e4d08d23954a428e58939701a40368df921461f1c72b862d1caa0cec7c7493b832606440af806d08c2036c0668069004a006405985f3099e130c26989cb03124a7449d8f312146524482c8f8f20ad24ee06680190166134c26184cf0be602c423090a32922174c2aa876912660c8c205822b1275272e03684611ece52442348f6c92a301b4033804508c201a46ca8d27021a52644a88dbb139635440a981bb027644d441f8627231a03b475c518d8c4e019c03680691a4e06ec0a981e903363ae6a488cec9b5f093c6c34d3d833634f26bcc08b040a1f6269ec0ed013d272e033806d12a218bc6dd495180ce01b42308029003216344a885370a76166c6d78431139634f42f98d789a7b019c03680691a4e055c2c680db004a4f0c49b8d3d0b12181c0c44d799d721f1c31287cb0676274a4e5c46112a214dc014801900da019c29d8daf08623ae40348d2702ae17ec4e581b50b1a1f1c6bc85fd067624da6bcc06d00ce527a4e5c461005200648c6495180ce01b40348d2702ae163406d8025294235e467689511a7a06240d4893325f624da4a8c06700da01a46938157294235e4676858d021a037c0668019038204ec40c8829242202cc058870727862544268946f137e272c2aa816b280e36e4a0287c7293f18946de546f8e0e01b403485890c4a1f1a4a8c95528de25429e1c06700da01a469381571aa2064c491521180ce01b40348d2702ae16344999101126d35e6033806d00d2349c0868d791a7a0704908949e9af3010c033806d00d2349c086806b1ade037406d802503120ec40c8812b101a204440b87fb254204ec6d180bd03760de404e8d511af209fc14193c31b0d52862c6806d00d24c644df86070b11527e021819902555276408882aa90300a400c85f12901526e0cd923aa933019c03680691a4e0114a4c8d5102a6250a7a5c04301da3d2aa4cc06700da01a469386230c5e36f42ad8dbaa8f351e423654978cce1b2aa4ac087056a03bc405549380ce01b46ca80691a42157c27180df01ba227422486770cf652346cf4045808a4e163139384a92318b4a4787c6a70b18b423087c70dea037c0669384a91f1f0406f80cd09a64fd428b548d8e5e1c72a45cea50f8d522631686270f8d521e39c9384a90b1e8c752c0df019a1ce4752543f920e1e5293ac6270e7d463e9439275231d40ee81d880aa5271184313929288d751e42355293a8c64a4a8f5ce15126d40ee46a8602a04b3b546ca846920753b5623384631b2501160228461005200642f985f108624094036806723d634242348ed4a3d7119c2318d06a04b01b40338d0d1dbe119476b42ff8b4224da022c06923d60bfc2338e73008a0bfc2af85fd287d0bfe02285fd067601b4035806905fe3feca438f1085ff01b40348e6f008a0bfc2fe833b00da521481294878ab62752a42c25323d701142fe806d00d2019c8f58dbb1a56157ca1fc33b13a947ae02285fd05fe0cec230943f23d65144a3194850ab21f1c96487cf1335521603680671b7d50fe39f85fd0676118406f80cd00da01a40338517290a361c693855b287e46a2a42c5fd067615644ea543f8fa6266a7c7c55b126d0bfe02285fd06761184036806900ce0bfc7c78d951a4236642318d9328c64294a3f8d4a9f1f17f419d806d00d23e3c8208f230ab650fa7c7c5fd06761184034846508ce3c9481e855f28c642947c7893685ff011417f83d101ba03349318300a907416c2349068a4bb1194233905e85ff17f423086350f8e037c06e80cd079e4974931870705fd518e06f80cd099a518c28b54818be610c2a28c06d00ce50de6df84631b69506e2318d86a7eb006499392318e021f1a8f5c0671b19468e0ad81bb03d9463e06e80cd060141360be941a9db317749fa4eb98052006421a870308613aae8269285203d3a9628b87030d9533ee3169092808b019c03680451a123b840348e6f08c2037c0668ea50c36)))) (q (q (ReplayFast.packedGroup 6 0x149499d50c184421bc49a250598592092a822c259268a200646d8848825b14ec09640019002000400792ae9ff30cfc1244fc5841209227dec6e90ca53ea631f86f70cdd1d6e3ad853e9f334e2436f4f938e4a4e1c3ca4f91878e4cd27c7c3cf1a513e36186837e9ecb03f405b4f4d840a4ff2556caad070e0e2c55d45658b22146c2b24e4b9c963d9270fca0d1412166c50c40298052387c7a64f858be2153a533ca670bc228327c1c7890f0e116a7bfc7870c7a1a827bcc10106013dde6aa8cf31a5e4af46884f73985a102462b416d823e05b27b6c06701ee43027b3c04f092a4fba798c49328293c4607b92ac9dfb082c1184ed58bd214942ea4eb98bc2442a755c649006d39661f692209ca70e0c1db4e478d12503a707c66900b208c414e94889bf33ea41298df89bfb07040ac8845123136de37c864b09521b726b6c2f90e020c02694c10503fa0be418089518bea24ee3e79230926709cc15447e18592091a3ecc08900ca15640e287e1282d125e08084968733020403f80d30042115a17fc6ef0ca508de3ba863927c61e42022c6ef2119001e9c2800707320114230806905fe119c2328f33046e37f44998eff0336057c3ec493388c20bfc233806908ca254479942ff80d2019c2308d2b08c63494a31948121460cec696855905fe4c744e942ff80d2019c17f8d2a91fb17ec0da48d5833624ea3ffc5c31a5118ce334823586160c8a003c0070c5e08d221fc5f70aa508d60228d6d02aa0e642328db7000e043411a846101ba01ac316861b0c4e23f40dd80f1087e3fe412987ff0c6510fe0228d6d02aa0e6423280070b1a0434271855f11d624dc8f588210b6624cc46a89410bfe10fc3ca48fd80d63ddc7ce88fd04a63e0a6b6c007008a08d4230894302a6383c31686271ad938fe0d380b29adb522c6b64e0f8f4635b26e0c13b1032447c0964db7a526001a6d8c5dd0a3a14fa6b6c0670c5e355221fc9010bba147421f4d3b8086526a66ec6650d951f8e3f1879493971c4c352493f8b9e0622498c1bb01ea2262491c3c5076923f606e88fc923f134439f48fd8f4645cca3a8627250d18ce0dd810d0c6644d441f81e903da066c1dc8e5322e638fa3ffc1bb01e203740668019046e18cc89a883f03d207b41288191077202cc058850b0602486c7dd463391d64a847559062887f21bc29f405d8a6a1daa003c04528d2001a014c19b0326383a003c04500ba055c1cc855d000e01b4034938d126d001e0ab855d08c60434230806d00d2019c49b85890c42385430380291a9e06ec09d8819104244d43fc889d107e10fc00340298052006411b94630c66517c218463380ce33740d68922800f24dc231846101be0374035806728a24c046b689330b362504003893f0cf652346db400781be033403386770d66112428b800707ce12cc69e8db1098633aa21fc06900da1624231846101b601ac03380290032030421f893f28821e1449985870b361d940f489410d4e06440c986af254e10d469d405d808a04341cc846100ce18cc3ff8d530376017421f843d09ba24fc49b813b1b82510440c8e5912661fe46d98407009624c469e84c319e101763198067008a1ffc48f8d5300d635c411a839911fa0c9c1968da700ba371a3ecd2b3124501760dd806b00ce35c402e92851b120ad407a80c91082037406d87d891fb247c0dd806700d635c4086846101ba033402e88fd1032272c89880ed01ea33c46c482371b660f8c0258d791b8e35f43a1829705f9272e03580671ae20ad416082c31b12369c6e483c524c11ffe319839900ce188c19d8eb91b8918ce03382350732011423080db019a054c6a989cb1b66371c3ff81fd0c6618ac3118555067637142af89bf080e102c4d989cd19cf1c0c84947ff8ffe42924e5c067008a054c4e58d52925b1d843b4835e846b01140338235125a339c0aa81571b31339e496839900d2019c69084671e4924b611a862f1df11f6690081ec846b019c11a806b1ad20e644968ed51b3a364c6cc83e30fb2208430d94931b351f660338235073224b476a8d990c5e019c11a804500d234840868d4b037604ec2ab87d8925b391c259804500ce08d4230823719ce010c0348d21021a24b46a587d9037634f42ab87fb226a04ea496c2350732019c31786231b320cec4964e47846a0e642308067005200642188e150fb218bc3118d99125b366c2ac89368fb3019c03482351a420e646a5947f126e36642af861b1b3508dea3180df019a133c28b87cf29021f1a11ac0730732119423380dd019a01b4035823528d640f47f1825104a63f14806919722e60a8431392c8846b1184014801928c608d411b942b0cd210cc265873f0f8e1f2c3654237a8c6037c06e80cd0e8645cc28b84cb259108d6230839901be0334036806b00520064a368fed04a6404c11a9045097a145c9a887370d4a24b211ac399008a01ac7f68253202609447e380691e520434036946d007a017404684dd07ce08d440c862f1f2223f40dd8e470472450a11ac0691e5201ac7f680dd019a01743ec8d79046e08d48039131052a06ec0e382f91f220f2c81c4eb98abe24da475c1c90abe04ea1ccc8eb13960e62752c2531ff9396601480191caf12f484d8e4da63210c24e5c46112a3518c852493b850e0272475c39912a201b4475862f290523ae4758398924f) (q (ReplayFast.packedGroup 6 0x305c632859714e129be6318a6f0b2e3052aeaca570b1e29daae9c58724e61602ae8c7791741573e0038968ab9b05f42ec55cb81a2033c1da55c987da116a9c9c5030a2a4e4aae3c1b500aa17d499381b4ab8b3ffc81582531b8d570e186958eab831f4cabfc1f90bea55fc0da4b898bba178c5c455bf8a22302a875c51b21d556f63b79498ab571034ad5557f8bea55fa978c60725e14e6e2c3939b0d064a2247ec4d311f956ee2fa85b312b618d40fb8f90ab7355ec14955b38f9e56caadbc369063d56d63e7924aab6717d43e355b191b623bc83a55af8efe1f2c2de910cab5b034c30955ab88163022ad4c409136d569e28684ff01cd56963c2876b1d57191c75555a3aa0600daad0c17d06fd567e20b8552ab3b0164219959b806a08c2a1fd43f0ca94bee2d692faab330164909559790ba2202acac2e304b9564e296864729e956463e8924aa87f237ca1f558f86d20c82ac6c369219d562e45b8db0a0df238c427906eab13032446885feaabb23ec430822105c255741c682e1212d561e05588fcab0b17ecabe5583881630f2a66c7c90f060d8ca6650ef8f0216d4877558182aa3c72abfc4d30f8d55f637f8438aaf7218c471556baad61c9247bc8f70e492006400825caaf30b9483a9577aad60ef27a9cf530e4955d607f81b4aae715d4a55467d847619f2284c4fd0a1148662fc817d243111be470889f08dd55c6946845eaadf524432d556d85ae0012ab5c7e5110955a617087bf212e218caaec3932aba0a2aab3c2e120dd55962969094aac70ba47c9556182360532aafc3932abb097c968555b85d22c72a69d4d30f7d1eae1b187aaaab30b8c39155578a5a1daaaaac2e31f25554e24c916eaaa3447c44b554f861a0d9c190554d86c6441aaa5c22f06455526a97954780ae06caaa2c34306f94cce1c1933306fd550e1748722aa830b94391553f884a19c2a9ec2090d4d54ee3e083deaa7318f4a5a530f8dfa4c3aa99c7852a6554de16b8244a96b1144a5a55358dfa52e2a99c4510d4d54c616383dcaa5f06bc0d980f9016954b600f803508614d7631e935caa570b8c145552985c20ef2011c0910046546aa93d51706f9549622b86a4aa471de43ba8b9eaa4307440d7551f858e547607d82fcaa370dfc1c080932a2d546604880930701545e18c831b006d545607280d305f9544e1be86d70ed55446095912103d1543e3e087a4aa1b07d41ee550b8d4e1a8ca84c4f908ad5236381948caa0f05a42e3550585921d1aa81c7870c921daaa80c7650ec2090435552d78eda4b5aa7fc76706f953f62008552a9f7422c3c754f98dfa18f4356866ca9ef1dd462b54f58f0a1daaa79c31307520df2a78c5eb0a4a53be02c8552a9db31ac2ef8c3c95b3177c56c54eb8de2235a7a8cf5111c153a60d482aca9cf17742f18c44a9cb17742f18c4a91bb237444154e380b210d2a70c40d2629537e110908ca9bb1e043b554db9bc2157c6f354bda97a2382a6cc5e311f5535e31c877521194bbe33a866f08564bba884c393221153563c3835ca9a722248be51d58a564752a68c5d10ed5533e082926905f1533635987a6904b04dc45c882502cd532e3c284510b01532602a80b8a4c317bc93043fd87f60ff2a63c10905f10e7e189839f06fd53168438290a98719cc33786bb08612f7602a80b295772f742f38abaa9830b7415454bf81fa02caa5ec8b70a8d52ee3bb8beaa97318f4356866ea96f14cc0c285d4a8eb1acca3a54b58f0a1a82a59c31326bd52c618983ab06f952be1be81d7031152b68648654a9571dfc35554a98f0a1aaaa53d0770a9d529607183b4a94717dc2148552a9430e54a29549f800e26b2a4dc2d103ae0ecaa4cc6e9290d142628480e6a317462c3c7549582ea06c2a49c545292322dc470548f8eca1d7c2c0548d883a3302a45c1d5022e0622a43c8d7290b24043ca54838d5e18f4a3a5481916e1512a3fc109060151d63bf86a0a8df00dc18d946d8a5e1daa983c52f028a4c1aa35d31512011e4e0928792a8d30bc415750e38816438aa33c6ab0d461adc22b546381ba00daa2fc41d0ce5514e1df8ac0a8a310ac1168672a8830734073513780c244daa15ca4108822912a02c87120e54ff637487bea7eb0ba499553ef88164e7a9f1c2c706014f0e480878ea77f001c4a74835906a0682001c2b700054a7e02c929ea4cf03b4933412d809604b26fec0f11bf91f6627187d891ab03d446a4d3b81da34ea71ec0ff0101388671e8e208b9b021c2e651f181e247c286bc1c921ad489615992248acb1ddc2b24f6d811e3db275cc38b1d7124ce37d8932a76b018ca4a4d7980c635e292ed25d29054e9e0e29404a48b17b4922538d89ca4efa9c4c109274d4e1e16593b4a6cb04449b253858212465a95dc0432575099615e8264a6a31384251490f89ba243a302c1cb0c0924160328904930317c44c052938bde4a4a7fcc2131ff124fe0ec893e9a7b010c69e5191859a464299ac7d128a54c7e0e7814aa5ef077c48e52f18bde4bc2951c11725454abe37e931ea0e303f483850b38f9642ca956c6f725ed05b60ec816c92b71f2c4ad52a783b24a9a847c2cf211d4a863ab85c6a52705f42eb526182fa48462ea87690705480627d91eb85a6039a8eec4f70ad64b023f3c7e720f546564588790a31f0824122454d8b5a15328c6c5b72217) (ReplayFast.packedGroup 6 0x5bc41488ccadcf191435156e589d21c5436e446b88d61e3ab71c4af0ba55b861b09106adbf0e2c46b56dd86c24a0ab6dc05920055b663e585bd0f495b5e38092e6a273073404881072271013637f870705f5005e1f2804d002d5b568878248ada71a4493c5687807a043c0c980f102de5a1c03b55719ff2117cab8803506960922b68c4e3282d5b3e081806703be204ab66c4dd07ce110ab65c47124595b2608781b902dd086613e82190db947c60df91f0ad8f045c49f480f807a203a1e6c3cd0f8d48360e4920cad8b03f427484c30166008425856c382be056473456c18c7e1b7ab5fc64525b55af624c86dcad770c1c19a56b981e2079c8ac8076a193432417f56b78de250fab5ac15502a63552b59c5e525ad5ac66b4867b1b295abe0348e76a7bb4f743c756ad860e0e5419a56ab86264b52b54c7010fa20bcc3a356a7a5b609cca7f52db8df64b6ab52c7010e6a0abab51c69d2c21235602188d4ad43054cb50569d8f025a72b39c5ef2ce5400637a9000abef02bcafb55cd8bde5732a28c70728a13db60ef8f6ca48b1be4922538988f64e2295dc0ed25753a6e2f48e9aabdb17bcaf6512982ae44a2898c06122614ad60de92b4a8fb0184a3e56a18376594a9dec089277953ae3b794eaa7a71dbc9e942f185e20bac073569f8bbe23e2b4ec5b30f495a6e1749096ad330c441905697820e4512792c21d0cb50efe1df87909d9b3b346cc81551e4951a60529468ad2b1b7c84786aaad27023c04a84d8ad2349746e35643828a161cb218584ad1f5864b12568d8ec21d8c09040238122024c06a80d724ae008a07bc0f701695a2e320841b0cd9000e0778002a8c7035ca31568982be054c68f49a78b3216844d3568790521fba34dc69b0ed53bfe37e863f23ce3bfab42c7870d4d4d960aa855f26c9587e216961ead0707341d85681862e0ec2b20d64117f959fe7f082511b2121f6321887cacfb00dc0bc951aaaaf1e24aab567b9f9a371c1288ffeac6308bcb1856799f1a0744999567786164d7aa1dc34d0ed53a6e30393369a973a6c6a5943b1a054486890812aacaf1ebc3d88bc2a8db106c2938552a0031c4c36f4fb18f0a51b277fd63d1dfd38ce0488093070521f637e887c9c4338848008e33050e3ec2801c0952cad3ece0bc81b29c47388c8018e43050a3efa711ce2305020a1c71c4e239c460a0c7d956758196035c17c567382f606cab38c6a52bb2431aaf6c17b2bd94f6629593d8aa4b5764a92566181ca5982b37c2c7059a1b7aa5cc63f0dfa52e438993a50dbd59b68f392acacd70b1c13e566980a601fab33c1d50295599602c866c93071bf43568982acc70b8412e55f5862257d2892c0e122494dee1c38b1aa6d34da4191521da43a4deab30c0d305f1597e2fa81f9036959761e38f8cacb701d46d9565983ae0ec2b2bc3ef006d59561f794c389d212c277fd2ad0dfa18fcb11887d803e00d4a61487b9dfe3a8c68681591ce51c36386887d10f5594e086813a9dff5944695815f1dfd59460a981551aa5593e7fb8db304a64072b26c3fb09614c2631f9308ac975594b1d5649871a0a22ab2d6252ac954a61c69528a023366480882531fd1591e37e95b2ab5b033cad656458a164c9ab21c4f708b105ce0b981af039e0482b20cbcb072a2e8ab1fd3d10ce5521e3b69486ac7b18fc37e92ad0dc6082cb11563b86164f62b1cc4af255958de3b3931082ef05dc2ea563584564c32affd5ff1da158ce1c4838d176158c6b108320ac5f1e1cb0c876aac5b04340dd8898ac570fb4b1055fd8dfa588c9565429abfa3574a148fa685130b84144562986ba589e08d876aac4b1e24a3656238dc61c5c13e5621861e0c4401b561f88365832b0cc3152c31467602b919cac3b0d043b5561b8ae615a43b5560b8a5657a2afed60b2bf94c2698486deac330c5c01b56178456580ab0ad0191b56094c7fa56139a5e157c6df561185ae091ab07d00920aa0db47b8560da2d20c8c1878036ac1709541278d68a8a70e541c39452ac133674809960784a63fb2b02c7890a5e0c5c3b554a78bf2529ab01c32506460c2c1b4560184560abaaffcf2d02aa369aafecfd528523602000c065000157ee2fa931cabf307441d955f78bf64aa2afac3b1035957a62f785d2a61318fc37d95e9261157ce5d08395179157a637d822b05521cc4af455f18232161aaf7c0a5036157b629985d4abd71ddc3ba8c88abd30ab415480a52bcf0b3418052118dd63a5a520c63f0df609cc36f8a412bce05f42f7921107020b640ef9256abcf579c520863f0df609cc37180950dbe02bc2fd8ce728a243b425482ad059a1cd41128301019a041401b81790361579e31f86fb04e61b7c37184f509620fbc1158672abcb214441d525187424942af1c6fb2bc317d49644be5814a0bc41554a4184e608ac18692d1063e0f144994a3f94f61674611458f947e57842ce858f148128fe5f28bcd0b2e28faa76d4e529d9578651e8593179d29962cd8a649447288c2cd859f143d288e59785a11445577e5a8859f1459576eaed859b2bbb167c52c55db982e29962d08a70949f576c527859b0b422992527d5db182e167c52755db8b22165460b4b47968e16442cf8a24968f2d1c2cc8a22abb31e1435155d5861a0c82537ca6f2bb25752aebd5d72bb229642c78a78abb316742c98c1aabaf))) (q (ReplayFast.packedGroup 6 0x5940dc96b887af06ec0ac96b886af38540f183570c3629dc6868e8519ea056c684847114110d5e70a85f10c6a343c2db85491cb22b2c684855f19ea599c67b8ed5276233fc566426183c603b484e80972cbe385408987d3077217c41309667281216342dc85490c360d5c52e81eb07ae20ec67a8d0f1196138c2af860287af0d5c01d80652cce11840768087077207ac41e883b0ff2027413f83d7141e056473a84e31cce11ac45043d780ca599c2308e5901da021c21e8e79114211ac1eb8eac88d70f5c73b4357acce118472c84011a1239bc7708159141e28642b0846a84c338542308e5901da427404b965f0226021c1dc85f10cba06e40f5883f107a20ec41487f911960d5c684803b013e02741308ed51dc2426c76e84df22e9098613f84b300be06e42f8861b09da29dc2a793191dbe39bcb26816526fa044476e8a1106d6127424d87db114207fc13082b104fa3af21abc3b901da044c2f8909d1c2a19740dc81eb107a228c04b965f06ae23b430d8a771d0923b676a8d0f2136138c685877d87ce170c2514357944a0ee407681130be2427470a81e30cba06e40f5883b119620f43fc8829107e44d423080972cbe1f4c01d809f013a3a0431a8ed50b72426c3be88ed06ae076c66e814b021605ba476c1b91cea39c427191748efb1bcc23381b926fa04446fe81590f620e240b788ed0efa28642ef92d69d03385430d84ed03be3baa512c065077203b408985f1213a385432e81b903d620f4414883b08c2025cb2f80871d023a0c512861b2632426c74284671da23b9473984dd26fa37f41cb88a09d0b343467a815b0aba283a741ce77022205bc2e0909b19ba186c68884671dd93a0608985f1213a385432e8461012e597c53b8ed5144a426c66e8afa99ff170c6854cdd9dde170c7744a779c2a17c430d81dd0a9e14a40a54a2580ca0ee40768113037207ac41e87f9107642740f180870fa617c431a8ed50b72426c53b8d0f1dce00ec26e809d144a228253bc065077203b40dc81eb1076021c27188a1056229dc68282c1058a0af467e8d1319fe0844345824694ef0ee407681b903d620f43fc803b013a289613f83d78562078c1eb8cdd07b90f5e0f1938507ad19762308e59012e597c076808703c61f4c1dc8cf71d12017c2338e8d1d22186c74781bf09c607ac41d88a10cba0d5c7428e8107b51976b888e5f0abe283a089c1e30fa606440ca819b2346118470a8e591d06044ca048e8d08ce3a22089ce832346118470a8e59259e0e4c0ca819b0fa60ee42f8858d0b72152430d8a251d123a3c0df84e31d220d5c72f855f02250d5e03481db2dea052c1a28353069e0d5c1d2802b003a00ccb1495a70cba10ca512c19b2cce289452ec1bf037639d2512d66708c239640c8819b1cf2289473a84e31cdd289623084db2e42075c72c819b032203b41dc815903da20fc89a8ec714ee3aa42e988ed097a0fbc0858a5d253e061c04d893314493b1e77784e31dc539e6b3384611cb2399c73c8ead1d53075c53b85d3097a13a41f79721253e3aa2756ceef0abe3b8a754cead0abe3b0c12a8ea89d5b3b1c12a8eac9cf3075c2308e7714ee174c25e84e907de5c8494f8e6904aa398a733c1d72cce017c230839301da021c1dc81131cea39dc53b85c10ba617fc27488d12e42032473482b30572399c36c8e7894ef06243e3801d00661334a2c411380be03b4043815903da29dc41f883b226a228409d813f0472044c3bc878f0fd20cd2741d1a308c2385472c81e301da42749678191032a066c3e983b91a1233dcb3381d719ea06eca04861b1a1e138c2af903b1d0607b441f883b226a232c09d85ff02165c9e2e08188a077118472c8d090c36343c2718065010e0f14a448d0120760acc15c8cff0da2344aa04c5f128115c8e10b90e8a59f078c3e992cf07b5502631a92a70a9d4b3e84e8191234611840f187d30be25c8c31a854928124b3c943972101c613a42e9970f03114b3e3e992ceae4b1a143b55409832a066c076809703c63a3c67b93b11c123a2c03a940899bb498c66e9286a813017c0df83b903da20ec9dd8e81856e0b0415e8e811cfa39fc0849409250d5c8e3e981e30be2468c23084ed07ba5c863e384cd2e3f498cb8ec1090a2d5c6e2388e58ae3300ec03b51a38fa617c48d187c6ae2b1bb43748b32a347468c7c285b7099a1becb8a4b798ef21ddc5bc53f1819e038c28b51a383c603b484e8e15033606540c880970fa60ee42f885490a5218d49538cf71d1a00ec0b280770fe621048d181ed27e206dc0a5571782360542b8acb390136302ab86c01d2e195c3e019801d0df21bdc2194371860e0dc2741d70f2cce3a0ab89d1b325a15b0e0ee814ead135b0cb448d00ae23397c0ac8cf6ae1f078c6a55121821a4482b86c033086544860dd81530336010c89081ecae17054c6ed57099fca0cb481a529182064a42b83c6fb2bf55c1610882cf04895c0eb6a824b023603840a4570185920c02b7fc1cf035d599e08b9666adfb053c0a680cf003a01f2b7dc4f107ea117a48bc2cd234e42a2245c48b122d5b0637b96c0adf3139c38852c389564b0ab7bc2d704955bd60ed814eade7182427485d2ade3167cb59569d8f965a72b77c5e5024a151a99cc36326714f56374876f27aa1d2c3a494acaddb13cc25856eb8ed21d8c2c256e98bfe) (q (ReplayFast.packedGroup 6 0x376abb2d7052ec70d0c6ed5761822e4edabafc24f04a637a46e9913d19b15b3e26e8de3012a5b3abaec2551ba55cde16c9736aeb706dcbad8dd123c6045c0a78dcf038637741e395cb1f215d6e0dc92a31b9d5d669408de8a6fb19ec1f184e5089147168e2858aa327500c8c9937ca7db1a1c9f6575788ea391abaac0a503695d4e51397518de6297aba7c6f10dde2d124b3c6ef1441127624e89669f9b09547e6574d97ee2f1c1ca8b9eae972e6c5f9839517895d262b785670ed55d1e5958b0f072a2c6aba2c5750af6443a8cdca35233629228aacac1173539860ae816302ca39826fbc0f122a937c66f88285050237da6f8cdf105063c1aba1c7890b0905de2f78176aa23022ca88574180b210dab9fd3cf27960ab2b9ec77f2dcf1c4cb73573b913251f4b9ac01308853f1e7e38fed04a2367295ed0592e0a19727bbc38303ae0df221ece45087a33ca717cebb1efa3ddc7178253257938beb9a8e2e9efb3df46aa5739a522358ab9bc7670dae394a75dcec91a22094c75d52bd9c8a4af478f5735a57a3c52b99c24706bd2b96b998ae50b3a2b2ab99c5970b262b22b98c53b08c62932b97cb91177e0e545f4572d97822e5c1ca8bea85231bcc148572b8dea59bc38b874695572f6c1c7838715555ca63d88bb8833b06747e74b2d8dde2cb2b8fc38d071e2a3a041c10101055c4608080808b93479c2174357898a17241ab56bb8bca179c61b56b98a4653d2b56c4710cd95a5e430828ea6e3023c0489370ad1f146c2c88540aaf71c0cabd56298a3a04942a055f18dfa29763e7933e805300a452e557b8bee109cb4952ff8be216dc97f55138b6e3e12a88c2bd226150362f487c6a7231bec7d253398e0e424a92ac0950126503279fc7630ece1a824f2c6e91aee2792749c6ed272139ee0aa8eca9bdb37b473d4e119c223cfc0cc8e929c2717d477843b381ae03541d94e0d8f064ce26acc09301224952672c1991c2523b670688ec99c33564a888ce105023392a88c283050a356aa68c5e90bb10ece8df83b29c07036406b80950126380aa60c19503d148163229684a37f024c04892049aeb24148df93a69ab3338c6ac82871ae94bbe38192eea8b31d8c18f54358e0619b2a04c70108714ec69d8826f2a4d501629284170c5a4cea9d8c037030a546a9cfc6e90e45449e14b91268cb31bc4149957b0cb14b3e27a9208a42b04340e4813a827b043409e51c18dd24e7a8d1c895117945d63a186caa24305f41cf503ba3825b32800c4c301fa13a428b4fad83f218d27a7c7f91a793d2607e84cf1b593d160e396529ddf18e47a14c3f8dd21bac61f43bf8ef20efa539c59f14e53bae3c3835e9dd35764a5484510d953b9e37d8ee58c8a1b7a770c27304f608c233ec77b0cf93b76b7b90590e8d3b1e1bd92a72a253af6a0288809d5b0e1c1ca9073077a097ca604ea9872a3a8e3d88387212d3a46af895d29d1f0b54889824504260c7a746c56b218d3a2616a800486bb0d641ae81db2c524f6c0a54e85843a433a741c01f24293a061c683bc9cfb0c3c18f49158e0a08ac48a4e798e0a19ba73ad68f006d39c67a9865a9cdf12ac9494e678a56593272fc23b2d75358e72f94351ac5397e72f825304a23f0272fcfad04aa3f7a72cc1c10372345a70dc24f1ae5385e29292c29c1704340dd95109c0f17a42fa818881ef013c07b4e0180aa4c9a6fed4d10705366e3bc8790927f1bec139838106fa1d9c08e893f0dc519763229000893b366c24e865c9b871c0c33a454d8a4615326dec713256d36e604982d32d2d366e0cd865c990f066c0c98e0098ef321c541859318ed129e25383fe8fb303d43ec4d978aba5a826bfc77b04765ab26bdc4eb08b91fae83983950fd5350e2fb85549a6f102417f4d1d820e18d2685c7710bca235a67fccff0332064c70d4cff9c16066c7a448ed91da37823ffc7ff1ba933de9108cdd804201f252ecde51d1a06547514a259d0e065474f48ed9d42065474447ff9cfa065474a465d9c2e064c703449d83323d12235c19b03323d3a21ec2531c5d00fe01f807687af0f5c0b281591e390f5e68f815b1b11098612582470696443a10bc02f086507be01d809c83d7044409d412f842e09f2089d09d03c61f4c2f8826103de0584089863514ee21ea089c61b0a9216dc13081ef01da427408980972cbe010c29b83b922420f5c0f18e15010e1f4c2f88e59025e34b46938d4b037e019427181eb107a20ec41487f91142027c04e84b308d6345421e849d1a3a158469182c5056e34c4b4484ef2e4115860eb83792531127615e82831a460f14b44446b9a5a05a4b6493b10ffd04be2db8e151cb2152413080ed213a044c02183b907ae021cb3393b1025e06e40f5883d107620a43fc96c923de027c04e849d0ac20194450846b1b2e170c6cd45619b7a170c6dc449d8936370c2718db888d709fc1b582b104c611ac6bf85c31af511ae13e8031042e0d340a6412f81da427470a966704c20f5c0218113077214dc6a18d37037e07ac41f8811025e042c1b0814c83df03b40898261008614dc1dc81ee887b13a43e3971f0da6347c1418d1c87af14dc1dc80ed04c2010c089815f03df07bc41f881102610d5e279917684c31f4c84e8113012e597c0f1826106ae17c401d83d70c6a16dc56b43d787720f5c0f187d30c3629dca048e731cbe) (ReplayFast.packedGroup 6 0xac40189783048a117c6f581d31bc25e0c085802b007e0c9c18b97970cee1a5438c869b2c4a046c2998dcd0c26379c86b8de30db20aec6eb5797af060ac4bcac031048d117ebc182b10062091416297971bb9074ebc1979503a60c5cbc18033058a0af46f58dd70d3a1b5cb12845eaf2f5d8cbc15795af060ac4bc4c03104894e9e9d38de28d371a5434d54d1a9a214cc3095783804a375415ac2c31bd600fc27782b485775e2415d8dd4aee3052c6e6576588f64882badc6c31bd1540618a95012a055d16161855f0cf65e0ab51c4e509c237846f1809511e9460e6ee81cb1bce37740e38dcd0386373c08b803f2eb60d040a5837d0c0e0ec2387c7ed112a1fbc230928508f6121c2488ddd1bc2377c6f282c107c61c3c6eb82051af2042c8c182cd1bd6139433d8444a3071c3c6eb92851bba1d0c3f988410fda214401f9173270a42ac1dc827f1ba2460c1328165037a0dac6e7977503cd1c3e163870ea8770c5c08d943aa8430b649ddc03f124549fe16691449f1f0f8c27284630cee111444e87f5008248fc6e88f8f1baa44cc929d75f1bb13e3e02083e309ca118c33b8445113a1fd48a080650b1a3e3c6ec80f304aa01dc6e9938b225e0d246ee97052eb646dc6eb4f8f88c6010491f8dd1007e0b247c7523f81e2059403b513388761c24bb58cd91baa1a941288ddb1ba64ebc887c2a12149246e15f82668737040c04043318fbe3d3201fc03f1bd1084e24a80cf01c21d0c17e917323be4fc20dbc4e30662378201fc03f0426336201fc03f1baa37a40db8ddd1bb64a148c3433189ce137c6f5923f1bc506de6f4803f1baa06dc07082c1073637340ea81dd039e373c6f38dd1011203c4198891b1bb2443c899803f1baa018c0db93bb1142378c27384e31bd6378423d923f87ea391a887c3b922e5246e01f9382866300fc6ea8de90662443c6f5891b230f094c6ec491b8e5e12449f880cf24d61fae383948887370e6c887815912350e6e01f8dd5065a37a40db80e10736461c09f8dcf03b2094c6f382511bb2156c6e993851bca0a84a44439b807e375419682c11bd206dc070881f10f2094c6ec839b22e51c3e14a9384888f0e1c3f5435181ea03cc6e8976b19b1074ebb18ddc807f033c0708351007e50840e9976e86a3074c6e680cf01c20d4466c90b9003e5d9c122435183a6373407083311bd6376c91f8349231d074e070870f064e0d4466c803f0662056403a8deb1ba248fc0e681d304124f149b68de72d4619dc6f0920d0abe138c410889d088d1c3e06780e1048a007c104870f21723364198923f1bd51c3e0708245003e033c85c803e86a337a4109c0cf24fd050e2728dea807f038466c8de9007e4f141258dd304aa5dc46ec8dcd2e8a45ca01fcde919b2017c0db80cf01c219dc34586910d1e37ac6f084e5007e37340ed81d5039e37746e78dd1058a022407892b1100620246ef914b11a61c3c38f8143048a5c140ff8dd704ca09fc17182fd1bb1050e06d80d504825dc41a8814326c6374a01fcde90d1637ac3488de109ca336492982131bce077c0e9803ea4a7336406780e1048a5c141048dd304aa3764929974599b2376c12a8dd9079e0f1401fc03f1ba1084e6f0855f1bd619dc0db8327027e208444e8213089201cc007801322620b1415f97651bb948fe6e982551bd248fc6ec46038ab25b4430188d111350cc6198910f9bca4e2c0b281cf1ba10cc6198891b8c5e3742198cde901c205646e68ddb066237541a4824b2f0e09143478569221d0cc607183311bd205646e680f1036e017c0ed8ddd058a07546e780891012234c0ee8de712365be2a3ec5f10aa5246e33b867b12363782198c4e70662379c0ee938a8663139427384e11bc2379c6f184791d19084e2af8446807f37a466c80f11bba06dc06780e100be0cc4193918f048a5c141258ddb1ba6007c01a82150426375c33b86910d1e1a2c12a876b1bc237ac6ec84e5236e4ac43f88ddf007e11842338de50a9245cc3a1843107a2421417e43319bd233640788ddd01c603841988dd304aa37646ed923f1bd60b14a3e8de10d22091c9e795711bae155cba2808b1bce139c89b523f819e1a2c93593cf247d51f60db82c509ca51f42af8de703b2373c9b68089226151f6a3e913701165e4e0078dd7089219dc9e743319bd233640788ddd01c20824a0593c51bc21a2c6f582c509ca0cc46e781d91bce157c4a29136af230a5417e4331822202240db80e106615e3e1938244af1b42e466c445f89f2117abc5c1091bb15d96bb28dd6af130acc15f8dd91bd6042427791acaf0f0914018814caed75dac6f453c78cee0b3c6eb82c91bb20b5c6f5806105624f1c388c8d30e2150e60e38061065a00348a191531086004411e400d80160034a1c578585620b241658dd51bba08141969783847a2074a0157818776228441d880910f20c9c1a492b923ea37341b58dcf02b244c46fb810b2ee90d4e0dd81bd1b9a0d4c6ee577f8232589aa68c1df0db25344309577d80ce0404073577b88ce5de630d8de4aeef0dacbbac191030d5dce0de82b7114146de04582bd22850ad615a82bb1bb246dc6eb509987ea4262bb8c2511bb60d246ea536387e64d8abb7cddb06923732bb6c0d101a61c72108c211041248fab67c4e32d9e379abb5c0ff24fd5da61e78ddaa177014c85d57678692))))) (q (q (q (ReplayFast.packedGroup 6 0x1c46f5867b0236018c6e681c90abe074c085869f001a454a0b8d75f1bb20ca46f080711bd619ec08d803f064e248c6ed411b865237840318dcd02160b1c1658dd71bba0cb41c2920c80e35d7c6ec80631b9a07241948de10abe00546e781d3021600fc166832f0236454c0388327065a37446ee83cb020a0eb40bc81fc8237022c0468dd70db2378a038d75f1bb20b3419780631b9a07241948de10abe074c085889922a65c2c193832d2842377200ac071002a37ac012802b007e0b348d5801509de37aa038c0151bd613bc6ec80631b9a046c6ea8171065a3774193807102d200cc00e8025005600fc10080631b9a00fc0b4968d002a37ac6ec807102e20c9c08d8dd5065a37742518de706a207040e9808900c20fac4018829021600fc1db86d906d64e9a251c02b004a00cc00e80312e6e0edca8b946f29a20e0a1f5c0631b9a046c6ea8171065a37741938dd900e200546f5816906523784019801d004a00ac01f84dd1bc61b64100c3b72a2e394a0b8cdd900e2046c6ea83291bc205c46ee82012d9e0fa2100cdd906a2018c6e681c101120ca46f081d30216454c2af820082e301c41a880151bd6046c6ea80631b9a070404483291bc201840e98025005600fc0b88803121a180445185570abe375c6f383eb01ce1b646f183e709461704ad64171804a00ac01f84db01ce040c1f4407186a200546f5811b1baa018c0b4968d1b9a07041948de1021600fc07282d905a637746eb832d06da01c4300817109c617046f386130a5e456a00ac11b1baa494c00a83291bc2046c6ea867b00c6373416382cb1bae37741029785065a5d14100c55d2ef2379a00ac3291bc2046c6ea867b00c637340858025005600fc3be801501d20d4434f80e71bb20cb427684e91bba376c6f38de3078a480c6ba40158236375492980631b9a046c6ea80151bb60cb46ee877d277500561948de109ca018c6e681c103a60224030880b113a20243ef811b1baa19ec0859131047a5d7c00a82011bb211146e9846100ea42b466c477d86523784272811b1baa19ec0318dcd038202240e9810b004a00ac01f83270d3e454c2af975f0efa379a34fc3291bc2018c6e6810b004a00ac01f80e901ce13b42748de721ae378a08dc0310d3e046c1a887e11bb1046e0b4869f0fba00c440e82cf05aa0b246eb8ddd1bb2046c300481d8d3e5e523eec3291bc2018c012802b006200fc26d84e509c637ac6f382d7049a039c18b81210a6614bcad6469f80621a7c16a976304891a7e03181692d1a00c46f4869f06a237648b582c9250245cc18b835b19b20f3c0788dd08efb206c6ec469f80c6373433b8de90d1637ac03083291bc213940e081d301121c444044601865237840318dcd0112070408581d322a615746f2855f1bce01841b692b50c3e3742194c0631b9a0ca43008dd51bb60cb46ee877d19b20c9c01f869f0fba248c6ec47dd8efa0fa234fc2cb230d1806300869e8efb11f400e807e8c0b018c6e68025005600fc302469f806613ac34f4605a49a04246ee91ad065a3752194c4eb003a117c194807f19b10ca61948dd90066117c22c82531baa18063488de88653018c6e6810b00660ca416482cb058e37546ee8dd708be115c22c85570cee4fcc1c2c81d1e990ca6015803f11e909a616480312f1d09968a9811b864e0922038c82f10f22164102832d04ca0b848fa40638652018c6f582d71baa007406882cd1bb2094cbc640638c020ca408b8dcf0112046c08c81d30c0a3764164826900e25d6466c8de900c643446f040639baa018c272880301e244cc6e8407184d20ca43028dd90592375403181171b9e0b2c6ee82c71bae0db408c83850c0202240e990df10061df46f0867b2eb233640388a388efb0ca407280330d3f117c22c4269822e373c19486051bb20b2c6ee82c71bae0db41648dd5040a074c8a582688c0b5d7c6ea80310232046c6f48ddb0692092434797248c030ca407281171b9e009401581b9038637446ee976b270e0b5466c93831bb1117e23d8de886530ca46ee845f1baa5d7c6ec85099bb64a146f443eb89b613e427d84f51bc2379c3be8de28653117c6ea8063022e373c04481d303860ca419783eb09b613e427d84f5101637846f38de311521df21f5c329023604641f593ed1bd10fae194802b004a00fc07385150e390fa61298cd8865f0094015803f01d24512194c1171b9e070c22f8dd503a60094015803f1bd60ca407480e709d613b46f08de70cf60cbc47396f8865f13b46f384e91bc6170c0608600865337ac08b8dcf0386117c6ea80630112074c6568caf0d3e437c40480c922861f7c468914111a6155c2848de10cf64df49c684491bbe118400a83eb07d208f419783292cd2376c3ee8cd911fe119c03a878f1bca37a43d18a828a13155c08b8dcf00660094015803f0afa379c30285c10b86378c9448509214d234e08b8dcf0112074c0e1845f1baa018c86f880911a600cc93d8de72df619ec6f097651bd15bee0e996f8a4f7437c019927b1bc2376cb61845f1baa19ec03181171b9e02240e981c310121f7c08d8119003a0c9c1a68f4d047a1dac6eb82012ebe374c6ec863f1dc24e9286fc119022e139c27284e11bce37846f190df2df51a7e01f869f0f0a1e1c0a7469f8236046434ac6450ed5117ebb3978885771a5c34f876a83a7) (q (ReplayFast.packedGroup 6 0x9a466c805f007e44ec6f1808d009a378426e83e704aa05046e98ddb1bd64f14897918f06920ae433b8ddd1b9a071c8a19141088a2414bbd8de6809b01ac01f84eb01ce00bc6f4869108f64a22012cdd9007e37a401284eb04223754100874308f601c49c4804d05f609a466c82511ba64c7411586ca84230b2434893e6840337a43a1802509d611ec0a08deb007e01b48d98dd7057e01c49c484b3065e0cc426084cd1bc6377c27083e509421c444534025865e37a46f0821102821d0c6f58201004a145c0388355096613941348cd9066213042668de31bbe119425091b508890d561f383e31bc60fa46ef4025890e377c1f1826919b2121c6ef80410922379423084e5088a22743fa8024856b145c0388707259108066f4874304025c046ea42019bd21d0c1088de104d2336415a8de307d2377c2328de11bd208443a182b51bc60fa46ef83e3028237ac272832f04d2336402f8445228214241aa83011bba374416380f104010fa62438385897a145a1aacde90e8609a466c825105f6443c6e942b59bc205046f584e51bd21d0c197826919b20f9c15a80f11ba20d54222889722960c0417d82c704fe375c102891a86ab09a466c84670c5e379215ac08d028237ac1618de109ca37a43a1826919b2017c284830105f6376c163827f2306375c4048205228d0a661639790849b0b1ca1842119bc237a4072821122e60cbc1268dd504d23364bb48dd101e2136c07280df01b2017c000803f0282206c27482b51bd6379c6f181bf011a450c8a093c1120a155cbb8424d85320bcc3e28de92e7e1a2c126429981ca465c6f4421181ca37a410882fd2cc21cec198421181ca37a41348cd906aa1cec6b682990542375c6e982511baa376c85583c51ba23774006821122d50d560728de90f8e1d041808331a50e376a197c32f1baa19dc6f4833106a637ac33d8de108be4cb43a19389213e13ac17d807125510d4e39895e6866337a43a1832f1baa19dc6f4833124d60bf46f580e50cf6378493c845f0d8a4cb49c480710e061362012d23f00490cc61978dd505d619dc6f4803f028237ac33d8de109d623d423d802f08b10cbe33b8de905924f2c9e790590e8645cc17e82ad0e0a1b14bad849106c90ca602990b884d306dc6f442658652061a0dbc495073500366ed81b71bb20b2415e808b04ca0d4c078832700d600fc1a48dcd001a44dca88936d0122474c47a94da801b0424164803f09b65a8c8d6800d1bd506de15e808b04ca0d4c078832700d6017c000803f04aa376c6f48dd306925e041048dcd09b609a41988077036e377c02c832e8663136c0358001007201046ef832fa0065b4c6f184dd1bc109a61dd87ed04d221dc194c36b257106de230846508d206dc6f08de51bce1a449aa4269800200fc3f687f310ee21048fa8df72eea373a132c1592edd098627282b906a209846eb808b00c63794233912f1f8a37741a48dcd271615740e3973a84c34f3c031424d8212191407284e905fa4adc14c86e48403375c0de91b683a7052c0a485690ae658720a0c1d3020633640a08dd91bd213bc397938301a21a2c38e41d3828237646f484ef007e018c16b868b27cd05c61f69756828337a439784ef02120b340a081710a2e01c46ed810922e64a1c38382fc82e31a2c6ea928119b2118424884871bca377c0208ddb23223744078923f0e1e09446e941419bd21cbc08dc4ef215101c62f98516804b5da46e840158df60aba007c10924fd0036000802d003600bc04a8de31bd213746f0868908f65042000c03f0056009401983291bc200546e7800109b6139427184dd1bd6379c6f185cf0962569c28282d7059a37546ec839b07d100060068de7001e0002031d75f1ba9003e038800f1baa0ca46f080631b9a074c0a081711bd619eca1c811b1bb905060728071001e37540068de7065237840318dcd021602f41a88dd90c0a0b3416381411bd6375c40f867b066105c6038800f1baa018c6e681d302160b641698ddd1bae071c19691c280e300346f383291bc2018c0388dcc82370b2c929400f801e046c1648dd906a2018c6e682d51bba071c9e3411b801a379c00782cf1bae022c0e982c91bb20d440318dcd00c20b546ee81c7101622a408d80e5021600c401f91bd04c9046e00a8dcf065237842e085cf121e378a007c00d1bce000600783291bc2018c6e68025005600fc95f84ed1ba2039c0dd810319b2056400080718aba5de2000c00d1bce00546e783291bc2018c6e681d302162264000808d08ca378c6ef85cf2135003e012802b007e03a4409400d806200346ea807105aa5e3c0068dd500e20b540318dcd03920ca46f0855f002a373c08f811d03a6042c018920d1042227408d9153011602340078dd71bc6112433b824d0db60d543b5411b806205c2038c00d1baa00c4038811b06a2376416481718d3e19dc123411b9bba046c1948de10216018c6e68071241a208444e9135001a37540e4855f002a373c08e806103a600c48a991b7001e375c22482cf0cee093498289d682370ca46f0810b00c63734038920d1042227489a800d1baa07242af806103a6046c8a991b72f25046e00a8dcf023e0d446ec82c904c219dc34f4071801a37541348dd906a20c9c0318dcd039200c412493c7048900360318dcd001a0cb40b88ddc801b5d7c6ec83291bc2) (ReplayFast.packedGroup 6 0xa1e1438df11be9464631e94f4a30f5c1412582d506f9460e16582fd019e4d228bdcf751e1e05646b4436d9fa20db47f05171ae0a4b441c182d503ae0ed28adc3af201545661b19282a2a71994362483182d60e2c0f283951d7220c41b8514d863e1d8c3d4514785d2404a8a2c7690a4e14a484a8322a26f18e417f51338616592a898c6f92125443e37b963ea1bf0cbc3b292c28e6b06ec0f4472b8e6a1cac3e350d782c2482a85cc15f2d0d2aa634596f695172aa4546838715152aa61c68389155142ae036962a9e2f3b149c08d0c9e0b061c0c681d90ba5018e2708062850f025c6f88f05050e3c5a802d28d08ad3ed606892689f1f00c401a952d25de10d27b0c7b12dbd230635d866e8183168c45e88c1112a20fc22180c7018207a2766c4e30ab2110c735d1a30b4538ee44b87ef0886030403b4e25872a2f6a098c53b026137de26f85fe9bd711a48f89159247d37a6087880e9bcf01540d94de591f21d44329460d8c1a378e27585889bc31bec9a14ddf861659dcad14ddda5c608ac3024ddb862205326ecd28d08b5375e1158dd58f8a587cb1f4dd3a43e1e9a6e8c5330a6242526e7c7cf265d3736b10876a9aeb182c0bb4d6d8df25192690d4fb0cb5336637493ee995f00d413e82d31b6d32b6326832e950700c400e823080a3014403f4a39ab7219524edc7b107164b5a491c6fb04e60ab248cc5f72af9243e37f87cf21052436117930c920b1ae437a92af00b249ba473c39503ca0efa469c6f51b7a1974853941e91a31e441749180914f1c4cb5f47178e2e4902338d3d10ce10bfe20682fe913f1d4484648798c7a1ac4a9f48778c8a008400f86ab048a5c140728f9890271d343a485e525d511b6409877917320c2c23683228d5b088437882e10caa50fc4718889109e45f40b2825c88db1dcc3bb8c810ef22e643ba8c910d5a323c1858a7b10f208743a5878d114e227c3228ee90d561ad421d8c230b4201d4236840b11a221da236c46d0cad227e32295d888db238444f846c914f1dd46488a7b0c8a323c10e877917321dd464882410616277c3bb8c8113b61d2c9ed962518d600dc2cf82292d6e2d5a43cc6472aad1ab63ba8c910ef22e643bb8c810ee621e41198a7b114e1ab43588c931846168403a8795120e213412d825905d20874b6e8bec914f18f453d89df13b61a8448a845116ae308c2d080751036324c171879522fe096a43cc775192218f43bb8c810ee61aacaec843b08a6114461188a710f2100453d85a100ea51e43ca48798eea32443568c9318461de45cc877719021e34a3b88790dce5b74ab18bec914f277c3bc8b9913b60c2c453909490f3166c43c88d18a4631aa453c775192218f43bc8b990eee589464048798b1a166c99d8c6a90ef10042058c6b0b564cea42cc451284920be2888c2290271dd464888130e26324a40ec5071895206e185863d2c9654d2409c7090ef22e64185877719021dd4648864527b631ac883877917320c2c1b08bed14f60ba42cf8795120e1f9439186ed0dd22d5c9888c8e901755dc391480984524c323eec5e50fb91f862f28acc8fbb0494975477d812a13cc9d541418282391471282811c751d0618996808e233b343888e6b02c63482388c15d02ae340a387d6110dbd1b06322863f0d811a7e38087070a2d1a3e1c886f30136179ca6246058e0a19ca300c7092d8115ce36596708ad31ad4b5445098b22111226cc7630ec25184251c32308bf100479244498df63b9c15487091ec1111628d840d0bc614fa1f5c38d29d50d5600e952e86a31bec13986e2866353c4986432f895649c2167c229064509a601b9077082e5182132c7c30f821364130c0fd016108fe3b3875f06b1084616c93b2828703ec02a80b5229a17ec8b892e705f905060a09005050a3f020a0c28705063ed209cc7c30369018e1f284a0809b1c7427a86e2807f1294006c6f9256d0006000804d1bb20ae40a08dea800301346ec826919b2094c6ea804d1bb200041348cd92eba082400680d1048e37a4a05868b02863782000c001007e3754bb1800d04d233648898dd304aa5e2a026c109001900fe006826900c63362000c00d2f1600041348cd904aa094c01f8dd30412375201fc00d01a209a466c8253048a3752000cddd001a5e2c10880891b9e002c193804d1b9a071c006826919b2000401f81071ba205641dd813922f6207c0c8887904c90846193804d1b9a071c00680e904d2336402f88a1228620ec89a804d1b9a071c00680e904d2336402f8001007e041c0848dd11bb224641dd92b51b9e5ddc6fb406384a65e2a026c00d021237640318001007e5d9c0a4402587da115a006c02500c6013416b8deb004a09a466c800d04aa374c6f48ddb08f612442438de11bca377c7c78260801b37a4012800d1bc21a448dd928907f208447e295571ff2376a108c2692eba33620e9d54d0d8d00361348cd903a600940068fc52eb900361348cd903a6013416b8deb059e375c16a8ddd004a00346e882551ba6376c317826083a7013416b8deb059e375c04582d51bba0ac407280d700d600943478685047e08446f1832f1bbe0f8c0e9432f8cba0fa2108cdeb1bae022c1f381d38cee13941a8826919b2017c000803f04aa374c6ed82011bbe11947c784451bca45040e99143038e3732100c31d26c50136035802506a2))) (q (ReplayFast.packedGroup 6 0x388e034806710f53386035806926fe3c724b4cd491dee05747c3494f928601ac4a7815d1f7e09447ee494f80d601a478382511e190a1e6708e2302ba0a1a2ffc94301ba03340358067129e0be475d85ff129e001c4ce82e905c225a42888974a1cf439c2dc87611f09253ebb8894f0e025dd406e80db1a52250c03480672ed2522443d5775933a250c0f297710e0256cc28893be929f5dc43808943000e267403580670a2242947be81e52b66253abb8c94301ba0334035806706021bec75d8ed9214a3df276cc06900ce054c0af8d2e919f3df40cd843c8bff01a40338d8d02aa3c7a2a1c5c10961147e76c85ff119e450492184430a3e150abb7c5c102dd3c262488f08aed71da42a953978c0e4e5abb4c06900ce3984bb3cd1702ae33e2bb1c6fb0f8d5d7e035806704aa093c6b8569f8f5e5a7a4abc5e70bbe255abaec0af0e0e0ababadc0bd00ed3b0e03680691d8a39a42ae8ec2a1931bbc31c90c8aeb30e1ca104337866e250ababc1bf03d150ce30f943293270c34ad04337866e3be24b1c59f13890cde0f1949f00d2019c38895d5220e16c44c6899d12c6036c06e83ad13f6019c19b8e7b026e5cb219bc33713255c26840946092c7509c4b14f2b80da01ac0348f2a92c7258ca4f50b38efe1ea24b1c0dd21661afc0668301133a036c0358069076a27d44c682e912c542ce859949e9e575c24795541b9b0a506c6c457459dc24b42b9fc5e11ec15cf6035806906d20c2c775573b84aa35c2af7c1f52bdd5cde13d8382aadb09cc97c83810ece0c4c0ef891d25b53cfe3b387630ed21a9cab68f3eae4b016494d412f8dba1b8c169812eae333edc3d18fbeae173b7411d8d72ae0317e42aa4e5f849237fe32182090cdd1fa61ca8e5f0fd2540a6f6cdff1bd951067ce8f6b03263b6a708c091288137fe708819b032637fab7dc5e90be214d2b7cc4f11cce431ab79c19b24cd467e8cf8b64adcb1e242c3947b0ed239d2b6fc2e105d22d8ab69c76f0ee231c29f3c77727cd5b462db96cf8be21552b64d0770aa539d6aab8e74ad6f14ec76656ad8ed65a8e2998531006d5a6e1fd9676a8cb1d94a32568f8bd21f2c29587810c0e5a36a3c8584ad0f18fcb40d46b1be1135626a8dacaca30d4427a92daac271bbc8654e598f622f2a699d6131b95345672c8d3303763452aecc6fb0c9a09c436f4e7b9cf63642900c27310ad31363588f7e986f42fcaec4c05812648021a9cc05186e102c62642b58e86042493584ef056a0d4aa0fd41f1569592e0df81c91e0158fe2f385e3159110de0298436ac5714ac2c25623895a588ab14c3af2a2e4ccab12c0d9095a175c2ec92490eca1b92b11c5e90c12175a93ec0e1019e076c0e7927d224958763e983d8a83350640d65619835a06d42f79658abcf575488383aea83350640c74e1d81e203ac70e55bb84e65b02adcc38d0de20b841108a38a97b178c20694bd05fd568e3b187670d45567eacf8c510de62d6aacfc6f10dde2d0aabcc7312d8134de31c8d36aaef12ac00655659f52107436455418ede1ba47b0553f872a43f46bf552b9c8e1b727a3d4211e8e35faa8fd66f28fd5446b0c80370c9a4f6a10bc01b042d540e3ba8790a9eb13d425854e18b3e16845644e6d9a0a057473654db9cc20584a68c15b19e9531637586e918a553060a28120a8f318d40e78d1ca8df366c5ba546b8e364adaa33c47b2d59000e0cc8002a83f507c5624d1d9a3a07f431a52798d0649e2a32c1211d5550c665282e917f950861ca8370a83f0e545534f8b9d4e5ad478045838a56160c2e94ecb9d963e2c0a98f20a823297c3748a60a8170b0415e8fd0a66f36447e1825504a2402c82c8fe08b0714ac99b92ab0b050cf619e83aea7e74eec8dd456d8ada4aac99b53ef9e0a17629f3c779172d496e2fb925aa7971ddc64052b583724ad29e3c6ed2a81480e3779202a7831774b1450b9837242e26f5c0411bd50fa627483e89c37095470d53bb8bd25bca0e1c6f52dc9000e0e18002a48317c49204fad8fa63eb29d9c70721f5230637e88c0a7570a5ca8f51038536440a9d3c6b32e7949b6084926ca71f17dcacf538d81d65c629c5c5592da14c0e0c996c88b5b16b49814023805e008a963c5eb258d4e0e37b926e9b7b1bd46de418f83aa063a9c0c30b2ac9383e1058e0ea2530434894536d8dea588a9aac38d2af14d1e3bf9466a6871f2cadd52eb8dda5552537c1572ca1008e00d8022949f293c53752e7862a540a96bc3ed07ee154a8f5c6dd0dc613e48f552bf81f236b271fc0f91c7d4ae6278932d218e159c15d89132a494ad607694c083d707040f54143853e050a0f7c28303dd4aa602b83ef099210ca1c2c4e9070938160e58e04a50b0b54125512b87da44aa941d16d0cb54a06a358794a4ff524417f4911922245441b8527b8ef6397a237cd37081211ba4d8c6b71361237686088dd22f949a695385868e431bac39052538482086a920c5b90a9d487e3e9934725e948369c78790a407178ca7047dd8ee21f727d6c5f51f5947d61c886ed11f1470e1c7969a8fcf179409287e72d1d3ff611d8ffca37b1bb4a9551bb9a3a145a8dbcc9302d62c12308c61102ed421e1c8809b0bce421c14951b58bde05f4a9751ad8ede1dc460751ab9cce1daa8cbc41d261d37d6632859f14f137c637186dd05a61c72429c08b10a5) (q (ReplayFast.packedGroup 6 0x4b1c198818306f212b436786d512ae039c02692c925ce572a478d729135e1ebc6118955061a30cc618853711e21f044bd8c290c7e15844c285d30ed612b48f38687241126160038dd1261925ee3da87b712e24f52478c7b50e924b3447885370e121ebc61187b710461f1c60586f70df61b44614842f16724f549cf840d0502332a2b0c5ed09560cbc2b085d692f3173c7c64971843a4c324b1cc152b56309a4aec27b12af001cb5196e3006d2556986830d02fa39bc6f392f92a5d250e97993f292834a4ca1786d324c124de3b58909800e47b2405c2e91015111617f94910889208e2f691a88c03097c3004167ad0606d2035c3432e0901a61bc818a80cf04149f14027aefe052a00cc3670649001e00c802706ce001c4d68027284e059c00c80270f9a26d44c289b1139e24dc0358067287a01a46b481551d65059ea4f8167128604dc0138019136227bc034c06b00d2515a388c7cd0c271ea42ffc763064115362f885be8a3f1d243a993dc89171c0c8f244038dde5a7a1e4c7d32291009e013949e87831bac7c9439791b63c9219dd76b064508e6191876928c1081e19187690a9d067e1298f1482cf0064b70898c826b1bec36f40df87921f1a06ec30704720e5c19a40278a22009a06dc2070645009e00c96e1004e2632066c59f024a52f2036c5e71d2d009e4a180270bfa01b42c685b10b6e27ec3bc8ac111fe22ec4ea90eb138901b6066806d12c627ea036c06d004e00643e980df01b617c43e386e701ba442c2a6861281bb1004243842125f601ac03389d313a227343bc93291c364702066c0270c46388a036c135003201a40338137078200643e980dd019a16642c989f3138617c43e3806d0df60bf2036c5990b26270c09b806d02c6510c1298ec280db00643e985f10f8e1b9c035806900ce346c6538d1f0476093c17189ed1a3225e469786b124361c1c4f196d12632597c67a8cdb137210044ab819f12b9009e193813500321f4c036806900ce059c7d6833b0806274c09b80270be218d41e7848b0a3e34b42ac8d268a3f058cb6884872d5d122e034806719c234aa201c33b003201a403389d50b3204dc1e0cd2b19c20f3c43d4167826a16342d885b702ce2b0448083c113a226fc282948925d626cc4b892030e0a27321e0c13709220064036806b00d2019c78a8d3304a63c7c1e78f011db25aba0b3c5b113a604dc03580690782059c2488f14878301a403384911a5d059e034825304a2059c2488f1e82cf0374066806905fa52241508f08826b01a41e085b11286100c09a816713a5100e30f8ef8826b163456085b70b621184034813502cf04dc2488f28826b2424411890110de01b403489bf091617fc09a84031e460cb428f4135826a3c9c0df81668bff00640348067024a352c0fc89548807100c767451f803250b479583cb2845122e036806b00d2019c7878fe51ad23fac09a81550807138c28f43c1928601a40338710866f164ca2542078ed23e12013c95d1316270c4a0859300d204dc0928e72803317fc19b82070f4627ec19b85ff040e1e8c201973d07261634003899d0f2a242c4448019078226b44ce82e90bfe100c35a89f48033267419b85ff040e1e8c201973d072616343ca890b111254a400c80270916573c35882312c05122e2ff82070916124419b85ff040e1e8c1b4830b26221b2a245c4030bfe1ad424549758bd2373a421c5eb2625100e19b85ff040e1e8c20184910d8d100e20183370bfe081c3d1858d1286001c4ce86bb0dfa26a43ca890b1112210cae7917d03ca56cc9df48438bfe0cdc10387a32c2d122e4a1899d03ca25449df440393de17fc19b82070f461b0c24580dd019a0c042c68943133a01a403389f505d20b9c201821d0cce197cb44884307822204441888510ba22c43f293e112f223a49e3825f0e121b7a421c99d0bfe0cdc103848b0f461b0c4fa82e900d2037406683011286019c2019689043a0b9c1b4830b01be01ac1c9835f0e3a5b0412f884312f2249cacb88e89087081c3b9899d05d216348c5838d12f5100e2ff8337040e122c3d1910f0d850b9e115910e840f250c06e80db019a01a40338019004e527c4c3840310f607f4694899b12ea08c4b838987004e0cdc2ff949f0806019c7318d0d00d2250c43d80db019a07f478381a719e2010c0c8899d01ba0064694899b05ce0b8404e87fb108601ac6b882e912ea08c44a889e105be078c10e83690d8627cc19386772e7a08f41c9820727d61eeca1f4f0788060cdc0138019293e17fc4a1898701ba036c034806710f634a44cd8975063a03340fe823112a217d40d9934d220657ec36192572e79398e4a1898701ba036c034806710f634a44cd806b19c2094c0aa8eb6933701a40338d89129f56047624403930e019c4a78d612ebe100c6c4494f9336094c201894e9337261c4a180dd01b601ac7bd8fab1a525d7c7ee49879e0e261c4a180dd01b601a403394431cc634a44cd824f288d398e0b1815d04a2398a4c3cf071286037406d80691a52261c4cd89c182c60574734499b80d2019ca2249879286009c19b85ff293e510c00c80db019a3c1c0fe85f5133a0ba44ba823112a2266c4f986b706c6261a4cdc99d05d2250c2cc859f13364bec4e04975933a0b8417485ff0d7a1aecb0b89749e0f250c034806729b65da2201c4030bfd) (ReplayFast.packedGroup 6 0x4b7c7128ba4a5bf2ee41ca8b849e5b3cb46d381591f2926764ce92b6a59b4a34489506fa0de4302463c05913a9171e46385c6a5971da499d529593aa153a600c5e10bce30025d9c5df158d048609094a3006d239e5558bb3184e2f4c5678a5111ce2df2949c553067614a4293927f8452088c01b525781a24a52928cd8d07763552340d70d1ea10d76345868106b949360e7814e937f034c07181fc8bd717ac4df8c0285e305d417852498bf24c642a7852902cf059c0d9521f8bf24c642a785550a52149c219921f00ae059a134c5f9015e06cc0bc8ef110124c341118268a46b088c4ea513f8bf2081cb808f8500b24f32724ce49007603ac89f521faa8e10ca90cc169284147b615482ad23d703ec18051d385f6404a8d9c1d72a4146be3b4958ea3170624541930ca293026cadc514584424304170906ea277079446e4007800e5b22602c007180938460038e10a273001cb725133800e5ab287dc0072d4543ae00394649ceb001c73a5095800e5442848c0072c4941f60039628a0ef001c8f55003800e45127dec007243d375e0038dd69037001c40d4dd1800e37426eec0071bb91df6003877c9f1f001c7c74eab800e3aaa7c3c0072b4937560038dd49b9b001c6e64ddf800e377a38bc0070e2d3dee003913a9ea3001c9b14201800e0802795c0072db5003e003800e8423001c1084269800e09a2794c00727613c9e003962e9e4b001c9714f23800e5c4a6dcc0071b713c26003952685e3001c1784f07800e59f277cc00720053b6600393809d9f001cb184ec7800e44ca761c00724a139ce00394a69cc7001cb104e23800e587a70dc0072b4d352e003939299c3001cb064ccb800e545a65cc0072a3532de00392ee996b001c8484ca7800e46ca603c00727592eb60039376966b001c9c34b2d800e46ba4fdc00725c127d600392ca93e7001c92449ef800e49324f6c00723a50bde00382f693c7001c84a40e7800e039a4f0c00720f900de003803693ab001c83b49d3800e2eb24e8c5f51b9d273e1c781e5078527362068a4a938b02b415649c392124b6a4dfc6ef0dd2301a4dcd71f156e0e4458e49b58de21ba459a49b38bba178c60049ad881a2b1a4d4c8e1116e0cda4ced0c70d55266e3788b2c931b17942f18ac693170d14b7a4987a532175a4c2c007015e4d2cafb9139036525ee3de840d12ba1d2c3a68f511f7925e637f90fa92bb480c9e146998b3e1a624abc0af2bee06cc24c950692ab1914b4a47e18bba1f824a1c707015e0ab24a0c5dd293124fe3bc8e968d33480ca42469381fa145a2f5c6eb0dde3092287c00725864bcc25586f506f21b8428792488ac709cca7f835083071ebc61185e91b9e001cb9487af1846158c0c185250bd624fc4a089af0d261a6425785cf2a351a6600385250bd618fc4a0894324664ab42ec827b04f23b1c27d8185006e1c7434c841b07fd250e003817d243212bca8d4941885a154a49fc7af1846060c9988c2918621ebc6118183127e163498c493f986625ecb9446938f5e308c0c185eb0ac626bcb9494b725a20cc44ae437b81723ebc02a910e8307001c3d78c23135e060c30586090d261bdc1bd84ab2d0e569a1bdc6930dee1ebc61185e906f64c74619437b8d261ebc61189af2e5226143d78c230306181c60d8c170b22302c34986f70bd25ca49648bdb0c12158c4a0893f15ae2ce404d897918620b9431f86f70f5e308cb9487b30f6e48cc6f885d904be0dec9ae828f170a4b7c42f49418bd205f4a1788f18c4a06ba349c7af1846060c3038c1b0bd2305c6188c290d261be498e9729186616444bd469398521ebc61181830c0e306c60b85632e52302c217840d0d261f2c478817d285e56841c086d30ed25732478cc0b2e5224fc56b8b39013632d43dac0b90dab015498646938ea230cc93f85088307060c3d78c230bd21ebc61189af2e522614b9487af184652dc2e984af000e26bcb9490952619060e00387af184617a44d7972918521a4c25592f30bae1d940c1927104f2569a349cc170d26302c3a4875118664e7417f46cf8d9e0de496146cf8df212ac19786e10c8a48d22b0d2f31cde1d942b045638ac61ebc61193310f5e308c36786070ac6575c60b87af1846181c60d85e90f961d4498e88230dee302c2228c288d9f1ebc61185e90ac61f2c36785250b72250a367c5630d27305cb9487af18461f2c4a08ad70bd24c7441186f70df6302c614842f1672103404d8f651969158e2b1858d0f5e308c3499319182d1a4e2b195dd186518762f789548ac71ebc61186cf0c0e306c2fe8c312e521b5460b8525066223c456b86930ac630a437b863f2b7651746b68b3901721874605809b196d158eb9487af18460cc4292830d186626bc3da87530e921edc9ea878f043a23fc8679169117624242b18a590ed604dc1a38b848d272b5cb94830d03be1ebc61185e9246a0b64322869b0d264fb4b4283b50fa64b2441186fb18162ce405c809b197123c6a1993188dab5ca43d78c230d9e181c60d85e9186630c43a492cd12f6217c61486f725921f1c5ed86250daa2b5c3f38a588dab5ca418687af18461ecc3db817d148206c41c18b39012e097c96e46cf8f5e308c2f48c310d9e5ca44d787af184630cc4bd8c292d820de44c285d48d9f001cb9487af184617a4a5b89af05b223c460b85251daa)))) (q (q (ReplayFast.packedGroup 6 0x17942f38c3c95772aec2f285e31571512e2f285e315b5510e1c79442a88f398c1905443871a2a7a702c4e71c0950fe1878322a87b54f44e9543587464b42a19c40d17c521663c28858a85f08acb1b8e7898bf317c154542d9d860f72a13c0e50489508e07c82aaa843089c4ea5405885a106c01b53f38bf251b4103854f0a52278a92cc70724b146de8db8bc8a7d703f45ee4af595ea177c56d53e387222c8a622c5e118894f868ce965ea7ab17942f18ade971f2e3c2ef8b86a79b5c6c35253c38bd24fba9dfc70105520aac4a88bdca7630e1c1c68b16a75b133421753a18b42166c53440078be2001a8e4c66323914e7620c9434a72701540da53878c7a50941f6950aa7034f141af52e18a5e4b829a6c41b26994dfeaf492aaa6ef1c14b00536381c2033c17e534d8c7a10b490c4f7f89d613bc7bf533b8a2a140c93b470fa79e1c3a38ac71522ed4c5612396112a094bee3d88bbea5df21ec971c02914354b863c49642a39315243b5513983ae472262fcbdd055519d602896690ce92ffe4f186411d8d29ce5ff8a7318bd31861c6838f152d29d653a8c610b3229aa53ac59f0b2229d256ec5e315b92c46591838917552a2e545913907160e4458852df806a008411852838bce30d2308c52b0c21492601a827c843308643705179861645e291ac2cf2469487e292876aa433275479351d587520eac07351afacce3e328b3c3ed2a11458e3b2854ea2730e3c5454813871e204a876c7650d2e162a41ac38f03ca20d260dc5a1183537d66fa85910b3229c2843c4eb2009204e092881290471ec44114fcd828a44e2794c60723a9307637990868fbb146c3ee4c018bd218d430589e097ff16642c88a6897670c4c1bf966706bd2dde1209684936717e497d49afa1f6377a1d3c3a701cd26361c78d0a930b14b47c3497b9b8e59ec7e6916b205525066008bb3159919f64c6963f17fd13667618f08877f17ec4c2437189b22b5c6148c310dd22e143bc83bf03060dc426c8ad70b560e4459c897b0b5630a45c28c3116ee136456b83911672250433e8c2d14b20c3447f88650dd21de44d7908d0c6e1d64b5c90f9183526be4b885aa8cfb0c34167890711ca240446d89af0c724e8410e91690cfa1c244e1497b87264b4a4a0c4d915ae30c45bb890110de30a41df8a59182e0e4459c859f278225ec4a08c2289b330a461886e9170a1de41df818309b23a5c60e89b3182d30762f18c1c89b330c45c285ab061a0efc5bb8907109a240446d8c290dd21de44d78f290bf20c8c26c9283043a1004a6b908d0d964a4c2a98c2d0c6e2ce4291852705c6542c11982569e5330c452c8c29182e167c4bd8c1dab82302a1dfc5ab237e30745c28183185230c456b8bdb0dd20e3c5bb893f1216179c2f285e11112302c60b8c23066229640f283bf124e0e4c59c8f29280a4eca705c1531c153ef6186880925f205e44e14c1d970a1de42d58c29186230742fc8c31061a0c8c10e91c1080246bc2a94c1d8ef2305c5bb890712022f6c011830d183a308c30ec17d13264ccc0ef861c983b0c3446d86e90306177474b838d1672202460e80af1f7a1c242fd8fb313853ef63f2939f05ba480260ecc0b181f103494145ab832e30ca2a3c5ab26010dbe2f492c8832f2e140cb836f0a8e239e2f88dce8a8f305c61495dd15ae305c3bc93c30bca21bc52c81250a8e10344734c0d8c0e58aa473c90f1815208e1c494ea8f1f1f449974449a35e3e121b7c9d1032f30cc5c2877906de11240c18197185230c456b86e906e33a5c2f385e11816208c6114197970a0dbc5dc8449174a239c0cb890116ed065e438837118622b5c5ed9541032e0efa1b7cb8506de1e3c4d9ca590bf24e640fc965f183606bca0a813726ae1b2c73b944f1a5d1e3e5c2836f08922ee42fc8ba50f1e16348d7854e8f1f1de42fc878f120221c41b88169035e078ca508bda889311244d94b7dae0a59c25bdd21f015e4922560c7d322c511261b78eaf0bf22e143bc87bb177230a4618838707122f6c59c929308022ddc11b91c1120e30b410e87e50df60c942249469251e0f44b8280810bd71b2c6b1436f98660dbc5bd8c0d030630a45c28c31182e2b5c3bc86e92d650dbe2f5836f16fa0dbc5dc8b7b0bd62e1460b8bdb0b222ddc60d89011d3621c490c436f8bd60dbc6148b85182e1de44ae8c0b10471f4c411436f97722dec5d28c2918622e1460b8bdb0ef20c1c560895d1202242c605887111120dbc1de825f05ba0b948768b3896f72dec6194b7d8b1a3eb43038a4e96f717ac5dc8c0d07120e1c6148c31182e2f6c59c897b1283302c3e993b28bd730cc2f58c0d128126d6071807092832e143bc91ad128230a22f5c5eb13672ee41c58ad68bd730cc5bd8c0d0bd525060c18c31182e308c3c786e90bba459a2f5c9b30ef21e3c2f58c17235a060c6188941184517ae48088c910de060c6078c1d0bba14746d894870bd610044ab89b4936746b40c18b8116fa26cca4c4c2583f24fdc7de8fac96f730cc5bd8c0dabba305a5bdcc291772308c60b8b7712020e243de87bb262a480c28e8401181624044648b3912af17ec4ab47e18fc24b7c5644b778f221de45c249b396ee17745bd45eb916224048d681830bd6235c4d98c0d2d3e2ffa4dac9b52e2a309296fc5e50bc23032712c7190e36039a5d2d2df16de) (q (ReplayFast.packedGroup 6 0x460c11590aeae430d9c3e697152dc2460ab8ac6fb29115c4e7d18dc702b23cf2a24c5ab22bb1cdc93197132d2213ac22e95a322b926461b3945913214dce8b5937307b93eae7d594491ac2094c7df4fab9fba5cec7d554f990f65bc28aed22109d61174a7c915c9e271bf48524eb78b7e17fe1b385fe929f3adc129894e9d6f3adc0aa8f12a97f1ce485253cd8e6e1a94b8a93cd24421d7ca2a915c923f247ca5f571f89964a2ab8ac737210e1a92b89c4cb085d403e334959aa01b403c80684651b01566eacd8434adff444488983d8adfb35ecb4855a582aa5692b7ac4cd23c9445688a8516ade300a4b278a09141a101c5054ffba29e0edc06880709fef406c1298ff708ca3feab74c2cb27e20edab72d1bf061a44ca5d4d10717515b8e94690cd20095b6e365822b2da7122c94b5347adc20c843b3830d22264a6c43a8021229e08449a356c98796460a1e6c629079950de02c8324a4bb4974a1b56bb8fa60f3cb9096b389da18d2821d0431b3925661b091bf12b150f63b2876128795abe79f8322a52f042494b56ad8be25a8e33392c8a5af154c96b87610eca116c22b950b01ca463a089cd55022633cab4cc0512cd20ceab4ac41b085a19a496554a3882e528a965c36119c24c344ac5041a5960c8a81ed0412079453e072914e8bff17fc4c850419b321194820518387be460c1ed4c69824a269e31c94bc927331a42f08aea925f269c49c8595125d5a3e57785e118d55a0e54985e7167559f656285e517d159ee9af8eab1e4d2e3e5c885e5154d2e265c48b8e95470e3c5534aa195422a8ab38c23b198d37963c889011162236c6f253e98126023c9f4475791b621bc32987570a89255e4ab8db0ac8750546b451a184561c1c19196430ece4682b21c22b13120c8c670876728a15086358942088571d9c188830f0ce610642158036a0fb3c1c83e8036ac7f0e54481546da8da0cec2168ce0a73b088c6704dd79bae26241158ddd262251b42168e62996f4e744f18cb6a8ef5b445d5822301b5370e38194771b85528ea518320884f109c6a15637871e0e34500563394da2952b18c59f17d158be2f4893aab735804adc5517aa2e0c92b15c2e9174158a6731831eac4b18f4b5c562185c6404ab0fc0512c0558369a5975d00ce250ab00d7091d5e106c76755f78f1a580aaeec051064955d604094152ae9573e20d8e62a0fb05e48d9907cab9b444cb8292d0ab77094c80555b9864a5c94b844d0b843a580a28fc1250bca147c68555ab8ec63a42589c387071a2c4a5d3cb1f07122e9aad3c14f26ae5bfaad2cf3d029e5bf40e78eed1b8e057c7d14aa1871e0e1c5504ddda2d237743028767059d528e3b494a286e31e341b84fbda37e3ef2876c75f21d9065e3c681969e8f0e1c7a355a18b665a3a3f4c7750fd107be07581ee913f1d2444f4f8f805a3e3a65bd39d196d388e71193e19d5e4f82a53ceaf294d21663588858a7e73abc9f9406983ae01a2103c5f9040d4e76320939caa331db4b69538f8a4e4e3a791cec31e454ae61fa92b89bcb1dbc6f24a398de228e2a1cc1c52dd13b663b28ed8a25300f4894526f8e0649ba098c04b0261227e3d9889e9f1f007c7c74df7837e37da6f4c1631bd14c4e2f6931298ef03d4bb9460389c6180a160c2c1287129d653a8c76802f023400b480f82c6203a984c6fb2611400e6bb90029baf26246eb4ddd93123772784d5191e113b3e7678324ab2f4fc40a74ba9ad32053258acb1516420e245d44b15871a0e1c58a4b69940e0e4450e4aa396d20e2c5514e239d5e388a55cd59715720e4458f5597871a0e3c5485443a8862b141c88b2aab030e1c5df506b8e022972831cb01071e2fca6e5d06320d611946e55547a0a636ac232904ea7bf1e143b393df1cc554f64fd81ae94b7102c2048a5aaa735d2c3789746aa4f2eac4c05521971a179c553551b958a179c5f1551788be5c22a88ceaf047252841914a6d8b361684536550982aa3cf29efc4530d553e1e9ef852b1f0d53f610e94fd0cb5541e83c9332aa0b2ad42f08bc2a9ff1da49c794a2a8bb00cc229945ca947528c7314bab88462c5e4ea951292af10044ab4aaf97562abc1c88b1697570e241c58a9695cf2d2c1c88ae69027204c557838f1755204e1c3838b1579191e3b688132de1129e62985e716011046323844d082214c42534ae98b622ba2a73c227287d508642c95372a714f8611c9461045e5082224c5b70bf2112410396d10fa607e4b2f93e10f8e5d5486954cba7260c0e14f8302988b316c2f18c7c93a700d41fb89d290f308bc43c4af595ea179c62253d598b6179c5824ae98a56181ca654add95d25aec56e53b1a7aa4ec2a25c0fd18bd2e4e3bb877917254ec661c85e715d54c3e21185549e834b447bb83b499cb1e341b447ff8ffe321c6728f4098cf539c61a85df18cd2c469d88b10a507512c9414cb5996a4c3aa6dcc730b3e29fa9f1cc790b3e2a12941d28315cd2ba6b5d8ae898c331849f18abc9533536c54c838d157d536e1c78391164952de1c88b1aa2bb00d4010915ca94f5c2419094a18846104c731549f971a178c5c8549997c60e545dd548598a6178c6395465a4fa0f6c0ef858aa8bb14b4ae94e918ed23a429bdd63326f62caa585c1df03b61622584cb0b071a0e1c5844b0b96d20e245855457a89e2bbc2f18ae2a89f) (ReplayFast.packedGroup 6 0x44c02c89d51f0a044c0038059184e255437d82308227044c06d8070822701c43988361000e0cec1b389590b1a152c4aa832329fe1ffc01080571a6609246b182dd079e044c03a82d304a24fc49524d338ece1d8c79f950b284e4b023ffc959064653fc986836122d24fe41b38ef921563c1479f82491ac60b741e7934f022601d416982519bda09443ff4c27800e01c4398841b085a2564965866b13aa3e144aac0710a964b2219dc3672d2a1b2a01cd30d0b55001e00380710be20cea003c73112b201c4003801d004200e42a896fb0aa900e6613873106ce01c44ac8007045e0d8400e814d0452015401c802110860c7429b85f125ae154c3b28de11de62552679cf371db651047058f9c92ab25543e993f1298618bc30d818907ba372c6f982d104fa0dac75b8e1d1a2233cc6978d331a8a35540a993669c3b119470e8f3b1dc623b47058fa09d6f3cdc6da905b1db63daca2093649be71b9416c8e529bc31cc40388959000e08a47799296984f1cc41b380712d5a1b2a347c18306e22cdc6138c0915aa1dbc3474d41a086411a398c7310649283637a87131339264677e865c8f33431c9d492ac8e6301c4b70873100b2283443a879900b2567454182311dfa1be465689091321295eb828aa92d8128360388a0b8df64cf24c8d09b0dc525ee19690f88e6301c42f8873090eb46fc43a495586e230ca48fc2cb05f91e6620d94468e6342042a944bfa04a40f2142cf031e160a146f943c186e2295a15ad10f1df248ca038c39b056a01c44c896dd287e293c2df897a80e301c43e8932f0c560ad403887d107825c841ef83dd0b7e293c89795c487830ad403887d105e60bbc1e0836106ce1cdc52785bf231e0c7499793cd097e0f5443d878b0e6208bcb8f93828e63293c2df915d14b112fe52785bf27465b04a2443c180e21cdc03886f507810ad603885ff097e50fcb6e80710fa24dcc15a83670b7e293c3cc8faa856b1f4437a933507be0c7c86787312cd60ad225fc4bf00e217fe37a90a4897f01c439780710bfe0d9c2df8a4f0fa21e641ee898b10f644bc1b0932f0d82082c4aa822b045e19a49569353123e12fcb7849558d82293c2df86c7220636f425f842f22c25bc23ccc74300e11b0632e96c10d8d17fe3e886f507be1cc41e0d5d506424e9415ac7670dbd037e0e880931dfa242465b966c80e301c4b6e943f01be16fc527897b01be293c2df80710d961b2437b910f17520c9498682b5079e0c8c3b185ff23424afc9bb42b581be1b2c3648ba900e2443c37b8a4f0b7e0ad499283c1055e0c8c3b185ff92aa1a2c7d543c180e2037c365910f264a0fbc19286c917521bdc3608a4f0b7e50fcb6e82dd22d64a1c26290e1064605343b1887b0d561c6425885cb00520b4a15ac07101be1b2c3648a4f0b7e4ab43458fab01be1b2c15a92ac85a7285c50c83c11415037e00c807180e2037c16995d52dc2553cae685bf149e0f3cae243cb8dee429206fc2d300e20c34b70954f0b7e293c1e583d510f617fc06f90c70f324e0c8b392ac8f33293c2df821d0d0e3e8c776819b1cba01548818a0d24e20d4405c45ff94ae0dc4115879881bf01c418682d32a9e0f2c2df8a4f07aa21ec6a096911e920164900959b0dee17fcb488f490746037c26590e11c0e4b8a6a0c3c506fa33660848298809b013436f436581a637c2169c2d30cce429416983cb06ce1b245d4807107aa293c2df8361045621ec1b287989753431c5bcc68925591e660c18a5714aa287c5048a4d16f21bb41c885e51d2d0d9603883cb07aa0d9c52785bf06c2573416986670cd25b6c1b243d5931646ba1b2c3670d920c341dc83d506ca17fe3e983dc86cb037c1bc923306ca172c25f94c287ab593c7fb887b1a2a34ac6868d891aa63504086804b01ea064c89143cbabaa01c2169c0712a9e1b2a038c0710796089c115863f0dee0f5413e82d30dba3bcc8f343cb80e217fc1e58a4f0f320f3c1b085bf0b56371c81582531ffe3f14b82918f0c8a0b5c3728ef3218e10bcb484a1385a609f23ccc0710bfe0f2c1b0831d0f32089c115863f0dee4e0c1ea827d01a20b4c1c286dc87ab4e0c37b863f07a91e6652785bf043a16ac6e38fa31dda5694343819b1cba01548818799141a1b8c93886fb017128363af864524725bf23ccd0c725525a42343ca17142628645018a0d0ef233621ead233097a17221e5c3cb00e217fc1e9ca4f208d0f360e890a9009a192c86643cb80e23ada0e8c6df0dc202544844071a306074436586c90d82089c115866707960c741e987c7079a09f406880e500e10f3611782271aee48ccb6087190d0e4fb489984bf2c990f2e8c181d10b7e1b2c333822b044e1b0436483cb149e0f3436f90e92c390f36345901086cb48ccb6083fb27d907468c183cb06ce1f341ec81d1079a0d943d487610ec61d7c3bf914f076e42bc90482d10cce1b7a1e6c7cd23060f2c1b383d907aa199c1e643d58f9a0f2c1b383d90d8a18a40fd8de1268d0f2e1e78105274a0f543cc86cb0d8a1dfc5d483cb0f511e6611594e687970f541e581050f3218a48bc87c71bc2444437b926b0d8a1914a5590c70dc9539e93596c0a307460cb9086cb0d92539c11586672dc21f4c3e383dd21d25b0438c871b076e033c038572186ce1f341ef5183adb60d9c3e6972106ca1ea43b087630ebe))) (q (ReplayFast.packedGroup 6 0x1cfc36540df9de6037a1e0c09b14710a663148a1a81bf037cb8a83c101be4a5c313926281bf16ac14c85eb0782001cb5d87c525b208bc11592970e6e385487080de8b57001c4ac85eb053219c418e8227045e30bc11583c107a24a5c70c94550a06185c3208459291d0a66003873107820d8430291110bd60f141b380070212231c2d592d11f1a0a541638299254627b496f8737186e4a242c448c78bd618141e0810906c2444434384eb0a2e0bcc96f90d92dce4a22302c3c106c2001c191930d0ec60c3c3028e908e63385421746058ece0424275851705e61cf439b966b0dbd17ae1e0895906ce001c302831d0bd608bc1138c2f0e861b22302c5eb09160f042f583230e62181433294888c0b1d9c33986050dfa4a5a398c3c106c20c8c3b1800727123a42128c25128b517ae1e0836722e90f0677983c087970164acd41599f16057c0ac8e76878317ac1e583c08d4f18fc37b90768d0f4974b4845eb8bd6001c70a842f0d0e0f040fd8bdd078e0d9c1b0862f214a1a9c463851723c64a8c2758a832cba0a742d5925d00051a9e2ff83c0800740ac7b8900920aa3bb40018e5c8d0f17ac1e0831d0c565a8c1b38c27000d0f063e983dd0782001c3438e150dee4e0c97e90e1223a522485190a08d0f001c4ac85eb063a0f041178227045630bc3e983dd06ce1b2432f81c30a2a1cbc76190e90d810f0666f85eb000e38541b087d307ba0c744ac83670782088c11486fb25921a1ca44868f0df64fc485186a725464be47fd46a78c1a42fc2c4932d1be11a3e32289848d0f10bc3e983dd22262554b5485150a061c5c5ee91f31d86075c66d85aa8783337c2f580071c2a0d843e983dd22260d9c54192df223a33cc34383c106e23aec60a812515a91a1e2f592df000e0c741b087d307ba444c66f8367043a2a0ca64911d19e61a3c35392890c364fc470a85570d0e13a4277929d031228aa343c51701a210bc6e5964b0aae1c743988687119f233c75d4731885e3df45bc8730945710bc3148a2b0d0d1a9e3c286452e921a9a347c60d1c2a10bc9f88d1508b21624a3d86072dda06246f994f904be49743474d158c1a145c06893f11c2a10bc3c28c0d076e06241c1825f0d1e336ea7c8cdb1c3e5104689c46928b5336e2d08cda99e7255437a8dcf0e8e185c389940f0b11337e2f58007063a0d9c6134cdb8b3a2de4a2d8aec985f18f44c248ed946a08ec542462991da516c2328cff000218a40ca8e86930b3ec44c28036984f1b1c36587851b7a19140e191aa98334cb4a0792ac9707066c50d4b7d821a37025bccb7902aa057c77a82531ded2de65bc8e9904a63a525bcd68902b2094c7324a2b80ea34543988d491aae353c6a38d511456337a398d68916f2054c6968d271a3634946988cdb09c61cc25bcc00119fa344c6838d0914571394398d37d113a4ed2314ce9f08ca3a8230ac6452d7117ae2f5848b0bd63ea42f58367000e1cc493a86c906464c343b483110f0a1f4c1b086f7221e4b2430a86290bd20f748a7911d22ee2de42c547318bd60d9c1b080070e621b243c2832306223a44344845316fa478c5154b7d800e0c8c18885eb0fa60f7488e8a2badd63034b7692ac8e6354d437e93d10ce60c8c3b1909f1d2117ae77983670bd61b2c3e98361145650fc3178730945717ac1b0800706464c341888a2b03f6478c4634a2b8fa60f7488e96eb0c1a183c88a48c78c46378c28b45eb8a1650fc1b085eb24ea18bc46349558dea52222f5d43f06c2001c19183110bd6231c8f186232dd5231e3e98731a6e6358a2f5c361000e0c8c3b18e9106220d9c3638453297e1d8c3e983dd223a5bac60696ed1b790f265118b4f0b3a28aa0fac033086901c66ea946c80335b7486783b6800f0064003805100fe0204a0a930d003a07d408081392c320f7200cc00700e217ac1b3801925ea0f241658731053e5472398c0070bd61cc41b383c90bf64bd416593f703f206c40eb8e1a8fff3abca5197088e63001c2f58367079217d40fc83252996597a2f5c731000e17ac0fc93f70bea0f242df9709036a50dcaf094a3269d17ae00395c1000e1cc42df965f0bd64f846eb919c8bd7001c39885bf0bf207e4b2f87d312b20d8403895e10ffe015c741934f26e617ac90d959c8fff17e411c92931c011c461b387108a9f02e421782171d06081c463854e8f1f3804b2f47318fa6001cabf800700e23eb427684c18a2e03f4b2f446bab0a10ba05cc5f90bf610ba038c78f0bea001e03880070be25a62003c0070fa202e4038443dad6a34ba19dc7d10a061454317926328590b4e3898dbd16fa1972089d25b086502e62f8932e80735d9435540078e620d9c1b0800700620c3c0a680b9022600e411382230412082c2d583c106e22cdc9689401185e0b8c1e296891ef9044e003830f0e620d9c3658227064502e60038039044e02e4b7a8e82817301c4b6780710e6200e44218367000e089c365820b0412083c11183610062053400f85370be24b2496b85530c5e02e4260927081734fc405c929720f23aec21e8f7d008603b42358cf31c16387469740398e62001c01a801f2595001e398836706c201c4003833b022600e461385ab07820dc41ea95cd1706306409b8e771a5e3c540af82531e020f3c78f403980e21cc44ac836706c245a4a028038822701c4398800712b2) (q (ReplayFast.packedGroup 6 0x1ac45d44e7d844234526b2c2491f8a39f246cd4711aca23627c5c461000d3e1e3778c389efb55948874f47872a470a713c40d2191387616794469be71bdc1248a571bfd0a1609b823b050932d67928cb49acb219493d4cff88823ff261ac09b1c4d2ebe0b58f4695870b8c9064ab382ce3874aa4496395662b0c1c58bae81570c8c37c85fb0ed21d8c3b3831119b604bc05584ab02cd24ae3e082652d2637ca494cc3512c50ffe1ff8036924b24a44928d651255289667f8a2500013dae6bd86869e7717c431785549e67057c0aa8f9b249a3cca559c38f070e2aca77bc42310853a6637986ed18b1390e9ef8a2a9a935a2474c8d4902aa3bda3c7cf3b2b5a1e3a716ce4319e2094c716405d87e601721f8c63f0dee35dc767831f07de0fc43b1812e9e7746ec0718d1c9e7318dc97247178e2e1b7a1ffd0fb07fd3c16ba78f049e6f1bc45484f35ac622922631c74b1a292d2627d8df095ef5a3c2f28c62927324e42f285dd15ed2a4e54985e50bc22d22785d7591e1641ca70ec0571a892a563bc895c95272a4c2ee8a94834307940d04c079c3a301a593cb270dda1bc45f84b27964e1ba45914f2f97620e2c5624f218e263c4e32294b49e17097c0b490de9df735340aa8efa9e0b314c3798b5c9a8f1ebc64a4b4b8b1a16245274b1f8dde1bc458f42b59a8e2ca46a38b4a843718fc10d82b49e072ec41838b749df31034a4982fe9db71e444808edb1d2d3b8e951933303b60dfa76dd4eb0dd22d9275bc1631b053a86750816502b6348a750cd4d02ba3bea631c5dd15f5310662085e318c53a7e99691ff0db93a5679781531f2d3a460ac919a9d1f42949594e87a83e17845f69505072a2e6273dc0ad006d2de679a8d2d08ca3ce25adcc8d151204dc5d1443d96f22d8c3748b5a82b3056421e8d1099e736ac7cb815f1da52e9e0af8ed0963333cc58c4219a65a0864567c035174d26b656489ad159d273652689cd14a13996205974d2c82466cba5953928e2548c2d094fa8d9b19343664df387fa00da66fce651be6337a732d0491b42119c8254e1d95821ba45134e03885a573a6f9c46908c6368a6f6c64528d64e8c3714a9b8dd21bc454d46cd92121b3404981d09b9743ec2ea4d4582ce02d406783b099e70e241c68bae995f05f42f78531095e176264dc0e5294931c629694dc96332c641c38b2898a335146288c9a989f192c6578c368d9b242436b86cd01ae313a5d3c64b19e52c4e5898ba6980718e432b4b4b871e2a72599cb4b0dde1bc459d499b9336300c3798b3287ff12bc1ff444b87ea112c6f84c518dd21bbc62c4c359b9631446384b4b96961bcc61a45838c0e160a6f1c93f173537860198a669baf59042cd972e9bab1be49388a130db93146203840b18a1372e204840b1875370637897509aaf1dbc3b88a689a8f0e441c68ac29a8b1bac3748c509a671d9470189d49a63504437586ef14f9349e0e791fc99b70c347318caf19b534563b794ac84331164a07932d01ca08625b4d63716d133ce37a936d0db9337e6d3846520a1336e3b38c371cc531be13e804c94cf12bc9e144f989f213c43724a1194ce17942ee8a10932f583c4cb4c4f8c960744866871c986f12a49384c2f8ede1dc46374c2782ea30525acc7b117892cfe5ac86ed0dd61ba459f4b59984e2d643798c4e984f1bbc3788b40982b0e8c7c64c07958228a25bcc6ed0de2326a560c6ed0de229f2463c763092211ec748458baa461e421dbc0510645001e1cd800685fb4a342c342f78df20132177c3250452511a06fce7b1e41001eb708006803313343e340078fa6037c17e801907be3c4c00387012149001e3e980df00320f7c17e8ac107b207cc74791fd000e4b7c19087690ec61d9c18691c5076e453c22c82d9297e549200cc2fd05e621d400c81f30a060bda00cc7d305fa006470c82ef01be0c82177c0df05e6001c17787d307b60c349a4860f0c4e5baa177c32124fa0b56188814880330bf4179801925be001c06f88750fa60f6c19087690ec60c34b91914f0cba0b5200cc00701be0bf417987d307b6243c17790cf063e00648a787690ec61d9ca3297230b1648ba17ec7d301be001c4ad8ac105fa08acb7f86cb2c12037c56082fd0fa6421415090a507b65754b7442fd95821f4c06f800710ea0bf41ec83df03f607cc8fe95d506421da43b18767238a453c463848b0a2d231e3e9914f2dfe4b7c22c81fb12b6453c1088ee885fb037caea87d32d92037c19087670ec61da4560800722221f4c4ad83db020a07cc17e91fd059a4714b698ee9118d2b0606f8324947312a49194a2b9f4a1a3a4aac6690d8d231ea8a92df08b1114e2298f3e85ab0bbc17987d105ee116416a458b9cce0fd42c590d92e45162e32e932c85ab49f4a328c070b15037e16a95c101bd0b5616a80df2bc2231cb2f82a3252d231e2fa92628f1f13b428b44c19dda54246e342d585aa037c19dc6f72bc10b5606f84c11582522430d82d506764fc42fa81f906c2001c37d878f118e4da40d748c7a7e214ac2e984ad22290cee260948901be1bec3c7930c85ab0d9c06f84c10bea16aca448ac103f225641b0833b12a24c8c0eb83b705aa1e3c6b146058a4651822f5cf872cb1130600380df12b207e42fa87d3158218d427686070982077caf081f913ea254499183a12cb20074b22965e8b57) (ReplayFast.packedGroup 6 0x2f8c5c68ae318b63ca43bc838f05d23a5c46894d7211a4834a2b823318ae18dc3848b170ae64ada49fc4b9019a1bec52e962f171a312c61e87790f22240443795bf081636c225cd2e5043a227c32880cd157224fc59f8c63171a2b8c25c87790bc21e44625890111b6087432d8401108524fe32880cd15724b9410e889f2e9e2e34571893f289e1784a6b8c4b18ae53c44c848ad8bb6373a328c007019a4b943288223045222b44de8b16915b22b432880cd25ca087444f8b8d15c6515c3bc8e97211a0e2c31b8bbb152a1bec1b748ad8ca2033488e86e70dd20dbc56f95d1188e282c61c879314c11946066911d000e1184972821d0ca22e3462d87792382100497a4651a23a2cfc06692e5043a227c25ccb8d15c6515c5a2877907223a5a066c0cd15421bec97282290ca243ac11186ef043a2a8c58b83710812196c47088df11b622b448388ef0f221de4a9195d12a42191425c4aa38dde4b9410e945718c6375c206865b11be241c3c8946f0ef22a8a6ebcaef071e2fa2550d2e5019a1944377821d2886318c9ea95212a361de41748f428ca303343e786f50ca248c4b178a5d0bb61bbc972821d18c62a840228dd70f212a863bc9523114e2a826ebc9010c6e236c54a865b081a2ab2328c6f514ba0334a2b94430ca10336972821d0dde03343bc87911202236c32d8401223a001c99a8c631bae17c450585b7261e442c77e90a122f1375e972821d0dde033488e87790f22240446d865b266a318c20680450c6e4d1c37d836f1bae2a56186827325f22a547bb803303114d1e577839116a14cd62008779000e11843e985db0f8e1bec97a93b127f64b82066c6ef25ca0874a908c63266a282c0665335954e0e4458752f58be25b446e78370a5cb1e3425396029e73151c79c93da8a8b10342a24ddd8eda22044418ddd11ad442696a91091265452604d8fce9e871bbc99446518dde318c52f8651081a2bbc5f4914916a137963228f26956b1bbc2068a5e94d30e3c1c38ab494bf1db46f2874b0e923d0a38bc6f501c20b4438b4a5b94be29a42038a50939b296c4e6456da53a4cb42b652e1ad06178c2f28a90a5b308acba246a79aee1a9a96bc01f27394b2e18595aaa57f00cc97051ab8dee46aa18ac64906293c8635a8f20986f192c61b4121a71e04821aec78706b94aa62fa953ca27f033c9df47dd8b261f722e3c5e10b8d38161628e048d9f4fcc89f450f8a1e15863678560a3570394b43509181a642427b0c2e318393ca637786e918b50bc637d8933124651a404780a905e23b0cb288767121205e497c4a9586a2594425844a7952a578c0038f29094d276e6498b052e7e2f22253c4a7223a5b741f8930d13b6375e8d587791721276ea2b8dd7171a316c5318ae317761de4a62859f13b5375ea2b86ef019a103494087791bad129eb6e83f10eda2e6c58084a70ef2447464e94c50f2224047b0930d17894a5e63994db25da4f0293ec03319c10bc6139856307025a9c27a82f0a4f71bec13992db1eee3894026525d86ea352a631c89f18c63a5a54ad6dd152948467d6860f24b92a5690883f11e0a001c93d8a950442447493e890111b626dc32a874b252e4fec63e5297881a298c62d859f2aa949f693e87950b3e4a1e6cd8b90a4fb366c51a527b96ba536c288955519392a565168b0f168a2d442cf8a94a4eb10342048c16a45f103432d5211800e3ca62db80da9bf34a149684dc185b20f726b7c091012a175a60dcb330b3e259eba98dc112cd1c869088b4489731c8425c87092d79165660d85990b2a296260dcc1b14f11c5631f86f70dc61c54b60456d8f1217a4917856d1e5121b6072886c9abf37e46b78d5ea4d709041af525da7ee278292dc5f9003a059a929c5f5035d0c5618a9252a45f17a49cb52118de61bac5b24e538742394a904c23b18f147fe08082aea3fb1c141574987895635b42f683511be213ec0718986a38b5cb45d284412e9946be7e18fe1049e402a6eec749232910962558d6d09de37c21f8c3f11bba0fc44c484252bed375ea2b91ab0b3e298c50d8a3b1bae2a1a8d5d457177e30f45778c7d1baf1ec41c592109827375c5d243f1a61a0fc2536c4911f591366b198a6d0b3e304a13ac27509b10fc688782351aee0fc4212c007084a105467043f18f1a0da41f851a18f9e50328c5d3cf2a89191e2cf8646a3071cbc84d92ac9b63166c6d840cd954e2e4451a80cd0b3e1d2c4ae5179a2f252dc55a517987120e2c54f5175acd655e28b3d67f1f854576389865d1b7a5c1485386a4a29f5b04956827d224703948bb511d8a22001a6a2d04302ce01546a2511585c21f8a889c72f0d0d4446341947aa1d7032c06b83011bdd437e2f38d14a193455c86e82aaa15f0fcc64b50ab8d365842854d32d281e1b826d7d079291616126b7cdf91b5e35ba4cec64513393126b6f8bf92dbe3122146c2e305192b0e3768ac2a1430c341c18f772315410e6f3952e86ab17bc0bd835486070154181503d8892001a812c8d710ce35fa642ce232c024fcc9f0831d23912e56642823b17291ffe1b487fe992f5d041914c5598aa1bbc64b4c4985c62ca2176c70101a20bb41688c5f09a20aaa57ccc4915f2177c5704c498bce17846244ffd8d6224527fdc76721d523ce3b688f29fef404418e8faa9f4b09f49d1943e9f471d946e886729753)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6104dd5875e551c3178e90951f1b140038a8f2e06092c7da8c2b82b22962547c007261a46b461090850cfa296437d940d23b62a3a610c6c518412a3e5d283af0d8a358c16e8f9715562e940c18bdb03ca2a3c84b86eb158d308617d8d62940b001c1b485b905f3019c00383690f96001c1b486c505f201447b5855118424214028800714b22814acb8aa4820b04141804c2180a21b140038a8325be053422d868714b22a945028a0f8be646a2502c007136b26fc8ec45518aa215543b087c30f4913168ab91ff01010be600383690d8a1f2c3d287630645019e03386fd2b66001c1b48067136a0be43ce85b9255e08bc18e890f25150be6003836900ce1ae43e486fd136a1e9499087630ebe089c11584392be20be477f84c51ba90be60038ee32e561bf476e95c92cd2001c48785151f5e0be48528aa519fe01c64678a0f1405019e4da9669000e0da403380710f461e843ce942f19ce321417d952d21c209241008d6280e3019c4da800706d201c41b2866b2bf50d969e883230cde1d8ca874071800e0da48a995fa80cf001c1b480670f4650bc4da8067000e0da43d0879d0f4616e4038822f063a2e049454071800e0becb348c2080cf26d4b34800706d218fc37b8df3185608ac73c879f289a01c49888311029a0d9400a82ad00ce59bc5528301140a033c952436589aa4c941b24c2b936a001c1b48c2b0cd2439c37b863f0f962e042e492ad2356442267fc8cf02b22822615c007136a0da47d4879b0f3e4c3437b863f06461da4187812f18de2e04a06912298433e3c1248d62936b26d400383690dee57ea4dac00706d226d43d19382936b001c1b489b50d721f2498d9454936b443c117822718420c74028800706d230ac6bd86870f361e7c32f86670ed644cc3e38bb72a0e033c4da4bb7875e2eda615d10f045e089c610831d00a20b9c00383690c7e1bdc9c1879b0f3e1dac89987c718560ebc5d28c6f01a203847da80b12e2e41e45528e09141130aea8380e30be659346f84c2193aa15425dbccdf283e466cba6972f2e5a1104092859d1dbd0a1e1d78cdf2e8e0a1c8cd4b818e06420a569d355143d2b2e5009355140d2816986800726ee0ab412882dd04be280c503844714092a9643d858f1cc22b940f29766951f2b4c6158b81176e2ebc6104a0f942a33fc507428584a22a945048ad115960a14547517994b22a142208a78a22f1c747cc510989de1c72882cfe509c63faa846d2e9230a0aaa7a1c6af0f4d112e170910487ff112c1ff431595aa2cdc1708c1c84df09bc18a46438e0a190c11286729807508c62f4317862e300a797c7030c7e1092781c25f21113bbe31f804c9dcf1b5c36c95fc9db7016401b4e879cb2351c189863f27b139f637693d72ab139ce3d78c8e9ccb08243874e278cda19bc02c8e74879b59bc1e64e178a0e234a6f7c7b11635375e3b785e31c4d36de73984290aa91d4e91384330aa1098602a82608ca718e43b786531dde23843a994809b6331742068c7e99f749d4ac149db8df24bcc25589da98ab43045224c479c4a4dd2601c52f29812f26049808f05552d2637d969b256d2a86b4d8dbc94473b9c37187192c991c5e28a871726751ffe37d93911c4a267226cc6e918a9065e066819709b217ec2b9878d2672498c3998def1b6e288a0cbc5730f1a570c327878d019a15cc26c8507032e0da45a487ff154219141694b4989b203342fd873e95bf561c21a44d98df2033426c90a52695288e1b482ee89b313642b980cd0f1a1ffa26cc57305f62b7c3c6864f06d214143658a232c42136256fc78d0ae60da456f85050f1a193c365904695bf1be467d80cc9543193c1d790391cca5cba4edcb490db921d629294fc8ae70334af18ef3094e033432789db10ea4b7c2fa81f92726309c0038573074227824edc5f503f24e4c3e9965f016a0c0c88b950c930f4a8c2c2444b889a112a3d9cbe51d8515ce5508f068ac71bc473e40cd8f1a158cae180cd0ac615cc56f876f2cae1ecc4c387790f22240448588711112276c3748db111ad276e5e491b72eb1261e2b185732cae1ecc56f876f17422a9c5cc86e905d2178499547b395be158c5ba8779180503362b187b30c8a2b7c0668d6d065e4c5c384825f27ce1e44480890710e21f944ed8c471e16261c5e44c4790e215cc5fd8ac517623c0caa083732cfa05a470b49db97422dd44c3c6e92a851ece2b1878d2b8603342b18adf2a461e44485888911fe219448085730f66276c4c396571806311c3748e971b633a1c4814c47994235fc5e44c0397f62b145f686e90bc23a5a4c3c6f9130e1d945c7d0a325e5276e46d876f17422e7c5538b6d0dd251c4aa0973f08022e3c9898b988f67158c2b98adf2a461e4448588891202236c066876f18061ecc6238db12cae276c76d963f2a0936c63c8890110e21be42128f0b0c6e537c58d4c47973e43045874c0397ee43045954adf8a16033255cc21d22112a8e1398f40954309ec78447b38f661ee476d4a6980aa0c8a2b1c0070a0a033220fc30d14c102b6056841f2489143e25583510ac61d942874a6184e64b54b28935b1d85264654a8383095e061401b493f8802300a066c64f0199194613996bf0e363d022b9ca691e5d15a65fb838f160512e63898568819b194425c893f21d6033437d92e50452088c10e889f0f1a) (q (ReplayFast.packedGroup 6 0x572c28b412f800e1d4c11492392b9a01449688295053a1f1c097862b210e185c66f8a1f038e072c5bc412f94b2429455240db800e0da43cf80670d5e01c418e805110fe1dfc0978a8325be0534a718a0f01b50a161d78ba50f2e2962097c00706d2019c3578071063a014443f877f04522a3c91c80db2ac21a5206dc007075e0a144da83af154a466c8438cde80e3001c1b480670efe43940db832301b60c440a68769000e0da43cf8067261a21fc3bf80711d12001406880e101ca3ed40c38aa52336145c2f98a8f0f8e134c39d4071800e0da419180db261a01c4188814d061e1d9c3b4879f00ce1abc43f877f067a19f417d845b029a04bc3e286f91eca1e3c217805b14ce00da097c7c7025e26742f990c70db213d42178693050d116e5458ba508b519f63b3887f0efe2a3c9f880070df6547c00a80fd0ffd0a160c18aab174a46b4142867d0f2e29546988a2f14123d1c51b473b8f2e38245658a1688b70a1417d873b08b63eaa39dcad314a9131e3b589d32a150eb617d947f0212262a17cc0e5234d0a160c18a3d17a62f5c5e68ab7179e1ba43ee406780ce384c03380d5237e001c06b83ad0056053400d807f005a0924065808f01220da40fe892502b21e8c43d8ea11cc2516c4a4894b072a2532038c0cb01aa07f406b83ad005605344928aa50f460562033c2f913a20a1418e800706d21cec3ce8dd90f46131c1ea80511f8a0be4487806727d618bc313926302b201c2033c06705f20a1439d800706d21e8c26383d5063a26fc003890f0ea601447e2862724c633fa3a9d10317ba03447a0473b850a001c1b482f90f92019c39d8919135a5b3c39dc2f900ce001c1b4873b085e132cabe473b898e0f5414280511f8a001c17c890f1af61d4c7b5873b27d61d0c8528aa52bae294678b8e2d1706281250fcaa504fe575c78b8e2d00865bcc502cf9b1f3e11946a9475385f20a1448784c707aa01440338007137e2a945048a3d071e1d4a4dfc4c7050a0c7400389bf1f6a59e40838e108b1f243c1fe89750961131e142831d05f2019c0038369098e1e8c3ce858f00b20fcc91c89190865163e2dc8dd900a2001c52887c9140a163c5414a058c5e01440a68c2a8b1f189c91844c7850a001c1b482f90f92019c263858f123226b6ace85f12461131eb67828500a2001c17c8067121e287c5d283af135a4a8c0a780cf039e2f742638e0915ca28224d6cba515560ebc50244c7a096392c4d64285898e0a12525c3af08b6165cb9644398e7e1a1a142c06705f210e400383692b0a10bc07f82852bf6292c3d18d7b085e001c39e8a512e725c146fc4a51875e551cba6972f2e5a5d2c220840b20b5292eafd873b8e723daa21cc39b000e0da417c8a4b0f4650fc12486270e7610e2525c28505f2019c003930d121e10bc50fcd7b176d1cee39e8d62850b0be4142873b261a0c8c1578951000e2aac188814d00ce0ebc5d2836905f21f249188a8f0c4e2812157c70122ae020417a82ae940b1d4c3cbc45b2bfd1d4e0c18a51149a294c6eb8a4a8e77001c1b482f90f920a14918873b0a96036a39dc00706d241043d190e6850b0a1403382f9098e163e487842e898f001c1b490e7000e0da43d180da88b739b40b181571a450a16003836905f20a1437a95fa850b0be422d800706d21e8c9488323287e243c7fc8f650622053498680071ac64494a67966b254a0a1222dc00706d20be422d823906463fe419187c90ec61e9407f95fb0e76575c7d5445b800e0da417c87c90646116c3b187a488b7019c82082f906463fe41918311029a46b4487899b14b206dc33e8007154a26e40c18fb521e2116c7d58b2f1662164c50f445b83c63ed48788fab29a6163a17cc067000e0da436282f908b6131c02c84d725be566c118820f1baa43943b0875289af0c7402c822309ae1e843ce93390d01135e05c854f1b6e4ce43cb9238898f0be4033845b000e0da4362832306221d8c3b4930d017243943d087c70172439c21784d7098e06d40b3861f2bd1116e17c80670d8a001c1b4845b00a228147b582a5abf618bc89182a52565448eafd862f2566134c7004a0585f22814003970706d1420e2fc9292940b019c17c845b00a22a0c52c8a05029a1b147e2800705f618bc77fcebb1d2313040ab81631a5d262e072869e88b703fc00383692e0e116a07fd157010255d49868323019e03fc2f795f488b7001c17d86c506463fe46b142f980ce001c1b482f908b6016418e898b085e566c91c87070f2e132c3e34dd58f421e742a48dd288b7019c17c96690d8a001c1b4845b085e3e3c1248d6305f62a3e3e5908483eb00740fa445b8d8a001c22d4a05950629640a68a049317001c03386c508b7439c1b442f980ce001c1b482f90f421e7422d831d1bb2262c547814d029e2a0c84293f0951f014436294890c4e18bc7e2800702b23754547921b054201c2547c0511f8a1b1400382fb151e4b448818070951f0bec64d95cb0a2e134c038498b800e0da43d08a8f07aa4a8c0a6814f13162e9400e8a83019e073c84280b31c122b5a73cc3fd096130861be82cb1e812a3e0288a590c5e2816362815888b70be4948806705f22814986800706d21e743d086c5151e116c61097031ff237646ea445ba61a1b14003908506460c440a68dd508ba116c07280d300420c0405980149843) (ReplayFast.packedGroup 6 0x1e241a7829d1ea1294e1068fe509ca04247ea82b9020635a402f80fd1c52021c0838f7501d2121453388030ff2294a143c0592c0e19a41434a67820e3dd4530c1bf14ab186c7f54a53ac0e50a43348059050f0a1c96f827f25763aca143c433096634f4759420d82123f5415c810301fa38a404381071eea034c065847107da5c6c86c8557050e47742b885671fd63c3c8bd84e7126250a4085820d1db50a1eb8d855708e2034c1f690d902123f5415c81031ad203f47148087020e3dd47f4816514a648b4787828709c23f9c25e909b129a17047ac92071d650a1e2ab83ed019624c4a14810b050e3b6a529c1031ad2041c7ba8fe902ca155c0848fd50572017c07e8e29010e03a40678feb09ce06fc3eb9589032206542e08daf1eb1292e7ba8d69148f057c759497f9bfe54da4a1c7c912fd1b5e171822120dd17ee7ab90c082f71d9c3af864d0dae3d444a14015815e49140bd84ab0e0e35b4aec86e10eca1d9c3af826d258617ec7a8801493630d9c4d88006945305f41398a2882f705ec29992c2947b55ac4814a39a1f63c9a4f6c77f0f0a16fa2fdc5fb13da174a20ec0af2c8e1c14115937712864f4433982c7083a001ca3f46519482194251bd66f18bd28be3768e932abe4222514d56d24c1287e363964726ee36b41734a1d99a23a8a504c6fb25aa09cc3b3804c93eb061465b49d395464b5416c8fbc937f12f484d9331085d26d607887d6935b19a421745818b02162429791e293270c347a0468b861a308216bc68b05ae4f124c5c04f20e2428a4a6c5cf2dd9252e6dd8f9f02be3b7a4a4c08b24bd1c362e19438873b0b14273870d073924ae1b095d4924b00dc1f9892a92331bb4aac46518c7e5144287827325b60d4451c8f0919964b3c97c8a611eee194483c8de491fb1dfc7a148d384560fc2425c3af1fc11ffe1b180048fbb0c4c8c58bb28f431ae43e48783262a2eca39dc77f299a1acc39d478f9096217a39dc7c9000a1e9a225c44b0e751d4e3b4876124d51cee5f882e3164516562ca85472bb51cce3c88775185908b61168225006d0d5e04a86fd09d218fc9c18fa906ae45dc1f785110f9e14542e4972b1daa3dec0c089e28e5b409c7528dbe8e57001c1b447278ed6083408e8f2a86af025431f83570f9e5cac4fa435789d24e0c8bb85cf06ae1c9c3998e188e4f03849c18fa900b20fbc31f86fd0dbe32e435ac22b274503e607c8bdc8d2b019404684dd228506de0db92910d2903fe02880fe8d2b41540b08ed28cff05840b28d048cfb1f0417d8067194e0ab230bc5252a2515fe2fc931921fe5c042948ab28af71cb4393457780b2108477e45519dce453a0bfc17f182913f635a88d30f0e457227ad16f18e5056e0ad815d1aa9135e2ba8912898f379c77e44258df2109225bcffd000d116e37c90a31cdd0e6691991ab27450d9631f9197291a1c0c27e8df0867b1dc4a6c43018ede1bcc46d885d11ae26dc25b829285a7097c8de42a58e06517a150c6390cfd0a762bb857f04190a1e2bd857504190a1610b970d1d06080213ec689275105ce40b88950abe138cb9a88ea81b7036c0b98a1c80cf0384033423990f6398411c8a6f02c2345a11cce6129a233e20b9c2e905c228a2097c12f05d20b8c590412f969a0b845f340db85c60b8452340ab9d423cb2033c0cf06010016003836900ce1dfc0388005190a18f435780ab0f960a1a055c6af01b60d92002c00706d201c47098067000a02ac0b9930d025d05ce0558e130efe0c740b9805909ae08c48e7820f098d05cea3085510eca1e84143412f864608e41039169061e3cfc1f691dd006e431c963805724b502ae2fc879f0f461f1c10390ff2e02149c02c812e800b001c1b480670efe001418e9395015601c43e582a50f4902ae00383690f46019c002831d00e2384c05595fb0bea57343bf800702e6326cae591b3200a039c16c8645295505ce4c992d11f1a0a740bc92df0a6a1a52055c77f0bea02ac0a6814f2ac205ca055c007075e0144055908705a502ae028828480330a8417d400580e2001c1b4806701fe0c8c00c80ab2bf61da43bf827d067a116c00280d101ca0e6428b445b81fe358a1ccc62f11f90cf6b8382fa84fb0c8c2fa8f3f061e1da43bf895104fa358c00280e508ae18bc0109645256509f68b5872b2b4502e67e4901904aa36aa055c3690efe439200cc071000e0da43cf87a3015602e400c854e8157001c038930d0646019c1b486b30f3e57ec19e8689061e1d9c709827d267202aa13ed0c70df61b9492b827c867b001c1b487a300e20c8c188814d01fe4c34142833d05a7337c8cd974b2e5e292c2058db31e663b5a143c31d0efe374c263943d231e03948024071850e0c74003836900ce1dfc8438067000e0da43bf80710f460a1c18e943d0d290a1e003836900e21e8c033828707325aba143c32300e2019c00383690f460c3c3d0828705a6001c50782fb1ac6495c12242d3800e0da403887a10c4e5d8a143c76705a5036e3bf8671270e3e3c12282d701ca4b04a414071800e0da4033877f21ca001c1b4879f00ce1abc03880db24825b3c29385f100b21f1c097c4cd0865036e00383690f3e019c3578071063a21fc3bf80db07aa04bc1438c9b2b96283c28b428795063e34507800727e2381c68e92a70d2904be357887f0efe001c547812f1936))) (q (ReplayFast.packedGroup 6 0x98c7ac4b799fd23acc01e81951fc611a429d80770fda1fcc44a88c32716168c7f2855707ea5d947f64b218a22211437a85c9085e198c7e349bfa07601da422cd69108a121c33489bf0f9e1ce459a87c6937f19a402c8487164210bc10b8e8313aa49044df4b2180760fa433484871d6612cc26584cf1c522c840c8819b03323dd47ac8623039a575494c4b2181d63acc01e809f0ffa210459089bf0d8a436c8594b35899617c42174b31a4523d62597c3ef1c9a429a239c473218d2c8e75981950aae15c490a8f0e964318bc5908f748e4f00ec264809507de0bbc9e44485890a155c75981950e621c9c74685711fd63c3c0e4965321aa1fcc9c6911b1ad11cc625e84430ad51c9e591846107de13c486c932d218e00ec25e96f90c8a1c9c1c295350e612c8e23084bd218e3a6c8534ae58c5e3fa2301ceb3021a066c0218195241e5a82221cfe509d200ec30184431ad2124c30d85171fd6072c714804f016a254478844438c063f947598195007601bc0788ae50fda1fcc44a8841164206440cd8e292d8a3d247b285cf1fc63d6c7f5910507c605cc2218f0f0aae075495593571ef609cca794b21832a186cbab8fea95cb03c4759803d00de13a40ca803b00ee11847ad851707de426c7f685d1253e2112301cfe503c63acc0ca8f59021e064c0dc8ae51ad200f40788b21107e20f43f8882900ee05bc3018f5a9643078c7f28ae51ad203c47598f590372064c0ca81e895cb3d6401d861b1fd6189c1318e29009e06bc05947fb9d66064c08781951fd21fec9058d6910572b2c7f1436d80763dec2748eb3105647bc5728fd5194e0b2c1b64ae58372065407a81e895a7065416682d91faa0a0c7f04acb87de014c2448e568ff73acc21b80f123e237a47f58fe32d96426c7f285c108ce42e221bc1b91d66043c78784371ad203c48948de910563f8c0b786038b82426a21bcf0f1d66043c0ca909d1fc6482c40688171b2e07ac7f2855721310a0e07a91c6839713a404a8eb30076010c5658f750c5e073470882b1086e02f40e581c91fc23c3c1688211166a045c7e88fd50506180c04e8191030e47548f146039fa23fa43fd87f7228221449c58fe307de426c25e93192d824d64ba08fa6886f3fa404384e9012a00ec56980eb01de35a47ea800f194e180c7f183ef213612f498c96c1086d2b4e2ac84e300ca450cac491410b824e2c84d8fe29597021c27180651d66065401d81bf01da066c3eb81e9056220fc7bd913503aa3c3c2af965284c73acc021808709c601940ca810f038a066455b8fe90c5e3dd407692b524ce1f5c41e827f056220a40b791ef0b820dac13194c324923f4255bceb3021e138c0ca85592872170484d8fe315674e2caa8920a922713ac23d89129097010491f468d9e9238a2074c00709d6065407492211af60fe41fb868d2cee1dac186884a81d30654074830d0616212e8cd884a94df42746b44a6788e213ac89596470a2d298684e8fe294973fbc15c8fd4948f4e3407591888027225440b8443002604ea0a1cfc721a6050a4dfc6cb1fd913de2ab855b08ae13dc7f548d5832a29622d2d1a30b4921163a194288adf119c2ae820da0764e320cac47f1ad208340ca856b8c5e3dd223fc103050f12547f6420d9fd2058c7594195948e35a4759816102e33fa4249810380760202074c47f0ade159c96640c583362114b5040a1acd23f8a01dc0e9021203f408381031faa38a47ba8d69010e00ec02f81951fde0834050825500ee3e9c23080c5053a581c808872f02e23f947ad82870cd2383c3fc86cb1fa226fc1598fe709ba200a0b8c1951fde04247ea81031ad203f4714820d0142581c01d80e900ee0a7480881071eea0314230856b02e209f43448e471fd63f8c2ab8571265a0f847878fe7096a137c2508eb3114a44d4b29456b853a3fa4230856b069f09f47f6429d88d2119c7f18fed02e23f92062c1bf037629847f58f0f1fd211a423388d51fc502863f787f90fda21440818d6901fa38a401d81071eea04247ea80e9069e03140df81bd037206ec7f58fe11eb23c3c95992ab2ec2045cb63836b1fa202847f39361096a3e9c14e8fe291ab5b2c7f2434f8fe621043f787f90fda209c10681031ad2041c7ba80fd1c5204247ea80e901a23acc0cd88d52576079c0f78fa704fe0eec7e893a304163f841b5935323de3d62106c103020e292a0cac1951fd229540ca8fe9041a04247ea82b9020635a402f80fd1c52021c0838f7501d2139c0df85cd100622843f887f910763fb4248834f1eb6299c759819b25760b840f34a678206041c06980cf22f615c491e434f9ad23dd4523938c832b08347f181091faa0ae40818d6900be03f4714803b010e041c7ba80e908d248fc3f681951fd6139c0df88a0832b03a408180fd1c52041c7ba820d1fc635a401d8469247e0d3c7ac81951bd23aca1a7c7ef0ff21fb41068fe302123f5415c81031ad2017c07e8e290076021c0838f7501d20d3c63b88a11fc206ec7878117014212d47f385cf2d8e063c0c881ef14a70de47e840a18142027c1418191276e3f421a7c0cf01a2032c27284e11fca3f9c70d93fe841b04247ea82b9020635a402f80fd1c5200ec04381071eea03a41068fe509ca294c7f48467247e1fb463b88a11fc206fc0dc81bb1fd63d647879429053b045c06592732cce) (q (ReplayFast.packedGroup 6 0x260318fe1037a29547f4807b1fce023475982c500123f8c0088e29008603b40508a6f0253017c09440a19d660044714819b01da00247f180631fc20b140de8a551fd23fac03d8fe7011a11840508d6900be119c8a18fe5225248b478740a188c20024050401180123f8c52a8fe9002205dc02b803b08ce3f947a484cf14cd00460318fe1058a06f452a8fe900f63f9c0468eb3002235a402f803d01e204a688c923e802300247f18feb007613b48ce84890d3e428a004c0631fc20b140de8a551fd201ec7f3808d1d660654200853b018a35a40088061001201947878fe501d638a40b7812909663c44b80847d134504a603d8fe707ca3acc0258195081e2234449888b100a127c09585c10322064ca458f5881d712d47a5401180f63f9c0468a551fd2018c7f081bd058a03146b48eb3002205bc71480ed096a3d3c401401180f63f9c0468a551fd2018c7f081bd058a03146b4801101da38a47b38fec802301ec7f3808d037a0b140628d6907ca3acc29d804b032a450c40192c5102222448a5883b081e12cc25a8e29009e3c4407b819104fe0a0c9058fd500224ee448d8fd0818b017c23480f12232212a031ca551fd23fac03d8fe71d6600ec0ef84ed175a3f440628fe3009614ec1f280631ad2017c23480f110961fb43f787f11116223c20784b51c52023c4f98fef12924d440dc81bb0b823d64787818f022e475493940639d6629547f480c51fc614ec7f5807b1fce065401d80631fde3db44f98e29012212d47a5810f1eb1018e75980c51fc6012c7f581df007613b45d68fd103c601ec7f382bf00c627bc048808f1eb206b424e8e29124212d4a39406380f63f9c7e88fe31d6600ec7ea8fed092a44f47d3820326b2489442d8e291152018c25981030a2d03165378feb03be00ec2768bad1fa229547f4807b1fce0234759819501e20314233829d1fca3fbcb8d96cb057e155cb168f0e818b03c4759803d1fd6077c01d84ed175a3f4452a8fe9247e1fbc3fc80c51c52066c04e81ef04fe3f5416593851fd903163f7911f0fda2144759803d03be00ec2768bad1fa20654047919d1e9227cc13f81911fde246c0088128818303b407896431c5102de359894280f7025c05b847900f63a347f540b781d638a40608f751d66066c05b8fe30096025c0ca844309664a446b48f5b148d01ee0608f75037e03ac7148eb301da025c0ca807b0aae15c40628f0e82ef35a40b7c461282903ae26180ea82073c444a880f681d703047ba809709d2110c1fa8479265a436480080e92dcd0306317809680f7025c24c90c700f6098a05ec8eb0abe208444e9242816f025c3938e29090a11cc3984097812e38a405e804f01d602dc7f184c908ee2cba05bc103032203ac1fa84f101823d6405b8feb038a3acc08780971c523fa40ca920b101a209c0b785c1098612c2081c0971c5202f4027803b020503ae04b8e29017a013c01d80eb0207130c05940eb816e3fac7f48fe51d6603047ac810f012e38a40ca819115661c9c7f140bd816e3fac0608f59012e38a47f484991ad2072c0798fd509860fa41818fe508ce02f40c88ab6817b156475981951e924b947f1853b0b4a4e2a05bc0971c52130c2798eb301823d6408780971c523fa40ca803b01d63f8c08180b7016a03dc0c880211ad2482c6f484b1101a02f42e0922a82073acc0758fe3009613cc0608f59021e022404b8e291fd200ec13f81030042013c02a84b11ad23e9c2e0805f08d242e47ba877d056209b47e8820304ce21543ed83e307d23f92081c0eb1fc6030404b8e29007602cc0c881031eea06ac0bb41039d663fa40608f59021e065490588110206077421b4177835e1894bb140eb812e1c9c71440c1812e38a424c803b098603ac7f580c103223c447b28d69039603c47ba86fb214903061b685d10076025c71480eb1fd6130c7f480c102ee07347888f491eea35a46f58fe281830db42e593190076025c71484c31fd23acc7bd80c11eca3d245ee8fe325ca14ec57686fb263903061b6803b012e38a40758feb09863fa404a8499034e57b47ba81bf018207fc6b480f1039507fe158804f01ee00dc13f826d03fe57647e882672bca2b4a060ceb3032a0f841f783f51fc63f9429d84630ab203021b6c03b012e38a40758feb098613a47f48eb3032a501c85384b11fc63f941f0853b08c63b32075c4c3129a008405a86fb2145025e7f48eb3012e010c0758f7501da066c5658feb06da3d642e7909b1fc614ec3fd8e0b1e1d1fee95996c686db03ac7ba8acb1fd63acc0cd8fe9021e06e421b81dd0206204486b87fb1fc620f484d88292edd040e41f836c81d7126408180eb1057188c7f54103905611f4081482b90563f947f4828700fa3c3c2318b7880fb3fa475981950076073c03e801d00a6052c7f193012e612de67f28eb30a76010c0ca855d16f2505c0638b7c96f314ec7354acb893203ac75980431fd2065401d80ed037e066c91d81e909662b2c41f8fe322824e2c7f2847d16f103ae6b480eb03952de627890a712ea145a1f4c3e9164311ec7f643e98986429c4ba900080f700ec23c90c70c5e3dd407880ed1ad238a4027807a84c711e423e81cb9fce3fa47598d69032a072c28284bd1a863f8c234853b1499072e6b4803b16f2426c98c8b2107d20e14b048fc708e20c0c7f28e290396) (ReplayFast.packedGroup 6 0x123c7ea401180123dd40078d69216e3fa42ae84891d66043403d8fe709ba019404681950076594c44c91351fda123c0418fd50a2e17342778fee801f01ec7f38195001e15bc7f4400f801215aa006cf0f00f63f9c7f284dd00123dd475981951e92069c7ac81c1001a3f5484e8d69007a03cc57284670aba01dc00987ec801b015c83890a4801300240df807b1fce3acc0ca80111fc6012c006800f002e118424984791ad23f9407880770fe21a5200bc0111fc600240df807b1fce3acc0ca801700c638a200bc00f0022005c7f2809d1e623d6a00bc00f001a01ec7f3800909be06fc046803b014215c45918f0f21aa018400b80c8813b003475980111fc6012c00481bf00f63f9c0ca80c10d2a45043f880772d9a02746b440a1a442008427580a1291102fe27580a10a2e56cc05940a189a61a7c9934063896a34ea00bc0f12c85003e7f480111fc601ec7f38eb30012003c7ac80a1011a137c0df800d018a35a403180170b82522c7f681e31ece4aca050c07b1fce02340088fe30012137c0df800d018a35a4759853b07ca0654230847d1d9a3f9200bc07b1fce02340088fe30012137c0df800d1fd203146b48eb30a76065405f88bd0142118400b85a281433fa405f88bd1d6601ec7f3800900223f8c0078f59011a137c0df800d018a35a429d83e5032a00ec03180c31bee168c466846311463f9424f84eb096612d405040c383aa17f403d85570ab24d5c7f284eb244211741fb935f29664dfc3a040bf80f63f9c04680111fc6002426f81bf001a03146b483e50076225444588cb2716127c6fb8fe5096612d400b84eb0143145c0818e28801f043c0c985c321ae5274981400d801200ec0078557001a35a400b809d19ee3f9204ec0090ab205c200bc47d09263f942ac8fe8801b003c004800d16423f942ac8fe909223fb2006c06f001e155c008807b0076005c7ad8fed09d611740418689001a459200bc01100de030c00785571fc6002400b8fe509d6488422e83f728fa27b4074862d28fa1e9c2df4017832a3acc02580bf00ee1fb4158807b1fce137c95881730cee3c3c0508fd5002e1cdc88440179fde1c2c7f680831861003e05f8eb300223f8c025807b1fce065404e8f0f001e35a400b80c3018e3f947ad89be818f0ac401d84eb0ae2488422e802f24ee3fb47f08689058a3fba061cd691fc63acc0ca8fe90a7611a4b678a4c802f3acc0088fe3009601ec7f3800909be065423080770fda1fcc44a88c324863f9423c936f1fd1003e03d8fe700223f8c1f280091d660654007846108fa124c7f296b71fd1003e04e8f0f001217f403d8eb3001e042c0878f5903aa03ac0c792ab2c16052a007c09d1e1e02847ea90ad1f4e030c05f80111fc600240df807b1fce3acc0ca803b001e3f44a0582bf04063f847f7801723e62104048808f190e07a2007c09d1e1e02847ea82b100223f8c0048eb3032a024c0078fef058a3f840ed88f51fca031c5598fe9092e3fb2063ceb30322066c8938e28801f01ec7f3800909be3acc00781d51eb2064c38640a180760adc15982b91fc23f447f7809323e5027675996a1226a20fc05f82b1001206fc0ca8fed03da0ee416f91731fa9020e3a1872f149500460048eb3032a004404e8f0f018e5a8489a883f010602fc39a40838012027478780c71d660434050846100f63f9c26f81bf011a065444c893101e23f540418d68818f155c2af80c681d7024401d82b101ce13bc7f782c5057e294c7f0409da13a35a47f6809d1eb2017c008807b1fce002426f81bf03c602340ca89b5022e0754048803b0562039c2778fef05720b1415f8fd51fc23f443a18379276e4eaca0c409d9ad203c4759803d00be004403d8fe70012137c0df808d032a00ec2e19303225a209c3fe80c910760ac40f383b905be3f548b994c7028609fc04e8e28818f5c6c7f240a1802229bc00481bf1d66065401e80f100ee49943f940119d6606440cd868c801301ec7f38eb31fd629547f4800909ba13847f28fef002202846b4803d247e1fb440b80c71fc611c491683ed1e1e13dcb5040c79fd6295403d8fe7001213747f284e11fde00447f48eb3014235a401e923f0fe621043f7888f0fda214406384db007614ec1f2840f096612d424d8e292172023c7ac81d9180a039c0078fd115a63f540c8935917ba3e9a050cfeb14aa01ec7f3800909ba3f942708fef08fa42747f180630afa0d3a031ceb31fd214ec03d8fe7032a3c3c086941501d638a2008cfe90076118414e8d691fda3374723400980123fbc52a8fe900220a746b48a6100123fbc52a8fe900220a746b484611fd6118c7f28fed02de09f471485570afa180c787401180123fbc0318fe1037a29547f48feb00f63f9c0468eb3007602846b4803d01e248fc09487ef0fe60adca0587f910823f54602801103b238a47ac8297032637a48ce8fe2814300247f780631fc23fac01d812b02ee028415b940b1faa30141098fec82ef29547f580651fca0184787857d1fd23accb65847d24423f8ca09853b134504ae7f580ed01ea38a44c58fd481433fac0048fef09f6018c7f081bd00f63f9c0468eb3032a00ec40188a10ff220ec0088e29011e02840c98f5903b2039c1668fd5077607b2050c1bd00f63f9c04681950fad00460de8eb3032a066c95d828303ce09fc7ea83b924d9)))) (q (q (ReplayFast.packedGroup 6 0xc84395930d237e1b2c364865f0cce089c9ae890d1cea0f5408b837f1dd6047c16b89e307f61b7208bc6cb121a4c34113830d237e0c84395865f1cea1b249ae86690cce3e8c11581ef13aa0f543c38051225e0eac4ce907907061b6408b82651701045e2df94c9214a045a0f7d30d0d96089c48691bf061a0c8439586c926ba197c73a86670f0e07bc1fd80371e0e047c89783830db226720f7c6cb121a4c34113830d237e0c84395865f1cea1b243338787246646ac95b82d70e322ecc1bc92a883db001c17d81ef219e0a540f6868a83df001c39581ed85f2019c084947f194e53ca0f4c2f92e39079e6b280c483bf1abc48a41dd9b021e8c6c641d586c61e0c18594372471072e3e486b30dea1c4c9d392bd0e8d07167d08f9d08ca35520e0d6e10ae506ee2dd81b986d2529a0d5d6dd0ae5065610e8234832710840b8417b9426453a0bbc6bd2d3905ce2f190e3292234da0b8c6b1270505be4958572828759bc8f541298a4a4bf2087c10f29c2387a089c0072c05043e50c8ad50b3a2bb204bc08f135618a44af407facca19ba034c37d07020c6c70340538c8219ca004c7cf141e01a41178069120a007c04b85110f9e260c004863f0dfa19cc3878053085a293c2df8faa80d3144403f851100d21ae4087811300d208743e780970dfa1ae44c18511021e56cc094800713720dec0a18b3915ae1ccc458876d0306302c2f386f311f1050e0c18c09166e2b545ec809b05c232c418a4129821e01a411585110d72044e1f88c32821f01a435c85110012043c2a68dce8187030c6af410f8bfe1f3c99780690d72025c28887cf1306002431f81c308ba17d42f485f1223a043cb6092ad0a2a4f3cb2a96c5096200cc0948cdf0226038413c818902860c2c2c7816f069a12fa0b7caa50531050e3c58c131fee0ff2094c2d10c7e1bf433986b9012e1f3c4c18009038635dc35a91d506ea1e2c2c741138dfa595433996c5279e145435c8511143e4e8c7c6948b149e2a94528410f8e5e01a604b86fd0f9e35dc28a863f0cda3ea4b958511130600246e785f50bd217c4313862b09aa5954218810f239a01a408981170e2e04a209ecdab08ce414a094d3771f1a2b3a08bc239149e4b8a089c7cf0f4a1e0c00240699f5247349e280050c7e1bf433690e1031a1c54034952d0f42293cae2410f9b9e189c28887ad0be200241e940978e86144404b86fd0c7e19b43e7933f0b91025e39b92ac80af0e8c1ee40098a22045c094822b2c7a1bf43e7810f0c7e39946bb8ec7044e08bc089800704320ebc1ab866922ea00241d7807f06d2025c25f8ba5025500261d7807f244600240958ba523365d3403a872f00ad04aeadd8d9082531f3c08b810f0dfa044c31f83f10ce623040038129075e59046f9812b22360da48b3412b8c7e230437e86730cde045cad9872f230617a4b1c8582825318fc46080070dfa19cc08b811306164f649ed871510fa585c2a84117a23a4c3408b86bb0251045e1138d77061a18fc11789851d8e1bf43368511022e3a7c7c6933329122c2a094cd770c7e3b1c00381132b85045e37e87cf0f8e17a4ad9948b0c7e17c433690e11d3e06240ec94890b11044e35c969c821f52e44c1410b8f9e25e2081ccb7086903ce761837c81df3894b5f40eb8b6e51da074d0812a2503262e89078818f167c9e040c584760032061caf108822b52060d661224a329a05ec7830f5502861c992d32e95020e37486ed16ba1bac3748c530dd231cc04186e9017a29fc3dc8795120221bc464809d0dd202bc4f48c8f2ce649142008015066e05ec641832f269618446dc409d8a3a255a041c6e90106028405e8795120221bc04e8b012782323a05ec6e929b502863748c7281071ba404e808318e502763748a7e81071ee42cf809d0f2a240443780830a81027637481251601020e28c86e7171d01f6126868a80f702a415540778be64c72030c11329c5015eb588d9e80933594006403d80a2131201dc2e5071a0ee413f90cf05f608746668a2e802f1f04a9d891f07b5004e01580311f9900469048b90801b0024590800c801323540088fe308fe35a40048f7508d22b92008cfed08fe003401d84eb0022211428b401180123dd426690a4801f043c0cc870c801b00247ba8fe5001a003c948828700f9003e0048f751fca35a40098eb3007a00440c8800f00f63f9c7f283e700123dd40ca820d1c7638a488f81a71661004600680110012349c7ba401180123dd401d800d039e5b840fe400f8aae00247ba800d234a4c7a006cfe51e1e003c006855d02e10036006807b1fce3f941f384dd002e004440c401780f63f9c7f28f0f001a005cb66846107ce13740078eb3021a01940468195007604f40f58f45064e3d647f091cd1f4e012425088a50fb6080c8b08fd0802f01ec7f383e709ba225c008c8a30941003e7878fe500f63f9c75981951ad200f4007801700225b3200bcd691fca00247ba801388ce2b92007cf0f1fca157c2ae8feb1fd2002430f8f74801b3acc787810d00f63f9c7f284dd00123dd40ca84b3001a3f8c25a8e29001e3d6c05e882a8023226c44e90d50fea5d6cb29400f9d66043403d8fe709ba00247ba8195009e3c4471f90c303223d647f481c108c6157490580131019003678784b31fca00247ba800d1c52003c6b486231fd6072400880ef1fda) (q (ReplayFast.packedGroup 6 0xf6419e41a78bea1f2c0d396b30d250b7e212842e817708fcafd95af0a0a10dc05d82df233a17d40468087011606d40fb83291c6e33bc9e780c11c56094c72042df87de121cb6c86f70ec6325a05dc505086e16f4230954d2bf617d40c8808701160b7c0d98001254602ec24486d31c711226043808b09121b4c71a44898a76271a05dc08d010e393c72d8dfb02ae1222005c0bb0016021c0458ce31c72203c71a42df8b7a064405d800b0112022c07b82df034e13043698e7f1ebe3d744078d3485bf03dc2de954d264e380400e83230ec65b6416f814d04722512260c0bb001602240468f6f1a7e3a2c4078f68884b1f2c332866b2d3a1ffca2c87a687b3021c6e786f701b604bc2258075081633aa19ec08d010e022c72086d31c610c7e043808b030626644b589a513420e34170969706790ace159871084d3594437d82730f6508fe4fe87cd06ce26c4aa683d913e203144c7409d863e472c260402b805600cc70e8a8280db01b4aa68ca280db150404e823f12162224480885d00da0c2c5b0952907260df4191825f16c208744e888e9194108fe3c887952bd6163488093e2813b356404e823f0f221e5464c95eb0b1a0fc45ff92bf0b5a4f8a11fc90b111201b42a08b0316c20b844e78a84813b5b840368a990a821db45818b6105c20884378889f18c630742f08c5719224c5c11f406d84d2315c04e826925ca087421296e1113e1374377856900da2c0a26ed2e5043a1d2ca7b856916061bbc86f442591a63262134c09d16065b842b48541150a0794134890b111227ac4878ca084d32a1483d8795191238549f1409d884a13741348c9118f24f8c2ee8795013a240226ec30b11a632645428c570dde1a6463c8e1500e60c8c64495eb080208742cc8d20884b5b8451443d38442044211fc10b06161be425584250eca1d7c32683d309ba1f7411f4541adc22fda298c3872c7d14263bb85090b224bb228fc30d22e110a618689d2882f0da4adc41bb837615fa1d3c9b32b72181498683692b3a105c2148a8321290446088917c874b0e941d344df8126025406b80d927c9003e26f800e8a0f00d437d864d04e213da27dc649251113de36f94f50dc513769e790ab0dc1056eb89815b09b913ce31c856289db1e14a2e424b84960394ab844e9a49a5b0c31a44e78d7a4c82270d70520b20aa226ecd2f02ca3c0226dd2a324d2162226bc52b20f11356334939489a75054b88827d23fa1b12014ca251a2600a2262c52b2df25bb42c444b5a3c604647d844b38c8a1a2485386dc89634d8c02b44a3881a55bc1f443d9a50a41641ec44a1888a298a24fc6cb0d8e1c4c360449d801230c224bcc650bc6310a249ca4305d229f2248c491288a3622248c9c1129d123e78e81551b11122629d81310b520f9e46288148393281c5018a170392285214ec3632db20a721f2c63906290c7e0da915702b10b0e61882e32ab50b06115831e854310ec1504205871e47e44e741c985d254fa0cec63f026a3bbcbb68a3683331f14a7440739d5e420a025c46103321ffc1b185572d3a16cc3c0804b203613ac0e4901d1f760c740ce8ec1251a3f640b189132512135c723852b0af219dc80f902300e63c6c27382c305824ef480a8f632686075c6d741c989d611843ff87810aae0d8c02084691f7e0c740ce8ec5251a3f74489928909ae391c2bc86af205240b478e84e7058607240aa810d16fa01cc205893d1131012e2ab84611ab636246c2831d08c634046c3804b0a7613ac946891309ae15e46c58d1f288a07245be41998f9611844ad81990f521dfc6bd901b28350666809858d03325c620cec6911f8906664ad8461201a5d946bd86af25bd04461c686f110ba06749e94043a08e155c0488093011e3dc48048e5d00863cf41a483451ffe4154102882d1dd9010e776832701223dc4a01881f0fbe2064088809520da023c72e80932012411c0cc80432326583c1a18fff1af23d341f383e50cee41a484f905e890b3e3451d908f2c1d000e0488093011e0eccb3a800284cb09940e5447f8efe443223ec76f23ad11e62f88bab0aa911de37788db181d11ce174833688e30b8411085fa88bb0e1c812444384564562220c63f0f3231c460c44378b725c0424390e688635444a539701063a128a216c8db12e2196a215c59b25011086aa58f24881f1c0c21540f39c6603ca009c01d00250fee554897e875b1cf41d643f589d645921f4c5e30a890f8e015927c87c35b8481e431b871a0c6a1edc5311bc10f4e0858560879308a496c43a3864e065a1b6c64916ed0d5e01692d6807f1c6401f434f8122265a19fc59f0a3d09d606b827485fb14b417e43378dd61c920d0c38f03410c6e37692dc862b178c77c42df8616231a165c6450d990b1623083c8857f016480742b7871e191a159c5bd000d0ac63d382af86c656bc14ed69d00090a662d9860c852f234c614428392a20a0c49d4287861a50244e98283a5a60bb4551427d80a20aba133cedd1ae5027643788c9013909963c38dbd0e2619149d3887f0d661f24a3a85070f4e0cfc95c4263a6c6053a126c46100ea19d46b942198f222404483885d0fca23a430093c684271054660420d81ca12c2101cbe50f8a57ba0ffc4ab0df237b42f69577045e336c6e893ed13ea17620fec159068a33ca0f7cf1f1b1a05547644117861a) (ReplayFast.packedGroup 6 0x72e86088e3109e0884aca40ff88c2001c12681cb192629ec03a8c9102e611845f682e904ca2e6411d825b109a37cc44280c5139e1e8c57d80ff1ae109960e58443051d07760ee8d88849b29ec03a8461049a2e6437b867506c63672126ca7b19221bdc1264259800e2fb2126c23b064e397c12641cb94f601d464884610f921bf435c867503960c9cb8541cb8d7238345cc417388c229ec51f859718d638546404089839608dc12c821d011208845ab8c23081614dc3278a8f189610bc1328c810e7605cc648426598465a742d986b309a629ec51f965a839702241e68329011208dc8778c810a360cf429f88b511be1f2412c8265192218e42228c4b28e21bc45ab933903950cf6044823721de32042c98a7a84cb1afc3bf8e16846f0ca40448c95067a312c377840d0a1210ac11b826484b30ca40448259192a0cf462586ef081a142421594d704cb32046118f211921096604485370c9e0d04611840b04ca096457d8c230f9229ec03a83d90f4657742358d9287b3492c2178fcb00a236d21a0c08906820f36206881c868302248778c81065216f443f8c910c7229ec4d4865684cb02242058259068222d446f865b0cae1bbc31c8c4b04ca32421a0c58d08165bbc53d42598f9221fc8798c91173218e411d865711c6213c8d88258839708741a081cb19290d0619e92e4839702241108b57043a2bec1c783b922b2072c1438c912cae375c625833d8a160222194c0890a6e142ca7640899926022464a86e914f60c6e2cf95628113022437c8076855f273c53d428f80962d5a044cc9305d2312c20686e901120874738408999260ba462594e50dd21dbc8ac8b991d5202245e1404b97da09fc17d8c9305c2012c147901280970e34170827f06c62e640258c910dae08eca9f8c8f17861bdc6f995fb00ee2bec3da8c351895012e53d86ed04fe56bc1578c230d5e01d4647822104ba212446d839b0cb61004025428f94f61f2c4ad828f19221dfcad786af0f52308c6478075044207740288fb6851f441c6408a7b173204dc062828f1e310a46193831b192a26c4148823b19210c6e1938573191e234c1f88b57043a0c6c192800919250c9617191811b350c6e0038779064e15cc647823b19225234119885919021ac41f8821d11a62d5c113822f13be2c5c0048c6b29da324c28d859115860b8c6cd870927ba241c47f86a5109a22ec21d825d0aca055453d42cba9da3a5a148c36713620122147c14f01c25e1a146d02b04a63ffa01cc7650a5600e43514119868204648f142898af20aea11fc079064907b611d8a3483474fdc0fc87d3000e309c28985011d863c8c1ee415b9f5a16c4003413d9102249a08ec771246d02361c48e7c81170e342794089881a10b44778472810f1b2c0f6902e810b06340c5803301c2038c88b401582b657143968a59027a119c928942a8017002c00a89010f221ddc3ca89d71c2a0a32022c59f14750056044830d008a005442e823f010e022c2f88dcf06460874042831b12f9021611f8087011659244bb404581124c3404480152baa0c3496988db011a0b2c0058085059e088c4ea876b0c8a27c43ba8637008902361a3808c8113005408e899510e2002c46989e711b608fc044808b070e0dcc3ac83050e9e0c8c022c2cf0016021410e82230cae01144ea8401087e26ea08ec1a313ce217411f8087023a3f3c4b2411d823a0ca44be41a390ba08fc005808701160fc410e811d2c92259208ec85d047e021c0458387051225f2085c6f9094a13bc36e408d847e0ee4672800a802b271c147810b11920224046916f002a26ec4ee8085044608a49d990fb0c424bca00ac9bb011a0224464916f13ba0214287801527f212ac2f692c327de047419140158bda1bec3e38085047e0ee405780152d4a5832085c8c9010a022404682910346087419e916f079a25b44b9810b03fe3cba1e6c21d10ba08fc043808b2c910cf642e823f010e022cb24896e8523279c42e823f010e3f3c4be428f80160cf4165828f10ba0874148897c85970b2c0054291847e021c045838d05210cf645583cd138d0c7e10e92e4851b271c2cf8944847f08fc146800b1b36263a11fc99f047e0c7c19e43cd811a021c37784ba867b002cb70857313cd0c7e00489f6847f267c146800b0ae6279c00588d3047d0676139865103390b2e46989e6847f25f4480885d0dda0b2c10e823e8597002c2b9828f87e2279a146d6e1133d08fe043808b0519068e1f8800b847e267c00582cb12f9002e005838f0112021c04582e1063e0cf414787b9034620dc443917c863f0c7c005433d90c222148be43298442279a005c00b12c10b2e165800b047e0224046808713ba25844cf838f067a271c28e8328867b27f40058961047e267c1c782cb13ba022404680870be216bc4eb85210653171c18fc1e512890b7e05b86b3055d0b2e4fe87cb0bd25d8a0d3c76f27f9002e00589fc81df0c3430e40c185960d4205dc0a5015202bc514817502f209cc49980ef0a0e0b2c1e6400bae0e08fcafd80bb0df257ec2fa87cb001616cc3ff832506421d8c3d38667253618bc9c9400babf61b9c0c8808901161b3c18f82df001603dc06084c10da63d7c7ae84691a69030607b85f5034e21fc21c964500424a22005d5fb0dce1b3c18f82df0bea064404381b5000207dc71e800b0182))) (q (ReplayFast.packedGroup 6 0x1c06c8090817f00bc1f684fb017d009601280e3029502fe018802d003e00fc1f68f830616001c49b80bf08b2115c120861501da5d242bc843502061d4cb34881b0d5e3b6410d83f105a257e490e8a891892051e1eb8968817f00b406980e309e21a9c83b86f91d0500fe01f864d028e09ec27c403fa37e0fb47c18007017e0074b8781871d3e581490c8025007e485a0c3d70f003a0fb4322863f21523b848b441038062007c081952c828f00c400f91bf07da0c2c22c845725ce0904291857929aa54b421a83631036045c65b4141844609ba05fd1bf061602467a88039a2b2580a017c03907f20fdc0108033005e00d41858e752cf635ea021c05b08b100e61859221251200e402d80870086090c11b8eea810f0c2c2b897490d2e3baa02dc30b21a21a442bc8eea8087021c91081cb25120624275803900b602441b18f8306161f043e2804301ce051c3078eeb181a42fc31a869d1c223e347d28f988087151c01680930036023c0218141046200249378516810f072c910818909d60d8c04380e7008627fc2cd85a10a8e24d2043c1cb24424a240c484eb0072016c048830b01aa051c77582410d2e1a7415d96052d72261471385750162015404390a503c1021e1b1951906164f641cd8007064e384411c92b3031a2da4508836b0dba399c48780db010e301c818901919a64cac1ce40b186c6044a048c4eb06c60c2c003869f1792039c0a38eeb04821a5c4c282292c05016e00381cb073648841b183ad00b6024404780d501ae34a48b98e15035a5224058804280b7001c9448f8300b6531c17d82430e865b9a058c029021d016e01c928924420624185805b2c7658142bc8753059e00da02dc007075a4a2491084eb0616192434b8eeb028a051c01b8b2d194e08a44e281e8807306242758007076647540e5928924420c2c058803900b6075c05f818703be00c432493d92cb1061e003869f211902fe00381cb06c6580a02dc1cb031202c4275800707664754910805b062e586431581b280b700e40e58189016213ac00383b323aa0d14944839b24420c2c8fb83171ff600dcba483571516061a01cc1cb031202c41cd805b000e072c0c4830b09d602c47c1922125120d0c1a283b323aa00e405f91f7073608a45458259030d09361c9836303fa2a245089486830f0d141c98363000e4c040148239021e2a245009115140d02fe1918de70c5606b201cc01d03ae44e4b2c81870bde00e40da86230c5e5d0a058c30b14d2488405881d709d6001c1d991d525120d8c18580bf09a2130cb0185eb0062077c057929d0315077e4c2863d046102c61b18007244202c41d98317006e0154b0140b1803e02fc26891e906ae06bc058418981964a24910830b031200c400e868e8313062406592892442072c18581df006e59ec2b3943f019648841b18bff0499077e0c481cb03be032c9108bff25120d8c185824d04b31914ba4424d8212041c07e839b24424c0412688cf2b8a4acc087424d8a2a1b2a11bc5790c8a58ea0efc0fd0736016a0c4c0cb251248840e5830b04821a4434b9605130a5ae49ec974903120c8a0a0c141058906261a48343020e03f4067839b06c608a411c8189076206b4014810f0909062608380fd019e3e34959818883973e0c94492210396001caf341cb86164c141448358837b3f1427041ab97e650cc5f4417395fe13cc54e411189520d92044c23b05d23f6a025c5b90e21011e0398c952a9a01cc64a804718462e641488bed01123244025823b0ed21d8c18696d517860ebc1ca83871afe21a444189031fea1afc649408980e6325402395af1845012e0258b5717320a445f680471846277c0888c8f011203ac635411180964c445ab404b97320a445f68073192a012c16f8c91047611c40048c8e81ff0b3c4ea40ed84460904138941c80e703b407f807319262fb4174846d191e1ba499440ed81fe2fb4076821d00e6324c236822b04322d5a07fd6e105222e62076c3f1191e03b40d58bec81db0fc46478073192611b43c68047184608dc174879118d6242ca888889049901ce41780478396323c07f8c9502e61e544858889120e2134480885d11b611840038bed00e62d5c11095a905c23f3c740917d022226dc12e80ed008e06f403a923a80e7072c64780ff08c2001c5f6823718d632540b987951216222453d807315f6273c174906b192501ce07f8c9503be2e640e58c8f08c2001c5f6823718d638549e5830b00e617e41918401043a47046e78c9283bf072c64780ff192a05cc3ca890111b6118419387790746033462586ef12ba31ac3959516839703fc64a81730f2a241c426846114f601d41f8800711a608745f6966316ad03fe230800701fe072c0ef8b5705be012a0e5c461191e3e2c5f6808918d6072c70a87fe839729ec03a8c8f1f162fb40448c6b02e61184aee85b91b3103fe8d88c9101fe072c230954d173208ec647863902e6324c2378c4b0dd2001c5f682e908e2096c8228b57109a0874b068885049b0abc57d41cb8f9209345ab81cb01fe323c648817308c255345cc823b000e2fb4024827d011200141338c6b0f021e8c29196d51ae1093607f8c8f1922118411090c111c6213c12e82e104b1072e64880ff191e18e412681cb16ad09360b987070499072e64880ff191e18e40b981cb19261bfc126c46f1895) (q (ReplayFast.packedGroup 6 0x4e02030d4c9012e18a44f1817280731d843c4803880bf001c62480599d92057c6c6403f8d4a1a841a4876521da00e6a3e85be8053441c1b180072c3d009e8838363000e587c8838363000600943438113004e1ce4a4b4027a20e000c1b18027005236cc68390a51a9e05842ca8a888053441c1b180072c06000cb678039004e0094343910706c6016436591130e861cfc39c91a1214618ac80d85f527d600fc0878b4b291600a201fc00b00be000c012803f20ae3b5c82e8e5120c2057c0df84e303360ae44da4059a20e00e40138003004a1a1c1b1800705ce002433382fb00c2429480d846701b600fc0af8ed68073009c00180250d0e441c1b180070a1617cc01c86cb05ce199c32f842705f64294b498ec7149e00fc6d98ed7203a057c06d402780060094343910706c6001c01396cf0226018c28585f30d960b9c333865f05f64294b4980591d8e036c527894a80c7441c0018363004a1a1c01396cf02260c2c03080090a061cfc39c91a10d8e428c31585f50f0e4fac73c80631b7635446768d090336043a031c46900ea3e7c76f8e5520ce41940df806280c31a1c00386cb03d20b9c33390a500b2036c62485a11295016680d8d868073142c01c402788c6119400180250d0e441c1b1830b000e044c013850b0be61b2c08b86c905ce08bc11386670cbe2e043c382fb214a5a4c8998d8901b621ec0c7943b035e2492013d1070006009434383630616009c2fa84391de21b2c08b86c927e20b9c11782270cce197c3c3935d2a5e4294899907f0761009e8838d0d0006009434383630616001c9f58cf100b21b2c36481e927e20b9c11782270cce197c3c38d89214a036c43d8a2b004d0166005910700ca000c012868706c61c7c00491130e861cfc39c86c7214618ac6e48d890cee371401f82b909ca03d470281bf03361f5c66f834510f5010e0589106807f000c012839b140900e66e186ca805b18b4a44921b26d500ae36380090d91000e0158039004a1e1c0019107069218cca12402b8616009401c803f064600ac1b186cb0f0e243c142402b80b21e1c18583f309aa0d740159501005a00da01fc039007e00943c3800306160c841a4968500862cd48b18102808700e40128003061600fc3c383f306420d24b428043022601643f5843280871d941858084807f1e1c185836303aa42f42a4924f0ed500e61858323061600fc0308003220e0d341f98059272a00b421985f7007201649098efd15061d94266804303a1018601f966900c2000caa691070692001cb0b82fb010e198c6b14087807e0184883830b064659a4001954d069250ec003961705f60c2c1a682270cd6080406a89ff2912052cae293db14c90186364866922b100fe00480030616441c1a683f3007e538c191403f8006441c1a4834d007e3834012830b1c2a0182042d599064501861f99667010a0c8c2fc8de70f9e0182042c007010a17c43e78a7728f10216b33966907e6001c2a587cf2462021428592e52e1a3ebc651814b263e094489280c2810b0164030403f8c66074a001c00304690056a3182468007441c1b19669004a001c00187610ebe1e243c383470696255401f8087010a024400a83ad2a3d02468528f8527590216883836300061d843c48787068e0d2c01f808712aa1dcc3af9669080216342df802d012218bc10e830b064e056454480bd180e2b04111934b25aa276c090808522060a5471740bd9a4229fa048c58d000e255410e9669080218bc0ac8a891a621e54690890714fa1f942498724810f021c2df850b20d65672043c50b1f0a10ba021d76d221213bc1c29680807f08ac335910706c6000c3c3895506960d1c3c49669000e002417d803f220e0d8c001878712aa0d2c3c49669004a16fc2a587c70c620564017403f804a001c852801480070c2c01f86630ed600fc1138007010e0eccb34910700060d8c4aa80430cd63b6497e82010b7e293c08f84cb099e06cc85292ee810f000c01f866b0cc60c2c732835e8087089c33180590616106c021835f278a035c4ea8dcc8087089c18583b313aa1daa01fc05906160fcc21984bd061601641f98433007e08c477e820f24e100fe185939500b20fcc21985f7005a00e6111870729124a52017d1790e59000e02c830b000648e40019107004a00bc02c8363239e08c4ace836d0c9217dc365857b0d5500be001802d00b20c2c1118681061603fc9c78de4805b0164003802d042e08c42fb870721622f243a293e88007441c1b1830b000e089c334822b005e4d34b1291c913fe24bc001402f8cc60094334968504861a84335802f0126025406c8009248d00be33180250cd21a84113830b1ea2438433180250cd25a141219107068608ac335830b26ba047c7c68f7f099612f484786a9248d009601280bf005e0fb47c1830b000e024401c83b31ea20c8a01cc02f07da001c1858f83007e02fc0128039017a1164048835f06b6021c021869706c65ae4089820101260d3c4ff85a10b3624d201cc09107da3e0c18580072dc6016401c409187da488401f83ed1f060c2c0038091017b039443684552e6502461f6960508b218f470a81f4804b00bc1f68f8306160244b1380250af258ea048c02f01221914ae440918ae200bc05f8145012249e41f684590c7a3e0c70a80bd0616040e00393952c0502461f68f830616) (ReplayFast.packedGroup 6 0x178446b40bd859a3702058d56722fe540a04bd44b055502466b78dca810f004c2c540858d5e1f2cb4e87ff11f901ae1b4901280cb1bd40018063ab660332030c17d236a17bc6f3405f957623449d8405d872608cc496405980b2016e97f800280b300244698003220e0d8417d83f10d62523443c8227061618f43c3801312021db40148cd300b2016ca2188d7005b1c84379802c80b70c2c9ae8003291a21e4113863d0f0e17d48218ef1023e44cc02e817080b353b4a2b93712265011600989010eda235c3d7804680271e540098df500261e443ba8777191219144ec87730e96000c18581930ed6320cb7094bb00862d543568a7880870c2c07680fe80273854009402d8dda316a009c0590006011402396e1005e1e5402f859f0bba0184009852d150e2924a6d94b3005a0e1c02d40138026141497240138f2a017c2cf89470f2a1144021858d002649fa030c45100865b8401787950b1a1c141f8801304264fa4116405f88a2010c3ca858d1392017c38283f10026084c116405f808a017c28294ec80bf5b840178c7d18e627245f4845100861e542c6830b0026016c1c3802d10123aac0a0898480b70ba437487910e921db49954043adc21e443a5879500860164022804729da17745f48b512bb629c4a4686ad29b501163ca8ae92bb5010e3ca80430b3e017a021c0590086016c017804518f9017e02c804300b600bc54380458dda011202dd6e10f2a010c1c68f3480b31e443ba93e30f290116b70802f0f221d243a58795000600a422888f30e1231342b194da8087577c3ca403f83e62782017c511000500b60228bbe805708ec33b87630ed25b5400683050ef6001c18683110ffe2e9419a8ff510d61e8c47282a12ba5002e00587d48053467c17182e916550096b178046800700b4014910706c6009400181170c8a36f4b1d890f0386399a014d10706c6009400181170dea0c2c01687870c8a19745508dbd007e1dac0358f8d023e174452e85348007441c1b18025005600bc883823500a200a40018a5906c6009418580070f0e19143b5803f0d9608ac11782271aee400c17d82c3073244cc2df849107fa50ec29a403f8c8a2832017c2350052441c1b1802506161e2401786c70d96127c32287130126082c73a86ab045243a402d402f861608bc113865f1aee39d2016d10706c600ac012402986160094883836300520c8c16b8209005a024c84793cf04521a3a014d10706c6009411a82d70052423c016d6c1093d00a6883823500f2082401282d70692000c52c8363045608a437d86c70d0a49545a492190b7e429411c4025805a00940018029186208d452c8183005e08ac61486e9007e0ba456b89cf004e0adc44085db0bc2305c46d8875008d00fe0018039800e2f6a017c235005a00a40288003004a30c452c800713720bec1618d8d1d9201640b18795121622244f58bda805b000c0038bdb220e08d40128007005a0bec00c829f1d1d00b611a8003004a30c4174805114b236340f78ec900b20d240b18f890c5e0a32014d54d000630ca013c6e90ede0ba41024025846a08740018183000e38344e88025045630a4b17850b20d625040138bd915aa3024494838f2c25009e28580031816000c52c89d1046a00941158c290a1641ac00380272c5e250410e86990dde2f341c78c62804f2b2434c8ac6804b243c70680031866000c00389d1137208d410e80091852266c4568c62802b088464f4003804e522488383630f8a1bdc2d58025000600a40218015220e0d8c0138039043a1634003861b0c5e00fc90283630e5208cc1a4815915121bec3ca80db23010056001910706c6009c01c8043004a0c2c003802f005a08bc113861b29124c1c3308bff2aae586c1d9801506bd00b6001802f0a8e441c1b180270072010c014858d0616001c36394890c5e189c373806100be007c104820b041e00b49ec961b25664284b2b835f1516093202fc0270c4e373c8838043004e00a4001802506c61b1c313862f00c208c49c981c5000e52241d686e7005e087402f86f9004e16348838363000e1e5448088db0d8e000c2a3806300da4d14630844b2506334ca434063800e000c2a380270b1a15b4545806280bf017c5444063acae2bdca434061ae2a009a017d1070086009c1b180030b7e17c42a985270a520184017822304524a4ca4490cd01961a7a030c22f044e00244f190cd019655ec28b402f80c6001c013858d220e0d8c03087951202236c00185bf108617c40218029004a1b1c79d9489038a0eb401781fd02b2063c0d782610c522a7c02c83bb157a430455f402f800e00a40018025220e0d8c363802729120eb42df8f3b038a163403087951202236c0179547145a001c0328c55148501961dd9179204d00be8838007005200940139489075a0d0c0174063800e009c2c6910706c601843ca890b1112240446d80030b7e17c42a985290a4e00e4021821d005246fc3ee806d13c64a4c1c986c71e7652240fe86e7145a4d14a948a4280c3000c013910706c616fc2f885530a52149c01c804300522a24031806500c246fc3ee89e307261b1c79d81fc80cb001c48786c905f6312479d805f1f11018e2a98223045234ca030d10706c6000c01385bf1086351c65185f10aa614a42938039008600a4012830b000e351458c818d15f201847da95f9263e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a410e825d00de0da4806414780ca234c003878d0012051c5fd800705f62d94170806a828f019400380090f1a234c17d814706d2451a0a3c2fb16560b8c03541298296051c094806507e21e340bd81730d9105ee11786f700564e0c1cd9217291235020b9c065009204a41f88227045e1bdc6bb802b0cd205c485a9489097d05c637b8ba90d12390a0a5c00900c9051e0328d770252234c1f8822f19b60c820a2c2e105d22d02094c78d0e5501963c68007020601943658197025210bc0a08369207d050667d802a8253040c0cb80651e52001c066878d27324f9c1b487912116545a090c6e91f0d045e3bc8b74822753bc90941038206001c08981170242043c2fc8e1516f64f9c2c68791120221c45cd812903c6514c5e24129835e05a4bac8bc4824310a40874117800e043c003878d082e040a089c00717e5043e0398b9a82071e34003802b274245544858889120e21341b48b9b17e629fc03995dd00ea040c6ce8b5d12a21b2a081c2e12a520974742974a8123182c0c0809080ff011c08189150c7e1bdc03f8d770226043cb45944682273ea46bb81fe821f1f0c31f86f70252479c85185d28207441c31f86f70092519c08140498dee0fec024410393961bdc31f823f2c121f4ca8f40f58efe1f2c1584085ab5e021206cc0a51245033e1108300819718fc37b84f72c8e4e8c1068398816f13dc0bd8277274502c617996d7125609cc90092d1286a06a41868e52815f000c00240ab8c7e1bdc91996c109ee084c96792d081430c4c8ea837d06fe09e40ba80e6807702bc37c86550cb618dc200803b077d0226205802a81030884b3140779e6e2b6a018c64d006209ec18c80cb065e52ba039c327019a2fcc0398327019a418c580807725ca087404080b116b9020662985e7064e020433b83271f8a1fa411d800d178a0c741414081993a53146ee808080ef0c9c06690630ef201dc4878c9d0f22242c44480818142240a03bc327019a1de45ae890f193a0b94376932880e71de419380cd0f22242c44489070fca2404464807720c632641de83932e9602847c68b5d02d201cc83a8c9c80e71bd46de897514ba126427a807280ef1de419380cd0f2224044388c9905d20b8464e8b5d0cba229c12f90731789018e10592e480935c14772403d9e0a235a01dc26d2cde215a01cca890056000caee80752c820ebc6c8402b80722b5c0038bdb0056018c01d80b71862012461487cb01021f1c2ed8a590306009a015c03900c6001c3ff95a101021e042d993410fc25a7452c807701122aac01e80ab0056191425992cb0ed500ae01c8003000e00ac5ea8c11176a2b445bf8125106102ae003800301120ebc06780630ffe16cc04080770f961f1cb4e8a590eca1da429683b701b21314a9580aa81b3018c3ff852f0a5a1d9400380392b425a74001808102924fc4a61930a815702ac30c85888113001c00180630ffe1e042d98039010201dcb4e830d01123b8c3b2852d098a1b74723858909b64bdc7c640cf800e000c03187ff0f0216cc01c808100ee5a741c98ba51f1a0c340448ee309b61d9429684c52a550226003800300c61e042d9969d061a1dac771939b0b0900f6031800700725684b4e802b0306307c5e88acd00921acc0f28c29007a30c2024c08500c500f64f58889034d00ee0158c2c80730204afd80628057000c0038bdb01b230a43b78039019e19dc040806303062e1411d803b009200f452c80f517720ebc22e80890dd200ac61840f58ffe0a1c98683c9061a1b14ae58f911dc6056206cc007010219dc01c800901b22ee46188bdb05d20e1c08140d989be29040ce408980063f1404080491fea296401e92231ad63ad40b18ff280570ee4001806300720a1c1d780f500560c8a01dc00307264b4c5d24039821e036431f8063001230c401c8b3905ca1bb41c683b9019e19dc0c182fb00060c3401d8b851be611043ff823b198a02243c08ee31cfa3a4c3b58f0d0cf21464195410f81b20024618803916720b941c68bb9020754fc07ac003170903660678c290072060c0458b38819f176c040931d00c5020604086f51861020606c95d500c6033c07a800701b2000c18687ff0f463b8c888808081eb018c067877f0f820ac2067c00717b60ba40018b8501b20c348b8871f185a08ec37d86f705f61b147ef408180c61dfc06c830d0ed6001c00191710e3e1f1437d86f905f60b0caea87ff0f46564c52c8ee3098a03d47c680810da24b42040c52b0dca52a413c84550102033c83c957509210206708808081eb000cae58f91010302040a340d981b2018c3e294091862001c07a82e917b503d606c8705000e000c5d2806318521dbc38386e70072302c5dc8ea30bbe178c0239331182d036659c86f70dea30a400382c305f608840318003174a0ebc80590191f721e8c0288ebf14b23adc80b40a5814a02a4b55831323aa4be4b2880d582f22422031c0d500c6001c0018bdb071a0e1c59c8429177103560318c33000e000c4dc80cd052d018e61980d500c6000c1b8406381aa30cc37a800300c5035e48c86012379035661980070006234c1f8821d01aa2c745b78779001230c45618d9b0e122404b60885d05a50356619849d07e20874469800316722e143bc821880c7018c61440958126025493840cb86325cda061cebb02aa067c0f740bf8f5e) (q (ReplayFast.packedGroup 6 0x235c2828f0481df2fa42f28b2b018f004c480805d10462ec202ec0ef00ba17d46e780c725e2044c0c08d590a1a13fc050418180ba031c97885f51b9e03bc08983130f72004c48088db1e72011c2ee85df0371044e32780651366065c5c48779022503be02e80c725e2011c3d7806101de1ba423e95bd14be3a5c48084010ef2004c2a38a350b3e2e42077c05d0bea373c06392f10f1a193c8df83a701de574408940ef818e01742fa8dcf0f1a46fc32783a725e2011c3d780610026068448083eb16c9031e02e85f51b9e018401180ef002624040c080470f5e031c23e94eb16c9031e02e80c7004617d46e780ef0302011c09485dd0bbe14140dccb3b03ce30e20d0cb2703762fa20c0c17d209a588c1d492a881df017406385f51b9e4f9c07781138c9e065c59f8061008e1ebc16540c780ba1e3432780c703720192063c1ff00ba17d46e7864f167e017409485b700260c4c48088db0646117cb80405d80ba385408980470f5e0334009890110de0184327876d018e060446b86ef00ee2ccc60d93c112cd051659f8044818f044c02387af019a004c480886f00c2193c3b681450bc2243c05f847d29d6301c0638b4c828b044c4878047019a018454d804503762a4c0f3893882270174066831327b23a6c31b816902264c5c0668013120220cc46d864f25ca087432a87b90dde2ccc58f896700ee04940d04113a62e044a02ec05d028a07fc089c5250be2033432792e5043a044c3c380131202236c094806d127e26020a2c05d0c9e018e094801b21421414031405f88021024b4f802b231a011a02ec0cd002624040ff92e5043a227c10186f100ba2fa41f581290a22079c9d8405d819a4b9410e80131202236c32a874b0c6e196c9a2889f062601843b6840b081a235c0158add06420f543c38511028a1dac02e805e84070334972821d113e004c48080610c9e2d1c97082032406288454887e71679080e599948683ff141409441e78026241c3f2907517d106ee2e085dd0089051603080cd0026240446d93d30cb6176c6e7814480c34deca2181e70026240446d830b03761eec327878d220e580c10e8a8325be535c32a806d0c6e1e1c3b581ff0a6a116c03041ff83ce004c48088db0f76087432a8637061604a4a6b806d08a246fc79081ff1f1a0df40ba827913c107fe0f387870026242c44489070fca0e4c1a186ab00521c249cf8bfb2a522d920f3c78d06d257540b38b088377079c09485050f76193c2db801b03761e44885890108020e5c97241e782521ddca2189b329760e345aa401b825216dc2828479003608c497241bb825214143dd864f003e1e4448088db08624b9477e90a11515051629b864f167e06ac0a282070fc614e46ee41678c9e0c9c3bc83a300ca15cc06681e70bea373c3c889011216236c444816703762cfc32d81ff0406103458981ab040f05141de4203962a04bc1de8be883ff0c9cb97840d2931059e3bc83270ae603342fa864f1b9e1e4448088db00ca079c1d190eb0326059cb9781f52931059e327877907460c9c03280cd0bea373c3c8890111b6079c794865b0802193c3c6877907460c9c0328573019a17d46e787911202236c43888ff10ca242c44481e70df643ac0c981ff044608a41d7836905de0c84019864b060a0ffc19a8167053e455c09542018c9e18dc32284d90ca907fe19383af03fe0da47e141ff864e5cbc0ff81f58dde48ba0f3c779064e15cc3c680cd0bea373c3c8890b111223fc432890110e20e8c10e82212a22079c37d81f52e5e07fc34c919a83ff2eec7568be283eb17d46e790eb0df61e34193821d2b6e1d9c18287790f2223fc43283af066a08cc1278ce52016459c17c80672cde5df20f3c327043a56dc18283af05f65d1c19a823306d246ba0f0c6e90ef20ba499441d78d3228ea0c9c5b70325051e19380ef03c20c9c38f814703ce5214193871f028e1de40fa81d720e6097cb60870915862d142f18b5083af21c444081d683eb4c240eb825f1d79079e3bc8f0b232a21ca0a3cbbf0bc62eec0cb84ab178a10741b28399028d07863bc879112162224193819701de075e3de81d70bc658fc5dd41d7ac7e2efa0eac47b0b11074e203802a83a316f438841cb8b6230920e2c32703ce328a0e1c505033d06ce1c69569035310f4487959e834f43f487c419f800e000cae14071800601c201fc5250fa6001ca9383310b6e4eec0cf803f1801067e01a80d104e906760928f550b2620920cdc32f008d03060bc827301820d44370807b0c8a245a0c9d701040e43fc2bf854f294248d20c7c17d0bde09cc514838104064244761418da9e647b201dc41d193e254465294310dd23d4cb06821d007506264778724830f14140014183844650fa0c0c5e10bba2b620bdc2e9147905cead78c888253000c09440f384f203ca0b8cb011bc6052e1c88b5c816f1bdc31f80b6828f0fc4032412980ca00240328129028e001c3c6802b0d9205cc0a5817111a62caa0b8c1170f22241c3f2890110ba234c1f8866927c2087406bd44301ad052e0158065000e04a40a3878d0d9205cc1f88669043a052c10c854727cd052e0158065000e051c3c686c902e635dc1f8822f044e295c0b888d305f60fc43c682e90296213c4858d9b161d05ce6bb83f1045e089c52b817111a60bec3c695d10f22241c42680290297) (ReplayFast.packedGroup 6 0x378c1c595e3160100de030803700b20104021810309fa141c056807f00822e4c3c8890b1112010464e8bc517e614c45cd40ad8c8a5c14122871b026901fe02c804100865d2c322878d1dd21c2406040618086016402085050205017e020810e806f4e4402c80410086040c03f814700c217b420880ad00be00da03fc05900860104ba5807f0e121c4c060c041193a2f145f994c5070e202a05bc041173501fe021805900fe1d84020810f0c8a1bec36e84ad026a09b49c885ef13f635d4baa80e680ff191402181352e0a016402081030d4611ec35540438616010a022c041167e004c485888912021db40a288d716b203045ae4043adc2016402e8041008607fc02286450f0e004c483884d089601fc972821d04ae08cc8df81290f0e2ecc048c3a90756278203fc04102522cfc00989010eda2d6458888d700fe01dca42407f808201fc90f928280ff01046308af50289010e0ff9391008a19143c3876b00b2010403f8091008629ca03fc059272219143c3876b0082010c03f8c6681230c8c37d80b7256e1c6432287870ed601fc511826d27220164881814b0bea02420a5c6450f0e1dac03f80592722010c09484fd012a01045ac96e11026521c076c083193902de03f969b298502563b5965106a259341a882731bf901fe32287870ed614cc9c880ed00fe26ba022c6450f0e1dac0228095016e03b41678e74828f191404a80d101c209b462340b78c8a5ae49ec804700b2010473980450df201640208c7316ba177409491e50a222fcca6d8c9d071a020ca4340458c8a4f6402293910a0e39d403fc22925c9011632296b927b2010402c8c670252144459f804500fe24ac1b081cb155d01fe02c86452d724f6402081290a22319c59f804518c22c44011807f0a26028203fc45100fe038c4f0407f8c8a1c6c12194a880b304a4a4686f70c8a084c03f84f71982234c1f880b704f235dc0368227006e1e347318059028e05fc4f041098212329a0a3cd770dee084c1b4944680ff01b46bb86f70252084c1f882271cc6234c02c878d0b821bdc358836f281a0da403f4143a842082442c412196c247d45814117960a322c63e8f55150d03be0fc939301dd044e3b68e970ef257445538f61171903fe5a88a2d0f262a7a078d2ff025103be993965e81b3052c58040cf96a63d5451340cd81d604a2060c041209a44841c9952917e5024e0208a7e80b3077c02c406d845e0fc2020c04103fe01b406087650ed2149c29292e50df6088c04984f6818301b4327878d0182019422480cc818f1bec15481430559030603680c10dde004c48088db0252031cb7081ff25ca087432a8637268a0c2ca7e85db0ed6318c3c38568818f17e4a7e95108127024c07f40c183fe01b40208129137a03aa036c0c100da0334020895103fe316c03680cd008215cc21480c103fe01b42b980c702ce2dc2063c0c100da0334020857303fe2e343bc87911216222421485311775030603680cd008215cc214806d0ae61e3406080cf0bc62ad41c381170f22240446d80c6819f0304036857317d20e1c3d886ef019a01044a8876d250e240445888d70806011c5c8814718f9030603680cd008225442b981d717d22dac0f08bbc80db07fc009890111b601b4060831f03e9030602e80410df6137cb7080d900da004c4858889120223240ff8f291776033c18992f902d203bc4c68ae3031e0304aa9804681df01043db8ab9113d0366b7087b100da0174009890103fe1db479480cf070e235c2f18c450636298a067c06d03fe2f8c34c8a48818f342c0fa406d83fe30f40ff805d00da031c18980411ab2048400989011192236c37d816f25f203640c7816901820874a76804709324a8432a40c7818e5b84ac08be8818f004c480805d061607fc09088db018e45b49a240c780da0104009805d2bc61db44588403008e07fc63c8be90616010416790eb018e0f8c4d780ed1bbd031e18581210026240446d80410f1a087411182011cea44cc3c38c7514ea558a036c05d03fe0484009890111b622c4020876d25ca087444f8655268a18dc03682290446031c20188d7008e179c56e83db12a628e2063c06d2dc22ab2036c05d03fe0484009890111b64b9410e86550c6e4d140208229044601b43c396e51529027e5748046812327ec0da406184e232b202fc01d0122386a020c1c102520174282804080bb144409440418082017c04f8013120e1f94480830b00ba2fa423b8be280bb017462d847718f9017602e90751689017602e806108ee4bec5a88029019d027e02e864f010304a403bceaf0325017e3c6864f00ca1124030805f12021e543c895df0e961d2403b856280bf017c3c6836900c21db417d807711ae00a4667407780ba059ca4f405f8de21ba44e88b64808303340308129008214142db92e5043a017cba780131202236c3b6865b0802442c05f804680bf04a4282864f00be1bbc03b405f8eda018406680131162240446d804102521414972821d0cb6017c5714041825203340778041151a031c2828aba808303bc327807300c22a7c066801312162224483884d1202217446d86f1044226dca9490c122fa0b840408fcf113e1954180828b04ae0104078809f0c760af4423823c81df0334009890b1112240407783d3019a044c2f28b50822701746f7812900262404030864f0eda))) (q (ReplayFast.packedGroup 6 0x3292031c01318b901860098bca80bf004c646405d802631fa02bc013160d014e0098aec808b004c63d404380262e8a020c01316cd00f6381841900a500b61bc949a80370c4c3b540138026234c0948057005a006c28280808037010401680132bc62fcc4a88c9d0106536cab140138086017402b8041008a2d64009802d0036326464e8b9b178a1bd43f4838917e6540c3e8959112024a3c01e404380ba015c020804516b2004c032801b2a4600b43c8890111fe2194021821d2a2232645cd8bc51afe0e245f98ef300790176022804116b9010e17180450026006c0208c9900862e6a022c02d0676011401685f5003600241f8863f0dee015c036822718de034405a90a5036901166bb801300ae1e3462783691d9d004e01689d1002500f6020876d290a00f2009d6e100ba07fc0098057005a01045889485008901760ff805700360fc437b863f005a01b402e80cb006a00cc63780e1076217d4a97405d80ae0fc41cc8d77005a12bc1aa89e28027004c016801d0bf2015c09495110a0a3bdc6a24013805a274401685f90026241c4268057003601043c680f10d865b8417d844b025254444d98505043a2a0c8e78d45012654bc98c884304ba599c24680c280af00b409480571aee18fc1f885f5067601b4113805d0222042c28680a120f9017602e85130251017602b802d025229046bb800907e201b42fa86f7016a3ecc4f18caf015609e44f090a52929015e00d878d00ae017c02e86c3010e241c426806105ba0bec9b18063043a2a0c12e814900de024caea83cf02b1018e01684a722620f448674061861a0c8c02f806100c63bf2030c061005a017c61380571506052402e8093237e006c3c686c325a20e840318909009a0bdc3e295d5078e06d407b815880c7018401686d52cbd0186020805d00361e34361805f00ae112c035405f80ae00b402f80b10851017e13986fb005a064400d878d0d86137c0438907109a01841788be500c601ec18692f900be035493d4063843a09cc13f82dd05d60a7c12b825d14120f14724900680c3015c214802c80af00b44958d590bea373c02b8273014a53cca3f920080af006c3c6802d0bea373c3618013120e213449581290082112c17d8093046a404c10e825d1d9201bc0b181ef205616c41ea4037898e0c8a016c0571aee01b40ff92e5044e04a458b88d300c60184016805d006e18fc76396e100522d1c7c9406380c200dc02b88d303fe4b94b70821d0026241c3f2890110ba035a030c05d00ae00dc31f81ff25ca089c6bb8ec700da04a458b8013120221bc08b402d80ba015c0ff88d30059015e030805d00361e343618041006e004c480876d00ae018c03982fb0896318466988d680e700dc03991bf02520244b55406380e646fc02e81ff00c62cfa039c05700c2017402081ff006e004c480876d10262d6446b86e7167e137c031c0cd008203b202bc1ff0252010402b4061806e0d84883803680bf0394079405980b22d7c1748b2480b30b841718bf4807f0b845b94037806e0fc410e88d30036548c01f805916ea2c3c10c80091741016601f803707e20874469801b2a460024014804317ee2d8410c8ca0808708ec8c09502807f00dc1f8821d044e01b446986f71aee006ca9181290eda00240ff836f162e00b4a2b80470f5e010c0438e97116200fc11d80ff07220c945824043954e28d43c98b90807f048465040378036548c02080370df62e6c5808073008229fc1b7933d252e011a01bc01b00823264020812900be3bcc972851100361e343618037016e3f1410e823b00ae33245ae80d9022500de2888b3e8037010402c8043020600dc0308511167e00fc186830f16b2006c0318aaf2506378a031c0590082010c081803f06220c343b1876900c611442d895d2807f016402080430206144401b8061167e19143c6803f018e01fc3c2845115d216c4b5c80ad1ce6319c0608de31dd21c6438d92110bea2c444c991bf1dfa27ec9c940c780c2010c3c684a72b6d01fe021878d007e018c0d1958e80c7016401b80610082010c08185110bea2cfc5ac807714e6018c03f948701de2c42031c05900c20104021810300ee01640308041290900fe02c80410086040c030803f00af4a0c30b8af4807f018402c80410086040c2888037167e031c02c8043006e018402f92e5237e573402b80cf007e018a067c64500b2010402181032a6600dc03092e5150614440a6804114e6455447f8865120221bc59f80cf00821db446b8755199232fc5cd8c8312f629fa02bc059006e01840208043020614448df8b3f021e017c01f80590082010c0818511006e018402b8b930f22240459f814518e629fc19f8b00828b016401b80410086040c288805717261e44539890110de033e57380cf15fa4bac54b40cf8722033a087c0411ce605c202bc059006e018402080430206144497295cd237e2cfc322878d15d23ba473990a10e36378c3688c6125921f4c4f0862b270a015a063c04116b22abc6f140c1a39e2aa443b40ad88a2191478995331e7e50f434d407f80c24b9201bc0430c8a4e4401b96bf0e3601fc139841f132501fe01b96bf0e3609cc3228351114e4e44021807f25a60c344c98229044609a44c8407f894e031a01bc03723be00dc37d836f008e01640208043020600dc25c8b59193a2f1462994c50bbe) (q (ReplayFast.packedGroup 6 0x8e60e80232992330a00ec07d0037007490082732b8653cc7bc96ab07260c4c97c94b10df658d40168031068e041417c93e50192006c32286c303fa03ca018d1072b850076ae191072b860c4c97c827329e61bec26f802d00620074019818100aa02cc069808680ab1bec26f95c32d5609cc05391d5094a13bc370403184e600b402a8031186e39ea02ac31304e65aac1a386fb012a242402a818c80e720d47aa406d85aa3b8a029c0211c2a014c036806f00ca013eb70800701e2017402b804100860b8c11d80f3024a01cca8a804e80e70c34b7091871d6101be029806d018e0bec039877100fe01a4037407f81e2334c36180ed0a3e59c402140739c2a0172037c0c7000a036446b888100ae043c035406d861a01b431e91911f6205bc026830d0dee243413d8a2a80db014c0678e152a3203fc1868785237e19147d8876b02de1ebc039804d04be09e403680e713c101b600280d9018e01bc040807f022601b2040c00501b20884844404d861a0132039c785061a1dac0b787af00a6033c70a951901fe001400180070a3e03640638ee911f61c243f2872300df01bcaae80a080a7014c790819e80a703c418680051c2a002448781031b9e03fca8c81710c721ebc02980170646036410e8d1480a71ebc002805311f6237c04084f300e5020631c80ba80a718e4029851d062a02441c8808080a7014c1c8807281770bfc32a8221012101ee15684c90dc501367bb97270705008e04d82fb018e32cc60e402180421bdc01b4021abc256ccae1831300420dfc1c9839f009a02f402e85dd0ee21ebc05d807a8043013405e805d0bba1dc43d78023006e01ec0bc810b01d200d40108003082a32d4b708673043a01ac1c695690222035a085c1790626008c210803681d305e41898023006e278c19140bd8bf2008c01b830d2a964f84711805b25fe106c113800720f902ee0328e9300d5023e1c6806a806f068c04786f900c600dc2ef87af00f6005407f876f005a042c035408f811e070c031408f809a177cad9806500f6578403582e5071a1ebc07f876f002a28ba01bc5f5005a05f418680370705021e2a193e480f700b4020404d82fa0134011d5e1004501360bf87c7009a01ec3b4837f07060b44a9e407b82fe23c4023404d831e064c05e402d92a2578c2fa8023010e05d40bc92d3005a0ddc37d80bb00f60ea40479201020a4e4c484804d0f0e070c04a407b8df6008c9bc891d00f502ee37d80230176248a043cf8d010e0c4c97c4087abc6494c0fb808700464ccc64d876706ea084409a408783e20eac2fa81b1061a578c1c1829b2b6d01ee03d89c28107020c1748086817b05f40bf8196809f03a424580e901fa144c31f86f71be235dc3e987c7214a05c42a18035009e31bc05e966f2d8243a41ee404f81ce013a07ec0e9045603f40748fa9090e443a07ec6c9285e03a677980e881f7005402040e980c603a450580ff01d21f4c07d81712ec503ee0788639002e017407bc51d062903a607f80e901e203fc06a934511c6213c032804105c6095c11d96e1008503a6110804081cf1f4c0f984b080d3010437680648097051452d40178096001c0e8801700b9013e07387d3074254c40344017800e074400b80f3024a015a00bd11d0fa607e42fa965f002e0d9c2fa81f9009e597c8ab815b035e001c536966702b203ca027c61b03f21f4c07483dd2cbe07e42fa81af03b21f4cb5995e120e2013c00e80fd0e224fdc0798f23047206840c2966681d3597c07e87d30bea07e4b598711035e0764af193f7074a3b0c074850501ee4c9c00e81a1030a054411c80f281d33094388872a80974474025401787be1f1c07d82a3002d012e0258e150be21f4c00396e12da216dc97f84e901d203cc84e8959047207ec0f981c51c4a1b0c74841c583e60f3c1e3800712b25b442118413162e03ac67082090aee0b6c4f0412982d604a2056c461015902ae23080aa8057119401541c188ce00aa0ddc469005501d603a802a8373167401541b388c600aa0d4c5970055062e2e0818a834317041d840478baa011a0cbc5d7008d064e2568046831f182402341858c0e011a0c0c185008d05f60be804682ff17bc02341718bd2011a0b7c52b008d01de97f807682cf1bbc25140a5870e54fa047c08f014901260248df28297012c1f0414795be10ba0a2c64f139904a63d889108243000c060411786de011a04bc12501e5001608b81c3012e14140038003000a00e204bce15012d045e02b85e700c5025e02b85e500b901f6969807d022e1c04ad987cf12760bb4842925d012d045e03e87cf210a09cc89f407d822e0eac17a911d00fa563208bc7012b6624ec176911d076a0c4c6a54113804e03ca087c9cf01e5004e00981c48217004c0d94103802606a207fc013193d00ee009803a8073004c01c401580260052079c013151103c60098ca281df004c6d840ed80263a1a072c01312c5036600982b481af004c74c40d580263142068c0131881033e009843c819b004c5ad40cb80263962063c0131891030e00994308183004cb2040b78026279205ac01313fd02c600989f8815b004c2d340ab802616a2050c01317f1024e0098c3a8123004c5a1408780262f82041c01318b102060098ae080ff004c54e407380262d3a037c01316c501b60098b2880d7004c5fe40658026) (ReplayFast.packedGroup 6 0xbe000801d0b661e043e5817102de0614b46402b80ea3442012c1b71a45001e0038013075d008e52482e9150d006eb158b74802b56c4860400d8002006c000800d003a001400a895b0f96004c1cd972d233606a403a8d990b725cbc011974b011236746c982bf210a26b2011c001001a001400e8013233601d41cd8015001208ac04282fb2e8e3f14ba68d81018a0b8c01f400d803a0032010c0210046368c0dd9050804706cc0158da68043412c6d081c1209100761598000801b001400695d5075d00360008005002a256c3e5800d21ba007401083ad2911008600087a90efe364481b81c1037640d4ae49032803b000400dc7cb0b7a184a006c001002a256c00e822b0036003200ec001002a256c00e801b8642376c00d401d800200743e5908506421da43b192410f5216f4217804b20650076000801512b62a0c0a6801b001b000480580db05be3f14006812b20721afc028401b81be472c765401580021f2c00a85bd2299005600090cf0f96001c001839b00361dfc47e87a90b720054b97919b2e9601d40448d5d1b26088421790852e8d00560008003003603d48678007075e0e6c00086b322ce0054164947e8037000400190cf000e0ebc1cd895b1af64cdc1cd8003000e47148cd80751b2900566c88fc304aa402a009c0012baa02bcb4e800100261e8caea4013861a001c0018ee3261a005400087c500260c34aea80af0f36001c00180170be64fc4851933309ae161200bd5fb0001005600095d500260c34057879b05fa1e7c8df87c70cce1b148888fb10ed649fc14c801522624764ae34015800205bc1868fb10f8e001c001851f009a283c36895732375004e39c80012baa1e6c057830d05fa004c8518588802700043599288800b5534000c0131c2a0014000898925fe0b9c70180af0581000600280090026001497f805b0002031c17d819f06d2005c8ad4005802a1444010801d00360014020401b804209fc00d4021806e004c00a801d00ed005600a88e70025006e00e801a802b067c0008003075e1b2c00b80131c2a005200ec021005e0094000801d0046004c2828e15002e1b2c038903880430004012801d0a0a0082017c0250f9e496400940258026141470a80af121e000406386cb23a5008e00985051c2a3abca7f80af0641008600183ae800b0084000801d00ae000407280d501fe1dbc00280cb0f7e2224079800103ca030c1e14021800201aa00dc00101fe1dbc06382fb00ae018c07d8022802f00040904015815e40e2000c013000e02d407580130296015c003850500c6005c7b2804101360002009c05d0ee200bc0208033002a004c079801b00be2464477886f1eaa015c010803c8037004c02e8771005e010401980150aae014c012803a8027004c003803100861ac400d8039002a00bc02082e30e3e033402280170025011676482631ced010e01887090036010c01780410026005438f80f104760124b60825f008a01841c4804f043a3df419d8063002a00bc02082e300ae50fcb35837b1869013e17182570f1e46f2022c0150e3e004c0178021009d00c600d8043005e010400a80ff00621b5c0784031805e0104018802100ae0e4407d80ff0e120054171864500aa4dd402280630ea20f0202ac02f0082008402b839100a6017c07d805d002a097c8de885f01e622cc7aa4031805e03ec02e8771002a010417180330062032c03083890c8a3c0c022c02f01f603fc384803300624dd407790ca807b032c01dc08d00c100e60a186b11f5100ce0098ef300ba178c031402f80265b8402e802f00c600cc11580ff043a004c00380150e3e005c07e803b02cd00ce0218033005e017403185e3002612dc07f80ef0162001c13f8031002e578c3ab803900ae219c01d816707d20c5410f88af11721d6487a915110724c3437d8061022e0e2c06e8eb902d645bc2e281a506e6126c0df809910a500ee28e851b013e017a01cc74b0e9a0c52019c013002a1c7c07e402f9de6004a00dd6e100250056032911d00270054032805d0026015c03587710026001400a8031012e00bc00d803d05f6031c0198cbb238500ce1c98f8d02d2004c002805f00e603ca017c0310196263444082e9021d004e017803300d600c402e806300720104172808f0bea0084065811d1112218c49381e3002646641494013832a004a01cc06b003a018406583870bc61dc49fa4033830e004a017c01500c9004e009802100c1004e0358043005e00cc183838706d6030400a80f306d200e404980830bba004a01cc0f3002a178c2ef804505d2004e01c8013034e027c068403386d60ebc060801500620da466a80c31d4500be1b583af01820054018802f0076031c17d8a1c805f0dac1d780c1002a00bc20e83690a0a1b2c81c402f802a031c02e85dd014a111c078825f0c8a066a012c0cb00a6017a00ac015003a01840178025002a0024a8c801d00620304019800501ca010c09480568067254400a4025804a005648789d101b2010402b800900c6026c03582e100ba00c407f801501de452432c88630ea20472018c0330062018c03286ef001203fa019c90f006500f600d806e80670194018c6eb00c61b9c38f80b70dd203fc01e841d006200ca01ec71f00d100ce115863f28a2103c7be803d054a58a44c28070806318fc321822504e201ea016c1f72ea9)))) (q (q (ReplayFast.packedGroup 6 0x19c00181250092437406280250152053a019c05d00ce4d2c06980d500920c0ca0c815880330174002802b003200ca011c00500560334097811f00460b7402e80f3003302a406f924d011e1d8c00c832281e70014015805d00ce01bc9a580d301aa0c0ca0c80259df6054c0af802481ab00140ac91690291034e03380d322ae040486e80d501fa06b2011c005023e01bc09e802301e65852011c005028a0c8c05c81071e7e455c1cd810b089e04e40114145800a050e0008fc4827b001408f806f00be04f405c8fc52c2904f68e583230ec6037a097c0cd02430014009830d00824c340638049019d03ce0db8f96819f025c77f915723964aca066c02b000604945824049800a33640664003800600b601d807305d231f2001c03b019e00ac05480df011e1d8c05a83230006006600b85f5005a00648fd8048819f00ec015805d019e03cc05480df012e1d8c05a804922ae04248e892b2821300ec00140b58076024400284e90bea000a024c48f02c6511201bc03b00e6164c03b402b816a0124090802b000a004c1868041018e02a404b8037190604245cd412d8476014a05ac0b5009200ac09080a9000a0c3406380410026025c068812d00ee0ba47648273019904b601d8109173e2e445c68593134d042601d81371e7a3c542c99208809300ac0508012805701241cd802a8093001405a8121015200dc0688109007602a4037812d0ee2164c03b8049019230fc66b8b971782125c22e412d807602c40014109824203440548037012e0004002806f1da200ec05980bd0182269c07740b582420014028812d061a0104063810907260df4135812f016a4c348e58ea7077639a44038eb0825f0484096830d02120e4c1be826b008202ac75d4109825a0014020812f1d76034c0338109019904be0028ed30087029c021412d800a047c0378ed2825702c401941218052017476440b785c602da08fd5f300a103ce0548038812701d40754047810e261c023403d81e6068201dce150072544c048803d0ec200ec049403d80ae17c401e84870aa9047602b801082333fd482c8fc50171036603a81b91b56015c6d340c3814e0412008c075002102be37d830d018e02bc13980cb1f7a43240618238815f24ccb5392db04e603643b38f76801b02bc006411782320032089c24b0019037e06f800c82230f5400641079ff20032082cf910019023e047800c811b02340064085863a003202bc0570019001e002800680c33884516405f820a018401e800d020e0414030805f0c46015c042811107ea00142c08038822303440068105275e018471e806300ae044c08880050026001c04c90170376360a088c113001a04140308e3d275e0444311868300c6015c0028039096a5bac1918005000e004c1e58ec11b0a407480a81630175044e082805f0051044600681050c46015c0428111000a1602088c10500c200e2082c62f0209042e0028f3f08a6042a087c17f2ec5042e2268038820b0214048809282071bb40f2898d027903fe0ed806d00dd03f6069805d194e066402540fb80ce036207ac0910c6903ce08f90f68007000c57740ef81de2e32078c00523c502be04380ae813302cc04480c08047120c2408098803b0074011401b803a006a036c01d00d9016600e805881df0074a4c400181ea0002076c2df000103ae0ee800081d300740d540e7803a47da072c47f0001037e14e800081bb00740e440db803a07a206cc01d26f1035e00e842881ab007433e4019803a0062069c01d05f103465478000819f00740974067803a019a066c01d0d15032e00e8aa281930074b9640c7803a3b8a062c01d283d030e00e8fb481830074ba540bd803a5d3205dc01d233502de00e9746816b00747bc40b3803a5cba058d707000102ae00e947e81535a7400040a7803a572a050d5af0001027e8778000813747840004099a18a000204bc5bd000102562da800081271e9400040918f960002047c79d000102363cd8000810f1e0400040858efe0002041c01d1561020635f800080ff00745f1407d803a2afa03dc01d158901de00e8bea80e700745f44071803a2f7a037c01d075d01ae00e8a4880d300745224065803a2fba031c6af0001018635b800080bf1acc000405d803a0bea02dc6bd0001015e3d1800080ab00745954053803a2dd2028c01d17f5013e00e8bf2809b00745fb4029803a00a2025d339036a1f1c054934e80930004b4e817280670074019404580062baa021d1fb2619010600e80050a3d00fe29d812d07ce02aa01ece15007100ee0008e150b7600e6057800c802306e46d34003803a00040028b910006155c5f4838f001a02bc53895af03ca04dc0088039066621a444189030a2231f201cc01d0002003405795af002227241c9972f1f1a147c1ea8ef51f6a07344f0403780021c143e5800d015e08ac2de84e680673ed40824031800201d40158d030f463432001c0030bc200bc6324003806231cc0008c6502ee000c000801d18ca05dc0048be9071e0e6c00980072e5e00dc1748903110a1f9404280490dee18fca8f872526aa3f5c6c186eb006608ec03a8a6a806f002463e4031803a2fa40188c6514e2009e01787af004d00c66328001001a0d8c2d98031005d00ce000800d06c61f2c5869085170d00c600e800117d22e4463e90ef10fe004c63c8baf177d) (q (ReplayFast.packedGroup 6 0x348c682810d0aba00fc6d184751b41007e002800d00de002c2c6801f02661e5c05985930191007e002800d00de002c2c6801f0b260324691924d0031007e002800d00de002c2c680b50166348a009c007000a0034037800b0022000405d8da914f2156423d8da2801b001c004800b0b1a0044000808d01ca0c34986821d003e1414091800d00164c34009804902220104002944505d200840128cf51a4a14ec0474025800e002c2c680e502ae156c5ca8cfc8043002c69681571a1d007e003800b0b1a0044986821d0222039400686230471004e01b806a801b00245438a7f003a2a14374800c80231444003400d90024d12005c007012e001c0068007003e35c4005800501ca004408d812d00250046003801f1ae200446dd800b01ca372433d804c8027001c004800b01ca0194000808d003e01cc7fb801300e2048c2068db2803f001c005800501ca4f3c82c8fc504925bdc6be8d891ac20854140813500a900460038009001600140728011008241641248113250a362400f809b013e369c069802b1b6603a438381bc8023001c00580e500220132009c00701ca002c034807301d601640738d0d024a01f2008cd7100160014096400b800e002c006c0811b8d002e00380e50016369c0068005250a35c4008823b1741004600380e50016369c0068005014e2e740118a811a5608e409b8105191100360058da705d2362400280fa80170e4c0058005061a01040638d711a560cb400682e9004a3622006c0051741002e0028007001232ac072811f018202f405982e91b1241646b8823b16da0e1c6eb812f01dd002602d8007800a0e6c00980090e3e000400380b3017606e4006806300220ba4049805d0456002a006c0090e3e0034033401180121c7c0028013000e02ec03a80b30372000402b839b00c602f452b812d1ae100361cd80090e3e000402b80050026001c05d80b3037201d401c805f00c613b401d8089021600c409280c4800f001c0358013000e28ec00482e9070e240c44287e5066e298c004871f000200443628013000e28ec1c3800d0ee21ec400280ff01ba179474980d114590046004871f001a000403180110dd20262008c013000e28ec1c3817b001100360658007800e0e6c004871f0002015c03a801100e60ba46c1805d01a2036a004c00901da00d4004805f0072001c009839b000a000408f805700c6040406780210d060034022808327aa00bc0548a3b146634c40948a16801b000402b800d0072004c2fa801701ea4fc4991803d0309002600480358026001401a890f023e2a1c054c0070736036204cc00700260e6c00280c101b229fa01ac08f0dfe037c0844009813200d4047800900260014059809d0146022c05481270dde236201ac099000e004c1cd8005006a000408f805700222a1a01ac0130736001400480cf006a02ec01d8075037202266da80571b6500d600480cf000e0e6c00280b701123684827805700421d0c9449015006a094c1248ff0816f001c1cd8005016e08ec08c8057002229fa05bc0cf000e0e6c0028a31171601d40e98da08133001400980bd000e0e6c04c80b7019a002403a80b9019e3dcc6d04099800a004c05e80070736026400480cf01e6368403a8a8481e7074c0794099800a004c05e80070736000408e8a8081230244087403b80760262022c03b0089012e048804a825f0244507412780760502074c03b01d1039604880e4824700ec857412181225d8a085c03b028d041e01d8d56820300ec61740ff8122339a07ec091226103ce01d8352816700ec05940e781224ce206fc0912125035601d8fd281a700ec8dc409b8122026a067c03b085d01ce01d8072819b00ec53540cb807629c205cc03b18d902de01d8c74815f00ec5a840ab807631e2054c03b1879028e01d8b90813b00ec639408f807631f2045c03b177d01e604f8c8280cf1b14000406183ca067202dc00900b60002021c03b00e60ba4022402b816e047a00cc0190cfe3a740b18d4c8033369c5d38f9480171c1401c80570c7e443c74f92cb2621000e18680af25a60b6406540018006001400580412e0a02ec03780010032455c03c82a700c10066002800b0006010405d806f0002050c05c4001800a000482c400b8006001400580fb003202ec012d2d1058e02aa00cc00b000a03ec001800111da3fd2005c00100060014542801d03da3f7a001c005000603ec011801900ce0562001c00b0056000c092807b0242002c0158003024a001401280c5000a02a406f85f5006e023c3b195a7013a0c8a012c00b0056001405480df006e023c3b180250f2e369c926815f1f29009601b81b723a23e52011c00501fd0066002804300dd002e0158003024e0494091800500460ba400c802500be00cc0339019019a4c346b180bd22ae42ec72286712042334c7ef8fc1018214f4202808b081a002c3fb80a2819b00148e58d8d03de01d4048809b2499019e0198005000e01bc05380e7061a4c3406380ce8067017c00281071f8a0c8a012c02305d2006401282e9000a00cc6a492a324a500ce8ab92b2804b008c17480190056000c0928005004a021401980c700f20562019c06f018a3e040af81b71b050096002930d00de03147c081b7017100660158003024a001403380fb003200cc012930d0646031418881491d290096002802b01f6) (ReplayFast.packedGroup 5 0x28b406b8a3a802700140b28163002e164c0098b97006e45142fa812116a9005e38f800500e600b405188dd014a02bc06b808a80271c7c00080570c7200142fa801700260c5400f807f00a61c1c36b8054803f237407e80b11689004e00285190a3a0614023400f801a0014009801900222e848a2800e803703dc62d4019800e01ac028809f006d004e003800d0c720064009807300a2027cada8077088a01fa00cc007150e032c04f95b5094229e2009c00d0c72002c009815f0022001c04794bd0a0a316a009c00d11ba0044007c0b116c90036005800d00223282006c009009a326437482e9001e06240048c99001a02ac90180fd18ad003e0048c99001a0134542800502ca003c1c6838716c2035c5e3400f85d21ba447b400d8012001c055804d19322a140028b9f160617940f2819d1912027c0138ca08017001c006809b013e0014005858d01ca004c010800f0a0a006c951802300323e3407080e30c1e1c7407a8d8f090e11ec2fa8171006a35346c18d391b4236a43ec8da280370094005401980120014005858d2546008c0a48f8d01aa006405980c101de10346a781611a0d003e00680130042006c097801f039e003a00fc007001200a4002800b0b1a007c04f80871a46347c0198d1b049e34640428223045233d417e81231a4a14ec0598043237e3c1a007c007001a004c00d8021025e00a401580050016163400f80870aae039495180f1022e01b429783230ed61bec0588121180600d407c86190db633a469c8d051b52003c6d24029800e027c01481cf006100a60148d1e806300240028149022e457a010c021000e027c00280fb00ba002c2c680e50a0a00ac0188039003200d600280b3018a1474092803480730c340248322806b002400280bd01820f940774031800e027c02e85f5009500ae048802e8037002c2c68133003608e4010c007013e04ac02e401b800e008400581570266027c002858d005600cc67e8491065a006a015c133004b163411c4021801604cc2c682390f2e007e00280c28027001c006809f0aae0014005858d01ca02b445f88bd223e205c0098041061a031c00f8021150a00140f68d6b01f600746b34021800e0024083809f0aae002c2c680e514fe071c542813b027e18e4184811504761dec654875d109a007412d401f800e0014005858d01ca23b468d4013800e021c002800b0b1a039403780bb0026348cb8188ed1ad5004e0038005017601bc04d85570016163409981eb1a7207540038005017601bc04d808700161634307818502da062c2c3819108ea34140988da0801b001c002800b00220004006806f003e02ec0098a792d86))) (q (ReplayFast.packedGroup 4 0x27402781e5033a320c03c8095193a0ba40528bc50082000c5ae805d198e040a005c007001a18e400781090016004c035801900f60494a5e850500fd004e005801300222a1a009c00b001a003c002801300222e82009c639002600445824013800e042409281e5033a00446458505003600ba005c00f001a0014005871f0dd2000402b801305d2005402e8017003a2a9c89d8b0e803b005c084876f000a45140528a9f003a2c6c2f2820502ba0c340638cbc802f001451a914514590056006800f00260ba4374871f02121dbc00281830492005451a8a1b047602942f2838f14764b4c1c980fb198e425a00ac2e90dd2042431c876f000a005400b8c69226e10342228af311c2562c0174017800e1414084801715c601845c6401585d21ba4084876f0016058c2c98015002f001c2828ae318860e3c4e7802f017e220200ac1090c72178c20683150ca614741c7802f15e5004e00381090c7201ac03d8125002600dc282802f01ee01fa009c06b000a014c36b805500f6042463480d100fd003e004800d000a002c00780170026005403980530ef608ec36b805501ce01fc07485e3134e44dc901815511c2219c45b875b0671005638f800100ae0ba4058805d002a00760028b0f047602947ee80411635005e38f800500d628d400e9145014a) (q (ReplayFast.packedGroup 1 0xe00380a1001a002c008800900062c0453f80051736013c0008c9d00ae0ba40528bc500820c3406b80c700ba1242001c007001200145cd823b14fe) (ReplayFast.packedGroup 0 0xe000c00884950001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39402 : (runProg 6 (evenMask 217) (s39402,get4 s39402 0) p39402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h90 h94 h104 h112 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7634,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4734 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R (R Z2425 u48 48) u63 63),Z6919,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3615,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R Z4895 u76 76),Z1077,Z1077⟩,⟨Z1853,(R (R Z5795 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2640,(R Z7057 u74 74),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z366 71),Z3859,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),(R (R Z5046 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6737 u74 74),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u126 Z2813 126),(R Z7200 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z638,Z4316,Z638,Z638⟩,⟨(R (R Z1497 u94 94) u125 125),Z5451,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2236,(R Z6829 u28 28),Z2236,Z2236⟩,⟨(R u121 Z3047 121),Z7435,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7710 u52 52),(R u65 Z23 65)⟩,⟨(R u20 Z877 20),(R Z4773 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1752,Z5684,Z1752,Z1752⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6950,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩⟩,⟨⟨Z270,Z3661,Z270,Z270⟩,⟨Z1115,Z4952,Z1115,Z1115⟩,⟨(R Z1894 u53 53),(R (R Z5867 u63 63) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2660,(R Z7075 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R Z436 u74 74),Z3898,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5237,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z7248 u28 28),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z675,Z4471,Z675,Z675⟩,⟨Z1581,(R (R Z5507 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2262,Z6848,Z2262,Z2262⟩,⟨Z3116,(R Z7472 u52 52),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3472,(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨Z958,(R Z4829 u76 76),Z958,Z958⟩,⟨Z1773,Z5723,Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z6986,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3727,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z4988,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1953 104),Z6245,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2713,(R Z7120 u74 74),Z2713,Z2713⟩⟩,⟨⟨Z519,(R Z4042 u76 76),Z519,Z519⟩,⟨Z1370,Z5265,Z1370,Z1370⟩,⟨Z2159,Z6775,Z2159,Z2159⟩,⟨Z2922,Z7294,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z716 7),Z4578,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5558 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2295,Z6870,Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z7520 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3531,Z7814,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1024,(R Z4856 u76 76),Z1024,Z1024⟩,⟨Z1818,Z5756,Z1818,Z1818⟩,⟨Z2593,(R Z7038 u74 74),Z2593,Z2593⟩⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1193 20),Z5010,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1993 7),Z6717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7155 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z559,(R (R Z4119 u63 63) u127 127),Z559,Z559⟩,⟨(R u90 Z1421 90),(R (R Z5306 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2208,Z6802,Z2208,Z2208⟩,⟨(R u121 Z2956 121),(R Z7343 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z754,Z4682,Z754,Z754⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨(R u62 Z2358 62),(R Z6894 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,(R Z7588 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R Z7683 u52 52),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z4739 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨(R u112 Z2429 112),Z6923,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3619,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1097,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1097,Z1097⟩,⟨(R u104 Z1857 104),(R (R Z5810 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2645,(R Z7061 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3863,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1251 57),Z5208,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u104 Z2069 104),(R Z6741 u74 74),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2825,(R Z7213 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z647,Z4360,Z647,Z647⟩,⟨(R u62 Z1509 62),Z5456,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2240,Z6835,Z2240,Z2240⟩,⟨(R u121 Z3060 121),(R Z7442 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,Z7727,(R u65 Z27 65)⟩,⟨(R u90 Z907 90),(R Z4781 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1756,(R (R Z5697 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u112 Z2493 112),(R Z6961 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨(R Z1124 u94 94),Z4966,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u117 Z1903 117),Z5979,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2664,(R Z7088 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R Z461 u26 26),(R Z3992 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1352,Z5245,Z1352,Z1352⟩,⟨(R u121 Z2119 121),Z6758,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2907 104),(R (R Z7255 u28 28) u52 52),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z687,Z4506,Z687,Z687⟩,⟨Z1590,Z5511,Z1590,Z1590⟩,⟨(R Z2268 u48 48),Z6853,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3120 u122 122),Z7494,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3509,Z7769,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3735,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z4992,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z6443 u52 52),Z1957,Z1957⟩,⟨(R Z2717 u84 84),(R (R Z7126 u52 52) u74 74),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R Z540 u76 76),Z4064,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1375,Z5269,Z1375,Z1375⟩,⟨Z2164,Z6782,Z2164,Z2164⟩,⟨(R u57 Z2938 57),Z7299,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4588 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,(R (R Z5585 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2323,Z6880,Z2323,Z2323⟩,⟨(R u126 Z3301 126),(R Z7537 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,(R Z7828 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4862 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1833,Z5765,Z1833,Z1833⟩,⟨Z2602,(R Z7042 u74 74),Z2602,Z2602⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨(R u20 Z1200 20),Z5016,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6722,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 Z2783 62),(R (R Z7161 u52 52) u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z599,Z4206,Z599,Z599⟩,⟨(R (R Z1445 u76 76) u84 84),Z5418,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2219,(R Z6808 u28 28),Z2219,Z2219⟩,⟨(R u121 Z2963 121),Z7371,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4692 u63 63) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1674 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z6899 u52 52) u74 74),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3339,(R Z7593 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R Z7693 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4743 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,Z5667,Z1739,Z1739⟩,⟨Z2440,Z6932,Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3635,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨(R u104 Z1861 104),(R (R Z5831 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2649,(R (R Z7066 u52 52) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5222,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z6746 u52 52) u74 74),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7220,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z652,(R (R Z4368 u63 63) u127 127),Z652,Z652⟩,⟨(R u62 Z1520 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2245,(R Z6839 u28 28),Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7451 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z7732 u52 52),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z4807 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1760,(R (R Z5706 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u112 Z2499 112),Z6971,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨Z294,Z3708,Z294,Z294⟩,⟨Z1129,Z4976,Z1129,Z1129⟩,⟨Z1919,Z6057,Z1919,Z1919⟩,⟨Z2695,(R Z7096 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R Z466 u26 26),(R Z4006 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨(R u121 Z2126 121),Z6763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,Z7265,Z2911,Z2911⟩⟩,⟨⟨(R Z702 u94 94),Z4516,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1602 u127 127),(R (R Z5520 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u112 Z2273 112),Z6857,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7503,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,Z7778,(R u65 Z64 65)⟩,⟨(R u20 Z973 20),(R Z4843 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨Z2570,Z7012,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z321 71),Z3754,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z4997,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z1965 104),Z6497,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2749 117),(R Z7141 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,⟨Z1381,(R (R Z5276 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R Z2186 u74 74) u122 122),Z6786,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2942 57),Z7308,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4610,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,Z5590,Z1650,Z1650⟩,⟨Z2339,(R Z6886 u74 74),Z2339,Z2339⟩,⟨(R u126 Z3305 126),(R Z7568 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3591,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u117 Z1056 117),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1845 104),Z5777,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2610 u122 122),(R Z7047 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z5027,Z1222,Z1222⟩,⟨(R u71 Z2016 71),Z6727,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),Z7173,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z625,Z4218,Z625,Z625⟩,⟨Z1470,Z5432,Z1470,Z1470⟩,⟨Z2224,Z6814,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7393 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4707 u63 63) u127 127),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u65 Z1694 65),Z5640,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6903,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3353,Z7597,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R Z7703 u52 52),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4749 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5678,Z1744,Z1744⟩,⟨(R u112 Z2484 112),Z6937,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z262,Z3645,Z262,Z262⟩,⟨Z1106,Z4932,Z1106,Z1106⟩,⟨Z1871,(R (R Z5856 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2656,(R Z7071 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6750,Z2083,Z2083⟩,⟨(R u117 Z2863 117),(R Z7238 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z657,Z4423,Z657,Z657⟩,⟨Z1574,(R (R Z5487 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2252,(R Z6844 u28 28),Z2252,Z2252⟩,⟨Z3105,Z7461,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R (R Z7739 u28 28) u52 52),Z35⟩,⟨(R u20 Z922 20),(R Z4821 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1764,Z5714,Z1764,Z1764⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z298,Z3715,Z298,Z298⟩,⟨(R u7 Z1139 7),Z4980,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1945 u40 40),(R Z6095 u52 52),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2703,(R Z7104 u74 74),Z2703,Z2703⟩⟩,⟨⟨Z514,(R Z4016 u76 76),Z514,Z514⟩,⟨(R Z1365 u28 28),(R (R Z5257 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2147,Z6770,Z2147,Z2147⟩,⟨(R u104 Z2916 104),Z7275,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u7 Z707 7),Z4546,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5531 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u112 Z2280 112),Z6863,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u62 Z3191 62),Z7513,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7800,(R u65 Z71 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1814,Z5750,Z1814,Z1814⟩,⟨Z2585,(R Z7020 u52 52),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z326 71),Z3775,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5002,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1975,(R Z6713 u74 74),Z1975,Z1975⟩,⟨(R u117 Z2761 117),(R Z7149 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,⟨Z1389,Z5300,Z1389,Z1389⟩,⟨Z2194,Z6794,Z2194,Z2194⟩,⟨(R u57 Z2946 57),(R Z7322 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4620 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u94 94),Z5596,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2346 u125 125),(R Z6890 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,Z7580,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3611,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1064 117),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1849 104),(R (R Z5782 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2625,(R Z7052 u74 74),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z362 71),Z3833,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5034,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6733 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7192 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z631,Z4246,Z631,Z631⟩,⟨Z1487,Z5445,Z1487,Z1487⟩,⟨Z2230,Z6822,Z2230,Z2230⟩,⟨(R u57 Z3022 57),Z7416,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4729 u63 63) u127 127),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1701 65),Z5650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z6910,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z7609,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,Z7639,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4736 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1713,Z5657,Z1713,Z1713⟩,⟨(R (R Z2426 u48 48) u63 63),Z6920,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3616,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,(R Z4896 u76 76),Z1079,Z1079⟩,⟨Z1854,(R (R Z5806 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2642,(R (R Z7058 u28 28) u74 74),Z2642,Z2642⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3860,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1234 u84 84),(R (R Z5050 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z6738 u28 28) u74 74),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u126 Z2815 126),Z7202,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z641,Z4328,Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),Z5452,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2237,Z6830,Z2237,Z2237⟩,⟨(R u121 Z3048 121),Z7436,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3437,Z7711,(R u65 Z24 65)⟩,⟨(R u90 Z895 90),(R Z4774 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1753,(R (R Z5686 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6955,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩⟩,⟨⟨Z272,Z3663,Z272,Z272⟩,⟨Z1118,Z4953,Z1118,Z1118⟩,⟨(R Z1897 u53 53),(R (R Z5868 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2661,(R Z7078 u74 74),Z2661,Z2661⟩⟩,⟨⟨Z444,(R Z3974 u76 76),Z444,Z444⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5241,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z6755,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7250 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z676,Z4473,Z676,Z676⟩,⟨Z1582,(R (R Z5508 u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2264 u48 48),Z6849,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3117,(R Z7484 u52 52),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R (R Z7752 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z961,(R Z4832 u76 76),Z961,Z961⟩,⟨Z1787,(R (R Z5724 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2542 121),Z6988,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3729,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),Z4989,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1954 104),Z6359,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2714 u84 84),(R Z7121 u74 74),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z531,(R (R (R Z4046 u63 63) u76 76) u127 127),Z531,Z531⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨Z2160,Z6776,Z2160,Z2160⟩,⟨(R u104 Z2923 104),Z7295,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u7 Z719 7),Z4582,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5565 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨(R u126 Z3202 126),(R Z7522 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3534,(R Z7815 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1025,Z1025⟩,⟨Z1820,Z5759,Z1820,Z1820⟩,⟨Z2596,(R Z7039 u74 74),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),Z3783,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1195 20),(R (R Z5011 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7156 u52 52) u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z561,(R (R Z4120 u63 63) u127 127),Z561,Z561⟩,⟨(R u90 Z1424 90),Z5310,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2212,(R Z6804 u52 52),Z2212,Z2212⟩,⟨(R u121 Z2957 121),Z7345,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z758,Z4686,Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),(R Z6895 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R Z7589 u28 28),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z7688 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4740 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R (R Z5662 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u112 Z2431 112),Z6924,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3620,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,Z4923,Z1098,Z1098⟩,⟨Z1858,(R (R Z5815 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2646,(R Z7062 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6742 u74 74),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z2832,Z7215,Z2832,Z2832⟩⟩,⟨⟨Z649,Z4362,Z649,Z649⟩,⟨(R u62 Z1510 62),Z5458,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,⟨(R Z3069 u127 127),(R Z7444 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R Z7728 u52 52),(R u65 Z28 65)⟩,⟨(R u90 Z908 90),(R Z4782 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1757,Z5699,Z1757,Z1757⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6965,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨(R Z1126 u94 94),Z4967,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u117 Z1905 117),Z6015,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,(R Z7091 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z462,(R Z3996 u76 76),Z462,Z462⟩,⟨Z1353,(R (R Z5246 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u121 Z2121 121),Z6760,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,Z7258,Z2908,Z2908⟩⟩,⟨⟨Z693,Z4508,Z693,Z693⟩,⟨Z1591,Z5515,Z1591,Z1591⟩,⟨(R u112 Z2269 112),(R Z6854 u52 52),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3121 u122 122),Z7497,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7772,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z4838 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1792,(R (R Z5731 u63 63) u127 127),Z1792,Z1792⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7005,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3750,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z4993,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1961 104),Z6463,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2718 u84 84),(R (R Z7128 u28 28) u74 74),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z541 u76 76),Z4068,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1376,Z5271,Z1376,Z1376⟩,⟨Z2173,(R Z6783 u28 28),Z2173,Z2173⟩,⟨(R u57 Z2939 57),Z7300,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4590,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5586 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2330,(R Z6881 u52 52),Z2330,Z2330⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7544 u52 52),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3577,(R Z7830 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z4863 u76 76),Z1051,Z1051⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5767 u63 63) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2605,(R (R Z7043 u28 28) u74 74),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,Z5018,Z1210,Z1210⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6723,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 Z2786 62),(R Z7167 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z609,Z4207,Z609,Z609⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,⟨Z2220,Z6809,Z2220,Z2220⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7375 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z782 u48 48),Z4698,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1675 1),(R (R Z5624 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2380 126),(R Z6900 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R (R Z7695 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4745 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,Z5669,Z1740,Z1740⟩,⟨(R Z2453 u127 127),Z6933,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3637,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨(R u104 Z1862 104),(R (R Z5836 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2651,(R Z7068 u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z401 1),Z3874,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1274 121),Z5224,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6747 u74 74),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u117 Z2852 117),Z7223,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z653,(R (R Z4418 u63 63) u127 127),Z653,Z653⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨Z2246,(R Z6840 u28 28),Z2246,Z2246⟩,⟨(R (R Z3094 u28 28) u64 64),Z7454,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨Z917,(R Z4810 u76 76),Z917,Z917⟩,⟨Z1761,(R (R Z5707 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6973,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩⟩,⟨⟨Z295,Z3710,Z295,Z295⟩,⟨(R u7 Z1132 7),Z4977,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6059,Z1924,Z1924⟩,⟨Z2697,(R (R Z7097 u28 28) u74 74),Z2697,Z2697⟩⟩,⟨⟨Z493,(R Z4010 u76 76),Z493,Z493⟩,⟨(R Z1362 u28 28),Z5252,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2128 121),Z6764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2912 104),Z7268,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4518,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1603 u127 127),Z5526,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u112 Z2274 112),Z6859,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u62 Z3181 62),Z7508,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R Z7780 u52 52),(R u65 Z65 65)⟩,⟨(R u20 Z976 20),(R Z4844 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1805,(R (R Z5742 u63 63) u127 127),Z1805,Z1805⟩,⟨(R Z2581 u52 52),(R Z7014 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3756,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z4999,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z1966 104),(R Z6527 u52 52),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2755 117),(R (R Z7143 u52 52) u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨(R (R Z2187 u74 74) u122 122),Z6789,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2943 57),Z7309,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4614,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z5592,Z1651,Z1651⟩,⟨(R Z2342 u125 125),(R Z6887 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7569,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3593,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u117 Z1058 117),(R Z4870 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1846,(R (R Z5778 u63 63) u127 127),Z1846,Z1846⟩,⟨(R Z2611 u122 122),(R Z7049 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R (R Z5028 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u71 Z2018 71),(R Z6729 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),(R Z7178 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z626,Z4223,Z626,Z626⟩,⟨Z1472,Z5440,Z1472,Z1472⟩,⟨Z2225,(R Z6816 u52 52),Z2225,Z2225⟩,⟨Z3018,Z7404,Z3018,Z3018⟩⟩,⟨⟨(R u112 Z794 112),Z4722,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u65 Z1695 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6904,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3355,Z7601,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,Z7705,(R u65 Z20 65)⟩,⟨Z859,(R (R (R Z4750 u63 63) u76 76) u127 127),Z859,Z859⟩,⟨Z1746,(R (R Z5679 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6938,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩⟩,⟨⟨Z267,Z3647,Z267,Z267⟩,⟨Z1108,Z4934,Z1108,Z1108⟩,⟨Z1873,Z5860,Z1873,Z1873⟩,⟨Z2657,(R (R Z7072 u28 28) u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2864 117),Z7240,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z663,Z4434,Z663,Z663⟩,⟨(R Z1578 u63 63),(R (R Z5498 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2256,(R Z6845 u28 28),Z2256,Z2256⟩,⟨Z3106,Z7464,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,(R Z7741 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R u57 Z2516 57),(R Z6980 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3716,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1949,(R Z6127 u74 74),Z1949,Z1949⟩,⟨Z2704,(R (R Z7105 u52 52) u74 74),Z2704,Z2704⟩⟩,⟨⟨Z515,(R Z4026 u76 76),Z515,Z515⟩,⟨(R Z1366 u28 28),Z5258,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2151,Z6771,Z2151,Z2151⟩,⟨Z2917,(R Z7276 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4551 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R Z5541 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2282,Z6865,Z2282,Z2282⟩,⟨(R u62 Z3192 62),Z7514,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3525,(R Z7801 u52 52),(R Z87 u74 74)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4849 u76 76),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1815,(R (R Z5751 u63 63) u127 127),Z1815,Z1815⟩,⟨(R Z2586 u52 52),Z7023,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3776,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z5006,Z1177,Z1177⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R u117 Z2764 117),(R (R Z7150 u52 52) u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z553,Z4112,Z553,Z553⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2196,Z6795,Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4646 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1655 u94 94),(R (R Z5597 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2348,(R (R Z6891 u28 28) u74 74),Z2348,Z2348⟩,⟨Z3321,Z7581,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3612,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1067 117),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1850 104),Z5786,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2632,(R Z7054 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),Z3839,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),(R (R Z5035 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2023 71),(R Z6734 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7193,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z632,(R (R Z4250 u63 63) u127 127),Z632,Z632⟩,⟨Z1490,Z5446,Z1490,Z1490⟩,⟨Z2232,Z6823,Z2232,Z2232⟩,⟨(R u57 Z3033 57),Z7419,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4730 u63 63) u127 127),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1703 65),(R (R Z5651 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6911,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z7641 u52 52),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4737 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z5658,Z1720,Z1720⟩,⟨(R Z2427 u63 63),Z6921,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z194,Z3617,Z194,Z194⟩,⟨Z1082,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1082,Z1082⟩,⟨(R u104 Z1855 104),Z5808,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2643,(R Z7059 u74 74),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5055 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z6739 u74 74),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u126 Z2816 126),Z7203,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z644,Z4334,Z644,Z644⟩,⟨(R Z1499 u125 125),(R (R Z5453 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2238,Z6831,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z7437,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3439,Z7714,(R u65 Z25 65)⟩,⟨Z897,(R Z4775 u76 76),Z897,Z897⟩,⟨Z1754,Z5695,Z1754,Z1754⟩,⟨(R u112 Z2490 112),(R Z6957 u52 52),(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨Z287,Z3665,Z287,Z287⟩,⟨Z1121,Z4954,Z1121,Z1121⟩,⟨(R u117 Z1900 117),(R (R Z5872 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2662,(R Z7079 u74 74),Z2662,Z2662⟩⟩,⟨⟨Z453,(R Z3976 u76 76),Z453,Z453⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5242,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z6756,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z7253 u28 28),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z677,Z4475,Z677,Z677⟩,⟨Z1584,Z5509,Z1584,Z1584⟩,⟨Z2266,Z6850,Z2266,Z2266⟩,⟨(R Z3118 u122 122),Z7489,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R (R Z7757 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z4833 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5726,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6990 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3732,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z4990 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1955,Z6405,Z1955,Z1955⟩,⟨(R Z2715 u84 84),(R Z7124 u74 74),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z535,(R (R (R Z4047 u63 63) u76 76) u127 127),Z535,Z535⟩,⟨Z1373,(R (R Z5267 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2161,(R Z6777 u52 52),Z2161,Z2161⟩,⟨(R u104 Z2924 104),(R Z7297 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4586 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5576 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2318,Z6878,Z2318,Z2318⟩,⟨(R u126 Z3207 126),(R Z7523 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3572,Z7819,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z4859 u76 76),Z1044,Z1044⟩,⟨Z1822,(R (R Z5760 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2598,(R Z7040 u74 74),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5012,Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7159 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z564,Z4199,Z564,Z564⟩,⟨Z1427,(R (R Z5311 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2213,Z6806,Z2213,Z2213⟩,⟨(R u121 Z2961 121),Z7366,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z770,Z4688,Z770,Z770⟩,⟨(R u1 Z1666 1),Z5608,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),(R Z6897 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3335,(R Z7590 u28 28),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,(R Z7689 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4741 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5664,Z1729,Z1729⟩,⟨(R u112 Z2432 112),Z6925,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3632,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1099,Z4924,Z1099,Z1099⟩,⟨Z1859,(R (R Z5816 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2647,(R Z7064 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5212,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6744 u74 74),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R (R Z2849 u53 53) u63 63),Z7216,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z650,(R (R Z4366 u63 63) u127 127),Z650,Z650⟩,⟨(R u62 Z1515 62),(R (R Z5463 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2242,(R Z6837 u52 52),Z2242,Z2242⟩,⟨Z3071,(R Z7446 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,Z7729,(R u65 Z29 65)⟩,⟨Z909,(R (R (R Z4783 u63 63) u76 76) u127 127),Z909,Z909⟩,⟨Z1758,(R (R Z5701 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6967,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩⟩,⟨⟨Z292,Z3677,Z292,Z292⟩,⟨(R Z1127 u94 94),Z4969,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u117 Z1911 117),(R Z6029 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2693,(R Z7092 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R Z464 u26 26),(R Z4002 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1358,Z5247,Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z6761,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2909,Z7261,Z2909,Z2909⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4510 u63 63) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1600,Z5518,Z1600,Z1600⟩,⟨Z2270,Z6855,Z2270,Z2270⟩,⟨(R Z3123 u122 122),(R Z7499 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z7773,(R u1 Z45 1)⟩,⟨Z969,(R Z4839 u76 76),Z969,Z969⟩,⟨Z1794,Z5738,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7009,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3752,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z4994,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1962 104),(R Z6493 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2746 117),(R (R Z7133 u28 28) u74 74),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z543 u76 76),Z4072,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1377,Z5274,Z1377,Z1377⟩,⟨(R Z2183 u122 122),Z6784,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2940 57),Z7303,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4598,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,Z5588,Z1642,Z1642⟩,⟨Z2334,(R Z6884 u74 74),Z2334,Z2334⟩,⟨(R u126 Z3303 126),(R Z7562 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R Z7838 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4865 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1842 u52 52),Z5774,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2607 u122 122),(R Z7044 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z5019,Z1212,Z1212⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6724,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 Z2787 62),(R (R Z7168 u52 52) u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z620,Z4211,Z620,Z620⟩,⟨Z1461,(R (R Z5430 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2222,Z6810,Z2222,Z2222⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7379,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z783 u48 48),Z4702,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1689 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2382 126),Z6901,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,(R (R Z7595 u28 28) u52 52),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3420,Z7697,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4746 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,Z5670,Z1741,Z1741⟩,⟨(R u112 Z2481 112),Z6934,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3642,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4929,Z1103,Z1103⟩,⟨(R u104 Z1863 104),(R (R Z5837 u63 63) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2652,(R Z7069 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),Z5225,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6748,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u117 Z2854 117),(R Z7225 u52 52),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z654,(R (R Z4419 u63 63) u127 127),Z654,Z654⟩,⟨Z1554,Z5478,Z1554,Z1554⟩,⟨Z2250,(R Z6841 u28 28),Z2250,Z2250⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7457,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3454,(R Z7734 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z918 20),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1762,Z5711,Z1762,Z1762⟩,⟨(R u112 Z2503 112),Z6974,(R u112 Z2503 112),(R u112 Z2503 112)⟩⟩,⟨⟨Z296,Z3712,Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z4978 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z6071,Z1931,Z1931⟩,⟨Z2698,(R Z7098 u74 74),Z2698,Z2698⟩⟩,⟨⟨Z499,(R Z4012 u76 76),Z499,Z499⟩,⟨(R Z1363 u28 28),Z5255,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2131,Z6767,Z2131,Z2131⟩,⟨Z2913,Z7269,Z2913,Z2913⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4524,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1604 u127 127),Z5527,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2276,(R Z6861 u52 52),Z2276,Z2276⟩,⟨(R u62 Z3182 62),(R Z7510 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R Z7792 u52 52),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R Z4846 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1808,Z5744,Z1808,Z1808⟩,⟨(R Z2582 u52 52),Z7018,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3757,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5000,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1968,(R Z6533 u28 28),Z1968,Z1968⟩,⟨(R u117 Z2757 117),(R Z7145 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,⟨Z1385,(R (R Z5284 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6791 u52 52),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z2944 57),(R Z7310 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4618 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z5593,Z1652,Z1652⟩,⟨(R Z2344 u125 125),(R Z6888 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3317,(R Z7578 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3596,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1060,(R Z4871 u76 76),Z1060,Z1060⟩,⟨Z1847,Z5780,Z1847,Z1847⟩,⟨(R Z2612 u122 122),(R Z7050 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5030,Z1224,Z1224⟩,⟨(R u71 Z2019 71),(R Z6731 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7189,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z628,Z4242,Z628,Z628⟩,⟨Z1484,(R (R Z5442 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2226,Z6818,Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z798,(R (R Z4726 u63 63) u127 127),Z798,Z798⟩,⟨(R u65 Z1698 65),Z5644,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6905,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3359,(R Z7603 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7708,(R u65 Z21 65)⟩,⟨Z864,(R Z4771 u76 76),Z864,Z864⟩,⟨Z1750,Z5681,Z1750,Z1750⟩,⟨(R u112 Z2486 112),Z6939,(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨Z268,Z3651,Z268,Z268⟩,⟨Z1109,Z4935,Z1109,Z1109⟩,⟨Z1876,(R (R Z5861 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2658,(R Z7073 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1316 90),Z5235,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2089 57),Z6752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u127 127),Z7244,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z667,(R (R Z4466 u63 63) u127 127),Z667,Z667⟩,⟨(R Z1579 u63 63),Z5500,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2257,(R (R Z6846 u28 28) u52 52),Z2257,Z2257⟩,⟨Z3107,(R Z7466 u52 52),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3470,(R Z7744 u28 28),(R u1 Z37 1)⟩,⟨Z943,(R Z4826 u76 76),Z943,Z943⟩,⟨Z1770,(R (R Z5716 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2535 121),Z6983,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3725,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z4985,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1951 104),Z6191,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2706,(R Z7111 u74 74),Z2706,Z2706⟩⟩,⟨⟨Z517,(R Z4027 u76 76),Z517,Z517⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨Z2154,Z6772,Z2154,Z2154⟩,⟨(R u104 Z2920 104),(R Z7288 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4552 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5548,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u112 Z2285 112),Z6866,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u62 Z3193 62),Z7515,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z7812,Z88⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4850 u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1816,(R (R Z5752 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2589,(R Z7032 u52 52),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z328 71),Z3778,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5007,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7152 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,⟨Z1391,(R (R Z5302 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2198,(R Z6796 u28 28),Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7335,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4647 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1656 u94 94),Z5598,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2354 62),(R Z6892 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3323,Z7584,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3613,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1070,(R Z4891 u76 76),Z1070,Z1070⟩,⟨(R u104 Z1851 104),(R (R Z5787 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2635 u52 52),(R Z7055 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3854,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1231 u84 84),Z5044,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u104 Z2057 104),(R Z6735 u74 74),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z2809 126),Z7195,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z635,(R (R Z4251 u63 63) u127 127),Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),Z5448,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2233,Z6825,Z2233,Z2233⟩,⟨(R u57 Z3034 57),(R Z7421 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4731 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,Z6913,Z2401,Z2401⟩,⟨Z3376,(R Z7616 u52 52),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R (R Z7650 u28 28) u52 52),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4738 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,Z5660,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z6922 u28 28),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3618,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1088,Z1088⟩,⟨(R u104 Z1856 104),Z5809,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2644,(R Z7060 u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3862,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1248 57),(R (R Z5056 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2068 104),(R Z6740 u74 74),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 Z2818 126),Z7204,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z646,Z4358,Z646,Z646⟩,⟨(R u62 Z1504 62),Z5454,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2239,Z6832,Z2239,Z2239⟩,⟨(R u121 Z3059 121),Z7440,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,(R Z7716 u52 52),(R u65 Z26 65)⟩,⟨(R u90 Z899 90),(R Z4778 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6960,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩⟩,⟨⟨Z289,Z3668,Z289,Z289⟩,⟨(R Z1123 u94 94),(R (R Z4965 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1902,Z5963,Z1902,Z1902⟩,⟨Z2663,(R (R Z7080 u52 52) u74 74),Z2663,Z2663⟩⟩,⟨⟨Z455,(R Z3990 u76 76),Z455,Z455⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6757,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,(R Z7254 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z680,Z4480,Z680,Z680⟩,⟨Z1585,Z5510,Z1585,Z1585⟩,⟨(R Z2267 u48 48),Z6852,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3119 u122 122),(R Z7491 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R (R Z7764 u28 28) u52 52),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z4835 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,Z5729,Z1790,Z1790⟩,⟨(R u121 Z2547 121),(R Z6994 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3733,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z4991,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z6407,Z1956,Z1956⟩,⟨(R Z2716 u84 84),(R Z7125 u74 74),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z538,(R (R (R Z4048 u63 63) u76 76) u127 127),Z538,Z538⟩,⟨Z1374,Z5268,Z1374,Z1374⟩,⟨Z2162,Z6780,Z2162,Z2162⟩,⟨Z2926,Z7298,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4587 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R (R Z5580 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2320,(R Z6879 u52 52),Z2320,Z2320⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7529 u28 28) u52 52),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3574,Z7827,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4860 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1827,Z5762,Z1827,Z1827⟩,⟨Z2599,(R Z7041 u74 74),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z333 71),Z3822,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1199 20),Z5015,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1997 7),(R Z6721 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,(R Z7160 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R Z569 u28 28),Z4200,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u90 Z1433 90),(R (R Z5312 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2217,Z6807,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z7370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z779,(R (R Z4691 u63 63) u127 127),Z779,Z779⟩,⟨(R u1 Z1672 1),Z5614,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),(R Z6898 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4742 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5666,Z1734,Z1734⟩,⟨(R u112 Z2434 112),Z6928,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3633,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,Z4925,Z1100,Z1100⟩,⟨Z1860,(R (R Z5827 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2648,(R Z7065 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5221 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u104 Z2072 104),(R Z6745 u74 74),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2850 u63 63),(R Z7217 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z651,(R (R Z4367 u63 63) u127 127),Z651,Z651⟩,⟨(R u62 Z1516 62),Z5465,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2244,Z6838,Z2244,Z2244⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7449 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3447,(R Z7730 u52 52),(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R Z4801 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1759,Z5705,Z1759,Z1759⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6969 u52 52),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨(R Z1128 u94 94),Z4973,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u117 Z1914 117),(R Z6031 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,(R Z7095 u74 74),Z2694,Z2694⟩⟩,⟨⟨(R Z465 u26 26),(R Z4004 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1359,Z5248,Z1359,Z1359⟩,⟨(R u121 Z2125 121),(R Z6762 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2910 104),(R Z7263 u52 52),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4512 u63 63) u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1601 u127 127),Z5519,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2271,Z6856,Z2271,Z2271⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7501,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R Z7774 u52 52),(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R Z4840 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1797,Z5740,Z1797,Z1797⟩,⟨Z2560,Z7010,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),Z3753,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z4996,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1963 104),(R Z6495 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2748 117),(R (R Z7134 u28 28) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z544 u76 76),Z4074,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1379,Z5275,Z1379,Z1379⟩,⟨(R (R Z2185 u74 74) u122 122),Z6785,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2941 57),(R Z7305 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4602,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5589,Z1649,Z1649⟩,⟨Z2336,(R Z6885 u74 74),Z2336,Z2336⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7567,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z1054,(R Z4866 u76 76),Z1054,Z1054⟩,⟨(R (R Z1844 u40 40) u52 52),Z5776,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2608 u122 122),(R Z7046 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3827,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R (R Z5020 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6725,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 Z2789 62),(R (R Z7170 u52 52) u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z621,Z4215,Z621,Z621⟩,⟨Z1469,Z5431,Z1469,Z1469⟩,⟨Z2223,Z6811,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7384,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z784 u48 48),(R (R Z4706 u63 63) u127 127),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u65 Z1692 65),Z5638,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2384 126),Z6902,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z7701,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4748 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R (R Z5671 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6936 u28 28),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨Z1864,Z5854,Z1864,Z1864⟩,⟨Z2655,(R Z7070 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5229,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2079 104),Z6749,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u117 Z2855 117),Z7227,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z656,(R (R Z4420 u63 63) u127 127),Z656,Z656⟩,⟨Z1564,(R (R Z5480 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2251,(R Z6842 u28 28),Z2251,Z2251⟩,⟨Z3104,(R Z7459 u52 52),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z7737 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z919 20),(R Z4814 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1763,Z5712,Z1763,Z1763⟩,⟨Z2507,Z6976,Z2507,Z2507⟩⟩,⟨⟨Z297,Z3713,Z297,Z297⟩,⟨(R u7 Z1137 7),Z4979,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1942,Z6087,Z1942,Z1942⟩,⟨Z2700,(R Z7103 u74 74),Z2700,Z2700⟩⟩,⟨⟨Z503,(R Z4014 u76 76),Z503,Z503⟩,⟨(R Z1364 u28 28),Z5256,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,(R Z6769 u28 28),Z2136,Z2136⟩,⟨(R u104 Z2914 104),(R Z7270 u52 52),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨(R Z1605 u127 127),Z5529,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u112 Z2279 112),Z6862,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u62 Z3183 62),(R Z7512 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,Z7799,(R u65 Z68 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4847 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1813,(R (R Z5746 u63 63) u127 127),Z1813,Z1813⟩,⟨(R Z2584 u52 52),Z7019,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5001 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1969,(R Z6595 u52 52),Z1969,Z1969⟩,⟨(R u117 Z2758 117),(R Z7148 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z550,Z4090,Z550,Z550⟩,⟨Z1386,(R (R Z5291 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2189,Z6792,Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z7320,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4619 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u94 94),Z5595,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2345 u125 125),(R Z6889 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z7579,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z163,Z3606,Z163,Z163⟩,⟨(R u117 Z1062 117),(R Z4874 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨Z2613,(R (R Z7051 u52 52) u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z361 71),Z3832,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5033,Z1228,Z1228⟩,⟨(R u71 Z2021 71),(R Z6732 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7191,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z629,Z4243,Z629,Z629⟩,⟨Z1485,Z5444,Z1485,Z1485⟩,⟨Z2228,Z6820,Z2228,Z2228⟩,⟨(R u57 Z3021 57),Z7415,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u112 Z799 112),(R (R Z4727 u63 63) u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1700 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z6906,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z7608,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,Z7709,(R u65 Z22 65)⟩,⟨(R u20 Z868 20),(R Z4772 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1751,Z5682,Z1751,Z1751⟩,⟨(R u112 Z2487 112),Z6942,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z269,Z3658,Z269,Z269⟩,⟨Z1114,(R (R Z4936 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1893,(R (R Z5862 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2659,(R Z7074 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),(R Z3895 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5236,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2091 57),Z6753,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,(R Z7246 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z669,(R (R Z4467 u63 63) u127 127),Z669,Z669⟩,⟨Z1580,(R (R Z5502 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2258,(R Z6847 u28 28),Z2258,Z2258⟩,⟨Z3115,Z7470,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,(R (R Z7746 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z956,(R Z4828 u76 76),Z956,Z956⟩,⟨Z1771,Z5719,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6984,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3726,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z4986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1952 104),(R Z6227 u52 52),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2709,(R Z7119 u74 74),Z2709,Z2709⟩⟩,⟨⟨Z518,(R Z4030 u76 76),Z518,Z518⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨Z2157,Z6773,Z2157,Z2157⟩,⟨(R u104 Z2921 104),Z7293,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u7 Z714 7),Z4554,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5550 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2292 u76 76),(R Z6867 u52 52),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7518,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3530,(R Z7813 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4853 u76 76),Z1023,Z1023⟩,⟨Z1817,Z5755,Z1817,Z1817⟩,⟨Z2590,(R Z7037 u74 74),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z329 71),Z3780,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1187 20),Z5009,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1992 7),Z6716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7154 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,⟨Z1393,Z5304,Z1393,Z1393⟩,⟨Z2207,Z6799,Z2207,Z2207⟩,⟨(R u121 Z2955 121),Z7339,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4648 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u94 94),Z5603,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2356 62),(R Z6893 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,(R Z7586 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3614,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R (R (R Z4893 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1852,(R (R Z5788 u63 63) u127 127),Z1852,Z1852⟩,⟨(R Z2637 u52 52),(R Z7056 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z365 71),Z3858,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z5045,Z1232,Z1232⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6736 u74 74),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u126 Z2812 126),Z7198,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z637,(R (R Z4252 u63 63) u127 127),Z637,Z637⟩,⟨(R (R Z1496 u94 94) u125 125),Z5449,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2234,Z6826,Z2234,Z2234⟩,⟨(R u121 Z3046 121),Z7427,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z811,(R (R Z4732 u63 63) u127 127),Z811,Z811⟩,⟨Z1706,Z5653,Z1706,Z1706⟩,⟨(R Z2423 u48 48),Z6918,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3378,(R Z7628 u52 52),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39402 ok39402)
