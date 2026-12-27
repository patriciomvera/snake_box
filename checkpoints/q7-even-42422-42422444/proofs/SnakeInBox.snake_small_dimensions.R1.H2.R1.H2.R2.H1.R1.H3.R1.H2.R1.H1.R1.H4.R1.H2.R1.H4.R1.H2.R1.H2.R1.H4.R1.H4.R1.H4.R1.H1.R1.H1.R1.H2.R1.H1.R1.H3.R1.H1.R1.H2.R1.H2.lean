import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24087 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 136350985551916) (lf 1138821) (lf 1138821)) (node (lf 12953526455) (lf 1130534357749841932) (lf 12953526455) (lf 12953526455)) (lf 6510338137) (lf 3244363)) (node (node (lf 1220629) (lf 112163071557696) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 13288784008) (lf 125908377182403) (lf 125908377182403)) (lf 66527500755045) (lf 10470121500)) (node (node (lf 121506572230797) (lf 9150666034429723279432) (lf 121506572230797) (lf 121506572230797)) (node (lf 5167947789) (lf 6272586620770541846548) (lf 5167947789) (lf 5167947789)) (lf 16175177933) (lf 8412490002516081475612)) (node (node (lf 24741897609229) (lf 8486511197877514797142) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 7010555475006696325162) (lf 1777753) (lf 1777753)) (lf 16712130743) (lf 8855491083462813499420))) (node (node (node (lf 13221666949) (lf 8486421108292781178934) (lf 13221666949) (lf 13221666949)) (node (lf 4362575917) (lf 1130525562596212762) (lf 4362575917) (lf 4362575917)) (lf 6913040483) (lf 3490145)) (node (node (lf 14429642899) (lf 8855446067257749012544) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172896167501956) (lf 130853024890990) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7584161865) (lf 1490998)) (node (node (lf 12819095703) (lf 8412724216084984234060) (lf 12819095703) (lf 12819095703)) (node (lf 16040714439) (lf 108864403062846) (lf 16040714439) (lf 16040714439)) (lf 1080995317913796782) (lf 8265006121918684200988)) (node (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (node (lf 15101272279) (lf 108864805994564) (lf 15101272279) (lf 15101272279)) (lf 1121531562716496056) (lf 8633941012189639344172))) (node (node (node (lf 112711552966797) (lf 8486511180285328752694) (lf 112711552966797) (lf 112711552966797)) (node (lf 1441187618913386528) (lf 138001998233642) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 107598678076773038304280612) (lf 3482023)) (node (node (lf 12416458901) (lf 7822338331533634011208) (lf 12416458901) (lf 12416458901)) (node (lf 7047028805) (lf 111063963074634) (lf 7047028805) (lf 7047028805)) (lf 1117024664621449416) (lf 1080973871060746312)) (node (node (lf 15100813457) (lf 9150639015030982262860) (lf 15100813457) (lf 15100813457)) (node (lf 963886882651390098) (lf 972878684917268506) (lf 963886882651390098) (lf 963886882651390098)) (lf 9445818464107210014896) (lf 8265060165114212745244)) (node (node (lf 132503030833297) (lf 126459138850916) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154291384346) (lf 8781650082664010203198) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 17249018049) (lf 8633995055385167888428))) (node (node (node (lf 927837191354318986) (lf 7527172407557188288576) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 14161600707) (lf 1130525565012131902) (lf 14161600707) (lf 14161600707)) (lf 131407277777095) (lf 3391869)) (node (node (lf 237595) (lf 8634040106774604464200) (lf 237595) (lf 237595)) (node (lf 1044953874296242312) (lf 7010483400919983849484) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1941613) (lf 1117018061242564708)) (node (node (lf 1035927981531652258) (lf 9150593983432754987092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990909030104334484) (lf 8191327234213792120864) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056371) (lf 8486466129995403804700)) (node (node (lf 1507506) (lf 136355548954736) (lf 1507506) (lf 1507506)) (lf 15101304989) (lf 3408183) (lf 8855446056262632734764)))) (node (node (node (node (lf 1204363) (lf 9150449851752004452406) (lf 1204363) (lf 1204363)) (node (lf 16711622839) (lf 138000119021610) (lf 16711622839) (lf 16711622839)) (lf 12986944728738600517664) (lf 3391829)) (node (node (lf 117108525670547) (lf 8486457142587358347328) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377215173) (lf 91270203637792) (lf 125908377215173) (lf 125908377215173)) (lf 7584161895) (lf 1080958477897957420)) (node (node (lf 720662262378037388) (lf 8265096220299510841420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 121509793800333) (lf 7969687075554907602964) (lf 121509793800333) (lf 121509793800333)) (lf 15906480301) (lf 9150359765465805717532)) (node (node (lf 90673421238059478307602444) (lf 123159664394326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53332287348809) (lf 999900283755282474) (lf 53332287348809) (lf 53332287348809)) (lf 1117028512710705334) (lf 136349911810076))) (node (node (node (lf 109960827576452) (lf 8412670160794827784246) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362592311) (lf 1130507970812559392) (lf 4362592311) (lf 4362592311)) (lf 15772459235) (lf 3424613)) (node (node (lf 963870386419851410) (lf 8634103152771341254720) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 127007486189767) (lf 882802293115224112) (lf 127007486189767) (lf 127007486189767)) (lf 128108608659657) (lf 954868683447631936)) (node (node (lf 1318945) (lf 9150593979034708475980) (lf 1318945) (lf 1318945)) (node (lf 7583932489) (lf 7010483408616565243930) (lf 7583932489) (lf 7583932489)) (lf 1076488969238724782) (lf 9150449837458353291292)) (node (node (lf 16040452263) (lf 9150612004428334268512) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493385) (lf 1044953873154637912) (lf 123709622493385) (lf 123709622493385)) (lf 892989) (lf 7527172396562072010796))) (node (node (node (lf 7527046286980976582794) (lf 123157516910646) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106115288670369) (lf 855780694075883568) (lf 106115288670369) (lf 106115288670369)) (lf 1062977070778040516) (lf 3473779)) (node (node (lf 14564139157) (lf 8633995070778330677320) (lf 14564139157) (lf 14564139157)) (node (lf 110514274869385) (lf 130855172374638) (lf 110514274869385) (lf 110514274869385)) (lf 59930565173291) (lf 1080976070084001868)) (node (node (lf 11476983971) (lf 136353133035596) (lf 11476983971) (lf 11476983971)) (node (lf 102762974726248130400632900) (lf 7453340374375221149722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011597586608) (lf 9150503880653881835548)) (node (node (lf 1080961229026328720) (lf 9150666049822886068324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 794717) (lf 999917877820375128) (lf 794717) (lf 794717)) (lf 1157561459784024256) (lf 7896161321232462676012))) (node (node (node (lf 10805715081) (lf 8412616123096857378880) (lf 10805715081) (lf 10805715081)) (node (lf 8338874188302428700867) (lf 1130525566756962392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631) (lf 3506557)) (node (node (lf 85772310036618) (lf 9150593976835685220424) (lf 85772310036618) (lf 85772310036618)) (node (lf 113813212455107) (lf 855775198061248524) (lf 113813212455107) (lf 113813212455107)) (lf 7315742765) (lf 15436177510)) (node (node (lf 7181017131) (lf 9150611997831264501844) (lf 7181017131) (lf 7181017131)) (node (lf 122610110881991) (lf 1044931877552914468) (lf 122610110881991) (lf 122610110881991)) (lf 1126035161941164210) (lf 8412724189696705167388)) (node (node (lf 1499191) (lf 16845684872) (lf 1499191) (lf 1499191)) (lf 1008927826794610844) (lf 3391803) (lf 8855464070661142249516)))) (node (node (node (node (lf 1597587) (lf 8412616117599299239990) (lf 1597587) (lf 1597587)) (node (lf 16711688377) (lf 138003608682590) (lf 16711688377) (lf 16711688377)) (lf 141302345441441) (lf 3408215)) (node (node (lf 14295474325) (lf 8265105220901695832128) (lf 14295474325) (lf 14295474325)) (node (lf 117111747289221) (lf 93469629546538) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 864791193341919286)) (node (node (lf 990879889489035404) (lf 8855392030659290234956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1062962225558880396) (lf 855785094202769428) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192090855) (lf 8412535038512355262492)) (node (node (lf 129754184655018) (lf 8855473100950141190230) (lf 129754184655018) (lf 129754184655018)) (node (lf 66526963769429) (lf 7969903260431649685546) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988264583256) (lf 100067101294636))) (node (node (node (lf 1663115) (lf 116560447045686) (lf 1663115) (lf 1663115)) (node (lf 105565935550622) (lf 16845832358) (lf 105565935550622) (lf 105565935550622)) (lf 15504007363) (lf 3408231)) (node (node (lf 14563860629) (lf 8855473088855513284672) (lf 14563860629) (lf 14563860629)) (node (lf 127008023109831) (lf 118759604944984) (lf 127008023109831) (lf 127008023109831)) (lf 136905372803301) (lf 1035933476740448320)) (node (node (lf 12953329823) (lf 8855464088253328293964) (lf 12953329823) (lf 12953329823)) (node (lf 5839167571) (lf 108862792482842) (lf 5839167571) (lf 5839167571)) (lf 132507192107241) (lf 7896107269240841109532)) (node (node (lf 7583703085) (lf 126458870415456) (lf 7583703085) (lf 7583703085)) (node (lf 16711885013) (lf 972886383914582078) (lf 16711885013) (lf 16711885013)) (lf 2056429) (lf 8633977040986658373676))) (node (node (node (lf 1433745) (lf 9150620988537844842550) (lf 1433745) (lf 1433745)) (node (lf 1153027620231119008) (lf 138002266783818) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 129757943210180) (lf 3408249)) (node (node (lf 14564139145) (lf 7896161336625625464904) (lf 14564139145) (lf 14564139145)) (node (lf 119310502109321) (lf 7010429357724455305228) (lf 119310502109321) (lf 119310502109321)) (lf 13355929156955920744490) (lf 1008922874092453972)) (node (node (lf 15235113123) (lf 8634040113371674230868) (lf 15235113123) (lf 15235113123)) (node (lf 102762974726248130400518164) (lf 8781505947684724785178) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 679987) (lf 8412670146501176623132)) (node (node (lf 1466419) (lf 9150639029324633423974) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 3547567) (lf 9150539918246993887276))) (node (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 693631317556019212) (lf 55531042054213) (lf 55531042054213)) (lf 9076870068535266394310) (lf 819740903416971292)) (node (node (lf 51129505521691) (lf 8855464086054305038408) (lf 51129505521691) (lf 51129505521691)) (node (lf 8634004080183119200394) (lf 7010555458514021908492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315693645) (lf 1117024658312331376)) (node (node (lf 8633859947400709554314) (lf 126458065109076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122609976533143) (lf 108863061016618) (lf 122609976533143) (lf 122609976533143)) (lf 8121147495) (lf 9150593952646429409308)) (node (node (lf 101717107957927) (lf 138001461084222) (lf 101717107957927) (lf 101717107957927)) (lf 123710025162911) (lf 3375425) (lf 8855473077860397006892)))) (node (node (node (node (lf 10000343173) (lf 7822338321638029361206) (lf 10000343173) (lf 10000343173)) (node (lf 1414163271698956314) (lf 1130496975293464602) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1153045214564941984) (lf 3440987)) (node (node (lf 10537312389) (lf 9150548936441364922432) (lf 10537312389) (lf 10537312389)) (node (lf 7822338331541218279556) (lf 13288915080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121032805) (lf 1026920779927552054)) (node (node (lf 14966595743) (lf 8412679180088710447180) (lf 14966595743) (lf 14966595743)) (node (lf 13893198023) (lf 12349390998) (lf 13893198023) (lf 13893198023)) (lf 132507192058031) (lf 7379562406379015110684)) (node (node (lf 11879702699) (lf 9150639020528540401750) (lf 11879702699) (lf 11879702699)) (node (lf 119311441764553) (lf 909831590682116158) (lf 119311441764553) (lf 119311441764553)) (lf 141303956185273) (lf 7896071249239915102252))) (node (node (node (lf 95118293082253) (lf 8855401025763917086774) (lf 95118293082253) (lf 95118293082253)) (node (lf 1581121) (lf 138004682555502) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3391851)) (node (node (lf 12416376969) (lf 128655746220096) (lf 12416376969) (lf 12416376969)) (node (lf 1035945575865450695) (lf 108864805601348) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1117024664621465828) (lf 12886040640)) (node (node (lf 15100813469) (lf 8855473095452583051340) (lf 15100813469) (lf 15100813469)) (node (lf 14295916739) (lf 7453250302382673575962) (lf 14295916739) (lf 14295916739)) (lf 141303419363505) (lf 9150485866255372320796)) (node (node (lf 132503030849709) (lf 131956428636256) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885001) (lf 8191264200311683235902) (lf 16711885001) (lf 16711885001)) (lf 1941725) (lf 7896125292435443646508))) (node (node (node (lf 1695883) (lf 128655075131446) (lf 1695883) (lf 1695883)) (node (lf 13624713411) (lf 138001998397502) (lf 13624713411) (lf 13624713411)) (lf 1612353544764842082) (lf 3506553)) (node (node (lf 972878684649324680) (lf 9150539933640156676168) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 972888033719779464) (lf 7453178237092054122508) (lf 972888033719779464) (lf 972888033719779464)) (lf 9224444023324234498250) (lf 1008923973604081750)) (node (node (lf 100067236438178) (lf 8412724220483030745172) (lf 100067236438178) (lf 100067236438178)) (node (lf 121510330671253) (lf 855785095008075808) (lf 121510330671253) (lf 121510330671253)) (lf 2023635) (lf 9150539909450900865052)) (node (node (lf 1466515) (lf 136354877866086) (lf 1466515) (lf 1466515)) (lf 6241820701) (lf 3522857) (lf 8855401020266358947884))) (node (node (node (lf 12013723795) (lf 8412634137495366893632) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853827) (lf 909804099670196236) (lf 117111478853827) (lf 117111478853827)) (lf 9076870068535266164902) (lf 1008892087766876188)) (node (node (lf 33537050976269) (lf 126457259802696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1679437) (lf 891817189219745804) (lf 1679437) (lf 1679437)) (lf 15906726117) (lf 7379472334386467536924)) (node (node (lf 1417261) (lf 9150666041026793046100) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 972881984257458238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986798647) (lf 125354795368476)) (node (node (lf 105015642742935) (lf 1130484879725854732) (lf 105015642742935) (lf 105015642742935)) (lf 123160269275294) (lf 3522881) (lf 9150638997438796218412))))) (node (node (node (node (node (lf 1204357) (lf 7379562420672666271798) (lf 1204357) (lf 1204357)) (node (lf 1515703) (lf 1130488178797658132) (lf 1515703) (lf 1515703)) (lf 53332690018337) (lf 3391821)) (node (node (lf 1220755) (lf 7896161332227578953792) (lf 1220755) (lf 1220755)) (node (lf 117111747322053) (lf 720660611901685786) (lf 117111747322053) (lf 117111747322053)) (lf 57731273498697) (lf 819749699509993516)) (node (node (lf 88521223348365) (lf 131954818023496) (lf 88521223348365) (lf 88521223348365)) (node (lf 100344827939107644646129676) (lf 828747003763834900) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177901) (lf 8486276978811053899804)) (node (node (lf 26941055082509) (lf 8634085150467459645526) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 7453277332776530870314) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975) (lf 9150638988642703196188))) (node (node (node (lf 882786900221427845) (lf 8855355989767643299894) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4362575901) (lf 1130534358689366042) (lf 4362575901) (lf 4362575901)) (lf 7181475939) (lf 3514795)) (node (node (lf 14429708439) (lf 9150593972437638709312) (lf 14429708439) (lf 14429708439)) (node (lf 118210990497987) (lf 792727002032767018) (lf 118210990497987) (lf 118210990497987)) (lf 8121032777) (lf 12214951990)) (node (node (lf 14966579351) (lf 8486511192379956658252) (lf 14966579351) (lf 14966579351)) (node (lf 16040845519) (lf 1044939577221775422) (lf 16040845519) (lf 16040845519)) (lf 8855513644349823500462) (lf 8412580074508629049372)) (node (node (lf 12819226795) (lf 8486529217773582450784) (lf 12819226795) (lf 12819226795)) (node (lf 136903762043081) (lf 118760544862296) (lf 136903762043081) (lf 136903762043081)) (lf 1153058409375531192) (lf 8855301941074556616748))) (node (node (node (lf 6346382602072256233604) (lf 8634085132875273601078) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106115691389105) (lf 1130514568553513002) (lf 106115691389105) (lf 106115691389105)) (lf 107598678076771388835266596) (lf 3359091)) (node (node (lf 14563942549) (lf 7896125307828606435400) (lf 14563942549) (lf 14563942549)) (node (lf 7047159881) (lf 118760544469080) (lf 7047159881) (lf 7047159881)) (lf 1925227) (lf 954875280517398604)) (node (node (lf 15101075617) (lf 128656551526476) (lf 15101075617) (lf 15101075617)) (node (lf 1744981) (lf 999900282681540634) (lf 1744981) (lf 1744981)) (lf 1085498367919587504) (lf 8412634117704157593628)) (node (node (lf 132504104607889) (lf 8855491123045232099428) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154291318810) (lf 972886384317235268) (lf 1558297154291318810) (lf 1558297154291318810)) (lf 17248952545) (lf 8855355984270085161004))) (node (node (node (lf 9731940489) (lf 7822320312737077985344) (lf 9731940489) (lf 9731940489)) (node (lf 15235342531) (lf 1130531062570352702) (lf 15235342531) (lf 15235342531)) (lf 131407277777063) (lf 3416479)) (node (node (lf 87421711769747) (lf 9150548940839411433544) (lf 87421711769747) (lf 87421711769747)) (node (lf 1663051) (lf 855760899175383052) (lf 1663051) (lf 1663051)) (lf 7584194667) (lf 15301959780)) (node (node (lf 7046832165) (lf 123159530176596) (lf 7046832165) (lf 7046832165)) (node (lf 990910679573102740) (lf 101166478606372) (lf 990910679573102740) (lf 990910679573102740)) (lf 1859795) (lf 8855401011470265925660)) (node (node (lf 12349489300) (lf 16845553800) (lf 12349489300) (lf 12349489300)) (lf 14832804045) (lf 3424567) (lf 9150593961442522431532)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (node (lf 1581241) (lf 16845832342) (lf 1581241) (lf 1581241)) (lf 123710025212121) (lf 3424597)) (node (node (lf 14295408787) (lf 8855392024062220468288) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853765) (lf 11141185572) (lf 117111478853765) (lf 117111478853765)) (lf 66527500755017) (lf 1116987274916986924)) (node (node (lf 990879889489084564) (lf 8412670172889455689804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 130305886822541) (lf 8781343814799604269076) (lf 130305886822541) (lf 130305886822541)) (lf 8855504637150434525356) (lf 94568469331996)) (node (node (lf 97318390292621) (lf 8855464093750886432854) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 1044936280029069354) (lf 66526963769431) (lf 66526963769431)) (lf 2039929) (lf 7084369473998944649260))) (node (node (node (lf 1155211) (lf 8486457137089800208438) (lf 1155211) (lf 1155211)) (node (lf 106115691372703) (lf 138003608223780) (lf 106115691372703) (lf 106115691372703)) (lf 15369789635) (lf 3457381)) (node (node (lf 10805764245) (lf 8855464081656258527296) (lf 10805764245) (lf 10805764245)) (node (lf 127008023060679) (lf 1071953477465129008) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803303) (lf 963875882702389312)) (node (node (lf 53330676293661) (lf 123158993305676) (lf 53330676293661) (lf 53330676293661)) (node (lf 7584096333) (lf 7453205266386399789082) (lf 7584096333) (lf 7584096333)) (lf 1974385) (lf 105563585773596)) (node (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 1071978769453793374) (lf 15101272277) (lf 15101272277)) (lf 761917) (lf 7822320301741961707564))) (node (node (node (lf 7527046286980775231620) (lf 8855464076158700388406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 141300197630113) (lf 1130507971886301232) (lf 141300197630113) (lf 141300197630113)) (lf 129757943210210) (lf 3539315)) (node (node (lf 12416458889) (lf 8855355999663247949896) (lf 12416458889) (lf 12416458889)) (node (lf 119310502125705) (lf 1044953869933412440) (lf 119310502125705) (lf 119310502125705)) (lf 61030076604459) (lf 1117004867103031372)) (node (node (lf 12013854883) (lf 8265105231896812109908) (lf 12013854883) (lf 12013854883)) (node (lf 102762974726248130400632852) (lf 7969849208440028119066) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 974947) (lf 112160655638556)) (node (node (lf 8855301943827497320592) (lf 131956697071716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 761941) (lf 1044953874094162008) (lf 761941) (lf 761941)) (lf 3449251) (lf 8265096202707324796972))) (node (node (node (lf 11879456905) (lf 8486403099391829803072) (lf 11879456905) (lf 11879456905)) (node (lf 1613893) (lf 1130531064717836382) (lf 1613893) (lf 1613893)) (lf 135805726941383) (lf 3539325)) (node (node (lf 86871821664394) (lf 123158724870216) (lf 86871821664394) (lf 86871821664394)) (node (lf 129206509478091) (lf 108862792368140) (lf 129206509478091) (lf 129206509478091)) (lf 7584194661) (lf 1080992562758418538)) (node (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415303) (lf 127555697704996) (lf 135804250415303) (lf 135804250415303)) (lf 991349) (lf 8486511165991677591580)) (node (node (lf 1396180759832092722) (lf 138000118906922) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 1826911) (lf 3440955) (lf 9150611975841031946284)))) (node (node (node (node (lf 1597603) (lf 8855337975369133785142) (lf 1597603) (lf 1597603)) (node (lf 4228210715) (lf 138004682424430) (lf 4228210715) (lf 4228210715)) (lf 1153045214564942040) (lf 3424599)) (node (node (lf 1220741) (lf 8412679173491640680512) (lf 1220741) (lf 1220741)) (node (lf 125907840311429) (lf 96768164429872) (lf 125907840311429) (lf 125907840311429)) (lf 62129454227529) (lf 918834388870463542)) (node (node (lf 10805829787) (lf 9150539935839179931724) (lf 10805829787) (lf 10805829787)) (node (lf 1062970472097464460) (lf 891817189756616724) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192090831) (lf 8486322014807327686684)) (node (node (lf 1062946280693907596) (lf 9150621006130030886998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426865737) (lf 855785096081817648) (lf 66526426865737) (lf 66526426865737)) (lf 1693419988130267224) (lf 7379562415175108132908))) (node (node (node (lf 42334217805837) (lf 8265105215404137693238) (lf 42334217805837) (lf 42334217805837)) (node (lf 105565935485086) (lf 138001461329982) (lf 105565935485086) (lf 105565935485086)) (lf 15504007331) (lf 3457383)) (node (node (lf 10805764233) (lf 9150620994035402981440) (lf 10805764233) (lf 10805764233)) (node (lf 963883583378350274) (lf 108864402948158) (lf 963883583378350274) (lf 963883583378350274)) (lf 132506789388489) (lf 1053947875249963072)) (node (node (lf 15100813471) (lf 9150611993433217990732) (lf 15100813471) (lf 15100813471)) (node (lf 696403) (lf 1044926383350677530) (lf 696403) (lf 696403)) (lf 132507192107185) (lf 8265042150715703230492)) (node (node (lf 62126769446957) (lf 8855491120846208843872) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930377) (lf 999907981678854206) (lf 136904298930377) (lf 136904298930377)) (lf 2056413) (lf 9150485875051465343020))) (node (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (node (lf 1153027620231053472) (lf 138003206307928) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1892455) (lf 3424633)) (node (node (lf 828750302433935496) (lf 8265096218100487585864) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 128106595131529) (lf 6272586616372495335436) (lf 128106595131529) (lf 128106595131529)) (lf 131407411962027) (lf 1080980468130512980)) (node (node (lf 1017911383730471075) (lf 8855401042256591503444) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 117112149942421) (lf 7969903251635556663322) (lf 117112149942421) (lf 117112149942421)) (lf 13651122103079349665842) (lf 8486457122796149047324)) (node (node (lf 450611) (lf 128658296356966) (lf 450611) (lf 450611)) (lf 6510321741) (lf 3178765) (lf 116559775957036))) (node (node (node (lf 12013707411) (lf 7822338327135587500096) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 720652915320291340) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266394278) (lf 864776899690758172)) (node (node (lf 15944730714125) (lf 9150611991234194735176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053955576194228362) (lf 8560081960708442816524) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7315693613) (lf 16644137080)) (node (node (lf 1053937981860438154) (lf 8855491114249139077204) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 135804653068439) (lf 1071950180943511594) (lf 135804653068439) (lf 135804653068439)) (lf 8121147479) (lf 123155772080156)) (node (node (lf 105015777091735) (lf 16845947016) (lf 105015777091735) (lf 105015777091735)) (lf 123160269340878) (lf 3408193) (lf 9150620983040286703660)))) (node (node (node (node (lf 13221568645) (lf 7896125297933001785398) (lf 13221568645) (lf 13221568645)) (node (lf 532541) (lf 138001058578458) (lf 532541) (lf 532541)) (lf 1153045214564909216) (lf 3473755)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412634141899923931268) (lf 111061815590986) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258185) (lf 1053942377691824182)) (node (node (lf 10671579287) (lf 8855401037858544992332) (lf 10671579287) (lf 10671579287)) (node (lf 14966972619) (lf 792727002972291114) (lf 14966972619) (lf 14966972619)) (lf 131407411994831) (lf 7527136358968959959068)) (node (node (lf 11879702695) (lf 128657222615126) (lf 11879702695) (lf 11879702695)) (node (lf 14564384981) (lf 972881985465417790) (lf 14564384981) (lf 14564384981)) (lf 1153058410315186392) (lf 8265006130714777223212))) (node (node (node (lf 95118293049477) (lf 9150548930943806783542) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738356162593) (lf 1130500274902138922) (lf 35738356162593) (lf 35738356162593)) (lf 59930162520133) (lf 3441003)) (node (node (lf 14563860617) (lf 9150666030031676768320) (lf 14563860617) (lf 14563860617)) (node (lf 1035945575865442498) (lf 909834885995774020) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1080992019110461640) (lf 918844284475113544)) (node (node (lf 123705863938193) (lf 9150621000632472748108) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295916691) (lf 7969759136447480545306) (lf 14295916691) (lf 14295916691)) (lf 132507057856689) (lf 109961632350236)) (node (node (lf 132504104607919) (lf 136354475212896) (lf 132504104607919) (lf 132504104607919)) (node (lf 9150593986187843240136) (lf 8191327250706466537534) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 140754267504860) (lf 8265060173910305767468))) (node (node (node (lf 1433759) (lf 9150666024534118629430) (lf 1433759) (lf 1433759)) (node (lf 14161584323) (lf 1130514569895690302) (lf 14161584323) (lf 14161584323)) (lf 128108608643271) (lf 3539321)) (node (node (lf 972878685320429704) (lf 116561655005256) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1044945627757707400) (lf 7969687071156861091852) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224444023324234498218) (lf 1053965467436007520)) (node (node (lf 126455515504802) (lf 8486511196778003169364) (lf 126455515504802) (lf 126455515504802)) (node (lf 990910679573217476) (lf 972878685319921696) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023603) (lf 116558702215196)) (node (node (lf 12282388643) (lf 9150666053121420951658) (lf 12282388643) (lf 12282388643)) (lf 6241755165) (lf 3457325) (lf 117659287601196))) (node (node (node (lf 14161207443) (lf 8486421113790339317824) (lf 14161207443) (lf 14161207443)) (node (lf 125907571876035) (lf 693635715602530324) (lf 125907571876035) (lf 125907571876035)) (lf 9076870067985174806694) (lf 1053928084040663068)) (node (node (lf 85837127663781805736280084) (lf 8855491107652069310536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5167996997) (lf 8560145011103226118156) (lf 5167996997) (lf 5167996997)) (lf 15906726093) (lf 7527046286976412385308)) (node (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076770979996205891734) (lf 111063963320394) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986667575) (lf 8855473069064303984668)) (node (node (lf 9076653869361651925158) (lf 1130488178260787212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008928926440472734) (lf 3547567) (lf 128654404042796))))) (node (node (node (node (node (lf 1335429) (lf 7527136373262611120182) (lf 1335429) (lf 1335429)) (node (lf 16711622839) (lf 1130491477332590612) (lf 16711622839) (lf 16711622839)) (lf 6510338081) (lf 3490125)) (node (node (lf 14295408787) (lf 8265096213702441074752) (lf 14295408787) (lf 14295408787)) (node (lf 125907840344261) (lf 91269800984602) (lf 125907840344261) (lf 125907840344261)) (lf 7047274597) (lf 864785695783780396)) (node (node (lf 121506840682637) (lf 136352864600136) (lf 121506840682637) (lf 121506840682637)) (node (lf 121509793849541) (lf 7010456383720266088468) (lf 121509793849541) (lf 121509793849541)) (lf 15906676941) (lf 8633850931400998748188)) (node (node (lf 90673421238059478307651620) (lf 8855446079352376918102) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106603593) (lf 8560081977201117233194) (lf 48934106603593) (lf 48934106603593)) (lf 16577781943) (lf 128653330300956))) (node (node (node (lf 9731907717) (lf 9150503894947532996662) (lf 9731907717) (lf 9731907717)) (node (lf 4094009373) (lf 137999850668064) (lf 4094009373) (lf 4094009373)) (lf 7181492323) (lf 3375461)) (node (node (lf 14429905047) (lf 123158187999296) (lf 14429905047) (lf 14429905047)) (node (lf 127007083520195) (lf 101166479376426) (lf 127007083520195) (lf 127007083520195)) (lf 132506789404901) (lf 900825487919087680)) (node (node (lf 14966841503) (lf 8634085144969901506636) (lf 14966841503) (lf 14966841503)) (node (lf 1071978770998051014) (lf 6272613645666841002010) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1080995317913600174) (lf 8486367050803601473564)) (node (node (lf 16040452267) (lf 8634103170363527299168) (lf 16040452267) (lf 16040452267)) (node (lf 14564384969) (lf 127556637884520) (lf 14564384969) (lf 14564384969)) (lf 2056427) (lf 9150449846254446313516))) (node (node (node (lf 7526974222789667537028) (lf 8855446061760190873654) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115691389089) (lf 1130525563669954602) (lf 106115691389089) (lf 106115691389089)) (lf 107598678076773038304034852) (lf 3391859)) (node (node (lf 12416360585) (lf 8265060189303468556360) (lf 12416360585) (lf 12416360585)) (node (lf 119310502125765) (lf 122059079352414) (lf 119310502125765) (lf 119310502125765)) (lf 61030211084363) (lf 1008918476045942860)) (node (node (lf 123708011454609) (lf 9150666036628746534988) (lf 123708011454609) (lf 123708011454609)) (node (lf 51132995625029) (lf 1071957876719599642) (lf 51132995625029) (lf 51132995625029)) (lf 1153054011731837104) (lf 8633995046589074866204)) (node (node (lf 864788446912544912) (lf 9150639028225121796196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558296054108602394) (lf 1044943978355294276) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 17248952513) (lf 9150503889449974857772))) (node (node (node (lf 10805715085) (lf 7896107289032050409536) (lf 10805715085) (lf 10805715085)) (node (lf 14161633475) (lf 1130534361105285182) (lf 14161633475) (lf 14161633475)) (lf 135805324288199) (lf 3441021)) (node (node (lf 711654513434574986) (lf 117661166649416) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7181279307) (lf 882782497342259212) (lf 7181279307) (lf 7181279307)) (lf 7315742821) (lf 1080990363735162982)) (node (node (lf 162734700625956) (lf 8486529211176512684116) (lf 162734700625956) (lf 162734700625956)) (node (lf 12618104422856315822162) (lf 1044928579017981988) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1859763) (lf 9150548916650155622428)) (node (node (lf 1458324) (lf 137999045165082) (lf 1458324) (lf 1458324)) (lf 14832803997) (lf 3522871) (lf 123156845821996)))) (node (node (node (node (lf 1597579) (lf 7896107283534492270646) (lf 1597579) (lf 1597579)) (node (lf 16711688377) (lf 16845947030) (lf 16711688377) (lf 16711688377)) (lf 123710025212065) (lf 3490133)) (node (node (lf 10537312389) (lf 9150539929242110165056) (lf 10537312389) (lf 10537312389)) (node (lf 125907571875973) (lf 104462731952164) (lf 125907571875973) (lf 125907571875973)) (lf 8121032807) (lf 1409068)) (node (node (lf 990879889489084556) (lf 8486457149184428113996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1062970472097464516) (lf 828750302298767380) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1957999) (lf 7379517370382741323804)) (node (node (lf 130304007577741) (lf 9150611998930776129622) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882121) (lf 7453340383171314171946) (lf 66526426882121) (lf 66526426882121)) (lf 13872496543863466164312) (lf 8855256905078282829868))) (node (node (node (lf 1269899) (lf 8855392018564662329398) (lf 1269899) (lf 1269899)) (node (lf 864796144030826654) (lf 138000119152682) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789603) (lf 3506533)) (node (node (lf 10134659209) (lf 125357211287616) (lf 10134659209) (lf 10134659209)) (node (lf 127007486173379) (lf 104465953783870) (lf 127007486173379) (lf 127007486173379)) (lf 132506789404873) (lf 1008911878976176192)) (node (node (lf 10805829789) (lf 8486529206778466173004) (lf 10805829789) (lf 10805829789)) (node (lf 7584096329) (lf 7969714100451206758426) (lf 7584096329) (lf 7584096329)) (lf 7584210993) (lf 7527172387765978988572)) (node (node (lf 1450033) (lf 8634112177562782056544) (lf 1450033) (lf 1450033)) (node (lf 136903762026697) (lf 891820491110121534) (lf 136903762026697) (lf 136903762026697)) (lf 1711431637323710524) (lf 8265042159511796252716))) (node (node (node (lf 1187979) (lf 125356540198966) (lf 1187979) (lf 1187979)) (node (lf 869299194036617376) (lf 138001461477438) (lf 869299194036617376) (lf 869299194036617376)) (lf 127558718603460) (lf 3252619)) (node (node (lf 14563942537) (lf 9150503904843137646664) (lf 14563942537) (lf 14563942537)) (node (lf 128106595147913) (lf 1071984263790706792) (lf 128106595147913) (lf 128106595147913)) (lf 13355938164705535475786) (lf 13691347020)) (node (node (lf 15235080355) (lf 8412679184486756958292) (lf 15235080355) (lf 15235080355)) (node (lf 102762974708232082422267924) (lf 8191210137324945391642) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 974931) (lf 7896161312436369653788)) (node (node (lf 1080969475564880016) (lf 136354743648356) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 761933) (lf 1071975471858434136) (lf 761933) (lf 761933)) (lf 3482023) (lf 8634031084182186917932))) (node (node (node (lf 11879587985) (lf 8855337980866691924032) (lf 11879587985) (lf 11879587985)) (node (lf 46734412161093) (lf 1130534363923857512) (lf 46734412161093) (lf 46734412161093)) (lf 131407143297191) (lf 3383707)) (node (node (lf 18143888236565) (lf 8486529204579442917448) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206375243971) (lf 828755799320117260) (lf 129206375243971) (lf 129206375243971)) (lf 7584194637) (lf 1117021359777448042)) (node (node (lf 129204227498147) (lf 8855473099850629562452) (lf 129204227498147) (lf 129204227498147)) (node (lf 122609976631495) (lf 882809985133166628) (lf 122609976631495) (lf 122609976631495)) (lf 958565) (lf 8634085118581622439964)) (node (node (lf 1396180759832092722) (lf 138000521560112) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 6510338135) (lf 3506491) (lf 125355869110316)))) (node (node (node (node (lf 873787397950750852) (lf 9150485880549023481910) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1414164371881738282) (lf 1130491477735243802) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1013431976714764448) (lf 3359067)) (node (node (lf 14295408773) (lf 8486466149786613104704) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182341) (lf 12349390984) (lf 125908377182341) (lf 125908377182341)) (lf 7584161893) (lf 954863185889493046)) (node (node (lf 10805829783) (lf 116561923440716) (lf 10805829783) (lf 10805829783)) (node (lf 8707854107422429315212) (lf 8560145015501272629268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192090799) (lf 9150404801462079504412)) (node (node (lf 129753983303820) (lf 126458199326806) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769417) (lf 1044943977013116976) (lf 66526963769417) (lf 66526963769417)) (lf 141303956300009) (lf 7527136367765052981292))) (node (node (node (lf 147339658625037) (lf 8412679167994082541622) (lf 147339658625037) (lf 147339658625037)) (node (lf 864796144030826654) (lf 16845947046) (lf 864796144030826654) (lf 864796144030826654)) (lf 15772442819) (lf 3539303)) (node (node (lf 12416458903) (lf 126456722931776) (lf 12416458903) (lf 12416458903)) (node (lf 1035941177416278210) (lf 972881982244192318) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136904835899593) (lf 1080969473014235200)) (node (node (lf 10805813393) (lf 125358016593996) (lf 10805813393) (lf 10805813393)) (node (lf 712787) (lf 828755800259641370) (lf 712787) (lf 712787)) (lf 141303419363561) (lf 8412616103305648078876)) (node (node (lf 7583834161) (lf 128657893703776) (lf 7583834161) (lf 7583834161)) (node (lf 15101272265) (lf 1044943977952641086) (lf 15101272265) (lf 15101272265)) (lf 2105581) (lf 109962706092076))) (node (node (node (lf 1302667) (lf 8855491097756464660534) (lf 1302667) (lf 1302667)) (node (lf 1153027619828400288) (lf 138004682702958) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 13208400242012188368994) (lf 3449251)) (node (node (lf 972865490509791368) (lf 8412670170690432434248) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 128107668906121) (lf 828747003226963980) (lf 128107668906121) (lf 128107668906121)) (lf 131407411765419) (lf 1117009265149542484)) (node (node (lf 6778363941) (lf 9150548947436481200212) (lf 6778363941) (lf 6778363941)) (node (lf 121510599237829) (lf 8191327230915257237530) (lf 121510599237829) (lf 121510599237829)) (lf 2056439) (lf 8634031075386093895708)) (node (node (lf 1499315) (lf 9150666050922397696102) (lf 1499315) (lf 1499315)) (lf 6510321693) (lf 3490077) (lf 8265105209906579554348))) (node (node (node (lf 14161191059) (lf 7896125303430559924288) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259950293061) (lf 91268861460492) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 8781695141208057757862) (lf 918820095219302428)) (node (node (lf 33537051025421) (lf 125357748158536) (lf 33537051025421) (lf 33537051025421)) (node (lf 1053954476615417994) (lf 855785093665898508) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7315497005) (lf 6715389547731715719196)) (node (node (lf 1053936882281627786) (lf 9150639019429028773972) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798002144061571270) (lf 104465954029630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147447) (lf 8486529180390187106332)) (node (node (lf 105015642841255) (lf 138002266390602) (lf 105015642841255) (lf 105015642841255)) (lf 1008928926440472734) (lf 3440961) (lf 126455380754476)))) (node (node (node (node (lf 10000375941) (lf 8265060179407863906358) (lf 10000375941) (lf 10000375941)) (node (lf 499757) (lf 138001998102554) (lf 499757) (lf 499757)) (lf 1153045214430691488) (lf 3490139)) (node (node (lf 14295474325) (lf 8412724209487914467392) (lf 14295474325) (lf 14295474325)) (node (lf 8412670170696942895236) (lf 118758396985432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642313) (lf 1080963975456096310)) (node (node (lf 12819095707) (lf 9150548943038434689100) (lf 12819095707) (lf 12819095707)) (node (lf 16040714443) (lf 104465953898558) (lf 16040714443) (lf 16040714443)) (lf 131407411994799) (lf 7822284264148849655836)) (node (node (lf 12819243183) (lf 9150666042126304673878) (lf 12819243183) (lf 12819243183)) (node (lf 123709622509769) (lf 999903583229689918) (lf 123709622509769) (lf 123709622509769)) (lf 1153058410315186360) (lf 8412580083304722071596))) (node (node (node (lf 112710479093893) (lf 117659958689846) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047702576) (lf 138001058709546) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 57731139018789) (lf 3457387)) (node (node (lf 14564139159) (lf 131954281152576) (lf 14564139159) (lf 14564139159)) (node (lf 1646665) (lf 972885280779075652) (lf 1646665) (lf 1646665)) (lf 1117020816129425608) (lf 1008916277022687304)) (node (node (lf 123708011454621) (lf 126457528238156) (lf 123708011454621) (lf 123708011454621)) (node (lf 14430134467) (lf 855785094605422618) (lf 14430134467) (lf 14430134467)) (lf 141303419314353) (lf 7822338307344378200092)) (node (node (lf 106114751766673) (lf 8855473108646722584676) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375956507) (lf 8560262132181328658494) (lf 6375956507) (lf 6375956507)) (lf 17249018097) (lf 8412634126500250615852))) (node (node (node (lf 1695903) (lf 131953610063926) (lf 1695903) (lf 1695903)) (node (lf 15235326147) (lf 1130522266477199422) (lf 15235326147) (lf 15235326147)) (lf 128108608643239) (lf 3187075)) (node (node (lf 972878685320413320) (lf 8265105225299742343240) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 8560262138234951729288) (lf 8781343810401557757964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610) (lf 15033524320)) (node (node (lf 126456052375714) (lf 8634085149367948017748) (lf 126456052375714) (lf 126456052375714)) (node (lf 990910679573217428) (lf 7969849211738563002400) (lf 990910679573217428) (lf 990910679573217428)) (lf 2056419) (lf 8265105201110486532124)) (node (node (lf 12282388627) (lf 131957099724906) (lf 12282388627) (lf 12282388627)) (lf 15101305045) (lf 3522861) (lf 8486511174787770613804))) (node (node (node (lf 12013756563) (lf 8855355995265201438784) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289283) (lf 720657313366802452) (lf 117111747289283) (lf 117111747289283)) (lf 1908841) (lf 1080949681804935196)) (node (node (lf 88521223397525) (lf 9150639012831959007304) (lf 88521223397525) (lf 88521223397525)) (node (lf 5167996941) (lf 8191327223218675843084) (lf 5167996941) (lf 5167996941)) (lf 15906726061) (lf 7822194192156302082076)) (node (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 122059079598174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130791) (lf 9150620974244193681436)) (node (node (lf 9076653869361651925142) (lf 1130491476795719692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122609909481630) (lf 3227973) (lf 9150666019036560490540))))) (node (node (node (node (node (lf 1597573) (lf 8486367065097252634678) (lf 1597573) (lf 1597573)) (node (lf 12953526455) (lf 16845684886) (lf 12953526455) (lf 12953526455)) (lf 6510288929) (lf 3375445)) (node (node (lf 10537312403) (lf 8412670166292385923136) (lf 10537312403) (lf 10537312403)) (node (lf 112713432342661) (lf 108861987029018) (lf 112713432342661) (lf 112713432342661)) (lf 66528037642343) (lf 1053936880133685292)) (node (node (lf 121506572181645) (lf 7896161338824648720460) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713566560397) (lf 7453178241490100633620) (lf 112713566560397) (lf 112713566560397)) (lf 15906676909) (lf 8855211860285916020764)) (node (node (lf 90673421238059478307651596) (lf 9150593984532266614870) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526426882133) (lf 972878685991010346) (lf 66526426882133) (lf 66526426882133)) (lf 16577650871) (lf 131951865233436))) (node (node (node (lf 13490004101) (lf 112162400469046) (lf 13490004101) (lf 13490004101)) (node (lf 1564735) (lf 1130496975696117792) (lf 1564735) (lf 1564735)) (lf 15504023779) (lf 3391845)) (node (node (lf 118209782145171) (lf 8486529200181396406336) (lf 118209782145171) (lf 118209782145171)) (node (lf 118211393167559) (lf 882798994580340778) (lf 118211393167559) (lf 118211393167559)) (lf 136904835916005) (lf 918839886428602432)) (node (node (lf 8191210140627843104918) (lf 8855446073854818779212) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6510190665) (lf 828750302701420570) (lf 6510190665) (lf 6510190665)) (lf 1080995317645164718) (lf 8855301932278463594524)) (node (node (lf 12819226791) (lf 8855464099248444571744) (lf 12819226791) (lf 12819226791)) (node (lf 16711885015) (lf 999910180299456586) (lf 16711885015) (lf 16711885015)) (lf 893021) (lf 105564659515436))) (node (node (node (lf 7527046280383705464964) (lf 9150593966940080570422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115691323553) (lf 1130534359763107882) (lf 106115691323553) (lf 106115691323553)) (lf 128108474425541) (lf 3424627)) (node (node (lf 14563844233) (lf 8412634141893413404744) (lf 14563844233) (lf 14563844233)) (node (lf 128106595147973) (lf 127556637491304) (lf 128106595147973) (lf 128106595147973)) (lf 61030211084331) (lf 1035940073810214988)) (node (node (lf 8265006124671624773776) (lf 131955086458956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 51133264076869) (lf 891817190159269914) (lf 51133264076869) (lf 51133264076869)) (lf 1153054011731804336) (lf 8855355975473992138780)) (node (node (lf 1080969475564880044) (lf 128658162139236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1810525) (lf 1071965576119566404) (lf 1810525) (lf 1810525)) (lf 17248821441) (lf 112161729380396))) (node (node (node (lf 11879456909) (lf 8265042170506912530496) (lf 11879456909) (lf 11879456909)) (node (lf 15235375299) (lf 1130525565414785092) (lf 15235375299) (lf 15235375299)) (lf 128108608413863) (lf 3473789)) (node (node (lf 86871888846986) (lf 8634085142770878251080) (lf 86871888846986) (lf 86871888846986)) (node (lf 181426532745291) (lf 1044912086343516172) (lf 181426532745291) (lf 181426532745291)) (lf 7315742797) (lf 1117019160754192486)) (node (node (lf 1400875) (lf 8855464092651374805076) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 855780690384781348) (lf 119311441748167) (lf 119311441748167)) (lf 1728691) (lf 117658213859356)) (node (node (lf 1507476) (lf 16845439012) (lf 1507476) (lf 1507476)) (lf 14832738461) (lf 3359035) (lf 8634103141776224976940)))) (node (node (node (node (lf 1335443) (lf 8265042165009354391606) (lf 1335443) (lf 1335443)) (node (lf 2039993) (lf 138002266505290) (lf 2039993) (lf 2039993)) (lf 123709890961569) (lf 3359063)) (node (node (lf 1286293) (lf 116561118134336) (lf 1286293) (lf 1286293)) (node (lf 125908377247941) (lf 130851011412004) (lf 125908377247941) (lf 125908377247941)) (lf 7047274569) (lf 11543863340)) (node (node (lf 990878240020267148) (lf 8634031101774372962380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 990904631520952460) (lf 7010483405318030360596) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856929895) (lf 7822239228152575868956)) (node (node (lf 96768634470540) (lf 125358687682646) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332287332425) (lf 8191210146121038413866) (lf 53332287332425) (lf 53332287332425)) (lf 1693419988264583272) (lf 9150404810258172526636))) (node (node (node (lf 1400971) (lf 9150539923744552026166) (lf 1400971) (lf 1400971)) (node (lf 105565935550638) (lf 138000521805872) (lf 105565935550638) (lf 105565935550638)) (lf 15772475619) (lf 3539301)) (node (node (lf 12416376981) (lf 8634112159970596012096) (lf 12416376981) (lf 12416376981)) (node (lf 127008023044291) (lf 13289062536) (lf 127008023044291) (lf 127008023044291)) (lf 136904835915977) (lf 1026926277485690944)) (node (node (lf 123705863954589) (lf 8634103159368411021388) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728595) (lf 8781370839695903424538) (lf 1728595) (lf 1728595)) (lf 13577312605488510992432) (lf 7822320292945868685340)) (node (node (lf 4362477613) (lf 8855473106447699329120) (lf 4362477613) (lf 4362477613)) (node (lf 14564368585) (lf 8560172060188781084734) (lf 14564368585) (lf 14564368585)) (lf 2105595) (lf 8412616112101741101100))) (node (node (node (lf 1302673) (lf 8855473083357955145782) (lf 1302673) (lf 1302673)) (node (lf 1153027620231119024) (lf 16845947064) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 129757741859012) (lf 3375481)) (node (node (lf 14564139169) (lf 112163608428616) (lf 14564139169) (lf 14564139169)) (node (lf 128107668906181) (lf 828743704692031500) (lf 128107668906181) (lf 128107668906181)) (lf 13355938164705535475754) (lf 963886877818667092)) (node (node (lf 12013887651) (lf 8486466160781729382484) (lf 12013887651) (lf 12013887651)) (node (lf 102762974726246480931749908) (lf 8560145018799807512602) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 811091) (lf 8265096193911231774748)) (node (node (lf 1080969475564863632) (lf 8855491124144743727206) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 761885) (lf 3514795) (lf 8855392013067104190508))) (node (node (node (lf 10134659219) (lf 9150485886046581620800) (lf 10134659219) (lf 10134659219)) (node (lf 55530505183301) (lf 666609719791747084) (lf 55530505183301) (lf 55530505183301)) (lf 135805189808295) (lf 774704907143184412)) (node (node (lf 18143888236557) (lf 8634103157169387765832) (lf 18143888236557) (lf 18143888236557)) (node (lf 927853687049044106) (lf 8560054939110678544396) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584194605) (lf 15704612970)) (node (node (lf 783720904639398026) (lf 9150621005030519259220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 135804653068487) (lf 855777398829334570) (lf 135804653068487) (lf 135804653068487)) (lf 958549) (lf 8855446047466539712540)) (node (node (lf 170432221601842) (lf 16845832328) (lf 170432221601842) (lf 170432221601842)) (lf 123710025162959) (lf 3522875) (lf 8634112148975479734316)))) (node (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (node (lf 1414164371881738266) (lf 137999850618906) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 9445746397716005191840) (lf 3391835)) (node (node (lf 1745045) (lf 8855401031261475225664) (lf 1745045) (lf 1745045)) (node (lf 8412670172896167502018) (lf 104464745824318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500738633) (lf 1008906381418037302)) (node (node (lf 12819112095) (lf 8265105227498765598796) (lf 12819112095) (lf 12819112095)) (node (lf 1062970472097415308) (lf 101165405749274) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192058063) (lf 100066027552796)) (node (node (lf 129754184654988) (lf 8855491115348650704982) (lf 129754184654988) (lf 129754184654988)) (node (lf 123709622509781) (lf 8560262124484747264048) (lf 123709622509781) (lf 123709622509781)) (lf 141303956185305) (lf 7822284272944942678060))) (node (node (node (lf 86321394720901) (lf 8486466144289054965814) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015575691422) (lf 138002266636362) (lf 105015575691422) (lf 105015575691422)) (lf 15772442787) (lf 3359083)) (node (node (lf 14563942551) (lf 9150639008433912496192) (lf 14563942551) (lf 14563942551)) (node (lf 1035945575462789314) (lf 1044939576282251326) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 136905372803273) (lf 1116998270033264704)) (node (node (lf 12953329821) (lf 8634112166567665778764) (lf 12953329821) (lf 12953329821)) (node (lf 14430150867) (lf 7010528444612839030810) (lf 14430150867) (lf 14430150867)) (lf 132507192074417) (lf 8855337961075482624028)) (node (node (lf 106114751783085) (lf 9150666047623862812768) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 7969903271426765963326) (lf 16711950553) (lf 16711950553)) (lf 2105565) (lf 7822338316140471222316))) (node (node (node (lf 1433739) (lf 9150639002936354357302) (lf 1433739) (lf 1433739)) (node (lf 13356277955) (lf 1130511271360757822) (lf 13356277955) (lf 13356277955)) (lf 13208400242012188368994) (lf 3473785)) (node (node (lf 972878685320429716) (lf 8634031099575349706824) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1044953874296258756) (lf 7010456379322219577356) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 129207851638955) (lf 14228217940)) (node (node (lf 127005875298467) (lf 117661971955796) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237781) (lf 8781623041275036631066) (lf 121510599237781) (lf 121510599237781)) (lf 2023651) (lf 8855392004271011168284)) (node (node (lf 1466531) (lf 131956831289446) (lf 1466531) (lf 1466531)) (lf 6241820749) (lf 3522845) (lf 8412679162496524402732))) (node (node (node (lf 10403111059) (lf 8265060184905422045248) (lf 10403111059) (lf 10403111059)) (node (lf 112713432342723) (lf 882782501905924108) (lf 112713432342723) (lf 112713432342723)) (lf 9076843046387410583718) (lf 954848892238331932)) (node (node (lf 18143888187405) (lf 9150620998433449492552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053955576127045770) (lf 1044936278015803404) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16175177963) (lf 7084324429206577840156)) (node (node (lf 1053937981793255562) (lf 128657088397396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 108864403193918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986798679) (lf 8855464061865049227292)) (node (node (lf 105015642841239) (lf 138003608567902) (lf 105015642841239) (lf 105015642841239)) (lf 123160269340830) (lf 3473729) (lf 8855491092258906521644)))) (node (node (node (node (lf 13221601413) (lf 8412634131997808754742) (lf 13221601413) (lf 13221601413)) (node (lf 499741) (lf 1130514567479771162) (lf 499741) (lf 499741)) (lf 1859683) (lf 3440993)) (node (node (lf 14295408773) (lf 8486511185782886891584) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172895966150788) (lf 127554490007656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121098345) (lf 1116992772475125814)) (node (node (lf 14966579355) (lf 117661435084876) (lf 14966579355) (lf 14966579355)) (node (lf 14966972615) (lf 118759605059672) (lf 14966972615) (lf 14966972615)) (lf 1080995317913796814) (lf 7896071240443822080028)) (node (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930391) (lf 1044939579503476798) (lf 136904298930391) (lf 136904298930391)) (lf 1153058410315055288) (lf 8486367059599694495788))) (node (node (node (lf 112711552835717) (lf 8412724203990356328502) (lf 112711552835717) (lf 112711552835717)) (node (lf 1441187619047702560) (lf 1130507971483648042) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 107598678076773038304280644) (lf 3457393)) (node (node (lf 10805747849) (lf 136352327729216) (lf 10805747849) (lf 10805747849)) (node (lf 5973286981) (lf 1044942874817134660) (lf 5973286981) (lf 5973286981)) (lf 1117024664621465800) (lf 1035937874786959432)) (node (node (lf 12953329809) (lf 8855491109851092566092) (lf 12953329809) (lf 12953329809)) (node (lf 14430134419) (lf 882806692369694746) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837160) (lf 7896125283639350624284)) (node (node (lf 132504104607917) (lf 9150621013826612281444) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154291384394) (lf 8560289153779092930622) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 17249018081) (lf 8486421102795223040044))) (node (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (node (lf 13624729795) (lf 999903578733396030) (lf 13624729795) (lf 13624729795)) (lf 135805726957799) (lf 3375485)) (node (node (lf 1269787) (lf 8412679177889687191624) (lf 1269787) (lf 1269787)) (node (lf 1044953874296258696) (lf 828750301761896460) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9224435015574619766954) (lf 1080989264223535204)) (node (node (lf 126456052433063) (lf 8855446078252865290324) (lf 126456052433063) (lf 126456052433063)) (node (lf 972894631594852500) (lf 8191210140623480274976) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056403) (lf 8412679153700431380508)) (node (node (lf 12416606357) (lf 136355146301546) (lf 12416606357) (lf 12416606357)) (lf 15101305037) (lf 3359031) (lf 8634085127377715462188))) (node (node (node (lf 14161240211) (lf 9150503900445091135552) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311491) (lf 12349259912) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243941) (lf 1116978478823964700)) (node (node (lf 88521223397517) (lf 128656283091016) (lf 88521223397517) (lf 88521223397517)) (node (lf 59928551710733) (lf 8560262104693537964044) (lf 59928551710733) (lf 59928551710733)) (lf 16175177957) (lf 7895981168451274506268)) (node (node (lf 59926672416811) (lf 8412724221582542372950) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798001593970114710) (lf 130855172620398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130775) (lf 126454307012636)) (node (node (lf 9076626847213796245654) (lf 1130507969470382092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3162443) (lf 131952938975276))))))
set_option maxRecDepth 524288 in
private def p24087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32c1bd8c8c9437285450d8a2c942b285c0cf85b30b6216945168a35064214a42308cb714ca0ff4015836905560c4c1098a5b14c627fc52e82fd05861aea4f2ca2d13ca285450c4a1b8426286650c8a1a942b084c51949f793ee084c52d49f7877a084c53049e5942a27946538c7101660fda4f2ca1513ee02cc4f249f78646285452883bd016627da50ac19f0b6616bc2d88cb91436287c4f28a1500d632d4653806118e200ac20c8a2106260b9420286c4997328b465a8ca718e232de1098c80996b0c8451a4a139426132c5044cb3805e066403042f380620bca658c1c100c132be1b4841c995316bc2d885a5195107e60fc8236995b169417bc03105ed32ae0cd8060994f15742aa85a5194d11b60d4846c995306a4292852908c61522653c19f0a4a14a429b847694cb16cc2d7831f07fa0fe4030836900da10720c5c1990315295652a8a64994b16943c387850a1e1dfa528c0b514a128160bd8a04942328441de8a0e9903169452c8a61125a0ef452d4a459902288e1de8a4494332864511446d8b4a11b2651c27f089d328602e805b0b4a328263cc09d06c1191633186450aa511b6236852883e707cc63c464d833e14a22fec64d0bf9062e01585a5031605ca650c5370a49327e0cf853e98df00bc6374c9d80ce071264dc3c9066a0fb41e04c9987da26aa64bc11d033a08ca64ac5170b5e16c429f4c93844206bc1204c918b6216940cb8195191f06640bb4c6f8b4a31ba2f4c6630bd132362d985af191710741f94a1b81fa080c50d4c8982861072643c6530be931be0a481a102ed29a60cd81589337163c2f8c5ad0ca2198c33040fd81fa08462b081e481fb17c4643802d01d601c40748c5701fa047c63785af044e09442d985550b4a157c048821101920de420b897713be266c4da838707da29a2643c5f118de082c50d4c83815e02ac12845cf8b9e183230fc61f081131e6121822e93f7082c0f046178cc6185a2f8c5f10b4a22e4105856113f629322f8c239043608bc5268c7903a6085c2f586550bc617c41078c82990b06d411e4c838b4a277a2f8c57503d5179e2f3866d0be1194e32a86528c13198c3044c77811e078a4fdc1e313f6286a639c20b04a131be2d28c79045222e262fc5af0b62151262cc48117d1293e527825481d7046c0754a4f80ca316250cca190996287a502ca0514aa06b46374a0598be281451843f787ee2792502c1ab140a317c11b81f9141528160d58c5f035a169402e8121022e14a4639846d149d280e19183f893fb018c63b49fb80e231824fcc9fd140627e407689fa940703dc0778a0293fb281450a80f313f9317e1018c5e99031694521892d148131fe06589e898fb19b42f34c7b80ba08da63cc5a510b13176220855318ba1892638c31f18e131de0158017008531d618d83fc98e716bc2b0855503fe09541174c7186e20ff2637c5b10b5e151429687fe98b300ac0818c5898db069c0ff4c6b817e078a634c5b1032d319e08b819d048e08ca073c02d01cd319611b819d04a9318e02781c498c3047462b4c5f841608ba52acc5f0416295262fc22f0406295262ec66d0c85316e2d2802f18b530460188c108c73198c31c4c5b834605ca075c02d00ee03aa62cc01d008518fe0278051046d17362e6863e98af00b40754231863e0ff2117c23100b608ba62ac5a5035614a402e823298a70a0c2f2c3e306b517462e885e498a3052c0a685688b9f173c32c45f18be208fa627c57109161632626c0e101f530ce61985e6989715dc1b24c4983aa078a623c581040a167a618c5bd1861311619b8c3a988708fc0f685f10bbf19b42ef4c41841e078a61fc091021530f619b839b18770f94048835c8b2315ac2c84c398afe0e9c2e08c37841a167a323c6470aa5182e32a860a8bdb187431185ec986b181c30ac66d0c2930ce336864e986312ac2cd4c2f80da07122e5c5cb0bc607b2307c66d0c1d30b60e181bb00c114c629885ba985715745f84c29834605ba30fc6530caa187a613c56f070a0cc41a44c258006004414c437d84be0df2496c0310632097c17b447f925a309423f8491127530964a28481127124b64998931090e24b260ecc1d1585308e2df85a29843013c60fc05307f130761618ac688cb0ad42c182b288b70ad422d84650ad1306e08c83f89833016400a4c178ada111460ac5ad0c5219543324c1386320aca608c31b05ed303e2bf83f2981b14fc2a4819f18170c8c0304c0987be0c4a603c5570ac60de2602c5c10b45300e2be85a098030f7c18b4bff8a1216ea5fec05b028d2fee035802897f30b4c0144bf780da09240e6437d80620c64177437786fa15641bb49f58b5e16cc20e43f793ea0ef44fb43f387ee01741f94bf58ace07825f9c5ad047a198433185f297e30f9c2dd4bef8b5a1854336865e97db06940b94beb829205ba5f4c56b0b1e11045f3c6510c4f198c3134be5830a176e2d685db0c82199a5f1c50917c30f7c2dd4985879a0b941e2495392a6257c1c3898492a70e2c1c8895297bf15ac25183950b252f762b585750b212f6e44582210f9d2f6611182250f451c1e39382210e0d2f5e19c833b00292f560e98229043608525e9c3c907da2f4619a83be901f203c1c5838d10cd203e432839511212036407880d072a20ca407c38b071a203a2c6c56b0b192f3e194832d1251) (q (ReplayFast.packedGroup 6 0x10261e48408995f1824313843f0a9e0d22654c4b30891329e10581e6994b161c0fe4ca18512323e19b835e991b0a241b14c8b8b861072643c33706b93206147844e98ff170c2dd4c7188521362637c5d50ccd314e21680149863183432c85909853182c1a54c13834608ca605c5c50b752fe604d836097db10b4215801497d718dc32f4bd987220d24135831694db06e46584a578796295a09dcc87047d04be09d812f00c129ae04e81e494cf082c12a4a658192042a531c429089529862f8858c94bb186452dc6530b21295e19983c494ab095c16282b28c93115c319864894a3007c0224a4d85e60bdc12c8c00949710bc26c4a4787c20442522c0170089290e08d807701c929062848314947f10bc292441b876a105620d85b7082928f603e80e4947701ac51cc01b17f1282e27c8a0a87f704941fd452d886e14b251bc02b021d28ce1f285ba9463098c1308568945f195414c424b849616ea516c1d503c128ae0e485c504a128a616382b4944f04840304a258a7a16ea511c4fb09bd19ee26f867a944310a42244a1f833e0712507c125141d28762938525143310bc26f4a1787320cdc6294a158a260182509c06f0151284632a829c941f06ac6054a0d863e0dc415c4a0b8852137a503c4f709bd27fe18f82b293f30f8c1ae49f780a2013c119470798fa197a336c013053519ae1908257056919a62fc85ac8cc713ec2dd4661982a110a32ec5ad0bf208fa32ac25d04b615a2323c1ab0469110e2b68442869b15bc1a643518ade0d421a7c56f069d0d2e2b7834a8b1f15ac2c745938ad6164a1a4c56f069119065ec8706888b15b4222443f8ada10fa220c56d088118a632a86468c27195430945e38caa178a311c6550c51180e33186608bff198c30145fb8cba17fa2fcc5fb0bf117be2fd85ee8bbb17ec2ee45d98bf617622ebc5fb0bad188631186208c3b188c30e460d8c461832302c6230c09175631185d48c7b190431e46338c8218ca315c6410c55190e33686428c6f19b431b45ad8cd616b2333c6690b59198633085ac8cbf197c2d646658cce16b2325c6650b59154e32585528c9319242a946438c86154a4f8c02f18510bbe01882ee809700ac02540478056011a178c03105e10bd601882f489b7169426d4177805e05da0b7c02f02dd05c6017817082e700bc0b949e5805e2faa0bac02f02e9137e2d284de808b00ac02240438056010a024c02b009113762d284dc89b3169426c40e5805a0392074c02d01d10b2e01782ca8f0315f461845af84be304a296c435002911fe2e38be088db14240c8443d8b8e2f8a1fbc40f082216ea153c11907f907ce2db824e831727bc07e81f3140d03f60c580fd01d6282a07ec18b054e080c07580df01fa283c63780eb142603ac2368a0c8597169464742a7831603ac503418b854e062c6378a1908da2872153c2cb149a0b2c4ff82a68597084c16542d5822a0182165c18b054e31bc4f580cb14790a9e1658a5b031631bc51f82a705aa29542658a4b13e216bc2d985b10b4a151429680e1149a27dc3c042d588da2962165c18b18de10f40c582a70b5e094c63782cb042616bc2d8854513f228ea165c18b054e31bc654832307ed0a9e1538a5b031631bc51f8a1114aa132c4f8806b145211fc2d985af0b62169450a82cb0a7e005c01482d505a6297420e830d14ae101c17d8924854f062c50889e504260a9a50ac06b033631bc2d985550b5e16c42af81cd039209440ca80170052081c05c80d102be10741f98a0985560dea153cc6f033616bc2d88a41141214fc153846702b52826035819b18de16bc0e68251017228224f2cc6f13c928460c5846d1422296223fc47f031631bc21e818b18de0fda508c18b18de11b41098a4088db0c842364a01805e2fb20c5c18b142d27fe06589f08317062c519447f88fe296a3a2c1a50a5111fe1de8a608317062c518423b863e11ea0c5cc7f0b5e062c129847f145e289411d8a390b5e16c42a2874493f3291c513823b0e8b14b445e447f8b5e062c2d885a513f200bc0d28177000a1d14027805d0a52149423f89e88e8b16c42d2802f034a05cc0cb89e900c632d4030447f8a9212b4014443d8426290a1fbc2131445062e50b818b14650b2e52d85b30b6216944ff8313021a0bf40fdc0ef0e89062e51b81fb00b6169402a89f902ee004c2d983f70232062c2aa843d146a01742ae85af0b6227a418982a70a7e11cc22582b50596166c23f85b3021a0384652447f8b5e16c429f8a0114da0bf423f43f7942207ec0918115087a28d4027805b00aa16bc2d885a507ee28540bb80b9054e094429f81cc887b28dc0fd805d0b4a016c2948a35009e01542d985af087a27e40bb8005142204644f48029146203441558c8a94370ed420e49f9842628b221ec1fb0b4a016c6508a35009e01542d9855d0b6204540918a1b031605dc225810d000a27a401480ad059227e41de877914d628ac21e8a66943707ec0918a15842629124fbc0c50215279610989ea83f7285c4f2802f033228d453289e903f62842153c06b000a0b3401441fb93ca00bc2d2819902ee28d400780050ac2155403580b900c207ec05482a7005127962d985af142a286451689e5042627c452680cb13ee32041fc8caf07f927de18f89f693cb285450c855513ca157c50d89f114b60ef45308a4d01a2) (ReplayFast.packedGroup 6 0x343c2da85bf0b7a0fe40a38a1d09ba1b2c018802f005a2cdc5a48b4b169a2ca45a8840309961b6a263c0b5015e1a4a262c3c301f702dc00480550152131407d83a70de513162e086f281f7015400480a9016e03ea0bfc503032503ee61b86f2816f084c07d817f0d0202dc26280e10d02087c26344c98cca18ac21f44c7844e0f1c2dc856b00b2015c018802f143a0f0c26e86710d0e1bbc34c85ad0bde08640b4868e898b02dc10980fb02fe1a0411385b9006200bc26286710d36038434784c702d21bbc26e85370991131e017802d098d132602b800b02b200bc016868f09921ba428886ef02d2131e26380b516691a6e2db81f3016a094a264c48d1665131e015802f005a2b4c59280f7160113161e1817e816f05fc07d80b70d360f0e26486a2816f03ec2dc802f04261a0410f83c70ad6016402b8031005a287426e86d50dde02dc38384c51672131c333861d0786295c36b83dd08021b72383c02d0e0e2c2c0578b448e0f00b40158add01ee2cbc05a8b44816f087c015802d15a21c1c5ab8add016202dc58580f7165d2b46018802b005a2d4c56c80b1016e2c1c07b8b2a8e0f15ac262c4c5099616b42f7821903a61a8a36ac2130d97038434046ad8326015c02681cc899f05a45f584ce82ff084c0bf86808d3f07b434b858e8d3716e4015802f037e064a17fc21d19f505fe0bf80fb00aa015c11b82fe8d33082c68546958aca0792343c6950dd613bc343469589c613a434442ff85fe19c62db8c8285ff1a4c05a802b005a2c420bfc0fb0426015c02a822d02fe19c4348821f078e15ac015802d05fe180c2f9823f02521a4c0578b5916790bfe2dc802b005e0bfc0ca868282ff03ec1e385b90ad6084c015802f03a615d434a8673043607b42f085e30bd2180c2fa8bd5047a06b40bf81930cdd1a4e015802d0b97172c34940fb84261a0407d80b1017a02dc34d467b8aea1a622e5cad1161e03cc570441f8bd2178207dc055001202a407d8c870426015c2e5822d0d46107c264c2290d71107e20f80e1005600b45828ad701ee1a7c35c441f8aea074c2b58031005e19dc33983330796086c11481ed0bc217a4322860317aa107c27084c90cf5172e2e585c719111a4e6818b288cd313b433345cb81f6172c05a81e68b97015400480a901f6321c10986930b961a0407086dd0b6a19a2349c67115ea038434945cb80aa00240548c870416172a349c02b005a1a4c58445cb9982172a34dc0e1005600b45938ad501ee2c0a2e5c57503a61a6c2e586788d37074c34a85750cee0e4434cc1ed0b221a5e2e8865a8d2b15d40e985cb843e038410b85cb0bd51a4e59680f715b503ee02a8057046e03ea2eac0e10e0e085a17fc031005e13a427986990d3503ee07d85b505fd03ee01880fd015602bc2dd825109c2025c05580af010215ac10986930ce21a54348821f079e038419986670baa187407d83c102560fac20b86968d2715ac0e985750d2619dc33983cb043608a42e5864a8d27340435c42ff85fe02ac05782130d461a0468086b90b8e1b7217fc0ab015e084c016809705fe19c434a80e107222cb409586690d210bfe1ff82ff0d02038433486ad0d9519a602c8057006200bc01685c50dae28741c884dd16ae2d4c59d84cb0ddd0bfe680867707221b2a109c00900aa02a4015802d1a1a19a417f86d51722084c2db86929723015402b802b005a08b45c3c1371a251a6650586988427084c09b82508dab00ac01685b90d270434055810e842700c407e8c3d005600bc016808f03c616ec36a81090aca0f9c09484df0d261a7c35686a704261aca34fc21b0d3d1a4e018802f005a1a5434b86930d360e44109c2e517222edc1098b5295eb1a541c886968d5b1aa41c886ac8dab00ac01683e102720432365c02f005a2d045c3821317351a7e2ba81d30452310a334c02b005a02d4057810885ff002402a8d0d015230f402b8031005600b468a8129026e02ac05a822d021e16dc1e383e71a1e1b2c34f86d50d6e15bc10d822915ea2e6411f82ff0cd13456015802d1a27023c0844d118b9e0d2a687c57f0b3d3436015802d016202dc0844d0b83a2078a684c057009a0722683c5cd0cc930a6614864a9a0b32d41a44d03960a03dc56b4ad181da03bc5684b11967a2bd40798b109a0300ac680822916b32bd40778b589a0300b41148b3c99ff06840a4815a99fb007c0234cfb89d205a432f8c7d042933e60a781510ad128a612b8a2899ef01b412481c499eb024c0f34cf3822e0182678c06d02320182677c321057133b65f3858e99d70cf41b782630ad133a621184428bf708840d98bf28ba706740e2403589960bf401a85d30bf60b9a673c19d046933962b78bf299c700bc0d1806099c313ec26d4cdf80fa315a66ec4310b0a15a266dc44f0a0a141c025411b80be014c0ad8005005101de08d8077015133661b48cbd863e0ae20e7c3191979071e0e78051038d335e1f38041022133560ce823698470edc6114cd387ba1072668c4210881333e1988383069531762108c5c999b0f742dd4ccb87ba0d6a664c5810962331e2de859c998b01c40724cc38aaa16ea660c22704a132fe27b85ba997b097c15a4cbb8b7a16ea150c4ff0a910a5e14b8007054132e600f830704b20a62531c4b114c532de2b2844e996b18343334cb18b7e16ea61bc57f186d))) (q (q (ReplayFast.packedGroup 6 0x24bc1794dd3885a113a6e8c273195d2fa60aa8be8907f0e4441f4dcf89d21e726e6c3df082536b66d6862c9b97122c1c685910cae18cc22a4c59884215c462c4c5388a2112c1498c52993f327c2a4464d8c9a1522682c56f1a0937262c380a506f1371e2c182ab06e92d5e24b8b569b8b12b429f4da78ae2369a133c26504cd370e2de84b10a7d37061c3839112fd36fe2728dc0925f017c0298dbe8fcf1f9c27984f10f811f9e3f384f5125d370627484e70f7936fe0e28da89b7b00cc3338605060536ee227844b09660a626dccdb91b761cf41e9874e9b770f541ed89089b730f5c1e883d90e81244e3ac83db122536de43983db0e3936d6095865c9b6706b40c84db189ce36be27288789b5b18341a84dab884e12942254da9863a15126d3c4810b1d26a62788698931b26a41c1898c9b4b160c2384da385ae006c16f475d870e1d726d0c3331af5367e60a84409b3b06ac2a24d9b8b0611ea6ccc0e10e69365e0188bd706b60d7412c80890029365602e82349b27124424988fc97f30f8c1488bf89b2308a46b64d8f8bda08625c3c573170d36360cc817697b30e445ec859294e70a145394d8b867a00526c4c26b14e5361e2ba858e97b30f9c328860917b136162c183749af710942b886451af5360e306862c97df2fbc52b4d8182a2112a6bfc285164935f61c3869a9af719442c74d798c0619442c948d187160e54468433f867e15a261ac33314ae30d41a44bc993420fb45e44d77995e19426bac5c30831352e6a580da8c7718a431d84d09ae709c46134d1d8ae616340da8d1c9ae30a142274d6f871e0e0c4704287850e0c5a6b6c13b17b935ae149844e9ad312cc14282da9acf044c0304d35837e34d26b2c293062d358e27189c89ac306640e64d5f8ca216324a8c38912a135760a481a102ed238e1c783910706238a6adc9db09d627126acc1a50a492e1e1c5869a80e30f84038469989022e1a349c6990d250926036824899d313946744c4d843e31325abc4e516ad355e2e185489aab14042a441f1829607c2539c3e714e5340e2e28d02960f0f7c58341f9824207e2323c1250c8d333e1e88cce94c713fc5314d2b81d200442d280e700ba0bdc08e80fc98e313e4638407f823e01fa22ec45d1a552c3e2df8b0e94ab023c5a5463d802e18f24f2c1a113c90da618f836914a9354e1d4841296a304f45a84a5d8ae629745e94cd1890a05542798cd09aa3066c0af41f183e20572124c249028d353e275843e9a9b10a427c844a9a97284c06e4d498436087c38e4d478436087c38f4d45843e1d9a674c27319d1350e6a18d4509da13ac4974d459a86270c278893e9a87138c27384e5126135063e684ef12e534fe1ee835c9a7b01b420a4d3b8b0a109c238436d8942127c479423186da08c2522c063148931361e78c4c9a7315a432a8d378866005269ac5c50a8934ce2308bea80ff01fc62b4d318b7a34be107859c9a5b13ec21a82ed09b114861f085c31409147e28f805f0a4134ae2ab855d0ac631440cd815a9a53007c0214d2789e210fa5c3c57108422e1c2c74d2587ce0442691c3e306c134861e58d1f86660d225d5c65107960ccc5d54d1d8ca2195c30485cd184e169c2974bab8c120d225d3c3410ad12e265d58ba709962e2268dc3e5053134662b183609a2f05a45ea4d158b9e164a689c5730b21281628185ba93d728144f542138796084a686c42309ca110263cc5630aae0dea23cc4c1097e109c227447588f2155c23a4a8387c6321a53ec5cf184d29ee18485ba94e71424020831694e30f9463c4a6f94e229f453780ef14f529c65388a7301e62a0a538c0f701da29c2685c4ff08912c5e2798b1698970cc46254d03837e0952680c5070b7533061988348947f11dc51f84789913141c641ccb703c1310e213847689af135426b847080fb01f4039810a8c031d7c1c587688bfb17f43004c3798320ad25f5c321056907e60d381f8976f014c028852897370c1c5c8c25905dd151e628815884cf099c2b445438a8616d42a3463d80c600a2038c10d148e01c462b461b8c7a186a5c3c6510c4e10fa5b3c3370b0e15a25a2c4f116892d6619c829a96af09c45a9c423087d2d461f084189697080c6244b4584de125c21f4b25884e2c9259dc1d90116079259cc5090082064a59bc27b051a005259ac01f00952866018802f14312cce2be8b2f8b821672596c26b06bd03ee015802d01f52cae2b5839507aa1a6a594c3df0b8e198a592c4a908912c0e581844a962f05542224b1180160562587c39f1a1d1a1e1ef868695b702dc1058adb0d0200b40708b16961b0eac20e4b0b82860952584c14304a12c1e018802b09f60c4a582c54f03ce02041a74b038aca0782580c60d06912bd61eb869a95e313fc2dd4ae185ca2f4a56ec3e706252b6e015802d170d2b66288854095af13fc568c42708952b3e2f78a5b81c2085a50ecb0d160603bc56746878a021a1a383c02b005e1b6e283819482ff00ac01781bf02fd1b5e015802d07ca027408746d58b062822365c3dd072e321a34dca5b0c951a660c0817b15e11a4e571817d16cd1a1e018802b0625131e2b584c68cff108c22044c78be2131624f858e84270ccc1a540fb826e042205bc0fb098a02dc109800900aa02a402b822d0d0e131c107867e8d0f1bcc02c805700aa0134018802f074e) (ReplayFast.packedGroup 6 0x20c2080c8bf116a21c44478bab189d01f674e88a480e73a5c26a816d02d610a427e85a5089e112c7508073094e12d4293805306460c840e68197007601f461283e5067602242dd859706b901f625a863d00ba306412d828100fa041c08185bb0b3216542cb83751a3a284c06d407d841e079a039cea309fa3a5c0b584d50852112c750844f0b4a040403e84a9058e0b3c2938323082201bc03983770b11104674b816b09fa10a422585a5089e1354750810100fa3a8c27e8429089612a422785a517ee028403c807b0b1215a203ec4bf184a117c1f2833b011216ec2b4835d0b92104403e4d1d8042347414c4ea38202021c0ee81e497ef13f42d282cf05a6036406a8bf70272065c2e481050b753a860208adc8203023c080412790622f5444741019d2e00bc0b684fd0852113c2258ea1024e04042d2845f0076005468ec1d50ca929f610d8218824f05ac27e8197039a013c0368e9e820313f4214844b1d2e00bc0b5816d089e3a84254851b08fa059c28685a5008200e431e826b03ca079c0e88ea30b9216ec1e383e5020204140308127024603541c08a7d1a3a2f542f586531d4f164c752ce9b1375347640b8827064e212253ec871114a0cb445e4127845e049c05180bd14fa234468e822916ba19ec4dd4ea387c204e40858ea3023e0182751c139082a0e041d583a11d46347475285eb17a93a96329860b0b2634844be4d1d90be205c418883d1a3a2172751cddf14fb202c45f88711136223c2ba8a7d0b1d3a8659b84be99630f84658407380e601d42b44a4187ce290274fcc5702113a76438832711013a5e21484fd089613f40c885371d2d3a6e4a48327120901c60978061007201c274cc58f0ae615c44ca4e97832a064401c8e95833e073257ac56b070e2bd2749c4ed098d3a4602081949d1f09642274ddf8796377a746c5c31caf0f8472b4c118272106a174cc09149a0ba46084e8b90c60e344414e3786660f2c71b4e898b0611ca743c07701a93a162118b449d0715d442e44d182ce0b8c268423580a2013c11a4e8184ae0ada73fc423099939f609c84149cf738442c64e798b0a11ca73bc3b5191539d61ce8c8a9caf04e420e40ff86660f2c1f080df0782295c1f582e3082a03fc1874e13811e384a71bce370cbd375e72b8188869b02041a6449384e2124c6eb43b38b7e0ecc20e4e7380a60ff2738c333066a2552737c3e506b9186e30d89849cdb0e444b54e6b915a08843f64e69871625325c3c56b170d399e2e28c2d04a934de2c18569086310c469b4e658a020a0c1864e63870e26225f4c57517d1398613e836097d3108c2728be88f930e2c1c887c89cbf09ac1b14e5b8732321a5f4c49917d136b615582d699d309cc6d68ce89c6713cc72d4be79c66189233fc1550b262f9c33f45d984e609c446241658c5e17640b24e5d8796258a72dc56d0bf5349604c803d1a493966138891487470e8c2d04c15982a2d4a72bc5dd0c5d17de2fb823c9cab10942bc850f08ad394e05780b5021539461418e009c9f186c2664dbf80260d023f3cdbf0fcd393651882ba9c9706a42a345f78b9a17da724c1b50f25391e04781e49c8b082c63b4e4389fe112a720c31b05e538fe0d8852e9c7b0cf42b44e3b8c120d2c04081e49c730b8c135830c9c6f18541e04e3590e208843da4e338c2a3592718c09903c921b6195832710d938be7098e2d803e043a715cb370891082610485a09c530a342264a65819e2992713c5b504a9309e1368c269c4b109c70e49c381be270a654c4ff195136966d28e2383520562710c2ab05bd387e213844c9c3b0aac6d24e1b8ae635f270cc4ff08a124961e589249c2f13fc6d547cd9c2e13d427387cc9c2f243c27487b69c27042c0878065008d237617288dc9acb0ccc4c24d41800a004c14c492587920f3448447df8fbe139c27487ba8fbf249427a87de9a2b350427184e90f9d20ae2ba8571105530d61f38505007a35924c3c963072a236a4a5cd150699234e469888491c706bc11e48d3872a218a468c8d311c6234470948dd879630d2469c8d311ba261a469c94b12c20e3446948dd870e0e4c46e4e15856611d24c3c8e9070a261a709c95507122362708c5750ae2214a707c56b0d35383604e83e51c170d84704c56703c92d7e1b084078ac6113a1fac05307e91006200840716bd2d765ae8405177528de0168a369c0f04d4088806301a9381602f8053039105c60cc8170906715cc2ba88329c07380c27384e90f8d380e3fd84f512851f063e084e709d2138c3e147f78fee13a427187fc8ff31fe427384e90f891fe63fc84f5128138061f28091075e0d8a6ffc4ff197537f619082b29aff14146bf4dfb81be0f124e1c129021524fe1dc8c028483180c2f982408fef276c27787f88f831f0449f84f50fed23ee12c82f48f8313b427787c091df23ec248849d11dd23ee4e1849711f537e62ba88589bef13cc34c4df5803a37ce03380429be30f243904a618ad629826f7c26b19d937b65f3858c9bd713fc21384a5089137a62c185689b9f13946e74de7875e0d726f2cde507a60f543a14de592420f6c3b44de39bc624ac1ed87729bc70f4c1ea874a9bc306bc5f94dc389fe370a6efc3cd1229377627384e5121534d62818d349bb70f241e7874e99db13946768b529bb313cc3014dd796a62c06580862c9bab)) (q (ReplayFast.packedGroup 6 0x2fc2122cc7f09fe01f42e1824513da375427f85970aba112c2e18c6705e2151263fc07d09fe16942cb407d80fa2d7e27f8245013a28dc5af8a7d852a346a4f3c28106720d822e9c51109b50bc629e85d301fa16ea03ec07d13761bcc12280391d3613fc18b827f052635b212dcea91d3d084627f8210820313fc22780211d1d01f603e84ff1d56112a03ec25b048a00e427f831313da11f42c984a50202091401c8e4703aa31fc03e8129011e044203ec9e700f9096e4f684a508fa164c32885e90202091401c84ff1c8e07442b281d703b207542278c610526008463f8a7d021e037c74c807c82030bc408084a50a22150a080c42909fe112c4f6824509fe16942dd842908fa14d42c984db0ca2059c214844f04d6040452a825a94fb096414c80211c62043c0e880df14fa01f2630c03118c13a3e27f8e8f1b75279e32d85f919250bc612289ed007213fc4f385d31b420bc407e85bb0a7a318c75e83131d3e004462b4ebd811e043a752c04d00ae071274fc44b08a21594718829885e313fc74f82f105ee10ac13f844885e33aa41784e9f89fe14f42dd8cad05e609fc18b4e4588ea3a242d74199833205ca70ace891c29368602f8da0984b06640cf84da93cf0914039c4290b4a13fc039469b833205ba122c3e507c20b3c12283e107ce3a92122c5b709fe279c66f84ff0b6e0f9c4f3869b0a9211f41e383e50489279e34d89e713da0f9c1f283c70b6e13fc6178c9f08fa1294122ca5504891a6e1f383e50b6e27b4722842909fe1a6c612844e99bf12942a449e799be0f944f6803909fe36ac4f38e9f07ca0f841674e9f8b6e0f841f3854908fa0f941e38e9e95b313fc2528ad898c7016c6314cdf807227b475e81c5009e337a75ec03900b6337e0478cde9d3f16647018ea50ad6086c6bc4cdf8212337c0f245d393ee174a046c003011a3a7a75dcbb7143d391621484ff089e112c29b8c7109b609640cc82ef1b43014c0e24c6184b20052612c2591b520bba4f6c20b0a4d09162b5824493d70bd42158e8e93cf0f9c27f84290d36113c12c8c251b760bbc04c89e68d371a6c63849e780ba3a7a34dc4ff0852384c108c005002636ea083c1bf032d00e601c85c5020e13fc1f2809d042216ea121c5611c89041e01c8243020e329a122ce031c22368410e869a848713fc2e2863d0b7615744f789e7089e32e407e8243048a27b44f5810b015e278a4f5ccb901fa16946308ebb184a01040ba89ea9d77004c0078c5718c2017475cccad01f92f4e2148bd291c708844714e73809e39ca75bc31f0569261e4c388009d6b08a442f4eb387020ddc4684eb18ad635e2757c429089d3ab6215844e8b331664080403980723aae2b28e46807313fc01c844e9d5310ac225403989fe36ac01c4ea78b0a076c2b44ea3891a23e274ec2571a393a661108217045205a442c4e9783ae391a73dc4ff02ea384c6384e5d879239724c3c16913bd00e600f802b09fe35ec31e8039003e261c0338047060e07140cd818b09fe14f45f8433f8b0e0cfa4c3c98709fe007c0158d7a9b4320043fd87d30fea1e440e9856b1b41384e26f851502dd35ee2258565085610b40f28c97810e00523d5c7ad07221eaa4c3c01f0056261c68d8cb8930f261c01c801f005613fc68d8c9704fe35b67238d1d83ae076400a4c97803e33f40278bb70a8a16dc6128c571c2531fe3f288010f4e380c10d83c9144b15ac708869a83b7076c5124c678a6a038c2dd47b38f661f8c1c787d098ab15ac6bd4987888e00e427f85a518e2137c29a851517e205bc009801f130d2f4e74b84da944b077400a45958352056a071cc5501f900e600f802b007232e412c8c7e80e728942254039803e01040398039005613fc5e98191037216541f28281012230f463385bb0a7a112c2168597056e038c1f9832481c70054030812d01c6042a633c0fd18ce325c085459589fe2f4c0c881b9003e010431e8299002610ac0ad844b08fa062c2cb804104d60b3c2ca4bd3803e00ac5e98d1b850231fe0488c12989f139c43b4c13967607940eb801497ef0b944954bd397a6007c02084ff0532004c21581770896068c23e80fd0b2e01040b38a5500fa0b3c5fb89b512c626c449589bb09ce0f5c2b8821b14c12fde5fb8e7b1d352fde32885e917ee0c9c5ea882697ef2f5440b4bd3803e010403984ff085231c426d8cb904b205b45cd8b3b183128ce519884913762f26114821b1ad928ce519861917a62394193891e9467194c2c98e9a820b02740f3407389fe01cc08281910a6e14e4225855d0856261e68d85ba820b13fc0d2874502ee017418e80131b02304c07e82990a6a28ca039c4fd00e610a408288d38966112a082c07314c6169427e8073085204141f285bb0a6a112a082c4fd08520414225459787c231fa208c111021e04b462b410580e6144c2888e9702d610a427e85a50a6a14dc2dd8597020a065a167c411059e261a082c3e108fa00bc0b380390c7a041c082844f04d628a403081e503aa035409180a311a201f412d86511d322f244dd459990e22204136888e8b2f169427e80730a6a16ec1f0838108fa10a4227826b0b2b3a9c32886091a42236c48a832712c5149e04781e6896b12d4437888d071e228a25ac8d307260e444334411920a25f41c789ba859f0e4c1c888ea84b717a43048d2117aa) (ReplayFast.packedGroup 6 0x1682351cccf0ade32d22fdc4fd143109062848bf08413156c2b28470840f13ac27186e11e061bb2102c4ef0bf508061ea821f0256090201ac057005e002c1038f030d4608040ad8035198e1bb4383868b02d22dc201ac201040e016402b8f030a46002c02b815b005e2dc40188b7b005600b401a8b3084031a8c1038057009a11f469d82010dce385c103420184121ba43838f03005e0814376868b02d22a8c0d786b704022a92374cf0300b2015c29242099e06016402b847d0dd2149410485850542171435b8f171e291ba670b8057009a1b9e38381c88d731c1c75246a38d461ae438382068d73015c0268adb03891a8e351805700aa08da351c2070d721a8c373868f8e0e1a3a373c2291e061bbc0178169035e2e0235ccadb0d71081e54382070de60134000847d0dce16f401483b9041e168a373c05900ae01540268b110dd211f451f86e68dd315f43734207950e11f410382098b020134000802907720822373cf130dd1081e54386e1005e121424a86e70de216142e986ed1e2a3c5c35b817f040e1a2c0aa816916c53c5e02b8055047208ca78acb4b0406075405681fc998f160423e8cc695232a442658aa0947f016402b8a3e95831a240b486ea950f3c54379802d150e00c402c805508fa15f41078ac09e2b015c005815b15313c4e24284890dbd2b062ce85bf07f22b02629c50518a53c4628284489e1f140c65d4d1987c60a3c68c8c809e1b139c1ed86029e1722141ea871c9e1337b45a94f078eb20f443b84f0587aa0f443a84df1879e37c2781c02f0062282a780c1951dff019c0224efd89c6383a77dc22507aa180a77cc4130b7214fa31ac27316a517462e886349def10842644c1589ca305209dc57502751dd63ba853e9deb18f406a4d9b9d12366c15584c0999310bc26d44578af2115a102c205199136ce10d822917aa08f40b38db29de708a4778c21b17e5052e0a581e09ddf069c2a34eed84ca0bda0c2c21d030932be6578d5e83eb15a423d8c5103e919b6002866c83eb069c0fa8158809700740254eeb83ae0782774c50715a12bae283844a946b0f8c147835a84b7096c00a4775864628d201acb7f006a2baa2fec4910ee90b9e1d5836284eb0f84072406385ce17f413a4017802e018a773ceb904b203f276fc02106b513162ba84c4964f0c8c76945d3885e174a56acedf164e2b52772c50508a13b8e1f283609dc314445254edf81ee2b5276ec1a502ed3b6e2bc8e7e9db30f8c1b14ed784de349a56fc56f07b2180a56acadf01da2b52593c0f3164d26f676b848d0932127c4de4ed79dae272424489be9daf121424a89d49dab126c4e44b1196220182769c1ab0a4933e6006829a958b33e40b74ac1958a0ef45604ed186362e42767c25d053527c667c89f09d9b162c260407b80f602a2586c3dd1619268e00189a296bb074c10b49a380220a6a200c40116b9068621384a7089505260a481a102b125964d18965072226fa765c31904be0aea22ec45d089d3a7e27c8e9e9d9316d40c84ec78a0606420afc1a902bd029605280da9d8b025c0f3440987da10222e7c5cf1a250e7e2df839e874715fc1d14ec39a3a3b0c00a4d5387ba170c6a94ec38106078a663c205198d3b0604b83af06bd3afe2b3855b06f13af61f183169d6b10bc2394da99b52144c26c4eb384023122755c21f0c053aa61008a2c84a706fc2e282529af315ac1ed82231af117b62f683c0806b038401a417398a205720a8c17302de054426c4d5989aa356274fc42909b53a6e0708c9a9bcf0f940488de69d33074c0f54e8f851232a2745c1d10c8534461988d110b1939fe0e9822903d5150628185c5037e1502592c4ff05122c92526c2f30a022932732ccf902ed0e7e2bf839e8ba713dc2e94a41808229021d9c3df076538f62728e7e9bb70f8c7324b518b8e2d426ecc3cb1bb537562848d6a96a713945a94c818a0a3202188c5071ad90c3e18885b9061d37262b68dd89b570aac1d282de987f037c61f4d1b879a192a1cfc39f0b3533c60da8bf2984f0f5c6134cad812e2b72648c0210531319e05481d903c52b761d58d3e827704ec2c74a35833e33c2326c64d0a7d250651a89db09da250251ac4e309ce25120dbc197032a06dc0bb4a3380b60174292459989b6279423d4315805600c418a433f814e07fa12dc1db067d04060528dc90ace3292031c063008d02362158281089101f6228844b08560a62039c333069d00e627f803900fa36ac0ca8cff011a13fc0cb83e700e606e40ca8dab1a362b7429e81cf146a2fc2046c03900fa1c1c633808d14fa3242046c03900fa319c27f81971b5627b41f283e104b611f429b844704222dac63882e3039e3a3c0808b911c62079c02e831b03aa023405a8129195a3acc51985989b03139c5c3c3d3170d0bd617a80fc9adb10b42254d1b9b0205da089c11318ad337675a88be995b033c05a8376992313fc0ca8c671922112c6c0842916d5324627f8195005e065c223853d042232442dd4c7f885a0842633c4ff032a065c22781b9085a10a40bb4c098b0e38f25c5cbb70a892dae0ca8197037205da5afc1d519b901f65af807d07023a34167807c95ef14546128544830b05a40c2492f9d160e1c1c9886485e32dac57b81811715091601480d480fb385c27f807d0b8627b401c82451802302413f892f195a)))) (q (q (ReplayFast.packedGroup 6 0x7921abc3dd07c60eb41ab860509ce0f1c1c0862d11d60e644c48573170118b61d6835707020ebc1cd8a5d11c9189624c88f48c0b0ebc467435786ae0f8c30286cd0c4a139456089348c4b0f8c1ab83c70702189449a84970c5a087c530462d870215d44138eb104463acc440462587c61b34560448b88fa122c2248427127918161ab8381064e139c1ee83c70b6e16e419489b90dba26ac211849704de3b5c312862d0c6e181426683030a1a00cc2a287e5037e35e445246dd87ba1b7456043ad87c60f743b9874b0f0a2f141ee83ad0f120f8c3a582e50ee60e645c28766875b0f8c3a583dd0ee60eb45e2c3270e752b062dc8ac1178732dc0f24ba58b862dc25d0cd1d1d7215a2504c3a514112e6e26f8195063a2e6a5c6c01302de05d40d28d2c970b0e2c52e4b8387222982220cdd708812e0610f8e0e96f714042e18be089af13dc77085d306fa135a5b8c5a5197d28562e28503037e152228ac51514292da62bd8499070e34425b2cd1d03c92d8e34a844c969309cc6934b318522348a579c427095238a201ac4fb0a2200d42db831695df080c51645f78556310a297c5f70a5d2b9e12c82f68303050420d417b83022bcc573817b15dd2c6e2da824e933f0fb44cf4b11823e315a57ac59509b52bb60df824e95ab13dc6388ecf09b12b4e1cd8c8695830a0414a83591825021e0ec808703c92a9611284f51b792a8e1418ed8953f0a241af856319512a4e283844e951712b42a04a87870e2876198827307ae0d22508c2211b91281e24c89aa90a7027c0f246ef9e0e0f641ea89608ddb16d418646eb8ade38da372c5091d411b8e0d58cf283070c1c47d418183062e140c08b688307060c0be8b648dc316dc08846df803e3182367c2eb0d9313ec52546c787160e4444146c582920652360c5371d291afe7548d508c8f31440ad411b8052046c32346bd863a067c35946a784ae1a9a237c4fd032d11a6234846f0ad11aee09080a885ab01b416a400d835634cc190800d00c11ad6166846702360ad2359c06b00c1149619185248d630c6c77646a7858e34ca352c0ed16811a7627984f10f8d1a4644e8391110d1a3e56a8a1c8d1322d411488528d0b213411488ac8d071e9c11487908cfb2f74426467990021f941c887d28ceb12343fa466f83b63292108c3e706190536009814d04220a7a323c0070569168e00280448b37144475a4581826610520b0c161151512764188229111d0dbe41e82291135058654f81631525042619a836481f716f408485a3041a16f42d284f70a7e1444084859b0afe160407d81610a26191c1b78cb107fa047c43888170e7608a40708b4686df16f40848c0f0b3508b610d8870821313dc2d2822d02110aee11082230df108b62058cba81f716f427b853f0a2203ec0b0ccd9197a0dbc2cd40fb81f62b1c07d84f70b7a1524035816103e22f120b0c2bf179603445d240fb89ee16f42a480fb02c201ac0f8c01b005105860f880d102c107c616182c1178505861608ba082130e9c1f940fb89ee16f429f8c9f0a22169460e82c1157232ec1aa80fb153104061828ed081f716946a680fb02c20014009829c81f716042ce815b03e20014508400b809a015c503867502f2071423e800b01f61ad424e84ff1e06015410e82bb0d661ac42748deb094609ac11981090d4a19bc1168d5705120ccc682820302010aee0268057140e19d40bc81c5001603ec35a849d1e06128c0d786ef006200bc0b48b8305ca385c35f82bb0d8d19d634786b48cdf1ac43528b250d511276246800a878704ac62642ff866e37a2080c38100b201541fc81010d9d08b62b5869103a60f0c17f41cb87c204e473b4109806200ac01683cb07921aec33a81cb1bb6024436281390211072e33c86e0836715ac5f940fb80161b7c0058f0303661c1c0e582f9150e1af433e856b011e295407d8688839708b4364849d1afe072a24ec6c1001508b6116847d0016127424385051dca2b4414286be845b1bb400541cb8016127c24686e483670c54781805700aa0134018802d0e0e025c3538aa3039608b405b869d0dc619cc0d987c70d0619bc172822901c22d22339c6730d091b8e1f28a368d3b3c0c005849f0dd506ce018802f02d206cc364869d05ca08a45c646d3811e28da35ac00b09321b8a0d9c02f036605a458d46898da61b2435a869d0dd61a241eb821b03a608a467d4aa38e0e3c0c015802f0406295454386c90cfa2b04344803315d92a1e24f800a940f3aa456d46d98ae62bd2368c031005e281a367c6cf070e0e4436c46cf8d9e0e2c3684a3f86620e1c1a546bd8d122b0435e86c8862b141418a46c397ba30cc5ea46a79d662b6a339c6730d661a9c0b486bd805600bc016803301c22b4a33bc5c3199919d61e780310cee0f346ed86748cef19dc1ec83db07aa1b0c33cc6870da119de33b83d707a219d434386788d770f341e486bb0d0e1af2378c3a919150c561f1828f06291b0625186c08ddb127c36446e987ba0ea464646c5879a0f2436246e7875234fa370c3cb079a1b0a36fc6e1093e1b7a370c49900151ade1cd809715050ee617284e71c9e0efa15dc03100560a1418740358a023712005c6f3006a016400680090002002c23e83b9186e0aec1d1c20f07450ee601a8059001a11f42be83b905660e9c35b43b9877215f423e86b7841e) (q (ReplayFast.packedGroup 6 0x10ec6904b398a123a4210bc5750599085610d86510cb617a42fc8217042a08f40708167035a2ce439a4f3399a205540d78185830a18ba6dfc00f1b7d3b5e63e8ed69e6313b427888f09ac32cd45e54c97812e0d82297c1b50a5d061e0b381868227044c08845e584fa17920dcc099192d00b60208f1d037207041f38cd7021e00b437282eb16d6003c089406d80da3582797c5c30a7d39e60ab8e7885fb0bf453b4b038a0e2c0a584c20b0b8e2c2223fc50508fd3cb62788d1a9e5716dc12a4dd18ace374252dc1d3043e296a794c55b13f53c9e1988bc49e4b13f426d4f239e4607926c1c3310925353e13884211ae6360c6a74f238ace34fa790c0df1c953c7e27e85ba9c13382456e4c3b875e29ae61d856714d53c760208509032d32be2788cae8b9f0e1c2e789bf87b226fa725c21b1c3538b62e1854494af0f74209406380c6295a4dfc38719811bc61ee86f091ef0084716448f843a087c384447788ee26fc24d88f688ef123c24288f2841315942ad85610ace11dc72582089e37136426f81a515893a660d18dcc9b27017c11b4d67812e329a3eac3e506c51a5e1148e990d2e3aca3e4c7c90faa0e1c3e549db803200a24e2c3a10b0123be47789c51b26276a016c02d1acd3c6626c81b69dab0eec5d4c8d1175106162ee818486db3b5424c836d094623c276acf191daa240278cc49506d93c5e1c3899084b7161c1bd8c790abe159c12d4f15835e06d43fe4f138ada15bc4b44dcb8ae6372a785c5031aad30265eb836084b7302412d4403843e100a5afc13907c2042a132c26516bd1cf639e87490e7e0f2c6c54f0784160932727c32307f9267620e81190825266e1848a508d6b254c4db899d070625e2233c4fd086e05b426d42cd8ad6266a08dc2cd0d6a119c009811b00a2056a0f9c1f304aa04fc3714c0787da2392515ce4f180d244e1c983910f59048648983d907ae1d2208ac05b009e048408a8a2b18c53bb62e183df0a920c4c0338d289dc3141c259845106222cda220c22109e606bc0aa844088e7156c2b284729a530c4c694830c8fd73b8449984f50fd53b8627984f10f89133619a80e109990c7618e8b909daf13b432f4ed182da054a51aca350ac63202767c3af15453b1e0708e1a9d6b15b42758eaa9853386c20fc41f1db530562b68c1488070ccc07086eb1852100c1d845e78452179c70d4a21850a288267cc39104252d1624b84f1168900060008cf89d6715c4246858e9d5f12a45684ea192e6139c4884e9589321de2177c31d05dd3676119819d1b3939863ad83930e75395627684eb1269393e75b8c789c5714745254e15862238aa2f6c3d901c20ccc2f68b5c8cdf015c0ed866e98db3854395466f8b0e31b43374ccb866e332a6dac3d51b6938de4f081b5117d38a62f482189c3708a45ae4e1584521c5a709cf0b07b20f44390490f921e138c4884de993ba13944e54dd7825604ea6e8c55b06f537362ad85610ace399203cc0790d75372e2ba883c9b8b15ec42f4085810a025400a4cb189e232c21aac3e506a928262c18a08830b13a40c24da989ee36a2621c3af188536f604f8e0891a713fc46946bd80621af26ddc3e31cc135660df8ec699430c746ac435787323282083c503020d040e0818356944313e45104d9789ee3b8252cca5901fa16944964d8b8ade386a6bcc4f71c252dae2818b6a892713942494d7789fe36ea69dc5731b9533a61eb8ce89a470f946cb4af789ee2bda50dc3df143511a62d7831288b7019452843198632073c2d7836708d2116c70a46ed87be1bb420e4ac395860afc55c448b8aae15942ae848a9a270f7c2828d11850a0c3267dc5c31b9908362e0820c995f0f4c1398391195d2b4e04b8ad2968b15ac3258a610c46152c5a24c8d875e3232679cd770b2533c624d857b0842116266cc65f18fa2d72666c5791d31331e6b6815a997f17140e184ff0966152265dc571090213cc530461f8c3e344a621c09505160d7a292c427188611c40d48524942715bc614407b80f6284c1ae4cb78b8e0f8420e4cb5875630ea658c3d71ba1115e21084568bab074c2ea4ca5844633c2241c5c307be106222ac4210906115249fc3230c9912be257893e95db1714576478781c21e1a645c9d913c2143c4ef47a18b060dea2edc4e509e61e820c4c22500660f6c2ed818898df15b42b788d4989b10a401c8775850a32a2323c7750a9107fe2448e5483fb12c472141a783fa07fc0d38646986f06740e4804f19a90836106861b83c2156c2cf44cd85ca186c2664c0f81c22d725fbc42116912f861138b5c979713e47574bc583a619125c2c3a71a1d2b9e1c58d12943b0e0c50e4abb920a23ac1c588e494bb07542b445398b8a2dc2299c5390a6616ea2a9c4210aee154a231c46302bd26d61428ee49287087410d86f68ecf0894111879a86370c6c57342fd85fa2aea36ec06500910bde17b830e8c6f12cc6a6462d845221c203ac0751b15183e1f784148ba33a642e884568c0b2fb454943b1843e31bc626435780ca007600e804486ab0d541f18357076225221abc35506ae0ec41d78904891728c415b435786aa0f7419383b113750d561aa83e312860f744da83af064e23fa1aac35707ba0f8c5fb82e50b720d541c083af0736233c48f857307da0cd4245858d0c9e183c1b2448b892e122c49a43ad83a2) (ReplayFast.packedGroup 6 0x35527b4c8ad138e1fb47b3c1690d853d9665389fb01263d8a7b0c5c51ec2093a7b1c00b08fa08241578d1c9ec309440988c2c9ebf030c06482509ebb09fc7884f5399fe3d4a750c48d12d9243e48784ed1d412b4624f848d1161273e2468ad1139e139c49c4981870e260276fc2db1d963934108830f00a6010a568c4e309da24da20ccedf12460f5c4ad42d7925a0b5a1b4cad10b7216d470f8d4d083a0da420c4f5b8a0e065a3f8c48d0fe13d6624f848d135e0e444b64f57801611f42268b631eab10ac79e49d7891a275a7a9c15b033606427a8c49f091a25b41e889ae8a4b127c4a9436986d214927a1c48d0efd38861ce8e2086030f7402e832314ae0c0420c4ee380063d0a03ec4ff08a2112c03e856500420792044c0891dc52d8643984f50f2d2d561c88387122d2bf66d0864c81df2bf45aa80ef16c12bd667f8af49e9f0a247004f4d8a262e427a5c48d13613d2624689709e8f258c1c589568d8f1b1c448838711093d163ef83910f991d763ae874e9e87002c23e845108960a545f64f4180de079279fc47d14293cf62168084945710ac5154ea389463a8a77cc05300ba051a776cb35002e0b8276fc3d107a62432748c21d0f3d253e1c58391129d39a6005847d0a0629b42a44965891a2592733c48d114d250e10f894292170f6c4854e1b828639da6fdc21d0fe9366624c848d138123b624c84a311d9332e0a884dc87eb013c1fa44718a2e11c265bcbd71d4d31be14582e100320d8a634c2231e1930fe06282de981f09ac6604be1893225aa5cfce6912b12366005847d0b860ed40c08ef90b0223625aec4990fd92d3e24c88ac967f15cc591c499131d2c562808eec84fb0f8c58a835d06b609f40424b1587c60ce45eb808505220d8a585c1f101a9235646f838711a9189625186249577170c280853e94873b7c1ae48f38b86002c23e88f291ef30bc20e48f38a0223c667d86470219236628c80608553145c1548474828b0514030461f8792187a409c4991025096e053825a831313d40c448c781022d2a409c49f13951cde78283d90ed11cd61118ade8e5b0f3c396472f84d6383220bc27319d904f605e890481e30e5c66540bd902e02f409e8adb01e21cdc6b3873b11ea15d42b588db07b2105c1678591170219442f1c60906663a4221dc43b1789105e46d873b11ea105c1c0838711ca050c0868297119e09cc07081431612082c3078e67023a2cfa20bc417044e2c2220bc73b0aea0c2c32884990b190c2e2f48c0e821b170c086413d902e15d4078822d0e7621c40708e1b0bd6178c73f410d87be1072078c0f11ace02f4078810d102e15d447a88db059e23ac1e885910ca2044c3da81bf0b8a126458088cf048201046344113843a3722086c0f1017a04342e28416821b03c405e88170aea23d446d81d3027a0f842e2856b16e223fc24c84230b1a1944199864481e318b405e8817021a21c40788113187a2aea089c21b07ca2f746c88651025217a461f8b5c821b205c31680bd0aea23d446d88710436044c16788eb17ba36441e886510252383c2f48dc909e22d743da88cf01be01041f3810c82270f842e1821b16e223fc27283cb01ef126410b40f18b86105a05ec90506da02f46b3881702261cbc316830b070203dc0788651148503de316822f017a1cd46fd8097098203da185c62d102e15d4089872f0b1a19442f48b5d1b3203c62f48b5d12061cec4388eb501e204ea089c36d017a359c40b80bd0e5e02741f2862d10260e041ae87d502260bf42af830b1e7621a62e48bf0902715d41f2858d0ca217a45ae80df021604a46c888709023052472247af8226010417e472f817a086c6b38870842b171c585413d870204f205ec90506da1ebc39780bd042a1c3463788f5102e240c167873b09d6038432f8c7d17c22c2210ac8170aea31bc10a88f48f5f1cbc39bc21f0e751cbe4f680bc842b240c46d858d09d60f2c2f8413d827a32da102c3e70f5d02f61b680bd0c5a08b446c870d045a18b46378a430ca2231c2f48603040a13ac10a8c0f0e6d1c361e583cf0e5d0856409870d11ee3ad2102c62d18de23544788869102208140e9821491b331bc46c88f31202205439c83cb09d6175205ec0bd07022bee0478f3b059d02f6316822f06da13045de8b9f017a2c8a521c58f0aea205a463c6530ca231bc46386030796346c46040f782522c5407b80ed15f62d3c31e8a4301a91cc6398872e9007146c28e80608c5b3cdc31688029e770f8409c8a47021618f479cc0eb01a93cde11488169a4f349c52543c582d20f126c7c56d099130264d18c0882cb0594668463b82d218ea1e2c2e5066a03846c783c49e6b0f54166461f8716187a476c48d11d93cc62dc819697fb03844c2472d879a1cb253cc097169523de1e7870c919701445fe48c79e62232c46343018756051a17ec3e506ba0cec20842fb85fa0bec1808a7882270f941ae836306760ce414d88f7003e044a47bc8f7053537ee47988690276204220bc3e5196a02441d58139082e01fc08547318e720e1c3984145828a1072220c0330881187e1f6861e919713c427588ca9abf139c36c4d278b5e11ea657c08f19ad2c061eb8273195e152c2a68b011a4d34366588d5e8f5f0104520810f05c637ea2ccc42f0b31081643487af10220f2c1148204830b06146864e91978a))) (q (q (ReplayFast.packedGroup 6 0x387c2d8826b1a72079419780810b5a192c2eb860b069e257c3ab83c31115269e577807b11b2254c31289911afe11f477487c10e6e383a4c8c49f12b526064b2839112cf12644b349658932269a4adc07b12c90c0e10482a51a3903d607a83028e7b127c4c045fd8e7a121c2fe494f879e3dca493c48d1321213e2e3814314351dee48783911366139c4934777908a0e44416474789321dda39ec77b09021dda2edc3cb0bb61cf239bc07b0c4a36e43a3894f1afe124439b484b95de212c240884e8e8f253c243874707a20f643b5474792b60f543a9473d8b560f3439e42a78e8e0a9a4c0c48d0ef51d86577876092db2bbc24c884a924b126449249658932272a4a7c94f0eae0f544af494f87a20f643b7493f891a3c5c4b6492592ce0e1c4c548358ae615d441a48d98ae615d441c4761891a213a362c89504461d82154c2ab0622109c6d285f681bb037403780da854f24441ed875680f7189415382a900f50a9e31282a715de002c23e879d04120a943628d1c8f3b025c0f246c585160ebc01382e088d7159c2ad854708e50a9e312807b08d63664153807b0c4a2bbc005847d1c8e075c1048b6b054a00ec68e46b3884a3c9a2d1cf470722398a153c625054e01ec23e81c11e16285423586b2854f01ec31282a7055311ac6cc42a78c4a01ec23e82a7142a11ac1548c9516f61aca154c07b0c4a0aa4235c00b12150aa6577807b08fa18941538d9900be140c15481590b461b12153c07b0c4a002c485807b0a06189423e8f3f124a1e7446c846b07d63a541538be1169e088c2f6492580f63cfc359ce95169e088c359490b9dc21dd441bc08303c91efe10481e5187e07823cec5c30c991d4610d8e908ceb1efc70745178a2e19d2046c94f1302256a045cdc1173d02262b8883680f701ec23e808d011613fc4858625011a022c04487511c06249403d8aef0f3a28942468dfa811313fc0058e8f05123b8c2b1808917d9242e2e18f2f1aae19341918b511d751dd62b281d703b22cdc65447518116023427f807b0c4a11f41f382850eea30d4688855d05af15942ab8c7705ae0e940688ede8543027472d408d88fa189403d808d0b86022c15084ff1e5e3aec2e18e1b028616e420d893f1e5d19d64858750811b2594312808b011a0e0433a4a098932399a046c00b08fa13fc747808d1e7a2a7a503c96b072226aa4b2c67500f61e7233ac07b0c4a11f46cc8f431e960f544da86748e071fbc38182210e491fbe11182250f3d19d67a187ef044a19d23f7ce0315de28923dfc7ef0f7d1e767a583911e910bf61998bfc846312642c589648117366403dc6250116072c5778625011608c461e83e508fa1e741c08f77013a0bf4503801700ca013c03d80d4940f1f5467e82fc8f3b022c11883e50c4a2c945778a09013a396c6e587e70f3a281c1e48e0e96470a2c13c8d1c9413022c1188e510c4908c670b8230938f08a444042318c4a022c0e58231140e0f445f048f381462822118c08b0462072c31248dd843a1e9a3fdc849072220c2121c1b903c908c61188e17048508c61188e170ff522a610e821b0f4d1fee3f382a70aea383c3cec21d16b9090e7ba8a068463090c3128d7f0462086c10e879c8463090c3128d7f054e2d3c5038be1072208c2121c501011617141218bf08de31bc43ad83d70e951bc61ec85db87b6245216dcdb707b20f5c38d408b81160f1c31286f1164a0b6c2ed83a908fa2cfa16dc47d0a020a0c6ed831713fa24b416d46f19c2e022c74a83d917c11ace6558e948bb712646f2451787b20f5c3a1408b9c2e022a124c0e111b908c62ba8e0f17ba19447b48a1109ca1fea045ce950c4a002c23e808b0462170c6ab83b50a8616e428b85191cee26740a0806081cf176c6e788a8811706b46a986250ad6250c235808b076a23cc5a787e717e5022e6a9846b15de08bc4a18c630116189423e82491956025c1d78ecf1dda039c2e5446b95de1264342408b9d2a18943598b23011608c66a989c68117002c23e83a90de20f741188d570a8631bc05f808b0b620b7c170846b1d3a0d4c69c49c78ad62d3c5038b5d138e06bc1004b238d66189423e8b2307522cfe04b82309647354c0d6856b169e281c5ae8201138f13cc27489c68d671acc6a9894308fa18945778cab1aae13842dc8be11b162c8c1558e211cea082463546b39aa636444a18c631b422f84312856b076a1acc4798b3f16461f9c6be4d919aa6250c655caef169e281c5f0812b0722364475146b3801611f41558dab00d61acc655851908e9354e312820b15de002c23e81e103ce082415286e781263472238c00700850a9e5778ea28463170c3788d5307ba267437386cb054e08c42ac856308e1256613988808bef160c2fb47379e0a1cdc4ac479d89321e727bbc28305ae376a69bc209014234da7bac39117c13a8e24c884c8c77074c31d46258c4a3a8a49bc12b192520de2b98575106d1fbe27a84e70fdd1efe49b87bf10413d9e0088ec2899f143426747bf8f7e3d9c43d47458e8a0642464c3d11c1d22be45784e90f3d1ec61ee8ad28f5323243d484e70f61232627484f511912ae61608ab89ee70f343a146258c4a128c24f89029ee3086c10e87a2946728cc11b4f6f936622844228f670fc11d1e1ec83d70e8d3db60e983c48c4b385c3124f6b871a0e4c4a64d558b86) (ReplayFast.packedGroup 6 0x2cec3ca4b259106360443944198cfe01ec2ba886d0d8e163432b8633011e2cc459d8b25167601ec2d5858d0ca21824660833104d601ec0f28b6303a212a462a841896771c1c04381e50aca2ce60eb8b3715252cc63b38087165200ec013828d00452ca628386a917da3b8470a888b095226460ff88888cff21b433f8990960321cc7428862932301ec2ba86c70b1a19442b58885112222741988423178919fe03d857510da1b1c58089910cfe221c44988b1066213846e789af80820c6233fc07b0b1a194431c84e5135e22c433f8796932301ec363858d0c9e19442b585ab132239ac3b387f1164b08743cc49918b521634328863913220104284888711260cc418c4b0190da1b1c2ba807b16022c94443887909ce22c2592c58d0ca2139456888b1170e21ca580c07b10da1b1c2d588ad0aea1634328856b0c9e2b44570c7f1111d2b4643a8cb1110521b6406886c954b21e444e8ae1112521b655288ac90c321b44304aa58aea01ec3978cec953f346c18a873e94fb12cc4da4a2b83fe225233fc4e90cfd275e68e81e08f47222c7b889d6855312a415444d18b1a19443138b5304d6108c2728639145613443d14a41832a36340cb4a2b9116343443e475189d21cd233ac2811a3910663a884190ce92896259803882bf35440af8544943737340c8496792ce392a4fac4e909c61e8a4f8c32d0f751e5627484e70f29275e03d87a31ede13a445849cf859a3bf427487a2938b138c273887c82d305a43cb49b3843a1e521a2c1d3068907be5ee864f0bbe15d40e981ee935f13944c849a78aea25da4cbc7070a0e112c2b289729323108c784898b84d613424c0c3d3042d208e11182210df91146411845092ef109422c49739c6235ea4b6c7990e3e22442748efa862b320418a8f551a31259e0768bc890a72cec3028a930aca214a36cc5670db125962138a2a817b162c05e495b843630a2476c391160111de47684768d2f15c434b49578ae63712493c92718a520364068e0c8bef12a42fb493f8b4a2ca2219c4331cf124e61f889c4924f10ac7ae41f78ad63c4a03cc1f700f1244e19c8dba859716c40cb82cb03290c661e88bd884bf097c18c48f19736136a46cc56d0c9517462bc85d091930f6c55248b187a22e0a42ac19b198d154e2b68552829b00140a643b9879a0ee2422cc5b13e11ece27e8bd28f571eac3d948398e0e2b02302c7070c09134659c84d114811eae3d58913072a1f2a3aec75d07220e2c3a6482d843e087437e4705843a1c1237ac21f0de91c1610f87048ecf086c10e87968e431d9c39048238f32089438f47f188461fc2406c6d714f91fc61988e8b1c751f663cb82250e391efe3df871b044a1e523dfc22104461bea3bbc21b043e1c6a3b7c5030ced1da632a8021053d04be097810a86a715a432a835319211d86280868711e1190e530821710190d162b5842319da0d1432147578eae23941c388da8eab25741ea87548eaf0e341c989568e8f0f241e78772843330cc10c470f87960f3c387473d879e1c8a312c3cb0c491b660eb808516623472312c3c912b911464418adf0e3d0a9e19a88828133372c166407b93220a9c03d847d04162c0a03dc2a7013201ec2288747044a27b439e445195de18944c88af30bae27ec153c991013201ec31286d90a0e002c23e8ee915a21144111828d054e1cf23a3c49f0fe11b6604c807b093e3dc22f8c7570446222a102c26b0409133e10e821f0e0112363b7822311410f0e3b4822311390da610d821f0e450a861f282a08133127c04c42d792ee223c68b87d2854f0c440438b370c09026603d82a712da2bbc03d8099054e18943b082d71e9e1ddc4228d7f10460f4c26742d7813220b41e142a785ae0a9c04c807b0c4a37a44b2857506d2024461e8ecf0e8e2e1c3df436992ca2604464896685af0a9c2ba862515de1f6461d82d715e6175c72342d7813201ec7a88f591c1d0a9e4ad8099105a0f0c2b587d900f61cf404c883907aa180c32885751eb2164204cc0990f62026403d862515de11f42c582a705ae26f415582091c8d0b5e03d809915de18941b489d6854f0a9c03d89d68133256c577807b1d0618941da847d0fb217c4047813907c229ac0858a47013201dc70382d71afe3ba402342d7827218941da807b08fa249c75086d9091a0a147888d130a0a335c4fa82d68be301ec2b587d9105a0a9c49f873d1d4216441ec85f08f1b049466a44cf88fa1f647748e0f00f61894577847d0ad6152c2ba88d910aa1e342678e2481330a3404c8b62891b123449c4839891a26ba416c62505123d5a3ecc07b0c4a11f43ec89b5139d1f666bf8ee90f811efe24c89308e8f12644c547379156120445842a7893e2bbc312807b07861cdc1b487bf08fa3ba46bf8e83054e1f042b585ad1c1e17bc3a3436995e6175c23e858303c2079406083688e8f1d1c1c38973105a222c68b87ce8e8f20e44cb88971a2e1f6239bc49f00f61cdc3a383d912cd1efe1da847d0416050c58487bf1c4203723dfc0270bae27ea06ec0db01ba1aea39bc3c30c4a2bbc23e87bf0e6d257e10481e08f7f0aac1da87be924b02e40f1473795de01ec7418737124a383a39bc07b1bd1175e005847d06050f0e24f8625132235fc23e8ee915e601ec3e0873715de15ac00589a70b0638942fb8f63035205640078d6d1eca)) (q (ReplayFast.packedGroup 6 0x18f451d8196848b3dac46a40f981f225fc1ca88de81f30e3447a40f592420e2c48c40e78aea039c1e080f505220c6403d858f0ca203e44fa872b111e087c56f40f981f224bc2ba858f0a0e09141538427089e09ac44783d90b9e225c6a38efc854f195c31986430c8909162838707125e15d42c786570c661944304871f0e3a0d1438c8c270662109c38d844f1baa09fc135834d16c903e62ba858f0cae18cc3288609076a091433989f508a20a9c6bf84a905b63bb416687d9070e28fc07c8afe854f27d41538adf0c8207fc3f746738a0e3abc15383d910c219165158896875b1c1c64481e104f60a3468e42458e3e1c743938245070e12a477486f7038e06c45cb431987560f7404b867f1a7e279c1b18dbd051e19cc60942a79322222a148c575054e0f0407a8319125e01ec2c6865101ce0a446f5826b111e226c30489bf0e550a46497807b0e560a442ba807b0b1a195c31986eb07b20eb453089a70e050eb603d89a7115d0a462ba892f0b1a194430482910c86220c44a83d90696315404083ac8c87195c31986510c1215d437583d9137e28fc13580810bff1a54549431989fe170c259879b1aae327c0e281819ce60602153c0f509fe0f041d580971a7e157c33b40f5915a226c2ba80f500f6163c32884230ad62f14198888e85230ccc15340f58782039c1d5809707ba0d741b1857504d60ce4197809700f615ac2c78ced0ca21abc391873d01ea0a445b240f58c2e17fc43c831909ce0b9407a898487830f0440780e70aea01ec2b5858d0ca2195c31986450c86384c3bb896d12860b3427489f50dee1e5c2e789a704d637ac45747778eee226a3cac26b0c091dde32280e70aea0f0403d880f0c86384c2c587770f2a0b3477e89c50e4e222c2e7826b08f11e56709880f0b1a1944304879503ca15946a48c0f15251e56709880f0b1a19443048081147e35223bbc6450a0e039c2ba83c100f6203c2c686510c86384c32b86330c12385c1a286eb0b9e28fc390c26b01022f0a375c9771111190e04b8df10dd601ec36386428dd719fc18a87948d8f250c33fc8390e0e214c0f289e7052a3472322c07b0aea0f04407867f0b1a1944313864510ca224c5ab88828c8b039c33f807b078215d440788ad1c26191233fc5750782039c03d8df1101e1b1c03d867f0c851b1e04b83690b1a19443138ced04d6382c1f1822d1d0a1dda1e0c3c101ce15d403d856b0b1e194432b86330dd61b1c3d18721112e25b42838eaf14551c8670985750b1e195c31986510c1221844e786091c262184320872103fe1c0c6bf832b0f7d2186383886103ca15940ec8b3890c302040498083147e2ca23d1ce130aea01ec3cd87a30fe3250c16647a3896626d43ca479b8e0e242a375c3c1080f025c1d78289851232341af85b9080d19162c7864f0ca215ac57043c181ce15d403d856b0b1e19441e08e130c8a180c33fc4e5115919166a38575078222b470986c70aea163c328864f0ad61fc46a443c18b1e194430b856b012e0ebc7678aa501ff0eb407f4345934e1c9218cc6031e1a36ba122c72703fe1c9207fc4230c4e19145a9832f1659039e18c83e1027215d403d858b01fe039c33f808f021601dc0b48039048a335c4fa83cb05990d0e13f8d1c848b01ec2ba831901ce023c1f08139021601dc0b4858b007203fc33f89c511020f5c1664169811e0f8409c810b02220ed459d80d5002e344c20d811f18e9039e2ba807b02d20d0c073892f0b1a194431380bd16ae22b2073c31901fe05a404783e10272042c06f824519ae106c07383eb0dd5091603d857502d2163c327865107820f5c1a2887882d303fc18c83e1027215d403d808f0216037c03b879b048a1e8c497858d02d219440e98e288f470f8409c83ab0faa381c585479b876a3c8c44742458272335c20c892f1bda091220cc13907c2044401d8cd7196a0eac5ac87d4848b2c0444340ff86320f8409c857500f616ac2c786510c12185c20c82450cfe03fc497808f02221e6c46e44798a0a11e4772479b810e00ec302826b1a3d03fe1f08139076a023c088810b00ee035459d8017050a03fa33fc88f048b0f8409c80910756323408587d500ee0a547038244883319fc20c8387113510662ba807b0b1e194432785ab0ad622b43f8889a878301ec18c86270c2e0f042ba856b08320e1c449863510e9106620c87f1115919fe03d83190b5615d42c786510c2e0f0444385750b1e194421188830ad6023c0f281d1066a19121e0c3e1027232d404883ab065e042c06f83c107d639f220ccad111250c6645284190cfe01ec2ba886d0d8e162c18c879b07a222c477e87a310c200e444b486189c2162c19889af007227d23d1c5751162162c01c89c48633106433f807b0aea21b4363858b0f36218428280390f46010418c833110ca0cb444b47a38f460cb471a486180f615d443686c70cfe10643cd886110ca0c9c43a48618b1a1944304858b00722184613832d10f91e6e2c5886300720cb444544198cfe01ec2ba886d0d8e1634328856b0832221444883310f3621dc6bf889f084a2f123cdcd5f00f615d42c686510c1216ac51f808116761ace10e879a883319fc03d857510da1b1c2c686510ad610646bf8b25111e22c453984e9115e1acc3cc4b258cfe106453988dc883319fc03d857510da10640478b251162) (ReplayFast.packedGroup 6 0x170c1d08e56811b15d4046807b0b1e19442f480f90a0e0a9c32d40f98aea023403d858f0ca2189c03b80230f6203e46a1816903fe085c11181ef1a9107fe3d886f082d3008c2ba875d011903e6046807b00ee008c1d08e8d01f20f2c0ff821702d21e8a0ffc5750b1e1944313822303df07fc3a540f980ee008c1d08e8d0f6201ec6ee8d491bbe085a073c1cb0071023603b802301ce07bc04682db068e01ec07c821683df0e8404781ee81cf0d1c046807b069a039c16d434d9b62085a1a3c0e7068b087c39542a9809e01120ffc63506d107be59d8f3a81cf008c046807b1b0e023c5af80df0ca2185c4408d65111d023601187b100ed008e03b807b03de008c046894301ce3d146dc821681cf01ec07383950fbe085c1e38ad281cf01ec04b8ad3078e085c3f383570f51023601181ef00ee15d403d8c3d03fe02342c786510bd2039c15481691a2e1eea154cd170f95039e2ba858f0ca217a41c880e71a2e1eda046c02300f607bc03b8c3d03fe15d404641ff8ece0e4410d86b2804707bc03b807b004607fc1548db9042e139427184e70ef60d1449089090f360e4c462434589ce0e541c888c10f363772154c07b0702025c3008ad3191e0f1c1a2826b182a24d20ffc02303de01dc2ba807b068e088c2c786510cae189c319834d082e1d3c3a083930c6a1ccc1e1879b055212340ff876a882f0e446a4434d80f60e0404b8601191e09ac6768368868f162c2ba8347096a163c32886570c4e18cc1a6839110ee18d4348879b055212340ff889e869b15d46a483478702025c647826b0c0233b4456402380f6008c16cc5750b1e0b5e32785df1cfd008e0f78077187a023c2c584b516761a442ba807b00460e4420b8876804701dc61e857500f61aa4676826b0045039e2738980811b163c04686510722313c07342bb83a608a433d42a78bf236ca0b4c4e707ae085a07cc4e7110103d6439832710c5039e2b5860311620f5c43b408d910a21cc27383d30599008e1d2808f1c8e008c2b3855b0aca02345b240238076009c011408d85460dd4720826880ef15d403d80e70b1e194432d85e90bf207bc1c080f5011a0f7c07c8a35054e01dc16c875680ef04e40478a47021601dc0b48ef4854f14146d940f981ce07bc07a857500f6163c32880f90e4e0a9c2f882bb070e0b5c3af87510fad0b5e2728ced068e0b3215dc07b01ce07bc07a80f90e4e0b5a153c07b01ce07bc07a808d07be15d42c786510bd204e4047874c85131f4c1c387da81ff04e465740f9811a025c1c08f22811b0e042ba807b0b1e195c31986510bd203e40468a350bb503e607c808b0e4e03fa07cc3810aea025c5518ed91bde03e207ac1ef0702039c15380f505120f0415d834d09d2139c3e683870f710d3607381ef054e0e0414483c101ea0aec1a685f18446088441183870dfd0aee03d80970dd20aec2f884e909ce1ea41c687b88577088c11082bb071a1bfa2f8c5750b1e194c2b582170e5a0e341e78a9e85130a9c0f7857501ce01ec2c786510bd20a242edcd170f910a2607a81ef070201ec04b8a6b0c820a2207ac2a703de0e042ba80e700f6163c328856b0fce03d436383c10bb6208c3df85170e7a3c345f487b68bb7189c39a873e878304e41f0808f148e19cc08540f581ea022c07fcbe90f9103d61c0857500f6163c328856b012e0f0407f80f487830e0453542a783de15d4073807b0b1e19442b585db054e0f041c385f104463c3439a84e3123517c60f783c107260e1c07385db070215d403d858f0cae18cc046867f054e1804283858b0ec61cc42718eaf03fe1b141a643c181ce07bc2ed83810aea01ec2c786570c66023433f82a70c02141c487834d044617c41e08eaf03fe1d4a33fc139011e2d7c5238b3b00ee3bd2153c57500f6163c32b8633011a18041c086510b1615ac3cd8e171d1a0a9c1c383930e6231a446142a78aea163c32b86330ca215ac1e08c69054d023630085070b1623443cd8eaf12a607fc0464601812e19fa2edc1ef070215d4073807b0b1e194431385db1a8618043bb87d9069a088c375873f870e1fbc39f47d9812e3c8a3bbc6010aea039c3aec07b0b1e19442f487768def25ac1c3898e8c0307bc1c0857501ce01ec2c786510c020f1c37b875d01e91bde0f786010b56176c1c0857501ce01ec2c7865b0bf2023c3ec8ced04d61f5432289528bb7140c37b45a78b4e176a3f7c6350ebd1d766dc8ced012e397a37bc57501ce01ec37b460183de0e042ba80e700f6163c32887ef01ea139416682230eba15ac04b80fe81eb15ac30082231e1a03d23f7c1ef0aea039c03d87d909ca086c16647d981f230ec04542d78aea01ec2c786510bd20b5a3dfc07b0f9a208c16647a389ca24d23bbc139011e0f843a6cf2102151cf65f486fc8e4f1424391c5750def163c32d85f90ca217a46d946eb84461d6a149c5051c8e15940ec81d7089e09fc14980148db304a45e446c7812e3822357c3ab14d519ce00b8e868c8b08a4642464393ce382c14a8c128c83025c36344518dae025c48986d918ee3b3c66b80cf0f5d0f062c5874d071a1cc21a6c07b0de2085a18cc9090716241a144c381068a0a2418c43458aea163c329856b09ce346a18cc319072a0e3448b431991860e2c46242d98a0a0ed46bf82851a26300476589fd05b10a9e4bb890c8523))))) (q (q (q (ReplayFast.packedGroup 6 0x29a429b8adb1d8604542e283bb01863d7c08e8605149a06dc12b8a8081b3312406c41fb8156050c06188d1163d047610585c504a2036c08e83ba837b1aec33841b7861e17045448a75150a0bec0fd411d9a56047413a8c0a822b082c02285c509563aa40f3820d1ebe02c45408605057103764ed81e6808b082c1a180dd037a082c0228227036e0b642468ea913f6329c08a856503ae024c56d822b0c8210644778e9d089908ae0de87051d52329c040847d098211fc3e0822b0f0626644ba833109a108ae6fc8a60836f082c10a8b090942067411581c900a60ff469e40d998ce0362022c20b01ba06f41068ea90942011426088ef1da901164fd81d70ab615842b3820b1912141c0db80450496199206ec20b1d5227ec65381d70126037456d8e9d065a1066104815d15290cb64fd8ca701263aa456d80dd1d3a156c2b08227077612fc2e3860681bb082c06e8ca701863aa411383bb0b8e105a06ec9fb0aca06f454980dd065a23fa06ecca7018627ec0eb855b04163aa459780dc865b11f426081bd076e0e044ee841909d60cb44d2441985b20cb44ae84710831089e0de822685e70c5c17946078416020c0618f5f04aa067411b86070c5601542184309905a192a0dbc1b7003e0c244cd8eff145e014450d41bd837a09861058342837b06f410581e703c2075c516826100f6162c33dc64101bb0374339ca69152919060a180c31751037610582151e0e0eec06e41bd841606f4130858b028623440f380c3156111fe10581e7012607840eb8a2d0c8106f610581e103ce024c51682611d9a19cc10a85610b8e159423f81bd082d19ce1058a2d0b160eec06e824d04a216d4332411581ba04541264343945a079c00c80bf00520144027806b046e3c1a022c1e701260d0c7ad8191008a0144732466583ce024c0f081d7145a352c08a804f068601140db464188f209fc31ccadb1d85045606d81151a95181e0d58a3281a715bc201407983c601e40694247848e105a2e0ca911535142e55c8ac6892700840f344478a1637cc18742698aca09a20c2c1550309098613084470c72241422384930c8225f2249c20b088e17042498a5308fe04844be87891342079c0408606892725f42498641870a268231cc261088e241413085c10702111c24987890702111c10581e70102031c4f7847f024225f43038329123906f677f820b1912141c0de8d411dba0652303c33109c6087c509449392fa1e241ec860709262732303c3311341170622389e0837b082c6448507068606f4680829904b2266c6a08f18888f082c2e383b70c350986130890513760cb44f043fb864e2512130c20d1d52111c130820b1666129c1c08dd9137223ac4c489ab1b06258a130c20b0b82181c105857d07f61814769826113f6159c2b085651d3207d42d78c07171109863028ed307f6082c2be85c1194e020c04980c3018e09544f7819d19aa0154218862b0b5e0acc1308e6517120cb44cf462b97ea07d22f8c20b0be1181e7af81e6888f082c22385f19e522cba223c20b0a3e12ec2f885c10416095420b81e71912141c1a181bd0126007422382991a82096478c460580be31ea1fdc1251b260fea2f8c0c303cd176e59381f48a47067c29144d19ace25d41ec8a12891b123447088d70706239a250c20b02860374584448d891a35bc1c28982891b25444ae42279ace30e42e0820b044e2ccc6028b2f0ab6078c06180c71ebe09540ce89dd11fe123458181c900a60ae4557448d8942082c1138c05076e2ccc61c848c844f083411388fe891b0b64196898312ba26b46a789a4844f3aa4246820b03ce0edc2e08f5f044e277416c878518720cb44c1895d108626946b9860718fa296a246cea90416079c25385c10416030c12a8d51018e2a5220cc419134911c610f8784883315bc332862b04e210fc2a78d04882f095461b825087a30f341e7871a8787189c31c8b531c7238f21a6c09108310d1e43b82731109008e01186a0868707fc3838c8903c2024c1a142e98c1207ba16dc83f10510b663aa83d107b21db2149c58f0ca62362046c02f00561ab2011c08d004508163138609087e153c1a74023804622e2086c08f03fd03e61098d2101020812011c023011b01ec16c4077805e00ac0ca4023804601dc35b808d01f204344fa89430aea01ec166888f07b21caa086c07b0aea01dc01186b7011a03e40868e1312860b3427487a681f303e401183e7011e28dc149410d87be0e84280810d0b8633ec11781410b760fbc17484711d71023603b80230d6e15d403d858b011a03e438381ff0102024c041892717da1814135827f1a3a078414280c101920b6c307810d097e08bc2c785830ca22e84304832f111e252c1a783930e190b6e2ba858b1c2612d42c686510c120a9c44741ff8a1207940ff856519450a9e040809301061e541a841ff8e0e07945b285651ba907be10987211a4103e603b802300f622b42ba858f0ca21adc447856b08460ccc5e2408d87ce023c51b8293011e00b42ba80ff187a05e40f781ff09c602342c786510c7203e20ffc8a111560e4426841ef910e362467640f98846262c676408d8a12227419989ae804701dc011808d03de03e40ff87c10aea01ec3f841ef874204e41f08169811e291c08580171e7103e601180770f62023407c89431bbe01ec701821681f3) (q (ReplayFast.packedGroup 6 0x181c20182808c1f1d643b28ccf0ee1100e303840301c2392c423460792aa3a6c4b043b1879e0ec22fec5050aca35ac68e45db92920f6c3c445cf8ada19822e0c77d1d8e21421e2c77d132624ec1e287f28aa720bc4aa896f12d2170473881d30bde154a2e0c82f12ea345c3e8453b82da0bca1e8c2250f4a1ca4404887f11320f447b688b6899b143c266450b911a0a0620188a280eb13d4277894480df005403a806f06f10216140808489bb19545d342838d3a0a0a26ac89b070e223a243c54b049d0efe1df8bd10666253221fc56b087e17f42438491109616b40e98229159d10fe2b582170c960b34311854b0ae220ac21f82731041121e39b8491090e229a023c01f008d1346288842f1c3912863448683083232ea246cbb71c5911fe01189cc850724d427a87ec844b089414187a4860b15b477b4283844a0c120a9c50105063af206cc42902a60362223c9e119ba2734223880088e3086c30185ad0be617bc6d9446583a6202a223ce33117d10d6636849d06de173c66e41cf839e19ac26c4419879e31b217bc21d05ed0d0e27a8742849b073c126801306850e5e01188010046277c45f8d1710bd0a5614a867487072ec415f8bac86ff28c460c8e4c808f1044023804f18ad0dae02f8d9485ef086c3d242698ace09a2130c26105ee27220b9c435171a05ca1b3c8a5045221221a1c435048d0cb610d89b2861f13540ba430584461c2217bc4eb09e22512179cf0103210ad61e583cf0eb10ac610b884c855b33741c9849c855326ec4d08949143a25f213ac49111d906f65e781bc844b0894110872884c313b4275893284ab169433141c39a3a2e340e1424f8ada367a126c2b517d6073c02f8cca848f13dc6bc84d8846f31846bc8ad483eb0c142dd41c38aca05cc68e41ab934226ec4be8383035506ee4bd8391137106ae4ef894912fa33a44e6417385da288a09fc13f09de13b427587bc827f04fc3f484f5126104fe27884f30f8504564dd83ed1341030e38587ff1d6a1fb2052c4ff089d0036130800c808b18f40f3819700322fea021c66b183900364f6820b001a15840f0400d801a050c022800d0416010c1d080a4808b00341058215001a050c0228adb038606ec00685c70416010c12883a101b6183c5134045801a171c10581e703c2030c5f1804504aa040c0cb84fd0229030e105800d042a082c00685c7048e2c2400640b1872e334a006c20b13de0032032c5b30b62169407e8ee705e500360218c391d5202c4105813f01861714280817304ea095412781170356073c03281f5001a15120fac5c50a910196032830e82e7082c0f380c3037e37d40b9813f039e2b6c058820b03c205f418741738416079c061820b037e04fc0588df500860abc1588583037e2b6c0dd81e10ace05f456285d305ed030e09f80b1041601140d581e7097e073c56d820b03c215940be8f11012604f40fd817301863caa0d5cadb0416079c09f8043055e082c37381e0827f04fc10581ab03c2010c2c1856703ea0ab40f341f5841215942e2825504a214dc31541ab8162082c0f0820908fe13020b9c30d061e16d428484fb088e293a058cea9008630e40588045841601140f040b18416079c058813f841607842b3855b02e62a52058c13f0416024c0f081d70c7207840eb85650ace024c04180430b060abc19684c1055a09340fa80b103563d6c1548236855b030c055837a8163160c42280d9164e0ab40588374865b0abc104413f808630e4754813e85b33afc0f041a38b0610c423d413f834604fc6b385c50416010c1f48af1181604f414b853b03f60dac1b382d91529068e09f8d670b8a0fa45788c0b027a0a5c29d850a82fb124c74e413f9d52171410582551ace093c08b82370356151427f82970416171412a824f022e08dc0d581a31ace079c2e2854509fe04fc6ac8049018604f4558817d0f550bfe28f8aa085f707942b28aea85b3066c2a342c387e20fbc616429d84ae11920fdc29d058607ea0bec2bf154e2aa40be8a768583169421782fe855b160c2ed837e853b07ec15f8abe84eb14042a486a70a89092e008829c84572b04321422786b616e4227404393da010a106cea9046d07ee55e82c1159506f648088cd065623a2021cd67008506de2888d971022174a0ccc5110b31063e27f8dd2823b05242318e9e822b2c6c12a81031d32063a06ccbcb18c2282a021c261008501e62e98e9f0979010e06c85c50416010c754807913f60954022c1d70ce5010e105804301b217145b88ea913f6329c0ec81d701262b6c7618045027e050c09885151a5a0fa2022c5c509ee340c12a85370d36011206ccea90086082c4fd8ca703ae047406c8d4d06da19ea06cc043023a130410584bf01b23aa408a84a111a22e8a08ec20d022b329c058820b14fd03662d7846118e1011626d84dd006214b2021c20b0686010c10580451d5207840eb80d900f304fc10581e103ae01e40498ea915b63b0c2b28e430ab634c42b085670c8211dc10482ad1ec23bbc371847281b31714339825480f3082c2e281e30ab634c403c813102860eec06c4079841601e4128404384160d0c10581150086085446883bb1561010e10580451d52079c0f081d90ac2045429d8c0b037a010c0fd80da8087082c0f381e103b23aa42b080450a76302c0de8093038606fc021819903ae) (ReplayFast.packedGroup 6 0x238a090cc6d0241066618a80d907b20d24197854f0aa215a42c181eb08b21a2206cc49d01b105466e5858f0ca2196c2f486090bf2162c21a875701b204841ec815082431c2c471872a81b31f4c471888e80973c0c56d80228067012c01980d90332048403d419981860a0c0c381991ace1bc20ccc2cd0a9615d412781550f21061e14184cf129e0ac206cc023024203641e38ad30de103664a180d8824311f46cc84a30932127c05e84d11395036614182cd0a9615d4413880b0e2e21342208790813311f46a6807a8067012c04c8033001a27ec653820b074a159c2ad81d703b21dd431a8b370546320c1bd85b50156105a061c21d043e1c2a019c6f10ad6250c0118bcb1a9a09ac23e80c3104e202c38b8791006606bc46484f505c616b450585dd030d030e2ba82cd03a61a0c11484f511010266025809715822b4a044c4f70331012e044848f018607640eb85650ace1e244a488010bb600cc06c89cd051215b4090897d04e6084c65380990102012c04982a903562b94630860d048e19a44f04213845e33745718b3516d904864e6856d1292200427a8789091e359c04b8cdd117e2b746da89ba81b302244a4880109ea176c4d0848f0186075c2b280d912fa15bc0908ca70132020435189ba82431e244a48801006613d42ed822f19ba22fc65289e109fe385c227815d166a2ba206cc0c30aca159c1098295044e0d5464b4099841600340a1821516121e3420d40898242329c049800d0112030c04c85d71b3102660908ca70102036404486f105ca0a0c04c4121811203641418dcb02421bc424c86f717021de2133c47d036e0db2122c4f70a2212b479741218de2250c04c40d98112030c2b38d67012e250c56e80d9027a372c1418de309460b3206cc5670a49022606181d903ae159406c8121001a082c1818b370eea2f2c22780890b6a050c20b4121818603646e581d903ae15942ad85610ace250c11780231ac22f2c6a684f904d62cdc23e811d1e36048470b8d27038e32842c784350ca2196c30485f90de20b342f3861916de26fc34987da824309ac4a18dcb0de21d5c2c686510c9e196c2f486090bbe17e416687570de210d430c812102a30d444df889b12ce20f2090cb6112e23b6c41840d98426359c01140c3906e09140f2879d018627ec049843101b2012c1178cdd0f122524400828900662b8a06cccdd045e04842478e1701b2071c2878075149216b42f7839681871e740f2824513f6024c011843101b2008c4a18dcb0de20a0c06184f70a22174c6cb814902a212b479785a31c1d05464a18e4508fa0262061c6f10506250c6e5856b0186180c13385f3050103662d28bcb09f23534757811d1a820d4c06c8c6108be38ac0a842e5905a15e42678b691a89030e2b585910ca2030c30142dd8a22174c6cb814906fa11d2061c5ab043a030a144c9cd02aa2002140c4d511c60a22133c36f1b161272124ce9f18e205bc02f8b90848b27ec3ce82dd049207940408589048a0a04049826685bb09240f280810b12025c1a089fb05030fcc11780230ff2337408a8a5f050109264fd824903ca16243ce82450126099c011847f05fa1372133c5a50a5a099a122c1e50b1212e44de84cd0b4a1da4049852d0ad236fc1bf81e1027e250c06480c50b4e2b2c16e8447087e0912124c9fb04910ad62598e18849307942c48943012e0d0401184cd07a20ad43fc83c50b8613fc315856f05ca092433084b315f90d062d2840285fb39c417e841e84cf15a41a08dbf04ce091a331c16d11e1100e27c8429080518a628286290895198627f84b31aad192636e841c8c870e6c6474641844636d231dc42f1a4d186631d88e30c3118ee37e86fb0dfe309c37c450f9e2a22ec78a850e8c6b020c04980148c5335c425f46198e321c7438f8c270e3511e66bf85fd04fe11e22f5ccfd1c19179e2f3891109ea1f3a2f3c4ef09da1eda2f0c21b0bcd17061d684bf1605074e2ba81d30d3d15e610e86f48a1f06c43d2442389523ba2181caf309520c0a184c155049d07ce10581f285fb0bf44288715104a12140708be70c690bf6211856f0612181c28781d305fa18a445985eb0b810bf60e9856f084a2f1431485e10c323b6c17e87288a1f1d2449d860f10fd1336011894102420c241e28e710ade107c2bc84250a1e20ec38a885b099a2092287c1d30a1e12244f045798c0e24ec2bc89d48a1f1094324850f13c118e6775815c8c3b26344b4457b82ce1b0a2bcc8b31dae17021e2c3c5111914965918ec086170c2c3284309861220ec2bb8850861315e42bd89928113329c040808884273c0c14a8bca8113376404482130d6a1f24277821d0a49084e03d856b1bb2163432886530c12187410983088c3b084c68a460b89f2057408e8d6c8a4b0b342928e0e883f008c42b88b70c721e0a1e2c61d0eb10b963a487650efa1c543c18e7105ca15dc30542498c56187412481d30c72345c20f83c484932054412883b10ae09b41c282488c73183c4e8462b8f1e1fcc30787088c472f5c56e461d905e25bc307c0e112b5182e212863a80eb01d43e284ed0ff9011e20880471c5d181e10d821f0e51154e6ad84e51ac5142e0f283e703b2070c01e841089bb154c44642818502086c26e42818dde192c2d682810ccd1376377850b0e51100e26e844e8503182c30e85ef0c1e))) (q (q (ReplayFast.packedGroup 6 0x25ec0dd85e310b907be06185c502fe06fc69a81ef0a71030e12780c305cb152c2ba879110921c5c2bc84f307aa0c22061cd6701860b92179c2cd07961d6c79a896285cb093c6ec858f0ca2162c2b682cd1b921f4c33c85e30f210b0628683c2855b0f7c5d242a989e60b32153c20b15d9093e07b884f001907be28981f28367086c1a241ad936223b44b841878a222a2a090c271024105862568a1481ef011407b893500672bbc07b8045030e00cc03681610ad622b43bc82ad1355061e036804501ee0da2019c03300da0aa2019caef01ee01144a7804501ee0584019898f0562362c40984f70b4a19dc4b5416195de13b401982a702c203dc0228779109a263c4d5812b07162f220b0c06d01ee008c2d284e1008a21344e586970cee270437b857b0ba500ce03682a9054e07bc57780f7008a061c01981610f6237920c3c04501ee145c019816180da011407b84fd06d21a140d981ad08de06445228149056211f40b040338b16061c0058032830f011407b818683df093c53c824f0b160114172847d1b3210bc0f78266849f2bbc12784f50b520a9c07b806d008a0b04342822f05ca0bcc2fa8653109a281c5ee42f3847a06b42378163148a2a32172c04500da03dc15385a9049e1de4342884d1bae26aa160c0f7008a1fb2127caef09da138407b8045049e0b044e5847d0b863cbc49c85131cd10b06005858b0065093e2d482a701ee01b4022824f109a15d42c7868506150ab63428db4849f138407b80450e221c8c12742a995de008a153c06d008a03dc456429584e60d3a07bcaef01ed0a262178ea6850713c4139828281ef03dc10d80f700da0d1207bc28901ee126441385750b1e194432d85e90bf21b34413806d0046162c14a428981ee01b444040f785120f6c07b849900da008c2c587170aea163c328865b0bd217e4340829580660a4e27e8db2851313c424c828304d609cc10b8831059a372c04b864281ef0f3427880f700da202a141c56b0526152c2644281872a2d1210cc0e10431093e1a18700840b02041024247890a115a121c60108a1089e25684d083a70ce42f2412f87c204ba0c0c0530601041e27884eb128d01b60c0804500da11f46cc807b102614442a0406d93da359c03641039d561dca036c1030486089c6f18ea9008a329c040806d03a6209c4958947020e1d2a0e9c4f103a609cc0dd87fb040a19442624243844e378c7548045109a1de44e589ab12d6041e2ba8e5507222e02081c181020e082c65381031a0501b6036822d8aea20c2113c00d161208541da819d041a04942c0421584160852109c48705990606754818083df0aac10482c083a723b4686857510910726139826f11b5069e155839d0f410666139844483032b6c2c58ca7011e00ca093c0a7034d047621484f909be3d3474f40d98302072204dce8111f60c9204ac09507160e544724095812a23aa04cc3e50006026c2084095871a2622043c143083502162548e1e80d70f7403581f100520eac04a83628097170c61288f6808b012c06c801d14aa012c383801d03322a4c043880d1d2e2cdc02283810b162bea022c01d0096008c3d98167101a141c04c85930ca217a430481ef024d007602587070132011470b801d0aca07543ba8a93052a02142c5800d044e08a41c981d3102d02160228e17003a075470880990b1a1944304804b0e0e159454982950eea003428381ef04510076025804503ca00740f08213009601140f2801d1c2e18dc0428aef023a08a41c9881711f21a5c4384229911e25c434b8830803b00340838cbf14fa007208ec1e1023a084e1018022823b012c0f081e501322f2c2c986510bd21824042821304fe080c6a6842903ca1c1c08e8ed10c69084e01085070de20bcc57782a702ce049a042cbcb0042141c38383150a760212022c04b0e0e01145498565085610b40d5c63503c90116025804501b3003410583ac80db1bc448a875b12f6087c749404580962bbc0118d4d08520364254811d0c02141c2c5822f00da084c0d5822703be0114556421380da012c57580d90b161c1c011811d035611e40ef822f0096180404c85930ca218243788b75054e12720d5c5a50106008457587071da218d4630865508be31c2036c58b0096180457580d909522d2c0d58227045e07fc0f285070e0e0b3c73087570426007c7ad819500da24e451e85ca844f0ab431642138de21d5c73083810ace15ac74e8d8507d6084c1c9862d102e08b42f64213922a223c4bd849d09da32920d5c0990096164c32885e91696008c0ff81e50c02141c0d5801b003e3d6c0ca806d184a07340b3804f147a29bc3958bd50e2d06ae2c986510c1217a413582f302ce348409340d980962bac28387070b1618a425f85c1051a09ec1018b6505e618d40b680228097162c06c8a55011e149c105804b03ca008c74b81990ace15842ad81d91796353427c850b166e06ac78d84bf0492146c5c841ab91a600e20ccc565085610b412140d995de03620a8c88f0fa61d6c49b896281b3012c2c580330a0a036400682850416320a090c3931a41036604c858b009600cc18a8023179609ac14280d91062205c1c98bab0b25036604c858b009600cc18a802317960a14135815102e617f421485a50aea163c32886570c9e196c30486330bbe17e406c812103320e4c3da88711e6e) (ReplayFast.packedGroup 6 0x80c4e68cdd13b210842e8885e853f07840ea85c3082616e414f854908c607ec54a429f83f6170c52b8cfb0a6e34f404382df05c2287c12b849316060a7a0fdc0bf0829010e2e18a5719f6105402180bf057a0a5c19e81fa817f02fc06581e680870af41a585c3082616e420a8e1706b60d440218e1886b701a40f880cb19050d46258834f0d4e0d441aac2bd001a0754117835399ba2aca1a8c1e1018207921a7c2bd089e2b0c2158d328697170c20983e119f603da0fdc2bd06960a5c0fd434b857a0a5c25e846115850cf60fd8ac3061e34cc687857f067a02d41bc4007800e0d2c1a8834f01f90d462d2892d13e50d3e006822e869718f401480530c7e019218ac3a706290d262778e3e83b715f40ed43458afa0d0e2558d3085db159c62042e580d228e2152c4ff089e28ec2a2428784423782114c2a5041102260448a550241011e1f28e6f0faa0cec02341c58a6a14c2090c16f0045022609081c504520b74044842f0b0a169452e40898b0a10bc3688511066e0d0c0444229885e1b442888d970ba613dc17682870686279411484ad05c908a65fc8228868710bc2d2846706850a1e6cb82ed085e144436885a5050e10cc1a1c03b196d048609085d30a220d060a484731c8d048621c802d02410b962ac83370c7504862178d970a22174c0a484ad05ca13dc1f2809d16e2041461e80cf0c761b842ac812106c10b961f2837d08f61564521835b0cda348a124c2e504910b7625684d70b0a0b7219fcc99131d093e198824e865f108c0064319850a00e2186c5af1d020c32160c5c307be14046aa854508fa0b0218ac57f0b410c3e2308cee861730f45418a5086130c240da81b10f2d0c263e781af11150c066a884630a89092e001824a84ab0f7c12a423b84760c9c19487e0847727c43e141dd864608ea04fcc490b0e075419b8b67013e314409341db894e1672053c28d04f6029c59b415b85fa141c5e58a40824f158c2ae842b0b0e076c0938014814f029c0ee866f02b50bf62838dd283bb161c0ee425b98c636841fe41578bee055c25482ab1b5a368c12d8b36829b13fc42a845d029a056a11bc42909fe31fc6bb844f002208da179c16717c90bae21283b885cb2804269830f1cf50aa62778d071c7d0a2625680888327389c0c942878b0a174c4f2859a83bb077419f426589f6014c1758d2884bf27e414d835e84a32524139897c8393072472c41818b8606042a241bd837a26dc1fd8900849f15b462e424d96aa0c62076c0ed193502266cb85af0111091e4018ce084531694144421989fa38046f3828b0ac6198c5eb40998b4a3c7a01dc03b013107162d282651b2d070e28a8d34837309c413788728347016c02e8528805b02540e181a307ce05bc01185a50dca00c41768f1d0a66119c0dc802c836f11dc21781b6838705bc04a802307ce1b4c047850a836710bc4018e1c807b0f9c01e8286834702540d980ff034506ce0d1816f00462c1c04a81391a4a06b60e18e46834705bc01184fb0b4a02542c5886882df27b404a415398ca09420a8c5010b8a30aa090c66d13461b7a061c1ad1279025621c80951026030c0d980950ada048435085750b1e194432d85e90bf2054c27581510c05054e3c38e4a82430254061880b0aea04820a8c4191909048645e872b09d60f3c2634095893203dc061802309f6169421c815116f6048450c85110ba634b4233816702d6054c05e816f012a0e5436186a0812b162c42486c3012a1adc167416f83661cac452846504322f7a0a9c4ad08d606aa090ce110b1e194406180230b4a03dc5bd812102a61a8470882d682a703dc061856d116a1cac45284211016185c7088e9b178a226c1998a170451048606180f71c22163c32b86330ca2182421c80bd02420b5c3504121916a202c678812111361adc11441518b1603dc061802309f605440b78511085e174c1228227095a05242a18473184a32740f0822f03ca00d40a980c904d6168c21a8bbc82df05bc708858f0ca2189c06187470346284434641a3916a33443d3416f818603dc156802282a3030c01180f702a2174c0a4816f0346250c0b382e50e8e163c32885e917aa37243c841a38186250c0618df10f4e0b94154416f8ba6365c217851109f628642d283df0b862bdc2a2816f185e07140258005001e075c6ba825f034639ca0a8ce110b1e194431386090cae18cc12682470cb617e4127815105fa1fd20a8c7470c12030c07b8a110f6a0484678830902a1093e708858f0ca2189c30486570c66093c123ce11018603dc123830b06020bca185c7930f3e0484678879706131adc3ed424d8872162c25e80f70186008c27d8abb1aaa2c544a180bd045e093463186bd183a2adc1c084a08603334438142fd8efe24dc4d842f389e6334443587251656227a127c7911c22163c32d85f90ca2189c6688c930e2604ac4204247900e33443c541ef884234ea081c4bd1575030e24c80f7001a030c2a685751b96285c3878831109e1fec2c986510c1207bc1a540c39ace093c2c786510186139417985ab020506ee4fd86e7194d030e6b3858f0cae18cc328824f018600340dd878510b218941238eb513b9091e69a8a150a1a12b412389d28377093c0dd85a90b56163c32881038ada040c75586090eb633e40f7c081194d06ee2c78651049e07bc179856d09d6)) (q (ReplayFast.packedGroup 6 0x2892002c043002e012c013841500ce129402a8021000a13fc1d0809a80ab008402580170086058c187402780960154013806700fa2a642528c7f0b2901f60338055009612942e184ff0a8a05ec0138a9880ab005c02183dd1ae9012e010804b0756019c03e404b802e010c20a4027802e010c20a80c701a2079a010c0170086106a00bc067000a39042e180210096049407e80170816340200bc0170096001425281a309fe170c2a280170096129400281a300b6009c2598cbd010e019c2e1899d07ba05345bf404b804e005c25284b3197a015404383eb00ce00147398e4f008a027c1ee840b1ce2012c5e68ac9057e07c45e3409f804e393c0108d3507fa017c2e18067000a390411980fd1a01012e4ec88fd05d6233200bc027002e13fc2e1804b0042001427f85c300ba3ba432640558962009c00b800509fe170c0258e170346370a010c00500aa009c27f85c304b60084252809f0346151204fce4f0a890086013805504b6008202ac0fb004e005c7398a0f0b86010c639404b9ce63032013c017004e0b0c025402780aa005c01380871c2e011400285c3008602c40338c7f02e23aec0ae817b130e2dca02ac4ff0b86001470b83ef0c9a12cc246805503e200a422783a100321594492896480ab170c27f854500ce00147208e1707de14a40d480e302ba193425981ab00aa102c0e24055896613fc1a7866b1531009e1f783f1000a13fc2e18a6d004e337c246402787de0fc453684ff0b8601840c881a50a89005e383800500aa009c00684ff0b863a9470b80170a89009e00284ff09663cbc0138e21002d015602c805507f9021e043850d09fe170c2a2850d017e003435c40878a1a019c27f85c3010e039c29f80af018a035425284ff0602066c04f814c81ab02bc0ed40c58a1a170c27f853f094a02fc65e80af008a039c6e1890513422bc41ee840b12fa0e145d140af8a1a021c02280e70266370c2e184ff0a7e129405f83eb0086241405789a1018a102c57840c593b2241420e83dd12fa062c1c282e90c2102be02185c30162170c27f853f017e02bc0628695054902be1f8820319ce129406a8a0d015e0d540f240d580860e84101806712ca035404981df1aee33746758ab282f7066c0a641338a1a03ee05f800c81cf143405f8067000a390427f85c301fa04940068d9c817f13fc2598f2e810f170c28684ff0a89019e021848300ce0ecc10780fa80cf039c021848307be001427f85c31c2e16ec661855f0aba15840c180870636019a021c04303fa12c42e180578aae34ba021c143026600142e1817b00ae0f7c207840d008613fc29f84b3017e011470b8d9d120a2ab40e780b50182079475f809b81360ae202bc4ff00ae033406789ef07ed015e2e184ff02f6385c02281430266104c6ce86f30c8e12cc48281cf063e015a0e7c38305ca2aca0bdc045028604765778cdc813727ac192809b0916113a02bceb71452098c227401d8aee268200bc05700b214a2002c5c304aa047400e86610b862b642148da90572005c00284ff15ea113c00d8a98802f00742d2817b002e073c27f8196839f05ec00e8661005201a42e18b0d046d06ae022890482f7007433085c315b204742148da9057213fc5d283dd18fe2bd454c404b8cc20032010c4ff1aad00760bd811d0b4a13fc2cb81ab096212cc00685af0096000c00e8bcb004207945c881d500ba18140548cdd1641012e0d584b3001a13fc2d2817b0852170c227825905320f7468083ab009506ae0bd842909fe112418e8f2e82f731c429b8d4c823b2bbc2148e1709fe113c46981cf001a057402289d9089616942cb86770356047463f824905220d540bd41ab9c2e10a4469800d02ba011466e822f09fe113c0e781e103ca0314559417b90de1ce4307881482c70e8420a415d89620e7a033c501062634a40338b8a82af22fc4dd812b0f11052e2b686671b1e183458240f9866603e2093c5bd1a1d029e31c81da810b021415a827b008a0e8c469842d0aca1bcc0d54085810a009c6d54085810a35341d182c4810b353401380850a3e029a042cd4d010a009c0e38e050a461afc55040a795562b340b18a8e810b0e8c013850706222bac2138f53008a353464582fe804f0e8c02282d1004e00bc01586db001600ac0178d0902f61a2a013c027010a0a3413d80c516c9021601380c516c5009e0ed8027074a021416480a702ae257a053c027010a052c053815c810b1134042842d024e0572168c2b511a60b2414682d10aca31e416f8f4117d90b7e15a82d111a60b2463c84ff008a0e8c017802b0016065434580b905e1004610580110012003c76142c5808a322a00bca450a42005a0edc1db03cd0a7e16285ae83b72a540568b1881f713fc2588dc301f616f419181db0c990a166b68e2283f3083c5c94165836205540b2418b870a312a0c1c55d15d616940c18d5d0ac215742aa855f0a0e021c142829113d1060e2ae8dd50b4a0434283819519b611b40c18a3b01fa062c0fc89e283f70f74173419f94923bc2043c44f0b6215a2021c5c30826010c043819f0f02311c006887107c21cec40b860f11f1067e043804306962412043c1fb082a0a7c0438537033e33dc16f82e1064210542e1841307c233ec22d8d3d0b7216046598194810f0a7c1a585c3082616e428685490cc211f425b84ad010e) (ReplayFast.packedGroup 6 0xe9c18a81270975041e1078ec48203083c05340fd8416029a07ac07701ea045404b80fc81eb038403b8d67012e29e466e822f01fa0fcc5a640c3843e052a05cc21d055102d60d48000815f16fc1db80ae816705d404cc1d703c9022628285a5189a21a201dc4390b1602cc01d813d064e10e4059858b02de048404480b5012a00b400086d7002a29c409e8497007613c4135869909fa20cc2c786510cb617a42fc8099113e36cc42040998b1605bc0908089016a02541f280b90131022601d84f10036025405a80b3005a030c3d6826f0d321f74044823a818700ec00d80b3064e1ed201dc01b005a1f1c05984390b1604f404a80b5007602542c580b3016a05bc01684390002048436b801514e2030c1ca866d134613f4630852d09b2137c286816701ea07bc44081010d862082080c0b5012a0f94090809902de162c05c40f590ea1b0c40d401586760ce4009803b0029030e0b780b5092e00b421c858b000220cc2c786570c66245c40e8cf102de025409080b5005a162c1f28099124602e604485c8816b00b405a892b005a02d44b180b30bb2397421c84f1017a125c09240b58172030c059802d119e02e413884970722164c32880b50cb617e472e8cf30bd21384016801b0f8e36cc41340b9816a02cc01680b911820e5401682bb103102e605c80b3087202f205cc0b51cba086c14040b5816600b40b780b501ea00b40b78881087223b424b80bc816b02cc0b7858b096a39740168877068e258c43384f1092e33ca059c0b301720404016816f110205bc05a888e817300b409080b9012904060b78047016600b4090809500361e6443a86ab0432224444180c3893223b2059c095016600b409080b98172008404a40b98dae0862059c499016502d62b98a87070e30c2059c04704363974016856b1b96163c3288609020209347588827122a247c66083310875011e0908047016602d406180b9044e041c424883104ea2172083c21b0872204c2ba8e5d020313c416640c38242006c6d389a90ca2196c13985e90bf21f4c1498830817302d401684391b32030a05ac2a1012902ce04a8c3d008e04840b788a5111e23b42408491116a089c45e404782de00b44408095054200b40238e11104e24f416b8da6808f0484113802d020e086c72e802d0932085c413401b803600ae577802c8037006c0b1801b0056011c059893d07a602d40898650816b2b9c61e89948167006c044801b0872204c059826b016a19443138b16816b164c2c78381188a29546e540b39c1a006a023c02b003624ac4d8808913720ca461d88ea8057006c3978df6804302741d78046803700840bc88a9016605e45778095024200ac05c801b0a22174c0a48e470ab60a2423940b395de397427984390b16048408080b3023200ac2178267016904660b7858b044212d40908e5d09e605e421c802d005610bc09e8267037233cc3b3410182de006c01680b9044222940b78881092223b444740b98922397427980b582aa084a059c121044e00ae0b78e5d09e600b401581550932084a015c4f3044200ac0aa8c58805710e444f888910f62824476401b82de3974279817909320554016821304422f6c45088ed10f9002657780948003025c1cd86cb001230f403b8a79066e323c4d1801b0202039400080b30055000603b8c8f134630f419b8a7900121b2c00d810101ca0004059c36b1df203dc66e85cb08021dc2000c077191e268c19b8a79187a0024365801b0202039400080b3017202d408c82570536069407b8a6d037904661178a6f18da2aca059cc8f172201dc19b8c3d00121b2c00d81010002046446580b305aa069412f8257155d046603b8c8f134630f40728a790d1e064c6368b3d173a0ef45cc410180ba028c015c377053a0de200dcc8f0d9601dc610801b02460464585401b80ee1b2c19b835d191e04042dc866d00120fe4501831f003631e426c8a4080371b2c1fc831f14f20dac5018c21187a051c03b8c8f1346039419b835d020216cc2dc800906e600ac14d801b01ee0d4a015c25d0caa1364011802b01722414011835480571a3c39c8749064e1dc2004c097187a2914015807714f20cdc365839b0c86068c004866d003e308400a82571b0a04f425e8c1c835301dc00641a587360cdc7988a4283470c2c321419d937a0c1203bc33700ee3b02009c01309fa10dc0ce419b805e066a0cec16d033501de5698279066e310c2dc835900ee304a0c9c63f0c0a08bc66a8a5119c6064a0cdc4db05de137a042c4a9010906462a98941021a1fda0c5c9571341039e5a4854f01cd002600489a280f3130425e851100f105060a08b0c81b30854584819d01b105ee04b8d671696008a0b8ca5513da008a0b1ca790129016602c843103b9057648181b11c91053607085e08013003c004827d049503b60768408828b13c41eb8273040a0792099c017132d04961c98cf281fb0ea479140fb88c60a1207cc3df04c9039e1eb8294809317ac02440e383d200b200ec571003901ce1e5807281ab146c36740d38b8e0512068c2d3052103162db81f2817f29541e040b18796034a003c5a5000e0bd2057c20f0c35027e0db836c813729540164087894e2b5a03ec22f03f1019e304861701f101560e38b94809712cc5104043841e149a019c2f90065009e61d80f680433aa40b740178962)))) (q (q (q (ReplayFast.packedGroup 6 0x174c2888d97095a089c01a814908ea0cfc14f808b07e62eea00ac041002a17ec27e824500ce07340cb402b8012272c45688131caa086c29740238fda0d244e54015885e00bc028805b02d6091a005c05300c9000e0228aef02e2000c011800900f2213c07b400382f601ec00489ab12d60e442c986590c42194430b860902961de467c808101da2d2c4c7802300160e94105800316b603a43524011800a0362004caef002200cc19c856300560024090809509fa066c00a4033802210e401981251bce0252008c499007600ac577816f00e20044402407180762bbc004812109fa00ac391882680772bbc04a803b02de10e4092809b07ae1264141821b028e01c42c7409b89322bbc0b7888f043615ac0a786531e5901c6047813907c2042c328814503b204b2033c04f00e100b615b85af1b2d00864f78b7a80370f241c88066801300cc004801b005a0082004c00907fe2bbc01d400980121f9404d802180120084019ca550011008621c812507c20ed409c81688023126421c81e90aea038c092816f024200ec04a80d107c22e942c786510cb6189c2fc8033004204fc22280e501ce09cc1968011027608f2073c767061208f444740e583d2127413989c6806710e424c857501c607a4092816f00760254090858f0ca2189c2f4864f0bbe196c2fc80d109fa00cc72381d103da07a424e813709e20662068c575093207a40b78095007604842c7865b0bf2193c2ef86510c1217a431380e302aa30ec723856703b2039427e8135093a04dc6588a8701ce2fdc1c0836f01021a240688dc6826f36cc44041359c8e07442ba869e825b2c4460840e583d2391c0e8868303d503465888b5e80670ea4535400b95de002c0198143008f025407d40338016011c04a8125024e0344019881e81a3359c0664047801602544d5800b024a0e9402380d10416000c098809512d602541c880e5168203843bc4047812a08e407d400b827204dc52a800b024a011c456400b826e29540928139008e008c61e8135025a04a40b382db0aea086c0b185f50ca6002c2c74167826e29540928139008e04a433e865b0bf2086c0b1c685047d002e005847d036608c20afc1e9014d057604b80990c4504f60078c08821f04f402083e7117e023c52a810f10be037c2f0411d917e1e242b683cf02ba0f7c5d289e109d60474652415d8f1222fc0ab80e10bc22bbc42f414b95de052a0adc22f16ee0dbc1b383ed16f9053e116858e82970114092413b835e06d43e141258b1601f403c8095092e00ec09284c1005a04ec14b814b0272023c523863d157d052e0e4807c828f15d4405413b80f2025404e8079007602541f083ab196a04e4085807f082901e603c800d0046162c04f8147027603ec1f2809d187a1ebc6e583810b1e19442f4884d0db21d3209dc147001a162c011809f027621320a3c00d115901e600688ad001a008c2c5809f109a01e409dc6850aea163c32d85f911c61fb203cc21b001a162c011809f01f6023c4268685027608bc0948cd7052e25ac2c5807d072624d41368baf0af601e207dc0cd1099027e23e809e817b13e407d80bc827b04a4657412b865201f2064c5c70191049e04b8ece81a7317c5bd40d1812a22b2066c1e9012a22b434b81e9012a008c066847d01a21de407b8813085e07a42e98511157626ac095861f131e052474440d183d202544e040cd8aea07a404a858f0cb617e406683690d0a08f2066c57503d202542c786510bd2008c4e081b51396174c0b38bd4817b0524664408b81161872043c0c7019a18f4347407d81a6021c03e85bf041e0edc2cf857d11f101f6577800d10e202f4043857d0686034403e88f50ada205c48181b509d63bca03ec0bd00fa068404340d181a23972080c56d09e60a1a069c453017b2bbc080808680fb01f404385b10b723c3c481800d017a06d443840bd80fa141c0068aef0c5a23d42b6850909c202f446783cd1de102f6006887080fb01f400688710f6a13dc47f80bd11ea021c799834511f10346083808680fb003403e40bd801a16e42d880871bfe01f60e3815d15de0034043862d00f9021e0d5890515de02f2018c01f010d00be0178031144503264ce80d2814b05544e6408786220bec225842b0c69015e02b84b10be1015e25885bd014a13fc02b808714c62bf2052c4b109fe16f42a440578b7a007c02b8aeb003f007c28380a5027a06540a780d103fe03240f040d1827a141c052818f032e28ec06884b30962049c002804515de337411782cf156904f6052801f0306049c2838f5b16d6056c0e086c10a7a07d463840d1803e141c1f1828f062d029657784b30c7a007c0c1850701a214f453d80a481a3129428380d119fe3b240af40d18962007c00284b301a22a5406481fe81a328d41678a9c803f2bbc25984b1014a00e43008c7f01a214d429e8ec91eb6007c5288cb900a22b540bb40d1800a12c425980390c0231fc05280d10382294416583e91409034628380a5024e12c406884a5008a12cc01c813d1eb6294411a8cdd152d04f667f84631aa23b242a240a5814a10ac17e87070c6a17fa093c00d09662852092caef024213dc2d28aef0b2e0252091ce6d1356006c3f2406593ee019206cc0d9001904664be89bb01621e2208accf513ad00464568959111d000e001801080e3014402980708227) (ReplayFast.packedGroup 6 0x25410d865d0cbe31f4094808f0216037c725802e806308bc29080ff0396001a00bc503006100160208017019a00e41ef80050b8607dc00980a5035e00ac0048b71079601ec5f24039802601040668e5d001200ac2b78603050e17cc649814301d9005e00b8013004600ec015856f008206bc0048201006600140528188802f00ec009802b07ae005c00180410286040200bc07909fe00e400b877512e50026004804b09ea004a025c04b0075015e278803a8013012c004803b003e00f2018c0790061007e27884e70006005400f8d4c809701b402b805d0096000c2728015021e046202bc04b000613cc009404b80da00140258a7d001a2bbc020802301da0534017404b821a012c09b8319002e0544685404b8012016c02584e1011203dc02b8319024a35a4496821080971384025801509d201b403c8031002501b6004803c80b7001401e404b801200f4002804b07762344577800d012a02f41178b78801313b401d84e1011613ac00184e3002a01b402d800880db14ac09b400983fe002431a405b88520bf40b680f080b300bc105815e808b15bc015400180b2041c53c800d012a041c050800300b200342b68c3d0d6e1ec408e80e5000202d402d85ad022e17e402288e300d903c60ca830709bd0006050810701a2000404d4077812e01da050c097020e01de03c822a80eb17140a94059880e025c19b839900ea1b5453c80b700b212b40504075820e0e64622807700ea359c0714075820e01dc09d81070732311408e800301d610840938077013601d4078826b0b9d01d61cc8c45020e000c0758421024e01dc04d83371ace01d41358ec080eb110c31785f9002601040768c9280b3025c02c8399020e0cdc737811d191e09ac1ab8077024e01d46b380e3029201e405041498006067407540a18732321c2d98c8f051629e419b82ab1a6e1b5202cc399190e16cc0838337191e0a2c1ab86cb14f20b1c25c8d850f42160c47980a107f2017c2a38058828f15bc03341458266051c27881450005051e1f3803a82670f1c1f28041026600ac009856f02860a1a099c1330287295404a413382860f941e38133005602fc6724133878e0f9409981f70b722954238802e828b13d42768013026600f20a1c21b008104fe27281190029019e1e58bee80cb01940da8066827702940094137802613bc01e400180ba000209ac03307da00d2031c3c9079a018a03ec49b00f904c61c4807c825f0e3c03e412d84361912092c4b305a102f605e860a80af015c01c4123831a29ea090c48902c9047e5778094823b0f3c0114103802a01f428480eb000a170c08180030c9a143429b8455058218c208bc32700f9016e03380630c82016a062c03300821904011405d801a06fc2e2805d002a031408e811f022e299a08fc05d002a031408e813104a504760bf81c2818b017400a853902fe06fc2e285030a8a014c062405d823a0174153805f041904760b081bf0b8a140c2a284c3037e140c3a2400380062732087c003021d0466001811c814b000c05240fd8006046207ac00301e903ee001818a81ef000c0c840ed8006055a075c00313b1039e001825081cb000c30340e38006089206cc003037901d6001807481a3000c13040cd80060bda064c0030a1d02fe0018e368137000c3f5409580063372045c003040d01ee001898680f3000c3794071800620ea036c0031145019e001887e80cb000c4a24063800624a202dc0030e91011e001882e808b000c3f14041800622fa01ec00313c100ee0018948806b000c4d04033800626ea017c00310bd00ae001897c804f000c3c7402380061e2200dc00312f1005600189de8027000c40040098a0a09fc7564003808a002400189c11d66193c2ef801314aa213466680a704161a12009caef008a000c004884d01fa0332001c01501ee01140048aef00f2000c00d856707c2004c0d380eb1ca6149a00dce470035004e0228013002a0024577807900060ed405f401b802a03da001c04500260054001800915de01e400d8227027e0aac03680f71876391c72e82091cd611f4158401b802a01140048aef00f2009c0228009002a2bbc2c5808b1cba20d403c800301ee006c2e98511095a0d0200dc01500da004c0228009027e39ac7074015802601140048aef00f2000c2c581270036008c045867d0ca2195c30b85cd00561b242868d97002900ae72e82e3067e0efa011c04515de008c0048079109e304407d40238006006c06a83fd00b6047c001804515de0354217802f127e011c047812e803701140048aef00f2000c06a84fb085e00bc00985830556166428e801b07be0e740648047007a06b200dc013008a00245778079024e006c00481228037000c27d80130b0601140048aef00f20aac2cc850d044e19f432b85cd002b204c0114013808a00245778079057a000c2d28013002a049c21e802b109a26ac4b584c50ca2185c304839105f2130c004801b1a421de40708062805701140048aef00f2004c0018187139500560368013802a000c022800915de01e416e8013006a00cc342802b001220d427e842f09b20df423a847d0b1e193c2ef8009115a39fc4264035885e05240ac851d1e4900ce022800915de1a14001842f0b16366c015c50d00550056577822f008a0024342800300f216942c58127008e090402080150b92)) (q (ReplayFast.packedGroup 5 0x1404b89130756049c577802b000203e404f82b30072170c01384bd0ec100e600480c909820152016c5010b8633ec0a086b11a5100ae0158039005a005c0028001026a0fcc004809d15de02cc117807b171d00b6016803984860012016c005000204d41f98039024e005c0048173005a2ecc01ecaef045d00e627d85a5001221a201bc091027232d45af834d00fe106a00dc01b00571abc002401f800a041404e86d707ca29ac0678a65022201240278037027a315a00dc01b0076008c020802b007a001400f876f1a5603d200fc009000a000c2b6802b007a007c01c80c48083006c015803d0012000c2b6801f000a005c577822f000e1dbc062403d803600c6017800901ca034408e8005006200e653c809480630024001856d017e2fca017c009008100ae00d8023002600ec09d80090082000c2b681af0311009e2e1800507c600240008511085e035457b80d318c630bc1fe8d748037005c577802f0046002407280030ada04fc08e85d4802f002408f401186da3052004cd67000b006c004848901d6001424a8003006200f2004c009005615bc0138013002e02e400d40098036009c002800d001200e40428d7f007600441958032807300c401c4009804e004c00d8003001204840754009804e04ec001802b0ade006c00981b1002e002410e8185002a10bc17980270276000c2868017001233840738c16807b003456d830313f5009e0028ea90036001401c832f00061254013802b0076039c1eb802b000a002410589ed0186008a01cc0590009009e02280270012008c015821f007200140138023043e0474006800905c6213c019865f0c2a01e40158005001a00240588e9b010200d410581150546078c13b8268804f27b4002401b807a006c002800d00ba3aa456d81e10eea000c0e8804b01f6009c02d81ba804f0024075815f090a011c038802702aa093a02dc4ad0451012e002800d074a3aa456d8ca713f606ec1518dd1014602ac03a40319d52001200dc20b000b001401e802b0036008c01880408073038403340318446002439a85f315de0254642401b94aa010401780390062397410d8095000a023c5af80df1c9617a42f9823d00ca0f5c096801a806308bc04a8005028a002401d8031011e0024025856f03ee006c59d812a8097086c66c89c30cb900e61178095000a002400b810f006303240e3819e802f0f2c0154005806229540188005002e07dc00180e500120474333860d0056008c19980e1118e051c1d880fd00e6284c171812904d6039c1c086ec8063001400b81f700120254018811d01ca00bc2ea80228063001400b81f70062010472e80090266) (ReplayFast.packedGroup 4 0x12f40098a4b1c1a0054135821b182900760028001000e04d400880630012000c2b6809b15de007c07d80e30c9600d4309833500420d92009c007002e0044001856d0012015c0624007800e004c2e1800507ba0eac20940078022004c2e1800507ba0024577822f000e281400f8001002e007419c807f13fe2d1c1d580970c922c4c57c80f30045007665680048027004c0088005006e00c2009c01700220344004802f000615b400f80cd019204745f94011800a0004008813507e6049c1f1800915de025c48980130a12026400b822f14b22ecc5ff830d0b5e0acc6fe85c91b2e2ee402f8bc1002a132c0bb8b8e80270014000812715de00ac00880090006038c00984f3006a0074010c13100650076002800101f6004409a802b023a000c2b68603006a18440844011804e007400885090012001409383e3000200840468469007e0572013c0090079008600b836d09822ed200ec005024e009c00e806b0041007600283e30b860eac4ce8141024e004415686870a1200ac00480010302034c030851901d600740814027800a049c00083ab03a633ec4ff83e30b8626745868011055a142401580090182032c56e81fb13e61ac41fe831302460602008c02b0012038c08e8005024e000c04b8cad03f609ac013801500220eac1f1802c804f))) (q (q (ReplayFast.packedGroup 3 0x13c5878c1e800b014c02783fd00020014034804f020e18f4577800d045e105400380ad198a00241b38b1c80132bbc006822f08021274636812f01de10145ad400780d20014012804f009a2bbc06b80a9001e3d9a002c04f000a031c00381e315de02ec006822f147a2c840068aef010e31b2003c11b03b500160f38001062a308c0068aef0032031c0148c0300a60fd431c82b902b5000e1078001800a01dc008803b000613c40038023003600cc08e800901ca15b40028001006a197c30a8e9a800f001461d800300fa002400e80050002001c09a83f30022018c017800315de005c11780d917662efc28185af061e) (ReplayFast.packedGroup 2 0x44a001c001000a0e9c0218003001a002400380da80133be460d4007800a000c1b88aae800b000402181e7010603a4001800d15de08bc55683f3001a2bbc636836f06ce0fb40708b428007000c000804301ba000431e800d00a2002c00283a7000e002405682d8801300042bf8aef05da151c0ed40078002)) (q (ReplayFast.packedGroup 1 0x83c51680a7000200142578002800b02bc00040038002079c0498aef000a15fc1d38b850b6a07842b3856503ae000c1bc8375016e05f4037844f055e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24087 : (runProg 6 (evenMask 217) (s24087,get4 s24087 0) p24087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h3 h28 h40 h63 h64 h76 h82 h84 h90 h93 h94 h104 h109 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u20 := (R (R (R (R u3 Z4185 3) u63 63) u84 84) u127 127)
  have u29 := (R (R (R (R u3 Z4417 3) u63 63) u93 93) u127 127)
  have u45 := (R (R (R (R u3 Z4645 3) u63 63) u109 109) u127 127)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s24087 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5312 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1421 90),Z6100,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u40 Z2459 40),Z3665⟩,⟨⟨Z440,(R (R Z5607 u63 63) u127 127),Z440,Z440⟩,⟨Z1746,(R (R (R Z6757 u4 4) u11 11) u35 35),Z1746,Z1746⟩,Z2668,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z687,Z5705,Z687,Z687⟩,⟨(R u40 Z1937 40),Z7056,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u126 Z2812 126),Z4931⟩,⟨⟨Z1082,Z5797,Z1082,Z1082⟩,⟨Z2242,Z7634,Z2242,Z2242⟩,(R u121 Z3048 121),Z5051⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5459,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1515 62),Z6284,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2509 57),Z3762⟩,⟨⟨(R u76 Z523 76),Z5635,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1764,(R (R Z6817 u4 4) u19 19),Z1764,Z1764⟩,(R u20 Z2685 20),(R (R (R u3 Z4365 3) u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),Z5732,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2022 71),(R (R Z7258 u11 11) u35 35),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2873 u127 127),Z4984⟩,⟨⟨(R u71 Z1167 71),(R (R Z5816 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2275 76),(R (R Z7741 u28 28) u35 35),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3121 u122 122),Z5243⟩⟩,⟨⟨⟨Z293,Z5489,Z293,Z293⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6468 u35 35),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2582,Z3830⟩,⟨⟨(R u76 Z584 76),Z5653,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u40 Z1830 40),(R (R Z6863 u4 4) u35 35),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z2718 u84 84),Z4504⟩,⟨⟨(R u76 Z802 76),Z5748,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z2131 u109 109),(R Z7358 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z2926,Z5005⟩,⟨⟨Z1224,(R (R Z5856 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R u45 Z2318 45) u61 61),Z7795,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,(R u126 Z3303 126),Z5264⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),Z5587,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u65 Z1700 65),Z6592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2645,Z3874⟩,⟨⟨(R u45 (R u29 Z609 29) 45),Z5676,(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,⟨(R Z1870 u104 104),Z6937,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2772,Z4688⟩,⟨⟨(R Z969 u67 67),Z5772,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2187 u122 122),Z7483,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2960 121),Z5024⟩,⟨⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5872 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,(R u126 Z2390 126),Z3574,Z5295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5441,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z1430 76),(R Z6188 u11 11),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2477 u64 64),Z3708⟩,⟨⟨Z473,Z5612,Z473,Z473⟩,⟨Z1752,(R (R Z6780 u4 4) u19 19),Z1752,Z1752⟩,(R u20 Z2673 20),Z4244⟩,⟨⟨(R Z699 u94 94),Z5710,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1968,Z7064,Z1968,Z1968⟩,(R u126 Z2818 126),Z4935⟩,⟨⟨Z1102,(R (R Z5801 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2247,(R Z7649 u28 28),Z2247,Z2247⟩,(R Z3069 u127 127),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5467,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u29 Z1554 29),Z6316,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u121 Z2538 121),Z3778⟩,⟨⟨(R Z545 u67 67),Z5639,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1797,(R Z6831 u4 4),Z1797,Z1797⟩,Z2695,Z4432⟩,⟨⟨Z758,Z5736,Z758,Z758⟩,⟨(R u40 Z2042 40),Z7298,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R Z2877 u127 127),Z4989⟩,⟨⟨(R u71 Z1174 71),Z5841,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2279,(R Z7764 u28 28),Z2279,Z2279⟩,(R u62 Z3192 62),Z5247⟩⟩,⟨⟨⟨Z297,(R (R Z5493 u63 63) u127 127),Z297,Z297⟩,⟨Z1649,Z6497,Z1649,Z1649⟩,(R Z2607 u122 122),Z3839⟩,⟨⟨(R u76 Z588 76),Z5659,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1848,(R (R Z6868 u4 4) u35 35),Z1848,Z1848⟩,Z2726,Z4544⟩,⟨⟨(R u65 Z849 65),(R (R Z5752 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2157,Z7364,Z2157,Z2157⟩,(R Z2930 u104 104),Z5010⟩,⟨⟨(R Z1231 u84 84),Z5860,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 (R u45 Z2351 45) 62),(R Z7827 u35 35),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,(R Z3315 u127 127),Z5268⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5592,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1706,Z6692,Z1706,Z1706⟩,Z2655,Z3878⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5691,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1898,(R Z6962 u19 19),Z1898,Z1898⟩,(R u62 Z2781 62),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u29 Z1032 29),Z5777,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2220,(R Z7520 u82 82),Z2220,Z2220⟩,(R (R u121 Z2964 121) u122 122),Z5036⟩,⟨⟨Z1341,(R (R Z5980 u4 4) u19 19),Z1341,Z1341⟩,(R Z2396 u109 109),Z3591,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z1439 76),(R Z6224 u11 11),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2499,Z3718⟩,⟨⟨(R u76 Z479 76),Z5618,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1756,(R (R Z6806 u4 4) u19 19),Z1756,Z1756⟩,Z2677,Z4320⟩,⟨⟨(R Z704 u94 94),Z5714,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1973 u104 104),(R Z7128 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2852,Z4960⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z5808,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2254,Z7674,Z2254,Z2254⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5472 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6412 u19 19) u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z2547 121),Z3786⟩,⟨⟨(R u76 Z576 76),Z5644,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1808,(R (R Z6844 u4 4) u28 28),Z1808,Z1808⟩,Z2703,Z4452⟩,⟨⟨(R u76 Z790 76),Z5740,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u57 Z2086 57),(R (R Z7325 u19 19) u35 35),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2905,Z4993⟩,⟨⟨(R u20 Z1195 20),(R (R Z5846 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u76 Z2284 76),(R Z7778 u35 35),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3197 126),Z5254⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5501,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1655 u94 94),(R Z6548 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2612 u82 82) u122 122),Z3859⟩,⟨⟨(R u76 Z592 76),Z5663,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1859,Z6892,Z1859,Z1859⟩,(R Z2744 u61 61),Z4564⟩,⟨⟨(R u65 Z856 65),Z5757,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2162,Z7369,Z2162,Z2162⟩,(R u57 Z2947 57),Z5015⟩,⟨⟨Z1235,Z5864,Z1235,Z1235⟩,(R u62 Z2360 62),Z3339,Z5275⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5597 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,(R Z6715 u4 4),Z1726,Z1726⟩,Z2660,Z4064⟩,⟨⟨Z656,Z5695,Z656,Z656⟩,⟨Z1920,Z6983,Z1920,Z1920⟩,(R u62 Z2789 62),Z4724⟩,⟨⟨Z1072,(R (R Z5782 u63 63) u127 127),Z1072,Z1072⟩,⟨Z2233,(R (R Z7571 u19 19) u35 35),Z2233,Z2233⟩,(R u57 Z3020 57),Z5040⟩,⟨⟨Z1369,(R Z5996 u4 4),Z1369,Z1369⟩,Z2434,Z3614,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u29 Z1472 29) u61 61),Z6248,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,(R Z2504 u104 104),Z3737⟩,⟨⟨(R u90 Z483 90),Z5623,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1760,(R (R (R Z6811 u4 4) u19 19) u35 35),Z1760,Z1760⟩,(R u20 Z2681 20),Z4348⟩,⟨⟨(R u71 Z740 71),Z5719,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2016 71),(R (R (R Z7217 u11 11) u19 19) u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2858,Z4979⟩,⟨⟨(R u71 Z1158 71),Z5812,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2270,(R Z7735 u28 28),Z2270,Z2270⟩,Z3115,Z5238⟩⟩,⟨⟨⟨Z287,Z5478,Z287,Z287⟩,⟨Z1606,(R Z6448 u19 19),Z1606,Z1606⟩,Z2560,Z3803⟩,⟨⟨(R u76 Z580 76),(R (R Z5649 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1816 u67 67),(R (R Z6856 u4 4) u35 35),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R Z2714 u84 84),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),Z5744,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u121 Z2117 121),Z7337,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2913,Z5000⟩,⟨⟨Z1212,(R (R Z5851 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u76 Z2288 76),Z7784,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3207 126),Z5259⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5505 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1692 65),(R Z6576 u35 35),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2637 u19 19) u35 35),Z3863⟩,⟨⟨(R u76 Z596 76),Z5670,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1866 u104 104),Z6926,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2766,Z4596⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5768,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2180,(R Z7444 u28 28),Z2180,Z2180⟩,(R u121 Z2956 121),Z5019⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5868 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u62 Z2367 62),Z3515,Z5282⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1740,(R Z6725 u4 4),Z1740,Z1740⟩,Z2664,Z4096⟩,⟨⟨Z669,(R (R Z5701 u63 63) u127 127),Z669,Z669⟩,⟨Z1924,(R Z7002 u35 35),Z1924,Z1924⟩,(R u126 Z2803 126),Z4925⟩,⟨⟨Z1076,Z5786,Z1076,Z1076⟩,⟨Z2238,(R Z7601 u19 19),Z2238,Z2238⟩,(R u57 Z3033 57),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1384,Z6032,Z1384,Z1384⟩,(R (R Z2451 u109 109) u127 127),Z3619,Z5308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5431,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6108,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,Z2461,Z3672⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5608,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1749,(R Z6764 u4 4),Z1749,Z1749⟩,Z2669,Z4196⟩,⟨⟨Z689,(R (R Z5706 u63 63) u127 127),Z689,Z689⟩,⟨Z1949,(R Z7058 u28 28),Z1949,Z1949⟩,(R u126 Z2813 126),Z4932⟩,⟨⟨Z1088,Z5798,Z1088,Z1088⟩,⟨Z2243,Z7637,Z2243,Z2243⟩,(R u121 Z3058 121),Z5052⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5461,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u62 Z1516 62),Z6292,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2512 57),Z3763⟩,⟨⟨(R u76 Z526 76),Z5636,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1793,(R Z6818 u4 4),Z1793,Z1793⟩,(R u20 Z2686 20),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z5733,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2023 71),(R Z7263 u11 11),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2874,Z4985⟩,⟨⟨(R u71 Z1169 71),Z5838,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2276,(R (R Z7750 u28 28) u35 35),Z2276,Z2276⟩,(R Z3123 u122 122),Z5244⟩⟩,⟨⟨⟨Z294,Z5490,Z294,Z294⟩,⟨Z1637,Z6472,Z1637,Z1637⟩,Z2585,Z3833⟩,⟨⟨(R u76 Z585 76),Z5654,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u40 Z1835 40),(R (R Z6865 u4 4) u35 35),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2719,Z4516⟩,⟨⟨(R u76 Z803 76),(R (R Z5749 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2136,(R Z7359 u28 28),Z2136,Z2136⟩,(R Z2927 u104 104),Z5006⟩,⟨⟨Z1228,Z5857,Z1228,Z1228⟩,⟨(R (R u45 Z2319 45) u61 61),(R Z7799 u35 35),(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,(R u126 Z3304 126),Z5265⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5588,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1701 65),Z6596,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2646,Z3875⟩,⟨⟨Z626,Z5678,Z626,Z626⟩,⟨Z1871,(R Z6950 u82 82),Z1871,Z1871⟩,(R u62 Z2774 62),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u20 Z983 20),(R (R Z5773 u63 63) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2188 u122 122),(R (R Z7502 u28 28) u82 82),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2961 121),Z5026⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5964 u4 4) u11 11),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u126 Z2391 126),Z3575,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5442 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z6196 u11 11) u28 28),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2481,Z3710⟩,⟨⟨(R u90 Z476 90),Z5614,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1753,(R (R (R Z6793 u4 4) u19 19) u82 82),Z1753,Z1753⟩,Z2674,Z4248⟩,⟨⟨(R Z701 u94 94),Z5711,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1969,Z7067,Z1969,Z1969⟩,Z2821,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1105,Z5804,Z1105,Z1105⟩,⟨Z2248,(R Z7650 u28 28),Z2248,Z2248⟩,Z3071,Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5468,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1585,(R Z6392 u82 82),Z1585,Z1585⟩,(R u121 Z2541 121),Z3780⟩,⟨⟨(R u76 Z573 76),Z5640,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1799,(R Z6838 u4 4),Z1799,Z1799⟩,Z2697,Z4436⟩,⟨⟨Z774,(R (R Z5737 u63 63) u127 127),Z774,Z774⟩,⟨(R u40 Z2044 40),Z7301,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2878,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2281 76),(R Z7767 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 Z3193 62),Z5248⟩⟩,⟨⟨⟨Z298,Z5496,Z298,Z298⟩,⟨Z1652,Z6500,Z1652,Z1652⟩,(R (R Z2608 u82 82) u122 122),Z3841⟩,⟨⟨(R u76 Z589 76),Z5660,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1853,(R Z6879 u4 4),Z1853,Z1853⟩,Z2735,Z4548⟩,⟨⟨(R u65 Z851 65),Z5754,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2159,Z7366,Z2159,Z2159⟩,(R u57 Z2939 57),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1232,(R (R Z5861 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u62 (R u45 Z2354 45) 62),(R Z7828 u35 35),(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,Z3333,Z5270⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5593,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1712,Z6704,Z1712,Z1712⟩,Z2656,Z3879⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5692 u63 63) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1900,(R (R Z6964 u19 19) u35 35),Z1900,Z1900⟩,(R u62 Z2783 62),Z4712⟩,⟨⟨Z1053,(R (R Z5778 u63 63) u127 127),Z1053,Z1053⟩,⟨Z2223,(R (R Z7529 u28 28) u82 82),Z2223,Z2223⟩,(R u62 (R u57 Z2966 57) 62),Z5037⟩,⟨⟨(R (R Z1363 u19 19) u28 28),(R Z5984 u4 4),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,Z2401,Z3593,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5451,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u29 Z1461 29),(R Z6232 u11 11),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2501 u104 104),Z3719⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5619,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1757,(R (R Z6807 u4 4) u19 19),Z1757,Z1757⟩,Z2678,Z4328⟩,⟨⟨(R u71 Z733 71),Z5715,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1974 u104 104),(R Z7138 u35 35),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2854,Z4961⟩,⟨⟨(R Z1126 u94 94),Z5809,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2256,(R Z7688 u28 28),Z2256,Z2256⟩,(R (R Z3097 u28 28) u64 64),Z5235⟩⟩,⟨⟨⟨Z267,Z5474,Z267,Z267⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6416 u19 19),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2548 121),Z3789⟩,⟨⟨(R u76 Z577 76),Z5645,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1813 u67 67),(R (R Z6849 u4 4) u35 35),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2704,Z4456⟩,⟨⟨(R u76 Z791 76),Z5741,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z7330 u19 19),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,Z2908,Z4995⟩,⟨⟨Z1197,Z5847,Z1197,Z1197⟩,⟨Z2285,(R Z7779 u35 35),Z2285,Z2285⟩,(R u126 Z3198 126),Z5256⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5502 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1656 u94 94),(R Z6556 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2613,Z3860⟩,⟨⟨(R u76 Z593 76),Z5665,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1860,Z6920,Z1860,Z1860⟩,Z2758,Z4580⟩,⟨⟨(R Z859 u82 82),Z5758,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z2171,Z7384,Z2171,Z2171⟩,(R (R u57 Z2948 57) u61 61),Z5016⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5865 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u62 Z2362 62),Z3372,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5598,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1729,(R Z6716 u4 4),Z1729,Z1729⟩,Z2661,Z4072⟩,⟨⟨Z657,Z5696,Z657,Z657⟩,⟨(R Z1921 u109 109),Z6990,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u62 Z2790 62),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z1073 u93 93),Z5783,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2234,(R Z7577 u19 19),Z2234,Z2234⟩,(R u57 Z3021 57),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1373,(R (R Z6004 u4 4) u35 35),Z1373,Z1373⟩,(R (R Z2448 u109 109) u127 127),Z3615,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6256 u28 28),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R Z2505 u104 104),Z3738⟩,⟨⟨Z484,(R (R Z5624 u63 63) u127 127),Z484,Z484⟩,⟨Z1761,(R (R Z6812 u4 4) u19 19),Z1761,Z1761⟩,(R u20 Z2682 20),Z4356⟩,⟨⟨(R u71 Z742 71),Z5722,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2018 71),(R Z7227 u11 11),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863,Z4980⟩,⟨⟨(R u71 Z1161 71),(R (R Z5813 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2272 76),(R Z7737 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3118 u122 122),Z5240⟩⟩,⟨⟨⟨Z290,Z5479,Z290,Z290⟩,⟨Z1614,Z6452,Z1614,Z1614⟩,Z2566,Z3805⟩,⟨⟨(R u76 Z581 76),Z5650,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1817 u67 67),(R Z6857 u4 4),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2715 u84 84),Z4472⟩,⟨⟨Z799,Z5745,Z799,Z799⟩,⟨(R u121 Z2119 121),Z7339,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2917,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z1217,(R (R Z5852 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2289,Z7791,Z2289,Z2289⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5261⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5506,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1694 65),Z6580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2642,Z3864⟩,⟨⟨(R u76 Z597 76),(R (R Z5671 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1867 u104 104),Z6928,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2767,Z4660⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5769,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2183 u122 122),(R Z7449 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2957 121),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u121 Z1276 121),Z5869,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2368 62),Z3531,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5603,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1741,(R Z6732 u4 4),Z1741,Z1741⟩,Z2665,Z4108⟩,⟨⟨Z675,Z5702,Z675,Z675⟩,⟨(R u40 Z1925 40),Z7007,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u126 Z2806 126),Z4926⟩,⟨⟨Z1077,(R (R Z5787 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2239,(R (R Z7612 u19 19) u35 35),Z2239,Z2239⟩,(R u57 Z3034 57),Z5048⟩,⟨⟨Z1389,Z6040,Z1389,Z1389⟩,(R Z2452 u127 127),Z3620,(R (R Z5309 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1424 90),Z6112,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u40 Z2463 40),Z3677⟩,⟨⟨(R u76 Z470 76),Z5610,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1750,(R (R Z6766 u4 4) u19 19),Z1750,Z1750⟩,(R u20 Z2670 20),Z4204⟩,⟨⟨Z693,(R (R Z5707 u63 63) u127 127),Z693,Z693⟩,⟨Z1955,Z7059,Z1955,Z1955⟩,(R u126 Z2815 126),Z4933⟩,⟨⟨Z1098,Z5799,Z1098,Z1098⟩,⟨Z2244,Z7641,Z2244,Z2244⟩,(R u121 Z3059 121),(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5462,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u62 Z1520 62),(R Z6300 u19 19),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2518 57),Z3775⟩,⟨⟨(R u76 Z529 76),(R (R Z5637 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1794,(R (R Z6819 u4 4) u28 28),Z1794,Z1794⟩,Z2693,Z4424⟩,⟨⟨(R u71 Z751 71),Z5734,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2024 u104 104),Z7295,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z2875 u127 127),Z4986⟩,⟨⟨(R u71 Z1171 71),Z5839,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2277 76),(R (R Z7752 u28 28) u35 35),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 (R u121 Z3155 121) 126),Z5245⟩⟩,⟨⟨⟨Z295,Z5491,Z295,Z295⟩,⟨Z1638,Z6484,Z1638,Z1638⟩,Z2586,Z3835⟩,⟨⟨(R u76 Z586 76),Z5656,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1846,(R (R Z6866 u4 4) u35 35),Z1846,Z1846⟩,Z2722,Z4528⟩,⟨⟨Z804,Z5750,Z804,Z804⟩,⟨Z2141,(R Z7361 u28 28),Z2141,Z2141⟩,(R Z2928 u104 104),Z5008⟩,⟨⟨(R Z1229 u84 84),Z5858,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z7801 u35 35),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,(R u126 Z3305 126),Z5266⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5589,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1703 65),Z6600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2647,Z3876⟩,⟨⟨(R Z646 u93 93),(R (R Z5679 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u45 Z1879 45),(R Z6951 u82 82),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u62 Z2777 62),Z4700⟩,⟨⟨(R (R u20 (R Z992 u19 19) 20) u28 28),Z5774,(R (R u20 (R Z992 u19 19) 20) u28 28),(R (R u20 (R Z992 u19 19) 20) u28 28)⟩,⟨(R Z2210 u35 35),(R Z7510 u82 82),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u121 Z2962 121),Z5027⟩,⟨⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5968 u4 4),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,(R u126 Z2393 126),Z3579,(R (R Z5297 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5445,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1433 90),(R (R Z6208 u11 11) u35 35),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2484,Z3713⟩,⟨⟨(R u76 Z477 76),Z5615,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1754,(R (R Z6797 u4 4) u82 82),Z1754,Z1754⟩,(R u20 Z2675 20),(R (R (R u3 Z4249 3) u63 63) u127 127)⟩,⟨⟨(R Z702 u94 94),Z5712,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1971 u104 104),(R Z7072 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2825,Z4954⟩,⟨⟨Z1118,Z5805,Z1118,Z1118⟩,⟨Z2250,Z7654,Z2250,Z2250⟩,(R Z3092 u64 64),Z5219⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5470,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1600 u93 93),(R Z6404 u19 19),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2542 121),Z3782⟩,⟨⟨(R u76 Z574 76),(R (R Z5642 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1803,(R (R Z6839 u4 4) u28 28),Z1803,Z1803⟩,Z2698,Z4444⟩,⟨⟨(R u76 Z785 76),Z5738,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u40 Z2047 40),Z7303,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u40 Z2888 40),Z4991⟩,⟨⟨Z1182,Z5843,Z1182,Z1182⟩,⟨Z2282,(R Z7769 u35 35),Z2282,Z2282⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5251⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5498 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1653 u94 94),(R Z6536 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2610 u82 82) u122 122),Z3854⟩,⟨⟨(R u76 Z590 76),Z5661,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1854,(R Z6883 u4 4),Z1854,Z1854⟩,(R Z2740 u61 61),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5755,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2160,Z7367,Z2160,Z2160⟩,(R u57 Z2940 57),Z5012⟩,⟨⟨(R Z1233 u84 84),(R (R Z5862 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u62 (R u45 Z2356 45) 62),(R Z7829 u35 35),(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,Z3335,Z5273⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5595,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1723,Z6712,Z1723,Z1723⟩,Z2658,Z3881⟩,⟨⟨Z653,Z5693,Z653,Z653⟩,⟨Z1903,(R Z6972 u28 28),Z1903,Z1903⟩,(R u62 Z2786 62),Z4716⟩,⟨⟨Z1056,Z5780,Z1056,Z1056⟩,⟨Z2226,(R Z7531 u82 82),Z2226,Z2226⟩,(R u62 (R u57 Z2970 57) 62),Z5038⟩,⟨⟨(R (R Z1364 u11 11) u28 28),(R Z5988 u4 4),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u45 Z2402 45),Z3595,(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5452,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u29 Z1469 29) u61 61),Z6236,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,(R Z2502 u104 104),Z3733⟩,⟨⟨(R u76 Z481 76),Z5620,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1758,(R (R (R Z6808 u4 4) u19 19) u28 28),Z1758,Z1758⟩,(R u20 Z2679 20),Z4332⟩,⟨⟨(R u71 Z736 71),(R (R Z5716 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1975,Z7143,Z1975,Z1975⟩,Z2855,Z4964⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5810 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2259,(R Z7716 u35 35),Z2259,Z2259⟩,Z3102,Z5236⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),Z5475,(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,⟨(R Z1604 u127 127),(R (R Z6424 u19 19) u35 35),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2550 121),Z3792⟩,⟨⟨(R u76 Z578 76),(R (R Z5646 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1814 u67 67),(R Z6852 u4 4),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2706,Z4460⟩,⟨⟨(R u76 Z795 76),(R (R Z5742 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z7333 u28 28),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z2909,Z4996⟩,⟨⟨(R u20 Z1200 20),(R (R Z5849 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u76 Z2286 76),(R Z7780 u35 35),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3201 126),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5503,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1658 u94 94),(R Z6568 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2634 u35 35),Z3861⟩,⟨⟨(R u76 Z594 76),Z5666,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1864,(R Z6922 u28 28),Z1864,Z1864⟩,Z2761,Z4584⟩,⟨⟨(R u20 Z877 20),Z5759,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2173,Z7392,Z2173,Z2173⟩,(R u121 Z2954 121),Z5017⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5866,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u62 Z2364 62),Z3456,Z5278⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5599,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1735 u2 2) u33 33),(R (R Z6718 u4 4) u19 19),(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,Z2662,Z4080⟩,⟨⟨Z660,(R (R Z5697 u63 63) u127 127),Z660,Z660⟩,⟨(R Z1922 u109 109),(R Z6992 u28 28),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u62 Z2792 62),Z4922⟩,⟨⟨(R Z1074 u93 93),Z5784,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2236,(R (R Z7588 u19 19) u28 28),Z2236,Z2236⟩,(R u57 Z3022 57),Z5042⟩,⟨⟨Z1378,(R Z6008 u4 4),Z1378,Z1378⟩,(R Z2449 u109 109),Z3616,(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5457,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6268 u35 35),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2506 u104 104),Z3739⟩,⟨⟨(R u90 Z485 90),Z5632,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1762,(R (R Z6814 u4 4) u19 19),Z1762,Z1762⟩,Z2683,Z4360⟩,⟨⟨(R u71 Z745 71),Z5723,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2019 71),(R (R Z7248 u11 11) u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2864,Z4981⟩,⟨⟨(R u71 Z1163 71),Z5814,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2273,(R Z7738 u28 28),Z2273,Z2273⟩,(R Z3119 u122 122),Z5241⟩⟩,⟨⟨⟨Z291,(R (R Z5480 u63 63) u127 127),Z291,Z291⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6456 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2576,Z3806⟩,⟨⟨(R u76 Z582 76),(R (R Z5651 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1818,(R Z6859 u4 4),Z1818,Z1818⟩,(R Z2716 u84 84),Z4488⟩,⟨⟨Z800,(R (R Z5746 u63 63) u127 127),Z800,Z800⟩,⟨(R u121 Z2123 121),(R Z7353 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2922,Z5002⟩,⟨⟨Z1222,Z5854,Z1222,Z1222⟩,⟨(R u45 Z2310 45),Z7792,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 Z3301 126),Z5262⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5507 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1695 65),Z6588,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2643,Z3866⟩,⟨⟨(R u76 Z598 76),Z5673,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1868,Z6931,Z1868,Z1868⟩,Z2769,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5770,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2185 u122 122),Z7457,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z2958 121),Z5022⟩,⟨⟨(R u121 Z1277 121),(R (R Z5870 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2386 126),Z3534,Z5293⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5605,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1743,(R Z6733 u4 4),Z1743,Z1743⟩,Z2666,Z4112⟩,⟨⟨Z679,Z5703,Z679,Z679⟩,⟨(R u40 Z1928 40),Z7031,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u126 Z2807 126),Z4927⟩,⟨⟨Z1079,(R (R Z5788 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2240,(R (R Z7615 u19 19) u35 35),Z2240,Z2240⟩,(R u121 Z3046 121),Z5049⟩,⟨⟨Z1390,Z6044,Z1390,Z1390⟩,(R (R Z2453 u109 109) u127 127),Z3635,Z5310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5438,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z1426 76),(R (R Z6184 u11 11) u19 19),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u40 Z2472 40),Z3707⟩,⟨⟨(R u90 Z472 90),Z5611,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1751,(R (R Z6772 u4 4) u35 35),Z1751,Z1751⟩,Z2671,Z4240⟩,⟨⟨Z696,Z5708,Z696,Z696⟩,⟨Z1957,Z7062,Z1957,Z1957⟩,(R u126 Z2816 126),Z4934⟩,⟨⟨Z1100,Z5800,Z1100,Z1100⟩,⟨Z2245,(R Z7648 u28 28),Z2245,Z2245⟩,(R u121 Z3060 121),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5463 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1553,Z6304,Z1553,Z1553⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨Z535,Z5638,Z535,Z535⟩,⟨Z1796,(R Z6821 u4 4),Z1796,Z1796⟩,Z2694,Z4428⟩,⟨⟨Z754,Z5735,Z754,Z754⟩,⟨(R u40 Z2041 40),(R Z7297 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R Z2876 u127 127),Z4988⟩,⟨⟨(R u71 Z1172 71),Z5840,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2278 76),(R Z7756 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3191 62),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨Z296,Z5492,Z296,Z296⟩,⟨Z1640,Z6492,Z1640,Z1640⟩,Z2589,Z3837⟩,⟨⟨(R u76 Z587 76),Z5657,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1847,(R (R Z6867 u4 4) u35 35),Z1847,Z1847⟩,Z2723,Z4536⟩,⟨⟨Z808,(R (R Z5751 u63 63) u127 127),Z808,Z808⟩,⟨Z2147,(R Z7363 u35 35),Z2147,Z2147⟩,(R Z2929 u104 104),Z5009⟩,⟨⟨(R Z1230 u84 84),(R (R Z5859 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2348,(R Z7802 u35 35),Z2348,Z2348⟩,(R u126 Z3306 126),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5591,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1704 65),Z6620,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2649,Z3877⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5689,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u39 39),(R Z6957 u82 82),(R (R (R Z1894 u5 5) u33 33) u39 39),(R (R (R Z1894 u5 5) u33 33) u39 39)⟩,(R u62 Z2780 62),Z4704⟩,⟨⟨Z1023,Z5776,Z1023,Z1023⟩,⟨Z2217,(R Z7513 u82 82),Z2217,Z2217⟩,(R u121 Z2963 121),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5976 u4 4) u82 82),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,(R u126 Z2394 126),Z3589,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z6212 u11 11),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2493,Z3716⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5616 u63 63) u127 127),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1755,(R (R Z6805 u4 4) u82 82),Z1755,Z1755⟩,(R u20 Z2676 20),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),Z5713,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1972 u104 104),Z7073,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2826,Z4956⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R (R Z5806 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2253,Z7657,Z2253,Z2253⟩,(R (R Z3093 u28 28) u64 64),Z5220⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5471,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6408 u19 19),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2544 121),Z3783⟩,⟨⟨(R u76 Z575 76),Z5643,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1805,(R (R (R Z6841 u4 4) u28 28) u35 35),Z1805,Z1805⟩,Z2700,Z4448⟩,⟨⟨Z788,Z5739,Z788,Z788⟩,⟨Z2083,Z7306,Z2083,Z2083⟩,(R Z2900 u64 64),Z4992⟩,⟨⟨(R u20 Z1193 20),Z5844,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2283 76),Z7774,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3195 126),Z5252⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5500,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1654 u94 94),(R (R Z6544 u28 28) u35 35),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2611 u82 82) u122 122),Z3858⟩,⟨⟨(R u76 Z591 76),(R (R Z5662 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1858,(R Z6891 u28 28),Z1858,Z1858⟩,(R Z2741 u61 61),Z4556⟩,⟨⟨(R u65 Z854 65),Z5756,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2161,Z7368,Z2161,Z2161⟩,(R u57 Z2945 57),Z5014⟩,⟨⟨(R Z1234 u84 84),Z5863,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u62 (R u45 Z2358 45) 62),Z3337,Z5274⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5596,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1724,(R Z6713 u4 4),Z1724,Z1724⟩,Z2659,Z4056⟩,⟨⟨Z654,Z5694,Z654,Z654⟩,⟨(R Z1919 u109 109),Z6980,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 Z2787 62),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R Z1070 u93 93),Z5781,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2232,(R Z7569 u19 19),Z2232,Z2232⟩,(R u62 (R u57 Z2971 57) 62),Z5039⟩,⟨⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R Z5992 u4 4) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,Z2432,Z3596,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5453 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z6244 u19 19),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,Z2503,Z3735⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5622,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1759,(R (R Z6809 u4 4) u19 19),Z1759,Z1759⟩,Z2680,Z4344⟩,⟨⟨(R u71 Z739 71),Z5718,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1976 u104 104),(R (R Z7178 u11 11) u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2857,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z5811,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2269,Z7728,Z2269,Z2269⟩,Z3114,Z5237⟩⟩,⟨⟨⟨Z284,Z5476,Z284,Z284⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6428 u19 19),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 Z2551 121),Z3801⟩,⟨⟨(R u76 Z579 76),Z5648,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1815 u67 67),(R Z6854 u4 4),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2709,Z4464⟩,⟨⟨(R u76 Z796 76),Z5743,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z2112 121),Z7334,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2911,Z4999⟩,⟨⟨Z1210,Z5850,Z1210,Z1210⟩,⟨(R u76 Z2287 76),Z7783,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3202 126),Z5258⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5504,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1689 65),Z6572,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2635 u19 19),Z3862⟩,⟨⟨(R u76 Z595 76),Z5668,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1865 u104 104),Z6923,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2764,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z958,(R (R Z5760 u63 63) u127 127),Z958,Z958⟩,⟨Z2175,Z7394,Z2175,Z2175⟩,(R u121 Z2955 121),Z5018⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5867 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u62 Z2365 62),Z3458,Z5279⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5601,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1739,(R Z6723 u4 4),Z1739,Z1739⟩,Z2663,Z4084⟩,⟨⟨Z663,Z5700,Z663,Z663⟩,⟨(R Z1923 u109 109),(R Z6999 u28 28),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u126 Z2800 126),Z4924⟩,⟨⟨(R Z1075 u93 93),(R (R Z5785 u63 63) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2237,(R (R Z7598 u19 19) u35 35),Z2237,Z2237⟩,(R u57 Z3032 57),Z5044⟩,⟨⟨Z1379,(R Z6020 u4 4),Z1379,Z1379⟩,(R (R Z2450 u109 109) u127 127),Z3617,Z5307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6272,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2507,Z3760⟩,⟨⟨(R u90 Z486 90),Z5633,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1763,(R (R Z6816 u4 4) u19 19),Z1763,Z1763⟩,(R u20 Z2684 20),Z4364⟩,⟨⟨(R u71 Z746 71),(R (R Z5724 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2021 71),(R (R Z7253 u11 11) u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2872 u127 127),Z4982⟩,⟨⟨(R u71 Z1165 71),(R (R Z5815 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2274,(R Z7739 u28 28),Z2274,Z2274⟩,(R Z3120 u122 122),Z5242⟩⟩,⟨⟨⟨Z292,Z5488,Z292,Z292⟩,⟨(R (R Z1629 u28 28) u64 64),Z6460,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2581,Z3829⟩,⟨⟨(R u76 Z583 76),(R (R Z5652 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u40 Z1829 40),(R Z6861 u4 4),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2717 u84 84),Z4496⟩,⟨⟨(R u76 Z801 76),Z5747,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u121 Z2125 121),(R Z7354 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2925 u104 104),Z5003⟩,⟨⟨Z1223,Z5855,Z1223,Z1223⟩,⟨(R (R u45 Z2316 45) u61 61),Z7794,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,(R u126 Z3302 126),Z5263⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5508 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1698 65),Z6589,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2644,Z3873⟩,⟨⟨Z599,Z5674,Z599,Z599⟩,⟨(R Z1869 u104 104),(R Z6936 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2770,Z4684⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5771,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2186 u122 122),Z7458,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2959 121),Z5023⟩,⟨⟨(R u90 Z1317 90),(R (R Z5871 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u126 Z2388 126),Z3572,Z5294⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5606,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1744,(R (R (R Z6754 u4 4) u11 11) u28 28),Z1744,Z1744⟩,Z2667,Z4116⟩,⟨⟨Z680,(R (R Z5704 u63 63) u127 127),Z680,Z680⟩,⟨Z1934,Z7032,Z1934,Z1934⟩,(R u126 Z2809 126),Z4928⟩,⟨⟨Z1080,Z5796,Z1080,Z1080⟩,⟨Z2241,(R (R Z7617 u19 19) u35 35),Z2241,Z2241⟩,(R u121 Z3047 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1391,Z6068,Z1391,Z1391⟩,Z2454,Z3661,(R (R Z5311 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24087 ok24087)
