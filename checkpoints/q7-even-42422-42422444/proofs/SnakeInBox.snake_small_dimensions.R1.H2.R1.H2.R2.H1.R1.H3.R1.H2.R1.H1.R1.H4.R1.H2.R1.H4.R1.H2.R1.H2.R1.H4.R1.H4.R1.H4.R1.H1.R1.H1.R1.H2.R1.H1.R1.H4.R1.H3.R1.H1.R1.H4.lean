import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33426 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 9150422815860589019164) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 8412724206189379584058) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930162520133) (lf 7969687071156861091852) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11611021453) (lf 3285391) (lf 11611021453) (lf 11611021453)) (node (lf 1062946280693907620) (lf 1026922976333217832) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 8412724213885960978504) (lf 16040714443) (lf 16040714443)) (node (lf 13355938164155175485482) (lf 104465954111536) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10537312403) (lf 954857688331354156) (lf 10537312403) (lf 10537312403)) (node (lf 1396180759362289686) (lf 8043645201829859950636) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14430134423) (lf 125359358771296) (lf 14430134423) (lf 14430134423)) (lf 7986667575)) (node (node (lf 8043618172539877081226) (lf 1026940568519524363) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744825) (lf 109963377180726) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810651) (lf 1130517866820010022) (lf 1810651) (lf 1810651)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 7896161312436369653788) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 8265096213702441074752) (lf 128107668906181) (lf 128107668906181)) (node (lf 1062975421309026468) (lf 828753600833699860) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1008922871206674472) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 8634058127770183745620) (lf 15101206673) (lf 15101206673)) (node (lf 15906726061) (lf 936856486981271620) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256632915856606773254) (lf 1008906378532012043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 8486457131592242069548) (lf 12953526455) (lf 12953526455)) (node (lf 12691900403601495457864) (lf 1130493675550572552) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1153058410315186392)) (node (node (lf 6375596055) (lf 15704342535) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 8265123229802647207990) (lf 1728707) (lf 1728707)) (node (lf 105784551419033653416149022) (lf 1130525564072607792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8634058096983858167836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 119859653066816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 936849887898239002) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 1053965465221333032) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569923) (lf 8634058128869695373398) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 8560262138778398425162) (lf 958547) (lf 958547))) (node (node (lf 1777815) (lf 954868679756480523) (lf 1777815) (lf 1777815)) (node (lf 102816351084699) (lf 8634085127377715462188) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 1130514566540247052) (lf 16711885013) (lf 16711885013)) (lf 2056429)) (node (node (lf 1581213) (lf 6715389547731715719196) (lf 1581213) (lf 1581213)) (node (lf 125908377182403) (lf 126456051843126) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348696) (lf 138004280098920) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173))) (node (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 11543085096) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472298791052) (lf 8265096218100487585864) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 128108608659657) (lf 936849888703545382) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10134659219) (lf 10469212171) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8633895976193365557292) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 8412724223781565628506) (lf 119311307415701) (lf 119311307415701)) (lf 1859763)) (node (node (lf 50031738707987) (lf 1008922874092453972) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 8633913996089433210934) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (lf 3227907)) (node (node (lf 12013838499) (lf 7822239228152575868956) (lf 12013838499) (lf 12013838499)) (node (lf 15503843529) (lf 7896161328929044070458) (lf 15503843529) (lf 15503843529)) (node (lf 17248821457) (lf 882806691161735176) (lf 17248821457) (lf 17248821457)) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 125356808634426) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076773038304280612) (lf 7453250294686092181516) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11611119757) (lf 3359091) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 963875879145439272) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 125357748158536) (lf 1712209) (lf 1712209)) (node (lf 129207851638955) (lf 972878686393663536) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670547) (lf 1008900883859898412) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 8633941012189639344172) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 128657893703776) (lf 1777753) (lf 1777753)) (lf 16577781975)) (node (node (lf 10478164998020038606860) (lf 14630469643) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559289) (lf 8265096208204882935862) (lf 17248559289) (lf 17248559289)) (node (lf 15101304989) (lf 138001461362730) (lf 15101304989) (lf 15101304989)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 8486457122796149047324) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 116561118134336) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108203214782563847118798886) (lf 972881983049498644) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433739) (lf 3375485) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1008923970718318632) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8634085149367948017748) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 972891881070067792) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 12214255627) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 8043744281021662281772) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043093) (lf 138001461084168) (lf 136903762043093) (lf 136903762043093)) (lf 1153058409375531192)) (node (node (lf 1826975) (lf 16643981323) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 16845881528) (lf 122610245099727) (lf 122610245099727)) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 8634085118581622439964) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027415693) (lf 8634085138372831739968) (lf 14027415693) (lf 14027415693)) (node (lf 66527500755045) (lf 828753601907441700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940557) (lf 819740903416971292) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 1117018059967332392) (lf 105564995944592) (lf 105564995944592)) (node (lf 51132995625029) (lf 8634085150467459645526) (lf 51132995625029) (lf 51132995625029)) (lf 811091)) (node (node (lf 1515669) (lf 1026926277485690944) (lf 1515669) (lf 1515669)) (node (lf 1126002723126591642) (lf 125355869110316) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885001) (lf 1130494776001740822) (lf 16711885001) (lf 16711885001)) (lf 1941725)) (node (node (lf 15101075613) (lf 7822194192156302082076) (lf 15101075613) (lf 15101075613)) (node (lf 125908377215173) (lf 7379562422871689527354) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321437) (lf 1130534361910591562) (lf 15101321437) (lf 15101321437)) (lf 3260711))) (node (node (node (lf 614411) (lf 3457381) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 981884780365135912) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 128108541542600) (lf 1071957877524906022) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403111059) (lf 100059182333963) (lf 10403111059) (lf 10403111059)) (node (lf 12013838485) (lf 7379535393577343860780) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 8486529214475047567450) (lf 972894631594852500) (lf 972894631594852500)) (lf 958565)) (node (node (lf 102815008792731) (lf 14227767307) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327646) (lf 7896071254737473241142) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956933029609626) (lf 1130525562596212762) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443)) (node (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 15503909071) (lf 8634031091878768312378) (lf 15503909071) (lf 15503909071)) (node (lf 7181475939) (lf 1044936277747367944) (lf 7181475939) (lf 7181475939)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 8633941003393546321948) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490495625) (lf 136351925076026) (lf 13490495625) (lf 13490495625)) (node (lf 128108474425541) (lf 936849886958714892) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 253963) (lf 3506547) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 12885426216) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252492816) (lf 8265105231896812109908) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9224435015574619766954) (lf 8560262124484747264048) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1220741) (lf 11543863340) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 7896107278036934131756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 128658162139236) (lf 53332287348809) (lf 53332287348809)) (lf 2039929)) (node (node (lf 10537361549) (lf 15033171979) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 116560447045686) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 8043744272225569259548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175328519692063694858) (lf 8412679173491640680512) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 135805726957799) (lf 1071957876451164182) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 1117010363385823272) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 8634103163766457532500) (lf 6107619411) (lf 6107619411)) (node (lf 13503516619794991923246) (lf 1044953873154637912) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429905047) (lf 981886979388424203) (lf 14429905047) (lf 14429905047)) (node (lf 1414163272303001642) (lf 9150548925446248644652) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136903762043081) (lf 1130531058946473992) (lf 136903762043081) (lf 136903762043081)) (lf 958573)) (node (node (lf 12819095703) (lf 864776894657396764) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 8634085132875273601078) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1008928926708973726) (lf 138003608961118) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244315))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 126454307012636) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832771269) (lf 8634103152771341254720) (lf 14832771269) (lf 14832771269)) (node (lf 57731273269289) (lf 1044936279626416164) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1450129) (lf 954848892238331932) (lf 1450129) (lf 1450129)) (node (lf 3691405331) (lf 16643981352) (lf 3691405331) (lf 3691405331)) (node (lf 51132995510293) (lf 8634103164865969160278) (lf 51132995510293) (lf 51132995510293)) (lf 2056439)) (node (node (lf 14564139157) (lf 981894679258415176) (lf 14564139157) (lf 14564139157)) (node (lf 4362575917) (lf 9150638997438796218412) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 138001461198870) (lf 52232909840411) (lf 52232909840411)) (lf 25636552798)) (node (node (lf 15101075601) (lf 8412490002516081475612) (lf 15101075601) (lf 15101075601)) (node (lf 14295801989) (lf 8265006138411358617658) (lf 14295801989) (lf 14295801989)) (node (lf 141302345490641) (lf 8559919828922833928200) (lf 141302345490641) (lf 141302345490641)) (lf 3457321))) (node (node (node (lf 1663115) (lf 3457383) (lf 1663115) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 12214255656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731147) (lf 8634040106774604464200) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084387) (lf 104465954062378) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 7748434236364146507923) (lf 125351036780555) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 8264979109117012951084) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232775720983) (lf 8634112174264247173210) (lf 52232775720983) (lf 52232775720983)) (lf 8121147495)) (node (node (lf 120409073885339) (lf 1008923973604081750) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 8486367065097252634678) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 138001461313572) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 126458200178888) (lf 8634040099078023069754) (lf 126458200178888) (lf 126458200178888)) (node (lf 15369789635) (lf 8560172030501967134728) (lf 15369789635) (lf 15369789635)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3195211) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 7896107269240841109532) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638143177) (lf 109964048269376) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 936853185493598220) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 13422362664) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 9150548947436481200212) (lf 15101206735) (lf 15101206735)) (node (lf 7315742765) (lf 118760007991384) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 900819990360948790) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7896161321232462676012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 136354877866086) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988130267224)) (node (node (lf 990878240020267148) (lf 15301640203) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 8412679167994082541622) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 104465416757296) (lf 6510338127) (lf 6510338127)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3178841) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 117658213859356) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772246211) (lf 8265123235300205346880) (lf 15772246211) (lf 15772246211)) (node (lf 15638257831) (lf 7969759136447480545306) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 14630469672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 126458065109076) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 1044953873557291096) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659209) (lf 12482723847) (lf 10134659209) (lf 10134659209)) (node (lf 1414162721943142426) (lf 8634058105779951190060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930389) (lf 1130496974353940492) (lf 136904298930389) (lf 136904298930389)) (lf 892989)) (node (node (lf 15100797085) (lf 1026906483658653724) (lf 15100797085) (lf 15100797085)) (node (lf 117111478853827) (lf 8634103147273783115830) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 138002266832970) (lf 1843297) (lf 1843297)) (lf 3440925))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 864785690750451752) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15906414733) (lf 128655746220096) (lf 15906414733) (lf 15906414733)) (node (lf 66527500509225) (lf 8560081975002093977638) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 1026906483658555403) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 7822239236948668891180) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 126458199326806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056419)) (node (node (lf 972878684649324680) (lf 13422911560) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691405487) (lf 7822257256844736544822) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765561280206010400794) (lf 1130494776270176282) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 141303889002688)) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 13893181635) (lf 9150449853951027707962) (lf 13893181635) (lf 13893181635)) (node (lf 15101305041) (lf 8560054936911655288840) (lf 15101305041) (lf 15101305041)) (lf 3309867))) (node (node (node (lf 9887652990688889487364) (lf 3457387) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 954865381221548072) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8412697192288196706376) (lf 14966989007) (lf 14966989007)) (node (lf 61030076604459) (lf 1044936280029069354) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1243008891726479364) (lf 837764092583575563) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 9150422824656682041388) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 9150639022727563657306) (lf 14564384979) (lf 14564384979)) (lf 974935)) (node (node (lf 6862900449933387776138) (lf 14362001419) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223011888) (lf 7822320307239519846454) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510321693) (lf 1130500274633703462) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 11611185315) (lf 8264979100320919928860) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 8486484160886587736122) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (lf 3506491))))) (node (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 7379562406379015110684) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 8634085135074296856634) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930430971973) (lf 828753600296828940) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 1053944574500093992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1827023) (lf 8634085142770878251080) (lf 1827023) (lf 1827023)) (node (lf 131407546245347) (lf 882806693846089776) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1220755) (lf 963864887586111532) (lf 1220755) (lf 1220755)) (node (lf 11437512780695877238806) (lf 8265006130714777223212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038103) (lf 9150612004428334268512) (lf 14967038103) (lf 14967038103)) (lf 16712130791)) (node (node (lf 1286173) (lf 1026940571136852058) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 9150485880549023481910) (lf 12953575601) (lf 12953575601)) (node (lf 14832853149) (lf 1130525563401519142) (lf 14832853149) (lf 14832853149)) (lf 3195149))) (node (node (node (lf 873787397950750852) (lf 3244369) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 8412670166292385923136) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070777794724) (lf 104465953882132) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1026937269984591912) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 119860995244116) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941733) (lf 972885284000301124) (lf 1941733) (lf 1941733))) (node (node (lf 10256777031044682629126) (lf 1008906381418037302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 8634031084182186917932) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987481672) (lf 1130494775062216712) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 1153058410315186360)) (node (node (lf 1302683) (lf 15704342539) (lf 1302683) (lf 1302683)) (node (lf 1859779) (lf 8412697182392592056374) (lf 1859779) (lf 1859779)) (node (lf 123710025195735) (lf 1130531061630828592) (lf 123710025195735) (lf 123710025195735)) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 119857237147676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027415749) (lf 9150566950839874437184) (lf 14027415749) (lf 14027415749)) (node (lf 16577781927) (lf 972878684917268506) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 15033172008) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 119861129461846) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 8560262142076933308496) (lf 974947) (lf 974947))) (node (node (lf 14563860617) (lf 981890277923356683) (lf 14563860617) (lf 14563860617)) (node (lf 1126004372998078634) (lf 123156845821996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930377) (lf 1130496974890811412) (lf 136904298930377) (lf 136904298930377)) (lf 2056413)) (node (node (lf 1843357) (lf 6862963500321660567580) (lf 1843357) (lf 1843357)) (node (lf 14295834821) (lf 128655075131446) (lf 14295834821) (lf 14295834821)) (node (lf 1585320401457348688) (lf 138004682752110) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162407))) (node (node (node (lf 106507) (lf 3375461) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970471896088716) (lf 8412670170690432434248) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136904835915977) (lf 972878685722574886) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 10470121500) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 100067101294636) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 8634085152666482901082) (lf 121510330671253) (lf 121510330671253)) (lf 1728691)) (node (node (lf 85231410240267290920763402) (lf 1026937272601968724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 102266795671606) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410684874907) (lf 138001461231642) (lf 120410684874907) (lf 120410684874907)) (lf 3252619)) (node (node (lf 15235063971) (lf 7896026204447548293148) (lf 15235063971) (lf 15235063971)) (node (lf 15503909065) (lf 8043735281518988918842) (lf 15503909065) (lf 15503909065)) (node (lf 9445746397716005191888) (lf 909828288926007304) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 8265006121918684200988) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 126456320278586) (lf 14027399365) (lf 14027399365)) (node (lf 107598678058756990325784612) (lf 8560081960708442816524) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 6346382602072256233604) (lf 3391859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 981890277923356712) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 126457259802696) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234498250) (lf 1044936280431722544) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14295408787) (lf 1035922481624170540) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 105564659515436) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 9150639026026098540640) (lf 53332287348821) (lf 53332287348821)) (lf 16577781943)) (node (node (lf 85837127663780156267462668) (lf 14630871130) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559281) (lf 8412670160794827784246) (lf 17248559281) (lf 17248559281)) (node (lf 1810645) (lf 1130514568553513002) (lf 1810645) (lf 1810645)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 8634031075386093895708) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 13208400238713586335782) (lf 828753600967917590) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1695883) (lf 3391869) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1026938369496236072) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 123159530176596) (lf 6107603027) (lf 6107603027)) (node (lf 7449960551) (lf 999913478834339920) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429642899) (lf 12214951990) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 8265105209906579554348) (lf 2039993) (lf 2039993)) (node (lf 14564384981) (lf 1130514566271811592) (lf 14564384981) (lf 14564384981)) (lf 2056427)) (node (node (lf 10671579287) (lf 16644137080) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 9150566945342316298294) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245099679) (lf 138002266783818) (lf 122610245099679) (lf 122610245099679)) (lf 3326231))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 123155772080156) (lf 129204227498147) (lf 129204227498147)) (node (lf 13624713357) (lf 123158187999296) (lf 13624713357) (lf 13624713357)) (node (lf 57731273498665) (lf 828759099465662500) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187977) (lf 837755296490422283) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 15435874344) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 123159664394326) (lf 46734814781461) (lf 46734814781461)) (lf 811059)) (node (node (lf 1777813) (lf 1053947873035026443) (lf 1777813) (lf 1777813)) (node (lf 4362575931) (lf 9150611975841031946284) (lf 4362575931) (lf 4362575931)) (node (lf 9150593986187843240136) (lf 1130496975025029142) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 140754267504860)) (node (node (lf 1581201) (lf 7895981168451274506268) (lf 1581201) (lf 1581201)) (node (lf 117111478853765) (lf 7822284280641524072506) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025179345) (lf 1130525566220091472) (lf 123710025179345) (lf 123710025179345)) (lf 3309863))) (node (node (node (lf 1155211) (lf 3506533) (lf 1155211) (lf 1155211)) (node (lf 90671650296583557193433100) (lf 1008906378532012072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6376005711) (lf 8043744296414825070664) (lf 6376005711) (lf 6376005711)) (node (lf 136355080093896) (lf 8560262118987189125158) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161207443) (lf 102258474024971) (lf 14161207443) (lf 14161207443)) (node (lf 12416491669) (lf 7822257251347178405932) (lf 12416491669) (lf 12416491669)) (node (lf 990909030104334484) (lf 8634103167064992415834) (lf 990909030104334484) (lf 990909030104334484)) (lf 958549)) (node (node (lf 120407194837147) (lf 14228217940) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 8043645207327418089526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9224362949183415074970) (lf 1130534358689366042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3318163)) (node (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 117661570236610) (lf 116560715481146) (lf 117661570236610) (lf 117661570236610)) (node (lf 7181492323) (lf 1071957875511640072) (lf 7181492323) (lf 7181492323)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 7822320312737077985344) (lf 14564335817) (lf 14564335817)) (node (lf 128108474425509) (lf 972878683977744396) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385035) (lf 3539315) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1116998268757737512) (lf 7449468971) (lf 7449468971)) (node (lf 1513262256791076880) (lf 8412679184486756958292) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9224444022773874507946) (lf 107764891713604) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14295408773) (lf 1116987274916986924) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 8265042159511796252716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 9150639028225121796196) (lf 66526963769431) (lf 66526963769431)) (lf 13872496543863466164312)) (node (node (lf 86322065875085) (lf 15033524320) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570650179) (lf 9150539923744552026166) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 8265105201110486532124) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698537163) (lf 8634040102376557953088) (lf 14698537163) (lf 14698537163)) (node (lf 16040927463) (lf 828753601236353050) (lf 16040927463) (lf 16040927463))) (node (node (lf 927837191354318986) (lf 3506557) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 91880723694654925561987088) (lf 1008926169741606952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430150867) (lf 125358553464916) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994831) (lf 1071975470918910040) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118209782145171) (lf 981886982677020730) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414163272303001626) (lf 8265123224305089069100) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14564384969) (lf 1130534357481406472) (lf 14564384969) (lf 14564384969)) (lf 958557)) (node (node (lf 14966841503) (lf 954848888546983964) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 123157516910646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1008928926708908190) (lf 138004280049768) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293467))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167022243) (lf 128653330300956) (lf 129205167022243) (lf 129205167022243)) (node (lf 15906513093) (lf 125357211287616) (lf 15906513093) (lf 15906513093)) (node (lf 66527500738633) (lf 828755801064947750) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1712273) (lf 963856091493089308) (lf 1712273) (lf 1712273)) (node (lf 1499315) (lf 6863008545114027376684) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 125358687682646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023651)) (node (node (lf 1515657) (lf 1008916277022687304) (lf 1515657) (lf 1515657)) (node (lf 4362575901) (lf 136350985551916) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625001034) (lf 1130514567211335702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 17249018081)) (node (node (lf 1008911880251736208) (lf 8486276978811053899804) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15369543813) (lf 8412580091001303466042) (lf 15369543813) (lf 15369543813)) (node (lf 15101321425) (lf 828752500516749320) (lf 15101321425) (lf 15101321425)) (lf 3522857))) (node (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 1116992771199516712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449862223) (lf 117661166649416) (lf 7449862223) (lf 7449862223)) (node (lf 61030211084331) (lf 909828291207708714) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1220629) (lf 1138728) (lf 1220629) (lf 1220629)) (node (lf 11946721428) (lf 8412553061706957799468) (lf 11946721428) (lf 11946721428)) (node (lf 12618104422856315822162) (lf 126458467762266) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 8121147479)) (node (node (lf 120407194820755) (lf 1026938372113596502) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223011888) (lf 8633941017687197483062) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241869909) (lf 1130514568150859812) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 55528088969251) (lf 7822257242551085383708) (lf 55528088969251) (lf 55528088969251)) (node (lf 126458200178882) (lf 117660227125306) (lf 126458200178882) (lf 126458200178882)) (node (lf 15369789603) (lf 7969930263337716285448) (lf 15369789603) (lf 15369789603)) (lf 3391803)))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 126456052375714) (lf 8412616103305648078876) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564270217) (lf 9150485886046581620800) (lf 14564270217) (lf 14564270217)) (node (lf 1062977070778040516) (lf 972881982512627724) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1117002666804314152) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 8265123246295321624660) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315693613) (lf 122058542874718) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295474325) (lf 954863185889493046) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 8043735273822407524396) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 136355146301546) (lf 66526426865737) (lf 66526426865737)) (lf 141303956299961)) (node (node (lf 1302559) (lf 15301959780) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 8634040096878999814198) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 138001461411888) (lf 6376087639) (lf 6376087639)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 8265123215508996046876) (lf 32438613270563) (lf 32438613270563)) (node (lf 15772377291) (lf 8412697187890150195264) (lf 15772377291) (lf 15772377291)) (node (lf 16040911075) (lf 7969786158045244817434) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1117012562409111592) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 128657088397396) (lf 14698602707) (lf 14698602707)) (node (lf 131407344681134) (lf 7969930296323065118788) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14563860629) (lf 12482723851) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276715) (lf 119858310889516) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 1130500272888872972) (lf 15101272277) (lf 15101272277)) (lf 761917)) (node (node (lf 1581215) (lf 1053928081825529884) (lf 1581215) (lf 1581215)) (node (lf 125907571876035) (lf 125356540198966) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690051161) (lf 138002669486160) (lf 53332690051161) (lf 53332690051161)) (lf 3473693))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633913990596238000266) (lf 954857684640038952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472298791108) (lf 9150639008433912496192) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13282128667113555558440) (lf 104465954029606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812111379) (lf 1026906486276390940) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8043600165833586163756) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 128657222615126) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056403)) (node (node (lf 1269787) (lf 1117002668079775816) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 8043618185729653817398) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765570287405265141786) (lf 765696606900404250) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162371)) (node (node (lf 2886000675) (lf 6863008536317934354460) (lf 2886000675) (lf 2886000675)) (node (lf 14430052547) (lf 8043681238323460374586) (lf 14430052547) (lf 14430052547)) (node (lf 141302345441489) (lf 828759097586614280) (lf 141302345441489) (lf 141302345441489)) (lf 3326251))) (node (node (node (lf 9731940485) (lf 3506539) (lf 9731940485) (lf 9731940485)) (node (lf 97318390243469) (lf 963872580610506792) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8634058121173113978952) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164705535475786) (lf 999903582290165802) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10182981046450943836164) (lf 864785690750451723) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 7379562415175108132908) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967054551) (lf 136354072559706) (lf 14967054551) (lf 14967054551)) (lf 974903)) (node (node (lf 8043492070650799079562) (lf 14362435670) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223011888) (lf 7896107283534492270646) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820701) (lf 138001058676774) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 125905692565667) (lf 8412553052910864777244) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 8634058113476532584506) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772442819) (lf 828747003226963980) (lf 15772442819) (lf 15772442819)) (lf 3522875))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 7822284264148849655836) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 123157785346106) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139018789) (lf 828755799320117260) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10537246853) (lf 3342703) (lf 10537246853) (lf 10537246853)) (node (lf 1062944631225090188) (lf 12482723880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958095) (lf 123158724870216) (lf 1958095) (lf 1958095)) (node (lf 131407411962027) (lf 909828291610361904) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295408787) (lf 981879282806915083) (lf 14295408787) (lf 14295408787)) (node (lf 1396180759362191382) (lf 8412580083304722071596) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16577650839) (lf 8634112177562782056544) (lf 16577650839) (lf 16577650839)) (lf 16712130775)) (node (node (lf 15944730714125) (lf 1053962166686400523) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559295) (lf 7896161326730020814902) (lf 17248559295) (lf 17248559295)) (node (lf 15101305045) (lf 1130500274902138922) (lf 15101305045) (lf 15101305045)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 8486457142587358347328) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 936849887495585812) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1053958868151468072) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 9150566961834990714964) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15906676909) (lf 1044942878038360132) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238822162438) (lf 1026920779927552054) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 116559775957036) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509781) (lf 1130500272620437512) (lf 123709622509781) (lf 123709622509781)) (lf 1153058410315055288)) (node (node (lf 1302679) (lf 15704612970) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 8486484158687564480566) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 1071953476190060592) (lf 123710025195727) (lf 123710025195727)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 9150566931048665137180) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832771275) (lf 8412724209487914467392) (lf 14832771275) (lf 14832771275)) (node (lf 9076870068535266394278) (lf 999900282681540634) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187981) (lf 774704907143184412) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 1117015860944044072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 8781695132953935151192) (lf 974931) (lf 974931))) (node (node (lf 14564139159) (lf 1008911876090232843) (lf 14564139159) (lf 14564139159)) (node (lf 1126004372998078618) (lf 9150593961442522431532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 138001461182484) (lf 15101272265) (lf 15101272265)) (lf 2105581)) (node (node (lf 12953297041) (lf 7084324429206577840156) (lf 12953297041) (lf 12953297041)) (node (lf 15369576645) (lf 9150639002936354357302) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401323098192) (lf 1130517869235929162) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211559))) (node (node (node (lf 221195) (lf 3391845) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 954863182198259752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298741900) (lf 8634031099575349706824) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136904835899593) (lf 999900283486847014) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 94560953106439) (lf 12013707411) (lf 12013707411)) (node (lf 12416606373) (lf 9150404810258172526636) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573217476) (lf 123159932829786) (lf 990910679573217476) (lf 990910679573217476)) (lf 1126035161941164210)) (node (node (lf 85232590831888008332066826) (lf 1053958868151468043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084410014100092207262) (lf 7379562420672666271798) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224371956933029675210) (lf 1130514567479771162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260675)) (node (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 14430101699) (lf 8265096210403906191418) (lf 14430101699) (lf 14430101699)) (node (lf 1859683) (lf 936849886690279432) (lf 1859683) (lf 1859683)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8412580074508629049372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 128655343566906) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 104465953816588) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1008911876090232872) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 128656283091016) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224444023324234498218) (lf 1071957878195994672) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1286293) (lf 1053936880133685292) (lf 1286293) (lf 1286293)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 136354475212896) (lf 48934106603593) (lf 48934106603593)) (lf 16577650871)) (node (node (lf 10478164998020038557708) (lf 1026943867054456843) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1153027620231119024) (lf 8486457137089800208438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832803997) (lf 1130517867088445482) (lf 14832803997) (lf 14832803997)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 116558702215196) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 8043744292016778559552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777123) (lf 104465953898518) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 1053959967663112232) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933443) (lf 9150593983432754987092) (lf 5704933443) (lf 5704933443)) (node (lf 7449960527) (lf 1044949475108126800) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282224791) (lf 864793387331960843) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 8412679162496524402732) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 1130517864806744072) (lf 136904298930391) (lf 136904298930391)) (lf 2056411)) (node (node (lf 12819095707) (lf 819740897712603164) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 8412724203990356328502) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708973774) (lf 138002669437008) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162395))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 9150593952646429409308) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832722061) (lf 9150593972437638709312) (lf 14832722061) (lf 14832722061)) (node (lf 66527500755017) (lf 855780697229885476) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456905) (lf 864776894657298443) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 15704342568) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 9150593984532266614870) (lf 51133264076869) (lf 51133264076869)) (lf 679987)) (node (node (lf 12416360585) (lf 1053947875249963072) (lf 12416360585) (lf 12416360585)) (node (lf 4094124077) (lf 126455380754476) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1130500273559961622) (lf 1794139) (lf 1794139)) (lf 210014640652382)) (node (node (lf 1843345) (lf 8043555121041219354652) (lf 1843345) (lf 1843345)) (node (lf 125907571875973) (lf 7896071256936496496698) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490649) (lf 1130534362313244752) (lf 141302345490649) (lf 141302345490649)) (lf 3326247))) (node (node (node (lf 1269899) (lf 3539301) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651620) (lf 1026920777309929512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 8265105225299742343240) (lf 7449747535) (lf 7449747535)) (node (lf 136355080077512) (lf 828759099868315690) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 12013756563) (lf 105557411561479) (lf 12013756563) (lf 12013756563)) (node (lf 12349489316) (lf 7896044227642150830124) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573102740) (lf 125358956118106) (lf 990910679573102740) (lf 990910679573102740)) (lf 2023543)) (node (node (lf 102814874558611) (lf 981902375839809622) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144030826654) (lf 8265006136212335362102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956382669815962) (lf 1130500274499485732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3449251)) (node (node (lf 15235113123) (lf 9150404801462079504412) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 8265105217603160948794) (lf 126457663258818) (lf 126457663258818)) (node (lf 15504023779) (lf 7674728314962298044424) (lf 15504023779) (lf 15504023779)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 9150449837458353291292) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 7896107289032050409536) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132933) (lf 1044936278015803404) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647179) (lf 3252619) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 981894675969933352) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 8634040113371674230868) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941613) (lf 111063426596938) (lf 1941613) (lf 1941613))) (node (node (lf 1745045) (lf 837769590141796363) (lf 1745045) (lf 1745045)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 136354743648356) (lf 66526426882121) (lf 66526426882121)) (lf 1693419988264583272)) (node (node (lf 10537312397) (lf 1117015860944044043) (lf 10537312397) (lf 10537312397)) (node (lf 6644392003) (lf 8043744286519220420662) (lf 6644392003) (lf 6644392003)) (node (lf 6510338139) (lf 101166881873968) (lf 6510338139) (lf 6510338139)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331913224) (lf 8412679153700431380508) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15772278987) (lf 117660629778496) (lf 15772278987) (lf 15772278987)) (node (lf 131407277777063) (lf 828755800259641370) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1026940568519524392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 1044957171689521246) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 963870386419851410) (lf 1026922976333217803) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414163272302936090) (lf 8412697176895033917484) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 16711885015) (lf 1130488178260787212) (lf 16711885015) (lf 16711885015)) (lf 958525)) (node (node (lf 1302685) (lf 981870486713860124) (lf 1302685) (lf 1302685)) (node (lf 11953940565910847266820) (lf 9150593966940080570422) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1008928926440472734) (lf 138004682702958) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375389))) (node (node (node (lf 9740061023700435124228) (lf 3342687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027366541) (lf 9150611986836148224064) (lf 14027366541) (lf 14027366541)) (node (lf 66527500738601) (lf 828759099599880230) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027202705) (lf 981870486713761803) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 7084369473998944649260) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 9150611998930776129622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023635)) (node (node (lf 1777801) (lf 1026930675532202056) (lf 1777801) (lf 1777801)) (node (lf 4094009373) (lf 7084387493895012302902) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625000986) (lf 1130517865746268182) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 17249018049)) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 8633941019886220738618) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821471) (lf 828753600028393480) (lf 17248821471) (lf 17248821471)) (lf 3162411))) (node (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 864793387331960872) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 9150548940839411433544) (lf 14027448523) (lf 14027448523)) (node (lf 59930565173323) (lf 936849888971980842) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 46731190509587) (lf 819749693805658123) (lf 46731190509587) (lf 46731190509587)) (node (lf 12349374612) (lf 8633913990591875072044) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038939215151126) (lf 9150621008329054142554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147447)) (node (node (lf 120409073901723) (lf 1053959967663112203) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223011888) (lf 105565330604086) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241869853) (lf 1130525563267301412) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 55528357437477) (lf 7896044218846057807900) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8265123232001670463546) (lf 1646665) (lf 1646665)) (node (lf 15772475619) (lf 8560226073697495678984) (lf 15772475619) (lf 15772475619)) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 126456052433063) (lf 109961632350236) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638012041) (lf 7896161332227578953792) (lf 15638012041) (lf 15638012041)) (node (lf 1062977070778040484) (lf 999903580276899852) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 963886874261880872) (lf 16040468655) (lf 16040468655)) (node (lf 15101206729) (lf 8412697198885266473044) (lf 15101206729) (lf 15101206729)) (node (lf 15906726117) (lf 127556101013608) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295408773) (lf 963870385144250422) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 8265096202707324796972) (lf 1515703) (lf 1515703)) (node (lf 66526963769417) (lf 16845881461) (lf 66526963769417) (lf 66526963769417)) (lf 141303956185305)) (node (node (lf 2080595991) (lf 15435874315) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 117659958689846) (lf 15235326147) (lf 15235326147)) (node (lf 6376087631) (lf 1130514568956166192) (lf 6376087631) (lf 6376087631)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 8412697168098940895260) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 8486484164185122619456) (lf 129206509461699) (lf 129206509461699)) (node (lf 15504007335) (lf 104465953931290) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1026943867054456872) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 136353669906516) (lf 14430134467) (lf 14430134467)) (node (lf 131407076245678) (lf 8560226106682844512324) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237129) (lf 12483387450) (lf 1237129) (lf 1237129)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026697) (lf 138001058463756) (lf 136903762026697) (lf 136903762026697)) (lf 1711431637323710524)) (node (node (lf 1843359) (lf 10469310492) (lf 1843359) (lf 1843359)) (node (lf 14295802051) (lf 9150611981338590085174) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018385) (lf 138003206357080) (lf 53332690018385) (lf 53332690018385)) (lf 3490077))) (node (node (node (lf 9740205152083120300038) (lf 3490145) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913991695749628042) (lf 963864884028997672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990906280788394124) (lf 136352327729216) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13282196222757367775272) (lf 882806693175001126) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812127763) (lf 1053928081825431563) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 9150639020528540401750) (lf 119311307530437) (lf 119311307530437)) (lf 2056371)) (node (node (lf 50031738724379) (lf 963886877818667092) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 8264979114614571089974) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066955) (lf 1130496975293464602) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 11208532131) (lf 7084369465202851627036) (lf 11208532131) (lf 11208532131)) (node (lf 15503794371) (lf 109963645616186) (lf 15503794371) (lf 15503794371)) (node (lf 15101272273) (lf 8560081958509419560968) (lf 15101272273) (lf 15101272273)) (lf 3391789))) (node (node (node (lf 95118293082253) (lf 3539307) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 981886979388424232) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695947) (lf 119860189937736) (lf 1695947) (lf 1695947)) (node (lf 13355938164705535475754) (lf 8560226092389193351210) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1243039678052057092) (lf 864785695783780396) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1396146124410372118) (lf 7822284272944942678060) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16577667287) (lf 8486529217773582450784) (lf 16577667287) (lf 16577667287)) (lf 7986798679)) (node (node (lf 8043618172539944263818) (lf 1008926169741606923) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 8043681236124437119030) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 138001461329958) (lf 15101305051) (lf 15101305051)) (lf 3293449)) (node (node (lf 15369281699) (lf 8633913981795782049820) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745221) (lf 119859250413626) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772442787) (lf 855768600991186956) (lf 15772442787) (lf 15772442787)) (lf 3350935))))) (node (node (node (node (node (lf 286731) (lf 3506497) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 7896071240443822080028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 8634103149472806371386) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280644) (lf 855777397084340236) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11610988677) (lf 3482023) (lf 11610988677) (lf 11610988677)) (node (lf 1062946280693858444) (lf 954868679756480552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 131407411765419) (lf 936849889374634032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10537312403) (lf 981879286095626284) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 8486367059599694495788) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 126458870415456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130743)) (node (node (lf 10478164998020038606868) (lf 1053962168901124186) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526449) (lf 8043735279319965663286) (lf 12953526449) (lf 12953526449)) (node (lf 1843421) (lf 138001058709546) (lf 1843421) (lf 1843421)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 8412670146501176623132) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 8634031095177303195712) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029942616103) (lf 972878684514615316) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 3219847) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 14227767336) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 999910180299456586) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546408279781031942) (lf 1053942377691824182) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581241) (lf 9150539918246993887276) (lf 1581241) (lf 1581241)) (node (lf 119311441764553) (lf 138001058430984) (lf 119311441764553) (lf 119311441764553)) (lf 1121531562716496056)) (node (node (lf 1564831) (lf 1117021359777448042) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 8634058111277509328950) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 1130534360165761072) (lf 123710025195679) (lf 123710025195679)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 8412724189696705167388) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513099) (lf 8486511185782886891584) (lf 15906513099) (lf 15906513099)) (node (lf 1908841) (lf 909831588668850202) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 819740897712504843) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 15301640232) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (lf 974899)) (node (node (lf 1220745) (lf 1026926274868150283) (lf 1220745) (lf 1220745)) (node (lf 1126004372998013082) (lf 8486529189186280128556) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711950553) (lf 1130488178931875862) (lf 16711950553) (lf 16711950553)) (lf 2105565)) (node (node (lf 15100780689) (lf 7379472334386467536924) (lf 15100780689) (lf 15100780689)) (node (lf 13490495621) (lf 136351656640566) (lf 13490495621) (lf 13490495621)) (node (lf 123710025212113) (lf 1130525565817438282) (lf 123710025212113) (lf 123710025212113)) (lf 3227943))) (node (node (node (lf 352267) (lf 3424613) (lf 352267) (lf 352267)) (node (lf 59926403964941) (lf 963870381587218472) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 116561655005256) (lf 1695823) (lf 1695823)) (node (lf 136355080093924) (lf 1044936279760633894) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161191059) (lf 94560953106443) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 7084387488397454164012) (lf 12416606357) (lf 12416606357)) (node (lf 990910679573217428) (lf 9150593986731289870426) (lf 990910679573217428) (lf 990910679573217428)) (lf 991349)) (node (node (lf 85232590957989897410068490) (lf 1053958870366240852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 7822284278442500816950) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956933029675162) (lf 1130517866014703642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391)) (node (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 15503909059) (lf 8412670162993851039802) (lf 15503909059) (lf 15503909059)) (node (lf 6913040483) (lf 972878683709308936) (lf 6913040483) (lf 6913040483)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8486367050803601473564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 9150639005135377612858) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304034852) (lf 909828289194442764) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647185) (lf 3473779) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1026926274868150312) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 136352864600136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224444023324234301610) (lf 8560226095687728234544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295474325) (lf 11543085067) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 7822320301741961707564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 126459138850916) (lf 66526426882133) (lf 66526426882133)) (lf 1117028512710705334)) (node (node (lf 10537361557) (lf 1053965467436007520) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 8634031089679745056822) (lf 1597507) (lf 1597507)) (node (lf 1810589) (lf 1130522265135022122) (lf 1810589) (lf 1810589)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 9150539909450900865052) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328513094792527882) (lf 8265105220901695832128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257891) (lf 936849887629803542) (lf 15638257891) (lf 15638257891))) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 14362001448) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 8486529211176512684116) (lf 5704933395) (lf 5704933395)) (node (lf 7449960495) (lf 999917876880851032) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429708439) (lf 900822189384204346) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 1130522262853320712) (lf 15101272279) (lf 15101272279)) (lf 2056379)) (node (node (lf 14966579355) (lf 837755296490520604) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 8486511180285328752694) (lf 55531042021381) (lf 55531042021381)) (node (lf 8265145767599913156766) (lf 118759604789336) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 125354795368476) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906463885) (lf 8486529200181396406336) (lf 15906463885) (lf 15906463885)) (node (lf 66527500754985) (lf 104465954013220) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940553) (lf 900805696709787676) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 1117021358502264872) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 8486529212276024311894) (lf 48933972254741) (lf 48933972254741)) (lf 13651122103079349665842)) (node (node (lf 14563844233) (lf 12885426187) (lf 14563844233) (lf 14563844233)) (node (lf 4094124061) (lf 128654404042796) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 138001058545686) (lf 52232909905947) (lf 52232909905947)) (lf 25636552814)) (node (node (lf 1843393) (lf 8264916049926136627228) (lf 1843393) (lf 1843393)) (node (lf 15369674949) (lf 8043645209526441345082) (lf 15369674949) (lf 15369674949)) (node (lf 15101321433) (lf 1130534363252768862) (lf 15101321433) (lf 15101321433)) (lf 3424553))) (node (node (node (lf 1400971) (lf 3359079) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 1053942375476805672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 8412679177889687191624) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 8560081977201117233194) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 116553870016523) (lf 14161240211) (lf 14161240211)) (node (lf 12349489300) (lf 8043618180232095678508) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 9150612001129799385178) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 120407060603027) (lf 1008923970718318603) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 8412580088802280210486) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810525) (lf 138001058660388) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 7084387479601361141788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200129730) (lf 8412679170193105797178) (lf 126458200129730) (lf 126458200129730)) (node (lf 15772459235) (lf 7969876220142187741192) (lf 15772459235) (lf 15772459235)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 100067236438178) (lf 7822320292945868685340) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399305) (lf 8265042170506912530496) (lf 14027399305) (lf 14027399305)) (node (lf 130307766132901) (lf 909831587729326092) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 1053952271081603112) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 117661971955796) (lf 14027448521) (lf 14027448521)) (node (lf 7315742821) (lf 114361961480272) (lf 7315742821) (lf 7315742821))) (node (node (lf 10537312389) (lf 864791188308672523) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 9150485875051465343020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 128658296356966) (lf 53332287332425) (lf 53332287332425)) (lf 1693419988264583256)) (node (node (lf 14832345229) (lf 1053967666459263076) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 138001058758704) (lf 6510338135) (lf 6510338135)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8634040082585348653084) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 9150548936441364922432) (lf 14698504387) (lf 14698504387)) (node (lf 16577798375) (lf 855777398023864346) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1053962166686400552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 8634112170965712289876) (lf 14295916739) (lf 14295916739)) (node (lf 131407344877774) (lf 1071978769453793374) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237141) (lf 1053944576715079738) (lf 1237141) (lf 1237141)) (node (lf 11584825526706189451290) (lf 8486484153190006341676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622493385) (lf 1130494775330652172) (lf 123709622493385) (lf 123709622493385)) (lf 893021)) (node (node (lf 12953313437) (lf 1008892084880736284) (lf 12953313437) (lf 12953313437)) (node (lf 13490495683) (lf 8486529194683838267446) (lf 13490495683) (lf 13490495683)) (node (lf 1004422578034032798) (lf 138001864179780) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391773))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 837764092583575592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513037) (lf 126456722931776) (lf 15906513037) (lf 15906513037)) (node (lf 57731139051561) (lf 855780697364103206) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1204243) (lf 981870490002604060) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 8634112172065223917654) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023603)) (node (node (lf 1777849) (lf 1053952273296474184) (lf 1777849) (lf 1777849)) (node (lf 106115691405495) (lf 7379535399074901999670) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765570287955624935450) (lf 1130525562327777302) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 17248821441)) (node (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 105565599039546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890961617) (lf 828755799051681800) (lf 123709890961617) (lf 123709890961617)) (lf 3244331))) (node (node (node (lf 9887580933094851559428) (lf 3441003) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 900822184887795752) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 8265123239698251857992) (lf 1712335) (lf 1712335)) (node (lf 59930565173291) (lf 999900283755282474) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 46731190509573) (lf 819749699509993516) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 102266124582956) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 128657491050586) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 974951)) (node (node (lf 120409073868947) (lf 1053959969877868630) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369020) (lf 9150449851752004452406) (lf 21475369020) (lf 21475369020)) (node (lf 6510321749) (lf 1130496976098770982) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 10773096719422698307588) (lf 8043618171436002656284) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852101) (lf 8412697184591615311930) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007363) (lf 8560262102494514708488) (lf 15504007363) (lf 15504007363)) (lf 3473723)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 9150485866255372320796) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 8043735284817523802176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1044961022799544484) (lf 8560226075896518934540) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1187979) (lf 3473785) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 981901273039798312) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 8486484175180238897236) (lf 14027399313) (lf 14027399313)) (node (lf 1941739) (lf 130854635896942) (lf 1941739) (lf 1941739))) (node (node (lf 1237015) (lf 981884783653765174) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8412670155297269645356) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565960) (lf 1130488177992351752) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 136904835801273)) (node (node (lf 6375596059) (lf 15436177510) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 9150548930943806783542) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 1130517867491098672) (lf 6376087583) (lf 6376087583)) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3342681) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8486484144393913319452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 8634058116775067467840) (lf 129207314768067) (lf 129207314768067)) (node (lf 16577847527) (lf 909828290133966874) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 1035951066443415592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 8412697199984778100822) (lf 14430134419) (lf 14430134419)) (node (lf 1076488969238724782) (lf 8560262135479863541828) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1515671) (lf 1116994971498381370) (lf 1515671) (lf 1515671)) (node (lf 105015911211163) (lf 8412724198492798189612) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 138001461116940) (lf 14564368585) (lf 14564368585)) (lf 2105595)) (node (node (lf 1286289) (lf 1116978477548240924) (lf 1286289) (lf 1286289)) (node (lf 15369543875) (lf 8634112154473037873206) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600517712) (lf 138003609010270) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845))) (node (node (node (lf 109960827576452) (lf 3514795) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 981879282806915112) (lf 1417261) (lf 1417261)) (node (lf 1062963874826322060) (lf 7896161336625625464904) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136904835916005) (lf 909828290939273254) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570256915) (lf 1053928084040663068) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 136353804124246) (lf 117112149942421) (lf 117112149942421)) (lf 1859795)) (node (node (lf 50031738740763) (lf 981901276328181844) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 8412553067204515938358) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066907) (lf 1130500273828397082) (lf 122610245066907) (lf 122610245066907)) (lf 3195139)) (node (node (lf 11476967587) (lf 7379517370382741323804) (lf 11476967587) (lf 11476967587)) (node (lf 14430101705) (lf 9150485882748046737466) (lf 14430101705) (lf 14430101705)) (node (lf 17248821465) (lf 104465953783816) (lf 17248821465) (lf 17248821465)) (lf 3457325))) (node (node (node (lf 10537279629) (lf 3244399) (lf 10537279629) (lf 10537279629)) (node (lf 130303739076749) (lf 1008908577555300392) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 13355929156955920744490) (lf 8560262121186212380714) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1243039678521843716) (lf 954857684640038923) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1396180759362289702) (lf 7896071249239915102252) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14564384919) (lf 8634103170363527299168) (lf 14564384919) (lf 14564384919)) (lf 7986798647)) (node (node (lf 8043618171440365453450) (lf 1008926172627337306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575609) (lf 8265042165009354391606) (lf 12953575609) (lf 12953575609)) (node (lf 14832853205) (lf 1130514568285077542) (lf 14832853205) (lf 14832853205)) (lf 3326217)) (node (node (lf 11611185285) (lf 102265050841116) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 9150566947541339553850) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p33426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ba818c8b90fe140be7f38d58a05b02bc1b7502b8e5a1cac7ae502989e23302813c02700a9409639786dd0da2069c7f4831506dd408e45387829fa33f4415a502185ee3f5a781c6cf0e7a3c0c444501da03a1d4280fc6e71f56407639e8f03116d1dce3b988b70ea1406e7ab8dca9fc718243678fe310c54046020808a9eaf120c8084d2b9afe34ac80980bd1ead406603580370115405e3c8809ca027076c10750118e5a3f52804cfbd0542401e00e825ca00b0a8412e4d4b8e5e0bdc6a583669fab140c2db4d4b86fe365a1f0c72d0e5611c47ae8d9c856f01b47ea400380ce098c05c800283a30f847fc8fdd1a96361c8028db507c2352c7fc82a50e5e069c1b5836f061a34f46a79007033a013405c826306e20a4c033900903a202cc23382b683a31cb405281d10b6636c459d8595168540263958071121a19e46d550078dba35847f7818f05dd40166cb8d4b854a3fa21f0c2a5200e077480481a707c11d9e3b3809c8fcf22543d247938f4a22543c847678ece1e4a1f0c2a5018a401c0ee804100d640146da872f06d60dbc0598371061a3ff4808825f202a08646a58d9708ce11dc1f0805f1a9e01341479013056f02743ca82b70ed71dac3f34d4b9a9e06746b04d479a9635a40d08d469a9706740cf8d5680070a3c396872b05663f4c3f18003009a1d746a587d51eba090433c8d52a02b01940338d5ca027030405e8d2ca0231b747e682eea01f357c0ce8d4c9f9b01ac0ca8fcca01b22943d0500b80aa3f3e04e8fcf0ee940261838216a00f1b74803830705d9401e152872f034e0dba802c72f0e56079412e50038e5e0df418383669eab0bdc1b88f548ecf1d9c3d38120a0030a34027872f013a3f4c3c883710ec60d9c3e382f704193ffe0ce81209ffb06447f74f5585663d541064ffb914e1eba7fcc7410e5e1cac141828700de0a847fbc1df04b93fd6453878e9fe7069c397829b1fe30e0c1b54fef8e5e1cb47f6c06d02f93fae3ae877500a93fa639781a706fe0daa7f3c1ad1f793f9645387989b6b3f941938db49fcb1cbc1b3831d1b693f8e45c88889fbb1cbc395806f1fb93f8645d8875915a21d27efc7cb013a1dac3ca4fd58e5e1cb47ea4fdd85420962184c72f06123f6e1bf83669fb31e143b1879b01f13f5e0ed820c9fab03a40c04fd385663f4604e87e31f9f22943c64fcd807e022a7e5c72d0e5611bc7e4cf5d1b913f1e29785069f8b0a947e1c1dd042d3f061528fbf83ba086220fc03d083d3ef6397872d1ddf01b40c043698dde3bba1b3c369015a0d9a7ddc0af06d53ee61e187ef8b1613923b8c7710fdd3ede294872483d3079c0f486e49f6b198c390476f8ede22827d9c7ff06ed3ec609883149f5f01fc2324fad82ba061a7d5c6ef0ea13dd67ba87f09f53200c1ba4fa785560dd27d2c2d305dd3e8e383831f0e490c8e383875506461c927d0c85d0ede3e7e40383769f3b3d0c0114f9b8ee61ffa7ccc1df0082081a7cbc6fb0ea13e560868f8c9f0b12cc7c247e991721fa27c9c0b10b693e460d9836c9f1f03cc7c6c2d51f170cac1774f898b7e20a445688589f0f12cc2958f858b1a3e0e08784e68edb1db44014f7f864e3dfa7c0c2d51eff045417747178dce1c5a7bec5810e953dee38285351ef31d547bbc3290e49223644686ce9057227441547f99092217c3fc4841917221027bac8b9112d3dce2798f71904e20ce45c88329edf1cbc1a2834705c2095a7b6c2a104a93dae34f85810876116a7b4c89b113a216a7b3c61b0e9213927b2c6fb05fd3d8e375850d0952134a7b0c1e103be0d227afc345069201bc0ef82a104ad3d76038847d073e11027adc7530e513d663a9866c9eaf0ad47aac7c3114a1f8a1a4c72f06913d4e1f6870907d53d4644087a69e9f11f47a6c3ed1e9718bc31b86e49e930b541764f478156008a7a2c73d10ce22744574f4383c2078c3724f418e1211f41f64f3f88fa0faa79ec7210e061c141f94f3b890e02ca79cc0e709893cde2c384609e6b1b4c36f85069e6706a42d74f318eaa1ca2797c7030e4d3cb62348492909b22944264f2b8b0e1192794c6a70e953c9e2e98f2588f21292791c0ad03a53c8633686690e061c9439f86e49e3f033402f4f1d8846017a78dc387058d3c660818f1783f2008a78ac29d0d79176636885071e2917462f085d90e95171e2e885c70e953c56395872f17e13c4e28387091e2311dc20585b1872e0fb22d6c5b1015e16b220fc0cf083e017a787c1a90ba611e42d94f0d897a12fc3718f0b9e0e0bb2784c73d06ea22ac45688009e0f08140fe80229e0b163c3a54f03917222a2780c2a304b13bfe0f282549dfb1b9c38a86091df72264432c8ad10c93be6136873d0fbe221c4584ef78db63bd63538ef38b0e1d2a778c6e30daa06ac0d68312894715c42aa449b8936128c0594eef8e2a3bb63a78eeb912e3ba645c88b69dcf1d4c1928ee58a8e1c92771c0ef02f53b867708cab0a1e332a770c5130a32325a76fc6e70dea1c5a76ecedd06960d4c4ff4edd94260d3c5eb4edb98520d445924ed986a60d545854ed794260d444eb4ed5896e12e40114ed19da23b4e34c8acc9da308045304ecf859a0d2c1984ecd8ae2164c765c4b10aa53b2676485130a2a305a764cc150a3a30ba5bdcec916f614745cb4ec98a2614545bf4ec7841608c2389c6e70e25) (ReplayFast.packedGroup 6 0x1e323d4c6331b451e56396872b08de1da67ae8db8872b370c14a8d7c86e73d746e342fb8eea0dca130c6790861000e0d28002836f3f7c1074003800602b48128d508007426c84f8003044a36a46cd83870729000e84f909b023e02b40d4909d05f636a400181a31ac61cb43958f5d1b72154454540038346358c032819b014202b4053804b0e561cbc0db83871b3602f414687691b8611cc7e9825f04b2362400182611a7e40446b84769815e02b481b42fb823e068c05681a905f640946b142fb86e2426c08f80ad05f608948128395814202b41638d9a85f702b408f909d213602bc395909f21264144032819b015e012c396872b05f636ec05f846b013a1e343c78791114a229c44a877510321f1c10786251eba36e42a8842d071e00041b9c3ed07ea016217dc7a91b520bec17c905101ba012c1ca820f0f96214c8158db908de15441b94395815e02b439586250d7e370c3138dc1082a2dcc1f84393823613aa1b9cd1d00ca066c02587950ed21ecc04e8165017a0d4c84b8373001a20041c98395111722b444586ce8f5341440cd804b21421ea410650a1815e02b43959093852a424a84fc11f015a40923d4c7cb10a61ea483e509da04a36fa84dc11f015a40946be47e58ef21f9284ccfcf00b9425e012802b212e34fa828c0ad014e1cac39781d503b6414284bc4551b6d42561458d9aa1271aec6e15091863a0c4a847c0af015a1cac2388dcf0c83190435f508d809600ac2008056a11719e46c44fcb88e63f2a7fbc72f053641227fac00d013a3fd43af4d6d8e561cbc6b68d8500de3fda408c89510214226035872b0e5e09dc12c50878f1e0272842c79901f1420e0378fdaa103012c05b807500ae41fe3bc8784a0fb0374090507b8ae212c42c98554a0f31cbc83bc1ad20eb0a6c1b5423f80ce08fa839cfc704621f4444f4fc78dce3f1a835c35106f70abc1bd417da0d601b42ec872d0dba1cbc0d1817d031e0c74177476d8eda1f3a838c34b06e93f6e395872f1fb541be45d87f3915a1fca3ecc8250ffa1e2a3c4c7d910a61e22836c0c704f60afa835c5d9063a3582833c06b018e09ec80850559fe6357a829c89b100540fe0f882f29fb7079414f825c9ed30a6410b4cdd8e2a303e39e8899115a22aa3e8c8870fa12dce36886db027e055c283494d864e0bba3b7c76f105d22de14c8fc28fe33da42e045d999ba1cac39787f1126e1cb42ec88b71ac625341958c0f16e6068c0be4b738e861cac39786db02ae070c6de84e7180614645f4494d8e5e1cac49b872d20cd22de397837d06cd17662ec82eb1fb61fc482987410e561cbc6b1906b1b3640fc5ea8287055e2bd22ecc72d0e561cbc3f88bfb20a61b7436d82f31fb6418468e8d9b023e0c9c1958bd5181e0abc57a8201180e19547e38897117222dc7d585910b3616545f885d90a5e300a3f8c72b0fe2253482a8b729f8f1bbc38a494d8fe21cbc4a6905506ce36a4830811f1a3a1bec829872b0656316c7e385911f5622dc45d88b9115a225c3f98715207a19541a68c5104022c227e3c72d0e5630fc36886db1b7e166c2ca8c331f8e312281cc6dd20710c261848d78929b1fc436e82ed05e60c9c4a6506b8dba41a619382ec929b1cb4395872f06ce25346b19067820604340bf50659176210e4568842a0ab0c9c66ec6dd20aa36a23f8d0530e5e0dc41a5836720c2347408f8da920ca0b3419987f10fea1fec45c889d10161ffc44b87ed1186419c1958f970e561cb467c86d10db616442cd859519ba3f1c68550678dea1c5417f822706e941963958bc29f6740f43f888b91f65226e44e889aa0c71e5404e50619ac60adc6a8505f81e60bba82ecd4f20b70adc6b05059906e217c4604829915a20a282bc10d05dd41561778fe71ac1414e3958acca0a309746c4504f86fa35827cdc3751f361fc2826c6f90b2e1d42825cdb908e2370a823c06d0e561cbc8235049835a0dba823c25b04b200740568fbca08b075412d50438c923bf215bc1ab056d40fe036872d0e5e40fa820c06d0e5a1cbc01280271a7e351481fc0e3032605fa81ec2cd06653f360628fcc8f331e64453877691cb239453050399fce0bba6b7cd5d0cf23592472c2ab11ca07447ed8d7b043e08941138d6f1a4e36cc06590198076295e20e805e91cb3f6c36e86d10e5e0aa40d3836f20720c544728d7b044a04f469348e59fba069c36886dd05521cbc1b78fdb20720c5415b901520320dac1b8872d0e56295c52f88e50d76119c240847b090e40ec7e980c11b9637142a88d66a077057c2cf8d68a0730aa439586410d7140de39586baa0671cac817c4870d75409e23d80b2a0330a2c1468d76a013030c80c4fe781c63f9a3eac8a50fa93f6e397831d1fb51d8e396872b1eba362a3aec04f051e02743c887630f8e1e343ae87e30e5e3f5c17b900906cd400603782a10e5e1cac12c825d04be0754800500986e20ae269bc8950f8d1de644a877886ff013c112902686130c240e89009206636d4396872b1a920dfc0cd819d1ab23fa40368fbd1ffa02c4150801f1ff234dc6bb844104c635fc33c8b4ea0131cbc395806100ca019c6ac8d77035a40221bfc1d11a9240bc0268db5206a0a3c397809d0f221d8c3d2837f06ce0bdc09050358e5a1cac2388f5d1afd049e026809d0f26049a819c0bd02a6348a817c0d701ba)) (q (ReplayFast.packedGroup 6 0x1cac6a787c29a9b35346dc4d8180ca012c6a583730532364c04e878f114e206484181270e5a1cac84e8d4b0c820dca6b8c06b00e211826a5cff31a95353e032804b1b0e0a4c04e8791112a1e9483e8d4e9aab067c6df4d4b9b5202941b982991e351f0e35d909286d31b9c1b443739fe61cb4395837308ce35d4825437386e61f0c8148dbe8f870dcc6dd80d5024e0194001804b0e5a1cac0cf8d4b1aea0e54849809d0f1e229c40c8f5d1b72353405982970f853536396872b00de422c4c34d4b86e61f8e23b8dba86e70dcc233846d08d235d47e4437386e60194001804b0e5a120c2db8d7509de0e5482847af914e20623aec06f052e02ca1b9c489024e0194025872d0e561d741b98dbf1afa067c7ae8db91aea0e5404e878d0f1e1e4445288a7112a1dd43d788190f4a10b41c780090fc60fd420283eb1b7a13bc27f81231aa10dce396872b08d611a41b9475d824e0194025872d0e5602ac05884671b7e067c7ae84851b720e54849809d0f1a1e3c45288a70f02206421680010eba1f0e1308d888ebb1cac39787c304b21d7469f47e38e561cb47ae812700ca012c3a187410002002402c81650442060c6b8906708c11d7612f8078856734fc3e18d88824f0acc09380bd017e40a47f98dc8824f0acc3ae81270fc60a9481981d0824f049c80d82b28ebb049c39682b30b22352c6a68d8f1e1e0194001872d0e5636046cf8d55044a3d740ce8dc508e21d748008d8c9b1f353439682b300063fa42db86dd0da21cbc14d836b06de0df47d84d4d9a961aa4396872b209642626a5cfe9212642243f14d498e5a3c3a3f1c2b32052049e7f481270c82424c23687e303a2366c147908e8fc7049c14c8ff31fd2049c320909308da364c84741278e5a0acc0018fe90b6616e42db84ef0e5e40ec849846d21323fcc6e78f5709f6409415081270fc606740af8d49044a2a123f1c46d00ca012c04e878d0f22229444a881f0f4a12543f18405044a1d746c7412780ca056c8078d4d01ba352c0935099872a423e159872d00063fa42db84ef00ca012c828cf571aa203740ce8793813a1e4c091503b9fd21cac81d8fe91aea1cb4395908920a23d742348db8a1131cac6e1505185661cb40018fe90b6e01940258d7d1b3608947ab84fb1aa236f40ce8405213140a63969028a0770a2435d50299e1e36ea80dc72d1e1e3fcc6dd444180e21102808c81f09293fa624182b29fb72b2c3558acc9b9f0a3c14a8d789b931cb47878d9e9aeb1cac6ba4dc787f6123a6c8c0710e5a1cac22083990e820a646b980b3018e3caa320c2a70c81355680d8d548f53012c31281b7044a08a43d44d8391761d326bac29d0d751f8e001804b0e5a3d5c2418d4920a216da17dc0d101650ace396872b1eba0bec15980bd1b423fcc6df47c3852e4222159cfe905f6373c6e384711b7e0acc6c886790f86360c80881d08f873fa417d8dcf05663644032815b0e561cbc3e18da1044a1d7481d8a828f87000c397829b21460daa159c00300961cac397806f1fb60a847ee8d8304ba0dbc1b5825f052a07540ef82f706e235d4110820d0f8622943f182b31fe636826d5c0a5058d0c261848d7a9ae701c423a80d501650bee395872d1eba0bea6a9c02500f10bee2a88fe91f96067c0328dc905f6354c6c58db9054a0a6c3d990289aa70bec2a88d728f6702f484742fb9fd215446e482fb1b160a4c7e5819f00ca012c3d9809d017a36747f98db88f673fa42a88dc905f6362c149819f0006012c3978791112a1e943e38db906de0dac17b8dab1aa635fa17dcfe90aa237247e5819f00ca427c3d982faa13f02f405b8d9d21123502814cd7f1b3a3f5e112875c9ae70a846dc42fb80961cac397806f1fb609746bf802103aa077c14a8d73013a0884014878d036e229431282fa9b57012c7eb82251b560df46ce47b381563fa42a88dc91f96067c032804b0e561cbc7ed825d1afe077c14a8d73013a088401487b29fd33fa4814909ea1470df46d850a1813a42843c64d53861a41f46a94d3b817a02dc69d50a1914a207c248509f8e56426e24286baa11f3fcc6ce4d578e821cac397806f04b2097405981df1aad40a61548dbe9fd33fa4154909a9fd31cac80a85511b720aa47f48daaa02b120435d4dc385521aea6b7c0c50165355e06482869a6b11ec5b9c72b05461aea001c72b015a02bc0d18d57016e02fc0018d351ace112435d8d6e8007069c0d48dbf000602b4057903716e640ac0d481a7034a1cb4368872b0db635446e18db90cf2405428390291b7940560d380af1aae02fc6dd80a108263f4e2ee84a48007000c0d38fd296e706a40d38d57017e02dc6df8dbb1a7e15445b94d57800602bc056872d0e56355c7ae86411add355e0d18003210640540cd80af015a012c6ab81a70352364c847809d0f1e229c40c8641213d412e7ae904aa13f1cb4395909d9b12370c7ae82611b71355e0d381a92135354e6ab85511aa5364e7e982930c82370a3b1c76308e2364a847c0af015a1cb439590371f96423c1b94fc98e5a1cac7e4509b8e5a1cac6df8f5d0aa236e284bc04b024535be0019083034635ae0be8d6f1ad5425617b8216a12736d46e1505189de03740915011a00636c27f5c7791045190639586409fbf0efc3104fd3a106362268ec78d01392dce2248db88f9742546c447b39fd6) (q (ReplayFast.packedGroup 6 0x15b6396856c8f430e7c79f479d80763c7a001c0031a651e560018d2e8f23000c696478f800634923c6c0031a451e0e0018d208ed3000c68f4763800634c2320c6a30e950f862fd8022872b221c3ef437f817a0dfa1b9c4570ba10c363ab8ef2860f1a9c14042fb8eae3bd215bc25f1f990ace353845a84c306a42db42598b6616d425d856a841b1a8414141d58e8e0e320e8cff3012d06062cb8b2882fb22943d640979b52000c04b41278006349a090c1a5016502760ee8206813301bc780409782a634a2046c03b00bd014e06a84790165000e04c8ff30006014c09080988007026402980030e5e0a941b783072072026402980030e5e0a941b7830d210602746a3864104b1014e395872d1eba0264001872d0e561cbc04b806d03020074802809700060dcc04c805302fa049c6da82b31ffa3fe4472808d0cf2098c6a0408d8e5a1cbc03680030302035c7f7818301323f9c1b9809d011a350c106802721090716440879c824f026415b82a92049025e1b9809d011a025c04c80530006012c395872f1ab2357c112812700de3f74150825d04be0dac1b781d51ea9049e04c872b04b20aa484d412185f6074204ed02b013202741f08ff304c1027604c839500061cbc152836b2106027409081c11fdd048604c80531aba0a2c82a409d81320e54001872f054a0dac025872d0ec601b47f7818101ae07140598467024202740338069024d048604c80030e5e0a941b782f700961e4444a87a502420264001872f054a0dbc183805320b91d8e04c839500061cbc152836f060e014c6b0439581321b74368839507c20adc13090791fee0df418a43e1817a02640299054872b02641ca828907c20adc81243e18e5e0264001828906d6014c6ac828d209e357a1cac3950132014c0be83e10d5a36d21f0c39508ce422404c4395872a02641f082a10ec6019c0348d8a8ec7014c0be837301320e541f082a105520acc6da804b013a1e344528775041a19e47eb8d7e87c30adc8128098872b0dcc0298d5f1aca35641ca846f08d235a46a48d66872b08940298d6500d20264001804b0e5e0274800879104b2357444a82a90f8e40841b743738132014c00186dd0da21cbc14d836b06de0df482d831481331cb4395876900a641846b1872d0e5e01b4001818101ae007404c826102fa01a41b98d7d210636243e5867921260a9c1f08395034236fc320c4870c810e56025839501390f862338640872b012c3c888950f4a4254090437380d2014c6b1872d0e5e01b4001818101c635147f78183013209848208d9b06fe1ddc45387831ffa01dc69f42fb89021902159cd9d1b0a19e46d3426180063ff469d420d8e5a1cbc03680030302038c6c28d4306fe35da04cc05302fa1cb4395820d2126026433c87688133026414b8d8884b3014c6b5420d80a6000c14e8d6300da121417d409980a6000c396872b0e5e358c6c4806d0131049e02980030e5a1cac3978d651b160266803818080a7000c396872b024e026405a80bd017e08341598d3b1b3e01ac22487b3061236d40e88d7908ee09846c28679156e014c114825918f50c26154902685673fcc106c099017a366c0938099041a02fc00182b305321f8c6a542b38566049c04c80b7017e08346dd872d0e5634fc8498d7d089236e433c8ab7056608348498127013202dc05f8dbb1a7e11246dc86790e5a1cac029822918f610546e042b3813202f46cd8099016e0aca106c099017a083423d8d751b35096620a8da2841b026405f8dba8133049c0018373041a119c04d8099061236d40e883e104b240d41308763044a1ea2184c099041a119c8444099841a0264396872b2095026610684670c820c246c08395041a026404d84670006012c39687951afa36fc11285b70a0613bc6a880dd212e1e843d388a511021dd43e48055202600ac312878e872b0834396872b072a412a12cc20d04b21cb43958dcd08e23d746e243e187c2369a3d4c04b00a21cb4395872f14fa2adc355823d0cf23d74695478f9e2236da1cac3091a6a3622184c2591b7509861508d5684b31cb4395820d08ce11b42348fc921121da2106c373024e1cb43d4825903a2083455c8225061108361b987a904b207446da87c300ca056c001804b1af2083404e819f201e3d5c6d0420d8006012c395872f0f1e1e44453889510321f1c1308d8500de0a8412e836f1ada075417b822104190986395872d1eba3674093806504c109663d481271aaa0964001872d16e61ea41ca8d81024e0194025872b0e5e424c6be8d4f1a9a089403786251fa206dc12f904484b31ea409382591aab420c6a7c72d0e56424c6c48f5d1ae509662418d550e561cb409387a91b023d741ca80b101560194025872f212635f46dc822519ee3f4433c825f04b236223d4c7a9090a42223d4c7a9090a19023d4c0030e5a12143d48b73833a353a3d4cd81090a0dcc032872b1afa2dcc1468d8903b61ea435b4d8186e6366a6b9cdb90cf233da6a6c72d0e5633dc3558cf28f870e546e78db486e7049c001872d0e560dcc14c87c308ce353481b8fcb212611c46b980d501661ab44c34d738e5a372c6e28d910b653536233846d08d219047e44d4b9b76424c06a8d731a9a02ca3e1c0030e5a352c3e1819d1fe6353e6aa8fd51aa11f0e6c0837300060a64397836f061a0bdc8018d4b2106) (ReplayFast.packedGroup 6 0x179c7f150a98e7642a284fc7030dae427c1a7909d14a142a62858597209a429e2e090a590ba2302851c50b209a135441588bca13f1c0c605509d8656415a84dc5851b9d42662c284e4a12f12ec2b3509581c605e2849c6d71f15423e272908b8dbe186a844c4b51f714216150836ca10712d4272508186960cd283ec4870d7941e61cf83eca0c3416c26d505d8dc2188282dc82f111141563a9874aa0a70cac39250518e0a3dda827c8c10ea1412e2b885c0a09315fc25a84e69e1f1a5c78750459052219430386c909a5156e2cd855aa0831aa43a7503b896a13aa81cc20105e540de16a82f2a06b0c9c17a50338b020224815c171033140962c086ef0bde10ec2b290250d1540a63868312a04f0f2427650258d5216443a650218fbe21e433f501b8966139a80bc3cf09d9404e16982f0a01f12747b55007879e1882802c70d02620c4a801c24d0691400641587f49fff17bc3454ffd8b0210ec2b24ff98b063fde0b885669ecf0f247b34ff38be6008a7f7c5950aad3fa62558845105613527f3c5191fbb1bbc38b8fd98dde1dce3b988969faf1bbc38b4fd585420daa320c5810c813f2e42c885b10523f2644d84d50d8a1c5a7dbc5f30be2008a77fc5791dfd3db624485be9ebf146426983a908ca12242e24f57896a15926e6c5731b993d5682983769e9f226c76f4f4182360bca79fc6950e953cee126868c9e4f303c3894f1f849a0d0a78ec24d1e370b541a14f1983be095a787c06900ce3b5a780c89b10ed3bfe032806306a60622771d07b108a3b6644d87169daf17a433f4dcf8eae1d2a19cc2cd0671373625585589b970a8419f90489adf01ac6b74dc98b0215aa6e3c397081a0faa3e3c62910e21f1a6e2d00d0f0136fe01580bd045e100402c4dbd8bea1a2a6ddc1ab01d205e26dcc6a708c5157e2af87a49b6f03b416a81789b6b3cc47ad81d29b4f033401e8f1c9b4712ec2be85a30ac9368607181a3031e05e26cfc20705ae0bba3c4c3970a0634d2148c29103b61e2269dc69d1a7536760bc8fed01de15926cdc1b30b690f862fe83e09b27007c07280e707e618ee31d863f0dc9364603581989b1f16343a54d8d87460e843724d89832e36246c5c38b0e95362604482c89b0f11dc1f64d8589e2048a6c0c29b01a20e0c15f4d7f8956154a6bec2d305d935e606a82c69aef120c1f94d75881e0fb26b9c1b1016535b601283fb1ac535ae34f86909ad317bc30d4d2f9a5e1e8a6b3c29d0585358e69880569ac30a4c80b4d5f8f0201da6aec46d102d35662c5874a9aaf0dac1b68d5585b60d226a9c35b0165354613e86910dc20bba029c29b0366014a69fc1b31a7d353e35e86bb1a9b17d43484d4b8a4e35262598fb88f9b1ff43e6430983620c226a3c39d07ad35162438d1e9a870a3431386b09a7f0aa479d4d3b8bde1a4269ac48307d534ce3c280769a631ddc697d02300ed34b62c584e69a57009402a4d2988ee0faa006c1231ea2003218bc0c5062d349e05180a106d509fe13f874a9a4b40c43f14d239e86081a690c4cf01f5347e15486bc9a3b07140064c7b872e0fca5b9c2d506912396197816291731de402c45b1890a16c245ac0bd080a22521b9c37303a522ce404873c91630aa41b548af872e103c1eb48ad8d3e1d2a455c79701f122a67ec8074914f0e5c1eb478980ea1e2412048a58e7a20241bb439d873a0e6c372489d833e205a44ac46d09210c5e1b984a4861f0c3c36b8316836f013c0db48939e82141a448c39f1e9d223e0888f18911b02fc6e3488780c64202442c72f1ebd220e0318d5280b3012c02c40558096015202dc04b00b5015e025805680bb012c02e460b8dd2182a306c6e90c19058e032816280f3018c03c424180ce09020b2c06502c9059e032816680eb018c03a442f80d210ba107c04f041d048e0268122824b0134092442d80d210b2218c069086101de031807689af1bac26b44db8dd6136a26cc6eb09b1135637584d48487019c12147158dce1c5238cc6e70e31134e37584d291033b6476b460f8dd2183a303c6e90c0d1826374860890cf22744464835913a20d23f6c89d0fd91f3e44e87ce90bf22744334819915a20623eec8ad0fb91ede45687b68ec322543b0483b912a20ea3cdc8950f35205e4528d1c8eb722943ad480b914a205a404c80b10111fee40587fa8fc3202c3f047d390161f4a3dfc80b0f7d217642f885c9093217c424483790be20da417c85f105d1ef642f87bc90f3221c43c4871910e21c2434c88710d11d9645c876490df22e443747fd8ffa221242ac7fd10a920fe3fe883e904b1ff441248158ffa2052429c853110521ce4298872907b220441e475f914e1d7a407c8a7101d1f0645387c08e7b22d439e488991661cf240cc8ab0e791f8e454873c8fbf22c439e47cb915e1cf2367c8930d9d1f2644886ce8f8f223c367476591121b3a006c76500191d863b0800c8ebf1d7c006475b8eb600323e1c0dd009a3ffa3d9c7051f6d1eb60378f6c8f53034c793468d8e561a3212ec06f04b90956037825484af01bc12b47a780de3bfa12dc06f04b50d1639783448acf1cb42b346918e561a422b4c72d0ad115ae396856a8acb1cb42b2408b80d6022a347c72b0d1d1a4e39586928d171cac34543478e5e0d1a1a1c72f06851e960368ee282f701b40bd417980da05e20bfc06d02fd)))) (q (q (ReplayFast.packedGroup 6 0x1b9c895806f00da15e447b89032212246c3f191271082247c0ae907b123a12cc483852b123238e411e8926923301ac037806d0a56380471c82631c76162c34f8d8a920f142428e8fb91231240e47b85790b7219d41a686e7064e240c34d873d10321fec44c89071dbe144c4ae8925220e25560ae903c924b01c403684bb203e15b2483c13f064e19d447b89070dce15e41a689030d361f8c774873d0ff60b3437a833302ba449c492904d12d9249689385b90156029c038806f0a5616cc79a874f0d521a4a484c6bd0d25241e3738579069a240c34d873d0ff60b3437a8183120e449c48491230665242616690f2920f0d3434d87e300e201b44b3823d0bd234943b2815d094e37244af49038dea15e42dc834d0dce01c403789031032226438b85090a3a144c48489071a76258c4aa8d4912e52426166857921e5241e284910512ee35244ab490380e201ac03786950d32240c69d89670b160f3c23149038b7202ac053806d12c6449c4c185b302ba165472248f78af219d41a686e7064e01c4037851911ee240c37a87171132225c40c8ee90d2a1a6434d899720821a3a481c5190af21b9c035806d2212249440c8fc9113203cc38b87191c261bcc329891d0a66246247bc07100de34ec28c8579069a1b9c47b892a9203206444c871891ef3b7c44c8911103119d6193912b11ee44dc33a48c58a66141a33ac90121fe23142bd834f059a1bd433a89090eae24242bd834f0dea1b9c2c38f3f223220640ae889922421c5c28789028ceb1b9c038806f0a321c5c44c88190d2a241c44585e50d22243433a86771ce5241e038806d094e12ac6e48906a1ff1bd40e4890921fe12ac8a08583120d43fe28c857700d601b438b88991052135407990fea26f0c9c035806d224e241c2c591370152029c036815d06de38f289bd137118944663739118a28301c403684a7095615ac4835119a2321cf2881c06b00de1a94881513f8caa3bf289ec53709c944ee3a48282a27301ac036858d226f046c0cc51358b0a149480d51338dce43ca898ced90f9544be05580a700e201b488685b50ad144b62f48608a25702a4053836f012d448e89188de9f9315dc7e44f4f9e9e1f2a7e4c6e70a3222243e5882f1f9144a625584d4a24f01c4036857f224d3dc67b884d4a24f12d42b54d5b823e0c02316c62d0dc93496037806d066e356c6925125850602a404f82c6a2070804142413fa20604fc4714d4f9a9e1a3a879c34d21e504fe05380a906de04fa891c15d130d448603889071b462422713c6e105e524464d28699122104fe09b813f00d601b4713511f8caa23ca88ec99b0d2e269288dc7f30fd544663fd903c8ee31dc4451511783b61d6a88ac15d22273494199510980e201bc34c869b2212249a888c4a508c1407e2c8901ea21f16542aa510d80e201b425d856aa217009402b907f1105442669d8924a20f257c28c897ea20b259c28c898ea20701ac036813721fd4406354868e8edf1dbc26a50ff8b1e066287ec7050e49219e43388bca1f702a404f82c2a0b7416c2694f278dce3c9a721c7050a6a1d543924e279c7a38340c28e229c27389c72181851c2543e614f81e5043143de34c90f58d56206445d90e2a1e71a6411e87e320620cc20f6c1eb03da1b92878c6e503da0d22877c5cf0b6935d61cb8d74a1db03743c950eb8882160484b50e980d211bc40b50e7845e399a872c11105e9438e37b874ea1c3034486fc1a70165437606881a901653a8e75183fb1d51436e24283f0a1b30a5c13a90d783be0952862c1a7218943562f48efca1a73bec38a50d186a20dda7fbc4bb1fed3e0e2c4852509663e0a867c5e90c1943360248d46a19742f4059806d0691432637386c79dbe0d446074305a0ca155217ec2fd0d8e0c12863c55108591e1e3c3807682c7067406e8162a18b0a6c1b250c39fd61242860d07f00e942fe05f84690f2534860198d20a17b01bc15080b28f331a7c34640fb87fe133c02b879901f542ee0768eee8f2701343c950b98092008a85bc5f721631c2c37250ab857a1a9c0408282a14706ac0748134a0f3120c1f842c988fa41e2160c2c901460b0284fc35705b60d0a2cec59d0d5a1d323b9c7731dbd1cd636b87351f1529ee2a38f5a8e6b1b5c84e87351db921ae4f9835317951cd636b832b05da045484f80f30e0a1cec39a8355069e42ac858886b146e2bb2435c705213e0cac08a86d705da1cd41aa834f215642c40f8820101e61ce48518a7b17de192c43590b58bce1822435c73b10d620bc5f990b38952142c26a50b183e21ce45f08aeb040229e45f3864b0bce182443190af9dd24132855c6ed0e0e427c19586d705da1cd41a78355215e42ac5b150af839e2bc2856c0a1058542ae0f887390402073c53f8c010416192c2f3860910c621bc31550a990de218a851c73b146d1cd608a86d7213a0cac84f80f30e0a1cec0e781bb039636840a58db50c8e1cd44fa89f313f228de25490a28e6b1b5c19582ed03e2045484e87050e720d3439a8a2113922894100904d144e22ec2f388650c111cd61a686d706560bb40f8909d0e0e1c1439c86ed0daa42a446989e31396223c1668201146a179c39a86090956218c5188ee90ea21d3c2c886ab0ada10fc51b50a9a15642a44f350ab89520d340f882cd21521cd44e78201148d1cd639c87351fc7) (ReplayFast.packedGroup 6 0x24aa8d1c0bb00ed438614d90e0a1df06a4877455b8962156a7f7c5711fdd35b605d8d6c910f0094443513d8b0a44f28cec583233945be234916ea22706bc889515d835e4572884c58f2211433e34b90cea16715dc8594ff78b063fda828c53520a1295e0668a56910702dc4414d6580ca1cac39680691eba35928d0c72d0e5e3fb40d680969fff1a747ff452d8ea614b28cfc10d12bd1f6e01b87da8abf06bc2af47a7853e1e9a8cec1710ad1466e0b885670dc60d228ccc487232f0a8c0595195890613ec6e3519380ca01a425384b50ab225f28c8c5370bc5463e37c874ca31b192c0fa869b2169462e14c821ca313133c07e518783ba086a8c2c5ef0d3a18728c1c2d506893dc62548f7090d721ac1a5834f140946061a5834f140d3dc627b850f1ee113de28784a909ed45fe2c284e6a2fb1c3438583eea1830094860517b83be081a8bcc4b50acd45de0d790949f5b15d47d651758dca0e748b9c5f9004545c61cb8d28a2df0e44216516d8c66263a860c0b7218201528b5c0ef0ac63bba889c47f222545a634f85fb08721a2a35cc1b106d91ade35b80b10d71459e1268280a2cb010c04551638b1613aa8b0c5730956134a8adc5730956456a8afc74d1dd61c5a8aec56102f5456e41484d2a2b30ddc8abc80322ab226c7e343198daa1b8c18c45db9d6e3a9c33c8e768baf176c2eb874aa2a703cc0ac42c58d4e0b122e8c5d10949454613c808a8ebf019c0ed875ea29f06440bd514d8dbe13aa6ecc2631bb1452e2c784eaa29309a403c5147847a3b3a8a2c6f30e2d450e25284530ba145067ec8fc69a9b05c46a651298ae644a289bc7130eca225a899c5e90d2e1822895c5ed0c39448e336866b0bda1882890c58b20354466377874ca22b10ec34551138ac216ca884c6a701121192876c19d21d9441e2bf874aa20b15dc2e050ff8056015c1d9c3b3101e1dda212c69b0849426e2b8901ca0c71a943a5501f8952134a3f2c7e505693e2640783b09e9f240c36b814b1f153cfe7cb8e7386ea392e40488c29c8b12a47c484d29c8708941108e4a9c771a941008e39a0ba0bb20dbc28d036d380636f86e303dd353616d83449a93123c45cc8b91045349600a801b00423b542744a3788d210b41d888111035265e7a383ec931f12141f6498781b606140b2498383d2085a40ec42f0d62214c40e497f809a068483143a7874e1b923fec19321291f6e061805e848309043ed87fd0d6125ee7aa871892ef1cbc3a5496d8e1a1b924b5c3ad12c717a4303495f863a3e924abc1a72179132e36484cb0c1924f62bb8a36925710ec23148d38bda234a493c2d902160bca492c5710b2a154a48fc6a701120a0a48ec3bb079a008a139c69b06a207d41578272921714ec82446bf80e201bc6a646518ca224f413383270d7e242a437c5490cd11afe3aa807100de24ac479899f059a082c37f910313361ba435f85e70d42246c34789030e4a1aa433485310a7a1f1c4bd84a912d51afe4cd899f00d601bc88e886f10c61afc85a486f933e26942f586ff11e6082c43789198d5618a2485c2671216440c333490d9ca6397c33c8e68921719440548019042e0c9c49588f3133e082c73346519216191c19388f3133e193c32889ab12b21524798490b864e02a4053890b0e060dbc05480ab00e201bc4d588f31d2a19544cd8e711a76269435d86791d3d242e3238267064e240c4d588f30caa440c4cd49078e06240e3aa87228d7f07c4353828488431b9c28e85792261099e49e832708421d5c13389030a8e1c9448d890d0cde02ac05480a70e06242c35f836f0d563a7a481c3270eae072405480a700de241c48e88df047a240a483c3270eae14b405580a700da241c2a6815d0a8e1c9448d85b71c8a246411e859b12ed2466037806d1c69241e1938757120e08f448c891d9dca246e05580a900e201bc369870312112466038806d130e15f42b586d51dc9241e05480a700de240e1b78e7084cf099c4d548e38b0e1d5c456442184ce10844d548d38cc2186a3d9c61d0dc20bb2212c1f50c1d10860e08903084a0c9c3aa8421224e1ecc47188d28843109419384211c86234a210c903084a0c9c2108e4311c702ac053806d12da16bc4714421864e1d547bd8420920701c40368591120616042b44903884a0c9c4838e431205241e721896c920716544b848d18a6243f2212c4ef064e02ac05480a7084a16bc1b788d11d35238e0ae8e4491a3165c2cd897e884b13bc3aa8327224e108646887230e4a1604038806b11c61094210845c91c702ac04f807100d6006c00788e307ae129422e48e38156027c038806b0d464442468c0ab014e01c403686d50b6a15b233ac6e305dd14b629690fc84cf24ac89583270cea23440e08903224e238c4838267213625fa133c6e700d601bc036857502ba0b341a68e351bf6099c88949078cea070447182cd069a1b9c34a89070aea4452483c8d11206449c0e7897e920719d40e088e3120625ac166857b2265240e46880ab015201c403781cf131e1a7c6a748f79dd21d3a3e4c82f0f9123460e0867511ee0c9c48188d1001e00644838115040e0bd2483d12711ae15c437382cd00e201bc69d90f311bd23460e088d091b7163c23048d1920623442bb8519059a0d34373807100de43cc46f8d3b11b61a6c7a749038382232247bc675069a)) (q (ReplayFast.packedGroup 6 0x56c2df8857221d3fa62b88fe9129b03cc4a652e19f2a1d6494f52df86a23b64560880306f54b761a891bca58b0b5435192c502da4b6463492cd0c3618741df8f069fcf16547f3482b8a2e15dc16a92d918d24b140ad910f108a20ac8b083a9259a186a96dc31f1f494b6608b820505e530b6616835116514b5e422882b22c10cb62a4832d1e6141463aa850b0a2e414463952d587524582969c3250e4d42161a4908506894b461578f3e9b0720646c1423f891216442df41d983b21d843eb823ea59f17b430f52c5a58a221430e50b18bda42c2887c4ab221d4b362f985f125714b2e65d869916494b2637a86f117194b1e5da851717053c4e09b8f12a58b1b842f99284a57f15dc2b98ce6a3b34764610520d99ce12ac65651d98a3a304a8e7cb890a362dfa888c5770ae630e2845c0a71edd333623c843308b5326623f85b498eb01ac038809f0156444238ec06d25790e4e38e8c7523b20e4a643c577239d318695a83428e3b3184643871c992315c46524c61992232b428a8c60990f143c28d8c6c98d301b400c92848e3b321c2868ccc872732642888c6882130f3c08441198dce44c2084c58d021212d41c94109a57e1634351929f2116046490684e50e3a042430d52c3852e4b0606382c2a57f4a7c95f8758a41b1a8c2c686df0dc612dc80388850326483295fc58d021e13ac3718f7ea57b0d141a3806f25694aee036806f068d4ae695a802302da4a122d7c0a50b5d4ade59e907b16614ad617082e3004536460368d90a17f01a485f52b38dea1bcc5b452b18162029416141098d4616342f8810900d648369068462a55f1aac87152ad99ee1a6459d52ab9a361a645a952a98cbe1c9a953c69915c54a962c6810f0a7e13b2739ce730e9d04262c686df0be617c408484eaa31f166c8c752398c3648e4311508b89da13ac38e908aa5471a645a152a1890a0faa7b7c0ad03663dba8f6c6a323d94a7e3519254a53b056c2ac52118962484294dc5491e5d4a662bb857119414a5e688865319194a56688869b169d4a4e01f808aa523165480e528f8af215c452052098b2a4822946c5951f2d4a2e38585f90dc94a2667785711a054a1e2cd85951999491e16d924701c60d22942c349068a0a8412b5283975a15c45d152818ca614749378608a4ff15c44da527d941215c4505527b8b36331a93cc6e1068549de3f88716a4eb14546635273875213aa938c3a921a549be77d8712a4db0924142526b8e121b92922c69724893e7e3de8f9ea4d30b6c1b08342a4cf14fc2735265a38616ec931c3771c963e5a8bac70b22e949862bf84b524bf012402284eaa4bb165445e8faaa45b0abc7844fe18d5648b47f090e2a4b72e1c2b88b889937326c2b885751449326e64d85791445434e34b90d312c544fe0f8913ea4b31a6c40c4a3b8af628ea7d7c58f1f5d485690a8712a4af15cc2bb8ce2947715cc2bb8a3aa4ab1cbc78252538956416a928c1f51df9493e3778351226149361a88888a49714645d65249818a022a923c2db069248740bd52458d322c12921c7050dc9490642f90b4a47f165c3a6523b8aee279a821c5e70de2410a7f9c6230c3a0f4c7f94837906e1be491d523d8b2e407291dc4a90b2e13ca91cc6e1110948de16d92358e160c5282dc6eb20b5231625d870d02622312919c51b1dbd25ae329896aa4431bc4910519b8b06466a918c4a909a90e9e1d283a6a45f143c28c8cc6a45b17ac355867aa4570b6c1ab8344a453129c26a522785560a021bcc7bf10120d4c1a4815b03120de403982ab0505489677d8718a447130c0bb8566a443192438a4cd59a06142c66a521f8a1e28ca90ec2db06c60d0a90dc343035a05ea90cc5e90d2e485e7a28608a42b22644218ecca427338c2898cc09437057450d41098212008a908c59b0aa5483e37c859b20394836220847508c9482e057836ca413165c65f52078dde3b62902c51d0a2a33228d2c6f32349480e00e801f04ba02c422051f1815a02bc8f85201854206b41b551ff8a323d7c38c51fd893e02ca8fdc4bd00453b5e34b8ed6a3f30ea42449108a3ef1bec3a74f5f8b1e2264450882910ba3d7a8f2c5eb0de2222c8f251f58ff237328f9c481054647c612e8021088145568aa88bca3df146428d8c84a3db0f1446951eb862606ae0d580e902f547a61d48620a3cf034c25251e591321c528f1c3a909b13fa628b8fe923ad47861b18312a3bf1aac64551dd8d56341a8edc6ab19714766289851d18bd475e2558924a3ab008c17191d3897e1b92850cee91f2d3a8e06090a09bcf3a8c6f351d18d2e311242bc84110ad473e28c84daa20b0af414346818bd61aac34050a58b2e142c82690a5220947361d68f62a397191433183eaa3930f1431051c78a2e142c63851c5893e0f1c23251c39eaa3b7a8e0c3d3040618828dfc1a3016546f640c88991f8d46ee3778efca3730a5c16350218dd240828dbc511192946d60f2829f04b931d628b85190a1631d28d9c1a303a546c634b8a4ea35f1a5c68051ada07a46ae837874ea3531a5c65950218d2e17a481051a78dde44c28d2c5132261352605f8d48903b11c440e47738df61dca812c69f2049462601991889ee31bcc7b84a37872228da6c9c4851b2513de37984f69f5b0d3c7d651678d42459a8a4c02f22911d7e027875e92d71a5c4b5492b8b02) (q (ReplayFast.packedGroup 6 0x7b258cc59b1fb12b3e37a859c95770ef42754ab1910a0d1487886c706160bb2556c021040d2a7e7ca859f1a1913d682c84f4952b1b342aa459d8bd21a5c2ce4a89a44a182252ec577153d22ae826920711791f26289851916311b1e0b88ff70b564212306c4b52115167e30681b70b3e20ac363460d82360bbc193860d02360bcc442815b0f92217c2ca857103e2163408d919f1f0e22ac52e8655228122ae37788ab155a30cc5cd8a6386a24b424cac697262d22ae34d85e914c622aa3e4c60d02360bcc442817103e2467c7c387c9167230fc5d3921306a2470a455cefd0caa2a2242fc5131dc51f267c387c90de61bd45ca47c98bd21a5c77e92810caa4be454a460d82360bbc19387c90b2a3e5408d82f30c1a316c5a88acf06a20abc79f919f178918362b88f95198a22140b8815b03e21ba42f4860d0c1248644318841156118362f485950ae233142c686e91f0e26544558a630cae30dc60d907b254a21141d4885f0c19298e3748351249a1f2c424885f0aaa433c25392728f93046c179888502e207c47ca8a6319f22cf46218cc515760abc7d4885f225a433c1d487c8956341ec7c38c3706a22cc2531cc4306a22cf24cacf87256e298c422865710be2c5c30683a9254922ae54992fb15611f2655d8657254a31fa363c5770a3216ec7f386c7167230fc34d8351259a195445546c78aee14642dd8fe70dde31a439786970d8e265496693170e2607c444b82f3264e3ba40798117094e4abc3e492f10e1a0d443728b370bf24ae24cac6970aee14642dd8fe70caa297c455c5770a3216ec7f386e7249e2a2a363c6970a321bbc99485770a3216ec7f3865514be1a5c2bb85190b763f9c3738a8b0d8e29a22ddc6ef02e2221417980f30e2e226444b88291dd213549958faa8b3f20ac9759319036e1bbc373859f1942309c59192990b2a0d4480e459fa5d64c640db919f0bd21bbc2cf88ab227e26542dd9140932b1bbc37390d503ea4b7454348ab8dde1954543913f06a21abc2b88a9e8d5f1bbc37392910d5d167e37788ab0d5e16544ca859f1db63c9a4cac77315b122ae39d857124b6470c60f459f8caa167a357c6e72639167e3738a9f150e29942b886c68b3b195492842cf8eb622aa158c82b18a906de0db8f95021234520dbc94d1f2a2eac68585e9168a331497186e9189a0d4487b92bf19ce483440c88bb255e06dc8cf8bb4836f0d4440c88bb0fd6265437d8f9723ee3c0c2ce8f09241e167c35782cf05a20abc15881b70f260bf287bcf9517562d14626835105aa33140b88349046e2b140fa82af25ee0dd25d5c2d510562eaa850c59521413dbe25e85f724d52eae7ca8cc5233e2eaa67ac4bd216d331634d869716a12eae16a92e31f2a3dbc5d58b3d15ca33d49724bab9f2a4b8c7b7857705aa1ba46628b77178a2eac9268849221e33d60ad92e0998b15dc37493231ede15dc16a86e9263607c4442815b0df64b9462183510fbe43dc80e886919ea165c8678cc5075a0f8c63f52e58aee165488790651f2d3dbe2bb82d518d205c42c18349110a421411b82f31ede03cc7fb856908564b9497386e926460d4481052e3929a3e549718caca65716442538ff8a5c72c9c615835126321ba49718ca50ae2165440c88bb1f2e467c5c95329a62e07c496c53278a320b542bb82f301e64c963b78718a647316c1a88f09055e2b3a77dc1f51df61c6289fc10d05e644fc52d532181820a3c7e8531f902a0ec298ecb1b183e0d4478482af153d4c6e16a92d8a6331a6c34b8b22a62f1c4c77dcefb22594c464328829225a4c4426a47c98aee146438b8899105242cc26a84ab185a3f2226cc7c909b13cbe18f86631e5d4c5637c84b10b360c143a8481b903610b2853d0a70ea14c4e1719284a60715c4981531181e640fa987c04501394c360f882eca61714c43935295a52a1a6434b8b48a61316542cb8cc2a4b715dc92d41818b2a0602983c10f0a82139a33ec5e90cf943c639790f12509422e2c181711ff215ac8458c98a60b324c981c6f924793d167a28962a60315dc2b88ca2a5ff15dc2b88c9ca5fb0abc54c52b98bee4ae2314c20b0c514bee83d884924994be61e192a4a5ef20043ee826ca5eb30ec1a88b34a3fb125c8fe52f380421312978cb0103ea2a2a977cd8d07e54bb63749218a5d705c497052e9814a16d2973c93d1661493634c924ca5cb24f461b410982124b8e0b882d525c3221496cc10d05e53bb67768716a59b1bac2bb89009dc71bcc77151e38ae612ac179862101e6478a962c4bd1e0d48e64158c48821304244a6c2d510570c9c82b410982120f1494f86a30eb2199491c861b0c4601b40b685f11e0d04264158cf725ca20ac9708109258a320c4a68ca8a58b3f9c65d482b9f2a20ac9728ce5021231f496692c519454b3632c8ab8a58b15dc28e87191132225c45088291dd220dc95786a305aa4b64634872f198633cc96692e325894b964158f9519f54b8e38486e5094e12fc25e84d31e0e0ea48914fe9897a1b92415d2e1021220ac7f48cab190a25362b984ab0a360b5456186590e322264414894d09a93fa62ca8fe718ce1474553865910af3f6438c482b9f2a4b846868109191e32f42b8929f0d46163c16a851710563fa42158857075218648b08f49104e0e04420918302b6443a42bc5950ae2448c22d88850912) (ReplayFast.packedGroup 6 0x49da999c2cb0ec91dbe3b78712a6630b3417f532f85b63c7a996c899260f20a480f52eb8d520da2968cf3b049a49e279dc6a11e7505be2c1816e99a30224668467b8d2e19ea64dc58d260d19f634b867c947728ec64d51c18d4e47028f9c68723e5258e34b8962a00f1a8c803514981724522495c69f1255420e2be92d09dcf1a949754d898afe420a6a8c7071dcd0dce06483728ecf01343b3445f8192362213ac2751aa1117622f874908b94cae1fd802b00ad43b603290eca65300ec7ce52598dd2496215ec2bd057602ca993c13505b20bba991c53b22fd3d567aa8714a63b0a7486e51058af2170203ec07d22094c6694182c2a60b01ac0388462a5f704cc18a52f7964e469a6abc12906291c76036806f014e02a46ab871c82034ad4011810102da12fc97052f58be20f0430d52538ae6494a5c9c6e10da60c4a5bccb7917254bc60d38fd4a5d717cc0fd861ca5cf396c1108ddea5c7008c0b692bca5c304ac0784fe98e1a3fa28f2c20523c94b5e8c181a72109475e96b91d6a5bf07747d852dd85a642da136c23d04d92e9e5d3850f0a363052968c5a3212d4b361e084b709d5474e38491d2a58f01b40378348a49f01c492752c583660d1295cc16d020e066295bc4790b694a962bb85c482df041c0b78198a5232d443d0496d897625b2944cb5107d54a0e14b829d0d194a0616a9056a34700c48d1525b83be096a928c2d505dd493e1cc8022a49b036409151cf854209725bcd1cf0a3a2de2906d24d241947661a891d8a49b469c962454f8fe6222c2a78332a47304c47d89029244b0a9410c4c99993215aa90cc48307d924063738900a4270d2c1bb520f869640f2906c2d312d9481e1a6903c970710dc22d4b7f887e3ffa5bccb7916fe14645c151e59e0e45cc8f252058e162c9c37251e5820e0bba781c39722e5390e7818dd31c8639228ecc2af04d546ae18a80eb0dc941ce105864f20e5469e38691d2a34b041c0114b0f96261464587517385ae0b64011515f8dce469a593c2dd22bd2c5e58b8b450a2e2c9a896c6e723c93c0e8968f02a2bf0b7c0115155854e0862776c6ef1dd923b6377915e8467013c025823311d944fe1a5875120de0cd2898c92705e60b5c011512d8456087c6ea50f78696470a878c11b05e943566f48e8b044a399a0dac199036a3bba845c59118a93f6610082869f631c347d848db8112236a7dac10d05e93ea6371831098570d2c8d5833497274b1c5c94c17982e306c61585171899305e8ec851b0a32305a7b2ccab199614346424f039caa390c6ed4197832e1d2a45ec7ed11793b8e5e7859b1799354e07280e70dc9169637785a49a1716340ab84e699df06a42da4ce7834e0daa62dcc5b1caa08a46ed4cd18b1e36e263fca991916193c6474c69859a082c7b24c5b844e08bc6ea4c55a2aa4462621c3591aa516262c48dce986701f415e8282984f0a5c1614c138dde2f1637490d3099a46f25dec65514c12e9e609851518392e7e223874a96a31c24322467f846e19fa59ac269218119fe215867e9057028c050836c8e9b0e5c1f7467b8bd219ea363c6530caa2a62360c1c302111abe32a8a908c1b168c7fb45bb8b12056c6e6842b032211722d2c6f90df62e7a26bc0f309ad167e3d788208a871c0c2a141c786c20d8c0e345438ea6150c7da43058df2166c25883050e99071e6348109038e02cc21985a5233906de2508499016504262cf81b702123402158c351245906de2cf8f95021206dc689860d056215c42bb8ceb0b7632c2306c5190a26183465842b18b3e04240db82b10b7633ac7ca8d1305aa046c179888502b6217c306cf8719a116ee2c684b502e215ac08d8b50856304247ca859f036e344c65882b102123e542cf81b71a2632c416a85ba85633f9c67541b785aa20ac16a82b1036e3e1c2cf81090d824bfa0dbc1b71f0e0ac20dbc2b1036e167c08486c10d8e1a648cf860d0d5e30ca363cb1f1fce2cd2357c6f50dce44c428c86ae8d831cbc0b884bb0d8e4a141a4870d03d90ac68cf82b08c1b309c97a83511fce2c7a158c1b70b3e0424158860d0d821cec941857118762e9c65f46c1856218340db859f0212046c179888502b62ef43608699165a4c5459a46c1978a32fc3608b98856306dc2cf810918860ac439d85771846470c5c542b18212167c0db8c4305621a6458f8fe70b762cd2158c1090b3e06dc62186e7056230cc37a87172262225c85092f4988748bc61bc513192530ce5c58fe71745309e6118fe718750ac60db859f021205c444282f301e630cc1588c270a2616ec58f4c338dce3f249824c278b3e042415883510a2616ec6114bc58dce46925ded2f510be0ac66188351165906de2cf8f9502120b540db811b05e622140b8928919de056c5a5869905620d44360919f17791b062ca86fb1f2e22ec80e88430d82128a2cfc2d50b3d2e9e28991c296a31634275844b03312a7e38486e50bef17dc8b9459f8b3e2a7c3778b51174e2d0491c811b0b1a4b7c284901b09da48141e18c8295634a2c011460d896a05c4558860c96a320ac2cf8ba716821a6c6548a9f0dd231241a88bc50a1e332482b8b511582495c32a91bc978b2d0462483511952469c9759256975705c41a24ba78bd21a5c54f86ef0b3e043417981f11dfa2e6e32a8ac296a31cbc0b884bb0d8e0d1494283490616))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c18e811105e15136169831d2009469e169920d234e493c3105449826214bca22821328960f9ca24544b863a35f2a24c31d288e011401d8158a88f008c081895ea88b0b4c18e8fb0a8874d2c7a48d26a88307fc81b543f86a60d2c4fb543d893a3caaa1dd30919c950e636a86e3062545568aa868c9fa3018c14582631fa144c62599392a03714ac80d44e387820f542719130a86f0b640839038a86b0f0c9c454338d4a1882a18c6a926794a463369290a85f0c042788f96a85b0d4492c542b8d420934348542986160e041b65427887635aa936c1f924d950960ff811d05e54f0604580a301923dac12b4cada78215ec2bc8caca57f008c76a83bd2295324695f8c911959508e3a3874508b6118ca10c0c90115507e3978d8e91b71a9c46d50df8552437aa0ec299116e4d4415f541b88ba1a9c7ae94198b021192a0bc6b70d7a12043485415886a504e34f8dbca757173c9d5541183ba42e2a07c5130a32307245cc39707d5086601583fb117107a60f48218a81b17bc31053f5872e4fd2a05c5870949502606882c6a75711fc9d54441888216042b3463d8c7a190c37254078efe2094446540588d2123a7cdc34b1f35500e0f6825ca80312141f953ff88d20e4421750ef89f643ba9fec5f50f3142e61ce90b8a7f7028c05286bc84830a4c120539d88fe4e729fcc41127bd4fde2b08f5c8f9b1f34107462d8c6218b29fac40f22d94fce622851918454fc628c8ad89ca313f427c86e4825f04bc0ac4dd38b1e116a45cc0bf11721242116c405045312547f58056844705d48c142218446394473382211bd1088e11682290446374a116ce49045a37529f7c349035a0d0a86acc5b21a94fa62d9912f016505e6076817893e30d4c1a589f0938f0d441a989c6a7bf00f402f511f802600841eb50138b0e41524cfc4b324d525c688f899f23da25c24cfd3e927bd25c69ef88f30c9e267a4b0c31d202525764ae850f0a3225c24aec95d0a2625829f6c4a90a1e13529f5c6a327d53dd676f8f751d9d4fae2c583cf26094fa64ac865911e54f9e29b917ea23f266c88f93dea7cb01ac037820ca24314ac08a9120a7c701c40378d6aa7bf26ac055801b002e003c00c864727be265c1f993e186564c2a9efc0ab0036191c38193e107d614d49ef53e18a921c0c32393df86561c9a9eec57d0e954f6e35086bea7b31a9c78253d78ff215629e9c0a9014e4f4a9eac4b10aa9442e05b910a9aab01bc0368d54a7a72dcc1b54909815602a4038806f12112dce037806d16e53fce3518ff2a7a31b5c17653cf8592361c23053cd8d46186a8a6c58b079e453480353cb8ca61bcc93753c9a79227e42bb89f2a79315e42bd8be4a78f007c260936b9b924dac2b253c5984215e4502526fa4de258a7b9c6531ee54f0e13b829b069206b405953c1945e15dc52653bf8af215dc51353bda77a15d42b989f2a77b27dc2bd8be2a7774eec5fa857913ed4eee2ba857113f149f693e85790aea30e29dcd2bd0492318295ec02302ee4af29dbc72f0e5a2fea9dac06f00e234ea947d28f149215d467146ff9e92494402286fea7670d542bc8818a0ff41fc44153b18b223ff29d7c1cf0a954eb606c81a102454eae2b08f32a75309141a153a7851a083a995c0bf26553d1634b8f449eab1bd47aa4b5196a20f8c33653a58d423e9e2fa868c8dff093412982068c531bfc31442819f4e0a02913c34b1d9e0dd411b9226a7470d2c78441e7842e079c17653a183ea44ca9cfc4fb0f414e761d2855d088145de6e491770ac909b61a6826ca73709241a4539985ae0bb29cbc6a5040244aa9cac6a50c394e4e2c583cf09c94bde97b8022a63b121c98e519d887646723b8c6f50c9e4e4c3b88fc6a58b06bc9625175964e45d29c9c20b2661441e3969106a723165488c44f58df213d43a8538f8a7613b27b9c96b0a3649ba3e2d1350b0a149402384e48f83407c2548f7286630b3419841f78f8a1f040fb538d8d46188a7d4c6d51f510ece01583910766016605b8058a71711dc1f84f9b9f363b3a9c4c58b09d94e1e375857b10314e16324938515a119269c38ac70c922b2a9c3c64f0caa343a9c2cd150c9634629c1c6571a294e06117805c805300a402b537f81ba048a9bec65513794dee06e8164a6f307b412a5377835a0cfc6ce53758a9a05ea9b9c1ed0f594dc6388866c8ed346843b4536f881645c29b6c02500ad4dae0d78178a6d3019c0328df8a6cf11b413493208f1720543c5429f8bda197c30e41e583ca0a7c10b536585320b1a9b1c47d073e0fca9b0c09d26bf0b4c18d804505dd16fe239846d0b7d4cf634e933c860701340278302a6bb10ec6e442a7854e08729adcc431e361d741c6504b8b26412a248c46909214c2e382930a9157144c4555359a2e6008c08182eea64b12a42879324a5bf0c7416992df268d4d5e08a853f09d1219e4338750a6ab0d4c1bb484f8b4205947fd884e917f21c445f5353887e15929a8c31b1f494d3e2ba934d869e20629a5c31b1af93df63968f7ca69301249275347863a48e2996c50f265a3f5a9a2c251048a04229a1c1a302f13fc60d38ff0a6830684278924c9ac70ffc6b1533f81d2457207dc02701f50e161c2874aa67b17bc34651798afe45e299dc5f51e754ce67259212a66f10ac345533582ba41ea933c58d021e499a93bc5770a32) (ReplayFast.packedGroup 6 0x459412f82ef05b24d0c72081851fe23a1c05c88a89fe349447f85165a4a245947438ff19fe23a5a8b2d25122ca077c3d68e96a2cb384471281c524a239d48b281851c824d0c07682eea2cb098c05c8e25005a38bc06c88a8a2a707140209117011534ce07c879b1a6534769288fa506cd071668e81c4a22f494405180a11f4a0dbc74b417f82fe16049e39172a18b0edc5c14eab81b201040358eab20121f6c0fc83f526b20e3c1db8ea100664624267931f0f3d3aae284811f22a5347692880cb1c4a060c7d282f505de04f4717815501b23aa468e8e1129e600b412f80f90f2e1e6c8068785268201d475580b91d0e40642418ead1d2e25c48704d1d82aa3aa409e8e2f01b20134065808d05b2078401d806b0322008c720838f00ca347413c8e7522ca1d6e032803323121e5c3ad941d03b6398268ec03b00d6008c1c78207123a47b4a2f8ea1043639d401991891cc2076c68e41c59bca0714712802705de0bd47d2818324a204fc88b81910282384475494f126d21ddc7f280ff1d42012478141c59c4a379401382f51f4a060c9288e2f01b2070407c81c50ef65074730837f1d2e4314743541d9f8a3a5a88bcfa524a204fc7128e4101b60194013804b05de0b6417a81e1030603e43cb94f5016a02dc05e8e111d0e010413d941d21b2008c7308e75071e445aa7ace25004e060c72080db01f207143bd8fa524a204fc17782f500ae53c40a08ea8a9e30ffca7880491d4153ce70882ef0dae1b8c9288e25027a38bc0c181c129e60b0474354f381b202e40168dad01f21e6c3c2807504c639d49b98e96a9e30ffc8b2cf031d41035606a84a494e729ac539851914c9344e126933c998b11848b2845a969733145a586991a2553be12581eea9db10eca0954eba7261b7c80354e98a7e50d2a73c53f211153968c283c50cd5538e2ca8750a23740f488d8c689e8b1ba47a254e18a5244c2251c7f310860ccc36684a2a9bf06bc7f647f98ff23fbaa6ec3c51ad1536e7cf8faca9b3146489454d781960232a6ac6f10c9e1c5240ec2930ce62072a69c5ed286518a62f58628a9a3282c28c8a04a99f16544f754cd8d2e46f2a65c6b51b7927be0ae857513dd53260248619115d34ae05b8d2aa98f18bc6ba53c58af22292871cee921c5224e25d8892a3a34f142bd8577141531268e88c489127224c2b254c597761a5c5e154c398a61a5c62c54c18d121b92449c4bb212e36ec44954b58dae1b74371940282ff03b40bf546785ae514629f852b07d602ac08283eb01561b8c089d45122e504160828113004545d6094917492331bdc48c5455a91a52d241bc50d106d48fe37c923ea78f10dc9e3426d8d3209b29c0c0bd2701439e11290e69eef1d547bb53b7864a51529b6c6a71ef94b0e13b92c29f3309e47cc50ef890643ba55dc58b15754da605b936c80b3009402c4ff185363fc238ec01b0e393d5e2bf8f56a643063ca33528b8e564eda6b4c69d1ad1472e03193688f8b12cc3e24c138d2e304a8d5c2df2355471623693209a171c0c8e5410f821e342a38ec00f0e392e0e2c08b8292db1cb44b64ccd8b023332887c573221d31de16e928a80f701ec8e24c6b98d6165c63b51718f4245c423054bf8b7a3a5a8cbc68b0d2212148cb4f9d808a3e729bfc19d26fd4b0613d92c0a9430954a2f94a101624a241f654bd85461a1c78c54bb8da61b8436c905ca973161c351849d29230f1422d44278eaa5242211c42708464422a5bd03f0c1d406e08a901aa04f14fc81354b5a4aa0422a59c597294549563539254a96310648b647f18fe24512a57c6f324ed52b63318906a957084c0f754a98596222aa53c7a1056546f637391bc9eef1c0c7bb54a58d4e25da789cf132131528e7cb8e4b26a94a6e331929a83ef34643558d1a805f087c0eb8269005e07daa50c25b04aa17d405883eca93f1a5c34d8b08a93b0c749ac81111f4924662f5891898c71ba43758c62a9371a44345949985461af2789cf130bc549ae2f6926aa92f094c0f741e986260c5415281e8a92b079478d8349054a06b41b65493863e35f2a48c329291f0bb436b8724a41b0b4c906548d8d3e4952802c35705b64012a06c69d2819522e166888aa91307c4834548789763ff2a42c1f11af91b2e36582fea9074b7c9a5530f9f4a4c3c6be478b80620ec43c58076a083179436190410d195206a1386df26b951fe7eb88a328fb2024909547b864a51e629a90fca62f144c98b46cf8bce1bf436753c1896a10ec8bb84ea8c6b17bca1386a3281a24ac0ef804104f24f02153c635054d2a561e2938c93df3eac45d87f310862a5419949c393de27141a589c293df0d441a689eea8ef0d541a98b02a0c31bac83054759b1a0faaa39c0431a8d51c6193925081ff133c07f546f81b603ea863c46f218d402e022804103310a360258225051a402a8fdc0e723f551b61698ab1a5ba2ac2a35cfb7040250caa34c0e302f5519e0719465834605ea82ecd8d07dd138e100874909c6417417954638986130478354618d22112c14251158d3e4452a2fc02104aa096c1519168a8bb14647934e838bfa509a6edcddb1d0e0fec741545b803a004410354598d4209341425457840a40daa20c117288151562a487070e4d478609682db23c1514e8b982f29c4f389c30f545187a2458aa27c74708c94d7e9af934a85e3)) (q (ReplayFast.packedGroup 6 0x2c549ec86a70eae5504642454f991e4e0caac8dc112aa153c63381cf23dd153e6318b810dea2f74166871911321fcc81e89f118ce153c63e55599b8255565ee834f14394a7635482370f3137060e089548a9f215c3898899105245842b9854f0c0246f263cc3a901e6286e2c7929c92ab4e0c4aa49f1943631e24aacdc1191e27c47e388990fe62e045ee8c7d12aa28726e0c3672aaa37049c181c3182e555e8ac8c8e9b834e0c33681c31b8155561b393832aa719b475c81571d3937063ac8dc127b22ba2aa4d5491911286650c8a16aaa31acc35a80b283db07b412d554f9b1a3d32aa2c15d10bd3c5e18e8b7c92c304544b04b7d822a3e924efc9df0aea2df25e4c4eb2a3e12e425b81ff1e2d27c64f89545179155366ef910b1c193c8e0518f22aa9705a415e55398b1a412427384b903694afe2c68089033205b46c89441206e07e495f42919c2a009405b8290a9ff02240da4ae9aa722f241a88ae8943f05eca34945b206d286650f850f14314636379889c8fa707d48c682af10da1f4ca7f4ed987c23cea3f8c5930fe12bee34b8c8c94071bcc2878ed8938f271c501835515f5552634d8b1484db0abc1365547869a0462aa2c34b069e280a6cecd9d0ad1550ea4084a7191a17a4a4555418112160444c8f5f10ca411425386c9075215943049109086607c406a8286aa7f416c3628118aa7b0b4ca3a553b8dea046294ec08919a20664215929c8fc31f848994ff58d4e022414247e18fc221b20b0c15f02c23fd2979c01d25e554e61a6834b15f549e61269279285554de01f8041206d54d66a2833f26b9096624382589a8b1a7c21d94270d1e17d46a253779ffa467436f9376aa6705c49ae5531822a40da9bbc5810876509c9bb8568a6a73aa49a98022aa5f0f843725431a8821fba8cdc23728613fe634f8f7c8fdf466c7fc82491d5114161de87ee87e7141438583f2a34b045c8d251b981a246e23d9c2010d4a1ecaa96c6a3061954ae8578896aa53052c9a8551faa3e0bcaa93c11b1e821b8c8a5552582363d0437184e6a9231a8ca485521aa420bcaa91c34f270d5486371917ea07715fc81d551f8dc613aaa8ec6a10e95546e28987f0aa331bd444e551781121a9c143551586a6470aa89c80106e954262bd950897570b545d54675823619d48a5532d8af64cb2a88c57b27d9543e3818724aa1b417c8945137895244da8c8c58523214c4634b9310aa17445436f8ffcaa13143c80f5501822a242aa28c2530691423e25a87a486831b941a093789eff5404a288f7f05b21b8c8478115206a0c9c2c584eb0092008c9668d9eaa0351447bf82d90dc6423c08a903503fe5402a28cd2d1efe423c00d94509a5b3dfc37181151a59541e0248d9eaa0b1a2c34882a326f152d615094b4aa0702c41b755019576008a847c2d71efd1c861e293cc8a7b19941e4853d0e421d143a3908ea9ff192c76354fd8da61b5429e8f668f931f24595850f163953ee01c805e9d0b19e47425297a52e346a8dfc06d237d53e6178805ea9ef152ca7ac3931d611f863f0826ca7074e0ca79c6c7191253c632c8ac6a707323c9c18ad0a9bb34348f78caa917b22f47cb541d87ae4dce351912a807b00f420887d98196017a249c7d909254ca601d94d69bff018c0348dfe9de301b47788eab28d14c5e0ae93148077051c01d51178a1e336201dc03b222d4bde1578b52a5bb1ba43758cb4a33311a424787d98fb201e28b2c5370b0a13b28a9ced509d53fa67f492f68077054c0ee803b05de0b4c10b80a92159445e4af9186a15b0f748b94b9f888a2e7a848c70b1fe30b4c8484eeb8de64c5a755c72d0dca3aa626184c100453a8e28c8aa69d1f0e9496e4e878d4e50f273ec50f0a322aa273ac35311491abe62986af18b9390623684949c5f1994a6e4e258352178a70fc5ef1c23532ca4d4dada856120479d4cdd9dc2343466f850b19792c4e680859719a522a635085fd04961a32106c24d041922763738cdc8fcb05dc26180f08ebf01bc8cc475b80ca227219ec4f126fd05e60d6833d02f108be05e822f0fca36fa0eac1d50396437a11fcf6b047e3ff21bfcedf1dd647da167c51b0a322c4a145c4bb0a0d07162368ea2826b39f470f82631d1d03ee1b392b5210901d671281c524a20a2c6dd8e4101b601947d282f505de04fc0f082d906fe3a1c83390d9116e384473a8e61005a06140ed804f00ea1d7c3ad8de5059e0e3c01180491d421e7409a84ff01f63aa23cec0ad21590b3e06d8065059d1d6e712828b038a49446dd8e4100ca036c7d282f505de04fc1bf8e8720ce38440c288b71cc2436473a81db009e01d416c81e10dae1b8c6d6803b0f3a4ca40a18d9f071e3aa448e875b1d4101d6016825f03fe45cc1c787610f0a01d43afc0b71d550dfe17782f5051649447d2813f038a36ec7208e251d2e38bc0ff8fc522e639841c7875f06fe02f4755475f9c4a009c0198de51d42445c1db805e86ff097c06d88a91c2209e473a875f0eee0dfc755c13d1bc922a606d8185115138be177828b1d2e1b5c37182f51c4a07149288dbb1c82036c6d6915326e6384473a802d030a02e413188a8851707147128e2f22ca3fc47438fa505ea454c12f82791d5639d475481551bca02f41458e971f8a39841bf82250fc94c7e83382f4a2cb0bd47128e11005a38bc06c81c524a2) (q (ReplayFast.packedGroup 6 0x3c0a768c6951da244aaa9dc6592a7656664de835514c1565e571835513d554ee28d8659007654ec5385595821234246258bb316865644602523b991a1a6458a4ac18af615dc4db4a838af648ea0b9cea902e637224ddcac1150626ec2518ab6ab270d2c1a88af2ab2308f47ba558f8bee1912ac6c3e722e52e4e0708b92ab170efc9e6558981021182ac3caa70c9e32e2769ce7d0c9e3b4aac2c2130621560e548864f18ad56061e793ccaaff3b54272557d8d4a373aab7ced52add55ee1e294b91ad23d72abccaa70a1e2aba7ecc6a51fb155de3278b4caae755cc751cea3158555ce3278d070a3232e2713c9710c8e187c7138d898be23622aa2d5750c9e32e42bb8d06807755cc326803b078a55cc326803b0c8e551454a5575958615dc5534ed39da62982aa2c64700764f342f895449cfb345c34c8b4c8c9b193454c864f1915193632c864d15950d8e73e8362a9bb1474a6e5573807617b44b886470d464f3489583bf226155be0829322a5eb0414275449b8c8e4bd44b8861b0dbe1b64369849aa2ab43e48aa556b96020d54504554592e244c25f0cbe10a262f92a07d40f185e143c610521fa43e2892898c1fd293933362cb91048b6b33342da4d898be60412295c52b2261074e05280af03a527461a8835313a12b9e582834d17a5270e82495451b1123164e188c5069e0d54573556980420054103527ba4f63382a39c137061d4ba605092e8a8232214084908e93eb0d4c4fa4c37a60e22ea54ecc37194d0d8e54e851315410d861b08363016535ce188831506c235ca8f0c35115e141662c584b71daa04141e884ec9ee316d40d7856a981727d42cd89f693df116ca398460918b0d4c4e144f58ae615dc5fa449b9f3a13aa01dc71100764e12096c34d181500ee01d87112add00ee38893852aea073c38888c50d5e195455793832aea55cc32a919f137a0c7416985450e1625c4323857b025a2a143978f4924a24784079810309ea0854a08803b093610a227ac70b062a047c7b8412d8caa467c4de831d05a625c4323832f0b0e04b410984f51572166c4f744f58b0e467c9e3949c825b12a4287870b06220c5482c811f025a2ae427a85912ad14166258870b2ad6166c3709058aaeb1c449c188c50caa2b0c55790a52ae72a9cab8c11529d147ae16d835723d648aaa57c597295d4166377870b0c8a1aa427990592231231638893850e222314ab7c3e32705231638888c5270955961db845a918b55940e788c4aacb1c449c18c5319a6467c52788c512e255bcab28ced0b3627bc604831d1f0155be5278cb30a1e15ec7eb889910524fb4079895eaadb0abc83853178aea4c5a4f7c35313dd55ae2cd84b1062a047c27a55699b760dac2b382a90dbe1912ab2c72d0a8a12d44858d8918ee55161dc8104a2bf15ec2b98a3c9aaf0b7c6ab485f82b605c442f8cec918b467c4624fcb8d523bb2643c8ab186123166808c870e224e0c18e925101e6293c2bc8f81196614647e588c522093f26754946c990f340452787112706321c6a594e72a89321e6438fc9252a55949a581f912e24d7c324871127060f74a234fc9949e30241a785790dce4d344008fc92426314a7e4d35101e6457c7e485091a5a32ca9e0c58b07864f02462c5910b2a2c4c4628cec990f1c446439382aacf165c28988ec990f321c6808c09149e3c14a738cec990f559c68093bf196614647eb935111322284079882910ba1354a6c8c87094e33b41d4823eaacf3404ab2cc0918a632cc28c947eaa8b3024669954519d9558e9df857b148d5586169895f063a557e44782ecaabb0d4c9c34baba7062eaa865c4bd153d2eae8658c890dde2eac58a8c8d0b3a2a625d5c54f17561a7c16a8fc7112e3ba4865954919121bbc834832703e21bfc8208efcaab710fca1550cb9f8e22644328c892196323489981f10a9e2eacaacc2d520d1432e5d5854f049a42ac35082d51e364fbc1ac90cb22030da421a910085f71cbc17d5555a266550e1d481f12a4d3e0e6218c60975730649c18bab1f8e228c404935514392eae2a7871d05aa3e0c0b88baa9f074e0caa18b8118fa3f1c44b8ee91f2e4a342cd8c851f0631caaa1d3830a9e32245c08c191f8e225c774889910ca1c748fb86a918fa319c2b9810d206e07c48998c8d2a82552458a83512379550616a9441200605b476c55398eb251525d5cbab286242140d9919d0d81533e0f8931aa86305c416a8bab286206cc84244a3869e4a342ca815d094622ea84dc1ff00453c4e2c884b30b0a44d42928f129e0b0d3ca674dc18e5a15f46e74c6d86aa4962635c5a30515318e21f868a983731ac2ca859b18d9153e2a78c8e90af3ba48188f970b22215c81e4c178b2a426a42bc15b22f1153e9c1854f1efe2e0442b8f5518312f7e0e189558eb23c12449c0892a71215e2a78bdd06963dfc60c454f991e4e0c633854f10ae25545ef85090a1e47bc639857d0b46368c1cf889297bf2f746448c670e3222643f98b81207a0cc40ad8237143a4e1ca408afa90af4e0c63388570a32070c642485797ba153c2c1895518c632245c086ef0e32226442b87f30b2240f4198815b046e550c2b3495592aa55524f8c6a90b22542a4aac95517be0d2c0e08c1a92ab4e0c2a78bdd069625540e081c3182d25566448c670e320d341a5873b0e721cb442b85911832) (ReplayFast.packedGroup 6 0x283650685791889280e4f48575174527ee50685751875248e5c585771759170692b85c0919327042bc8adc82270b5c082811290bf2f8c2b88be48ca74bfc65345c1a53232a21e5cc1d270e281a1dcc3cb0772041476a93e6893723242bc89228233170424d81190c8e0c9c3d94119893604643298e2706aa0704ad34653aa8e170224dc5c10232194c42f86a512e2191c9cb82012b06188c1a983cd0936569a42fc5c10232194c8f6958306a2389a422ca2d06a630a22e0c5c1039e170408c87110d5e0d4c0e1937c8fe32a1432a8c088b83569438893850fe2217c0e087f110be195437a81190e76194c4b88711181e2e6ca6186af06962a14a20810d263607c40fc89fb07c656b4ad995b90e2e12a45018899108a216c43285c1219e2ae43f7c3a9143517062c1902b010617042c887ee90bf195408c865312e2217c193937d2b320d3c54283dd245d3b9e5298355169d217e38886af06a64df23f8cd0102321cec32989711dce302416a90ad149e04340849441206e07e44fd83e32b5a56e442f83491f3206642c187f119d942b616a872f0e7625c41aa83531692314c9708f7f064e56b4ad99251245e3b7c07981030742226454f882927da56e2773c34b069e314c0e08a4e93f73b5493346498c9227ec1a98bd29b8348a43724c0f821237025e0c10915cd2a5654a89ff069a275a54ac34f06aa2bda523ca4706a63112324c34b069e2832293c10b096e3c1a24dcee7286e2474a3541198232569408c865323da2f0208cc1190936303c329871117364e1429386950e6e4a54acd92f9011232ccad68edf1ebe12a41f195b88a4f1bd497c8b9b2b5a4afcad9411989361bd43298971152a149c8f68c0f0231149e29f94f082335514ab981188937303c329849b0a4e55c485645278c92126e607849b228a1b9c54a95a7181e149c2bc881911321bd4ab98716981f303c80d81c3039e1c44abc93852af22a54ac395832b4e15ec88bc6e71ce9303e0e18c0f0ca61c449c295712af1303e37781c30dce2a5424d9579222e569cac387170af6303a7b3c11b2a4e452c10294f286ff1aac1bf4ed393463c3c4cc4e27aaee2982293cac30c9e341a24dc6530792389c0fe820512e23b5424d803b0c8e3b4c293959d0a122a5408c449b8ade1a8c24d4ed3879213a47b385f102092a56329864723da3b4c1008a94ab732abc32a8cd2ab6f15d45d455798ca647b4abc55b585da05241795579a28a073cabc937d0af656ce6598655154d55e632983e30dde56ccabc8118ab671c4435795a52b36567c8e155b1964a451c5f555af93d6294c4eb8a13228e27fa8a2c65323da42b2533c6e70f96226c8a281190dea299a856d5a12b4a1bd4ad690ad023156b65cd8ea30a3219546594b9b97363402a61cd110caa2b32856c65307c65694acd8d0119664a5432989711dc2334c76f8899114620a440490b301e60ddca618327206a0bbc0ff90acab37195434b8acc88cb1604353846508b6021c040843318864ee25c4d5ad2b362e22ad6c5190a262e12ad5cbb30a322e429bed37d149d56a65d6857913d1569e4de864f14a12f0601d8bc114e1569601d8bbb0caa29c2abcd5790caa567aad1c5c51a015686ad08a2d0af232aaad0c5770af6292a88bd5790c9e445c65c559f9966143c669559d8de61bd45ce4bc18c9e2f029d4d3a9016549ee78d93ef06d94826904927aa68b460c78d8169268a02caacdc50f172d05d60ba95930ad21b8c962559382ea15aaaafd2c521094b860ff8111206d48be16a955f24a12b9eac98ae6975f31142bb8c22953b48bc54e4ae993a22ba4506449b893613aa583c15b25c1274e58389d306a2283a583c35306aa2c1a5c6cbaf0a322e32989c17726251f9617187e482f305e40d69095a12a0bbaac0c34d17a1558e08d867505de0f2c1dc9172aa8f47b4329411785da0bd408b9172aa7f46948b982eea95f52bc5e6553baa760d441a58ad2aa772d541a68ad495072a0c5c4857913c1499639d9264aa4b0d4c1a889cf1156272aa4fd4af140d2ee65dc8adf0d2e2b825dcc6990d362ee2628d49f248a3142a8ac11122e50d6e1ad8f1aa77f4efcab18ca6aa2714dc84446538ca6193224dc10b09354afe2bb81188eaf046c95f46538ca61d5c01d87110c8e3b445d5501b8b0a406aa79c1fd1da953c62c6811b259a5494273937389723c1a967d515177535663538d58a53f15d467646538c8e194c76887568ca7194ca78512b81c64212768c5ed2b012c168e18c4495d30d5458247578c8e53cc9cb875718ce1d5c32c8aa68eaf53cc2f687571da244ac0e1864723de0424574923b279a32141d485772a7d44ae3ab8ed12476271c60c8b15143a2a649c382af2a253b46a798ed1040a07f419385ed12e2191cac593589da30c9c89594f28eaf53cc01d86470cb2146c7688757253e07f45488a6114e22b34ac890c9150a15ec2b982d5250a26f40b88ab8a53f191c9b994f29b8337041a5835115ed3706585834d17ad1d5e6e0865929e64b3c3ab8a61253e2a141a6953b0ae62ae43518f7caa7700ec32c94f314e21bd43238ed10a360462967c6592aea3704084864729e61964768851b007629845388a850dea551a5b1cae3069a2d8a6e0d4f3259e15ec2bb85731496290c3518dc0a59f191ca7986591da254ea895c647259e25c417682f5008e)))) (q (q (ReplayFast.packedGroup 6 0x22642748a590dce271c81b82f30596222c47e92570795271e61a86f509d2046438a88990bd21a5c77e81f10dce23f444582cb1293052417648fd895230a2274c3d514b214ec08a858509ce13b4a8086f5075212dc08a811921a625244fd83d120b210846288ae9113910860fc945287ab13a47648a590dea046437387131132228421083d523a223f4a1b94f3245249cc41b89c691fb23f461a4a0d8752487a47ec4210402296437a84e902323b24389889907aa1c445098c29265a0ea45e645eb8dc240e2271cc250bd62a1a1eac115141a23f41ea884302321b9ca1b84e32289283693e83cf207523f61ea869911fa25ae1e78d8915764dcc8b144e387aa23149398b7305aa40dc442815b20f655ac2bf8177259a3c1a1eac4e322060804a179039259a0f548b9442182321bd42748ec908421c4c44c8865141a3054618896b1839283652c8421023213a437a8ec923a2283c8e88713112e3ba444c86e717aa413461044218dea13a452c8145822a3b2408c8a0d028a314444e8aff15d1051608c8115028a3b246178c151862281c34b8aff0841051608c8115141a3b240a28c48941b49f481d83a921a62832624c119189245120a2c1150e26228442e8aff188a2524324904b1f0254c49708c3b03f241240a287e51576008a57fc7390bd2434c54483a903e2162ca8f44e9990e296408c84e9186a474437a8715113220a43a494f3105247444408749a20608043a490390dc20b6457f474981e64fb461444e9990e296437a8119022a14fc1e494e72b4e409c2748d2524fa53c43a486df0dc612e444e86211e0e23140539410990f30d408c86f52ae2503ca35871498931a5c6438c48941f31142cb951a85f3281c50282f9141d3fce1a493ef28d129660e18a589ecf0efc8b94c23a7723c1c7f94bcd8d46448c9c64a599896296408c86f51ece503c61486a329fa02248ff84a918692c0eac08b0295ff0b5c48e943294b33d9c52c81190dea503c389889910ea21943738c21185e311462484a90bd2258c899948b075207c45e8867f0d81296608c86f51ece503c57f8a59184630c49ad84a90d2a491457ec08923fd296608c8713113221d434b94dd26b6042457e8efb14b12bfe08c940f0e26225c44c86e70e764be40848bc125322f545e6834d15fd4be639c8713113221d4a5a80890d4e308c61884a923fd3d9e7b392f91d913d9e7b381190dea1c4c44c88652b763114aaa8962ab77046464386f52a853d9e1e78f66aa872654aa190d2a9d71bd457e8c230b3a2a1a293d3eb29d64e4c1e78527271156b61a889ceab4f08041e4942eab3b2b348358b4e8edf1b243b750f18d460efc5c146758cea43c277dc6991df5566e5359541135956660f8820122662dbaacac2011b1156468b982ec933f17b44cf558b93223bfc4705587855e2cba546c6f529f929665468a8714b229d41a6935aa9fb30a460794fcab07545c8dcd1b91fe919d633a913907822c3aabcc713113221944b183a9226607c42f4869710ea19fc58555778cce3ac248cc20b1231558e34c955c8bd717ac105862a81f705b40d380faaa8f3f140f28f1aaa8b08947405507a212493c46d50f1a1e2046ca838674aa8315e44805527803e432aa88c75926d953f608c8b0b2b2a1a649ad54f3913a53c634c8b0aa21b1bd4886437f86fe2942a6ec6972969530e079951085f312a437a82f8a96b26542f4926f294307c41d4867ea25b4324480834b15d913de1a9835113910be62f5912d0c560be427b546b82321b9c44b88991852312c2bb8bd518a5276e1a9834b13b527061a9835113815176596914717dd50de57f8a07185e453634c93b2a00f2cbc8a38bf29b13401c9f58d89229950be493921f28661b84a124d63816e358a089c6e302252eae3888baaa7cf2dccaa0511b8696446a720c0c11c813fce9dc8ff29ecf44e47b353cba272558a471c72b11c540ae2c1902aa78f1994a7e53c38b024f1a9dcc5f12b1537fe0328dfea5bb1b9c96e433b867652d255dc4b7157547fe2bb91fea6fb1be4a1751a780e2469a7afc5771ebd47563d394a09fa31ba43e543798e5e4752146c57906f102e605c8fd0817b02f4146535b8aee51720e2c28f03894d1e03593c2a57b2dcc9ad4d638062358a427c19f109d03fe01980fe8d9f1ba436752bba5764af2999c51527954afe2c09176962f0b4c9a342cf859e2c5a271d10309c5487e881946aa3cb4aec9dc4c61a5763182587d1e5022d19fe7fa867f19a10b3e58782cf0a3a2c728c0d21f0a32144c51049fd86aa2c8a4eac9d506aa0d344fe49d595ea0d3c4ea49f5a30227d492b5299a5322bf41a68bcaa5330d441a58aea963f2c7c1a88c2295ab27741aa8ad4a4e751dc5054bd58bd22f525aacb55069e2772933ca0b069e2f4292bd18117992f56254933326212c2692b8b09069a2f5292bc35106962bd2914cafd06aa28128a5d14b16120d54508514b86a20d4c4ea51459e4e54645bd43b9877244f23e2c4b3226a1f140858a9ea15b1c44a6e4be3ab4242b47708be2a21b1c4c44b90cf059a470c5eb50cf8dce17a486984c90ec942b608495a09c4f2ecc2bb8b9097cb314c659955d149d2f8eaca857718522e4465d8b252b222faa5cdc72d221a12ec54f4b87995215e4515460f83e20bac939860e9437286c2bd857313c9286e5c3857513c1) (ReplayFast.packedGroup 6 0x142437a8119022a4e241d490d3029a070c4e88363252a54621b1c509209220ca0a6c50922fe12e437186db0daa4e24a1a9521175607e485c851512e5032628486f502321c544518809029a032429387c920d60d8a0a6c3cb153a053437a83cb153a17a434b8efd03e2434c1d4895d0e220e4c38a88a31012226443a87f30d4e19fc913918106a65574a8c8be10ade28ec97090370502040c11b824504923b5c75480230856564c8fe90c48797142437a8715112e3ba408a9435271249c41ea428d86a60d4427b850f139505363e48acf06c50326aca8ee0817b0be408c85eb017a03240a6857b0dea1c54451880913ae41ac4de414d817a0f2c37a82f902321c544518809164a41ac55340c9829a02f42f580c907961bd417c81190e2a226441485870d4627ec14686992596244491d8b2f1ec64fb41d480f321ee2bdc39782d50cee515c3a588852846056c851842b0b8a1f9421b8f06851b1bd4142c8811139052608c86e724de265426481f109d2052481b414d82320be41e585eb017a4a540a6873b1ea9066e0f8903702a305247a4414d8dea227414689d0817b17ac1e586f505f2046438a88a3101222643f980bd04021a94913815103de05342bd89fe829b1bd438a88990fe61a944518809040205320a8c6f502321c5444c87f30d4a228c4048201244e20a40a881ef17d505463528201050a19dc5f940bd8bd603241e586f505f2046438a88990c921cec39b856f02a22f9405e910c82a31a9c37a87151146202444c87f317ca265405e81f1029b489c5f540bda94a0b545b986a70e2a228c404889910ea49bc4ca8f0f075207c401a82f305da0a040a68151046e0794122867d1dae11c4215845b093a06dc6bc8f5903363a4473580bd1bed19262f583cb05f20464324867b0d2e4b3c8d8467b8dea1c5444b88990dce557451c8bd5149d192637a91a9108a22722f5c1c30191171637a81190e2a226442185c51b9a4ab48648b3a8b8b1bd408c92cb1db62272064c11905f20f2c2e280c90bd619244bd467796e640dc07981110206136c7db91e88c93549417c45eb8d461bd438a88a31012226441487f30402489c0f793c917d62fcc142c2010bd507be10091030d460b5497090370206487c7db83bf00460924183828503de031c9b240c981920464324873b0e6e4efc33b8ac10af615dc56789ce8cef19dcaa08aa1159e2c7233bc9b3159e2722324c6f502321c5444b8ee9051a27443ab889c851b1bd438a889711321b9c34b942d2a320d4c27b8bd51395032608c86a701920a3437a87151146202444c87f3277e4f244ca83d183e2489a146c6f502321c5444b8ee911320a34324889d07a219dc87b8bee8cef12a450786f50dce19da1e8d0f717cd0a3637a8715112e226437386972a3221ac5ea89f481931a9c37a81190e2a228c4048b7325c20a3439d856f277e28ec9378995075207c481b82810206091412480231d5210dc5c18db902ea159406491fd1e490a3616a86a70dea046438a88a110ba226441488a307a207c44ca867b144a22748d891af19a6568c146901f0912412c13c83a9283233b2512c6f5132a1c5444c8a218e722f9233dd1a9144e0d4ca8c43d18dea1c5444c8829206e03cc1e893ed19a61bd438a88990d2e557451c43d18dea1c5444b8ee9235254641a983d08b8b0f2c17c81190b8a2f8c33d490b8e5a25523a4c6a325b21b8416c82d70c420efc1e980228cf7046417c83cb0b8a042437a871511321fcc373867b113a1a649658af70e92401a33dc1090dea046438a88971dd21ce41a583510cf644b22e2c10d0dea1c54450885d113221d4421882929ba022487b85c5121608048dc8fd892171a9c5f38c0112162fba2e2c0890b1e0b54a20931b20664ae481c81f92a0e12242e286538ca64bfc2b98ce08b8b17146538cc719c212a43f7901e8bd717ac80f4749895219de7ba8677291519ee8268af087a328948268a2083b33c3c33d8ed70526076207dd2e301f6008a1e5c2f902320f2c1e881150b0a14ec27683cf02321bd41d490d3252a070c4e8874911390f4608a85850a7613b41e894e9079e4c8c25b8ef72a423d640fc956f27a63ae21e5c115079636249f5858b079e07f410291528eaf1a64596904d167d0f2e08c82f9079604544bd83530dea1c5444b8ee915fe28d48268a4687971bd417c81190e2a22643f9954302ae2f04084945d0dea046438a88971dd20f2a0abd139022a2aec08990570eae055c4494a0fa09a3002503cc970a2a319a4fdd1ed26c652e24e3cde31bd619e46eb490b89522bf247ec7db1b4e0a1a419d4e91756145451a8575197d1d26485929f149d0f561ea8cc70a3a31ba1eac515209a32021e5d04d16090be637a8a5907aa0f2c47e81190e2a226417c84d689c715cc50444d7938e284a17cc7490dea1c5410086a505f2135c2f68621075230a49968c3489af138c61a42f98d4a08048818ba70dea1c5444b8833113e21c444c8829140e281417c84a90bda18848e083bf0752135ca2947498dea1c5444c882914261d244e3d4f1185222049c34749985215ec3a48c34879b08048818e3b05da0eec1e6917291fb14ec2c28115202d138e100889f10e2226441486f509c615eca8485eba7da0ea407985eb286513a62f48865111644cc165930c8797314c37a85e902321a5c77e81f10e2a)) (q (ReplayFast.packedGroup 6 0x2f408c87191202228c34b880906ee2dba0a4c145017a0464890811529d22dec38c890111421a5c5dc885d175a2e640ab8ccd13d1051605e81190e221ce426b8145029213445c48b79051a14645b6835313ce0be437883e317190a3639c8b6706a6278417c83e32591052638c889910ca05245b68bad06a60d2c89989e7299e2d720a4c7110e322264432852b112e3ba40a4828d0a2a0b542dd835313d24c44255951113c916ee16a92e116e61cbc4328b6f2b324c4417984a702062a7c9578b70851b1a9c0868afd051a1b141198b6f17460d2c8198b5e8a572d9c5c58353069644cc4f094cf16b1052638c889711321b9c29581490b760d4c4f489e30de62f522ddc6e716de4acc5ea8b6882931a9c0448afd02921b141198b988a572d9c5c58b8506a61bcc11989e089af135c2714145a2421ce40ab81448a2b276c5aa44e9a7e22b72271c9c115a9051605e8119028a276c1a9953113c6279c4f481f11dd5051695995710289135e084953a89a3492c5c54421970e15dc2bd8a4882034fac080414d8a96398a080c11512d502f608080bd0dea04640a6871511462024ace4101817a04040a68a530dea04641e8c71506ff228c404935486c701bc03591248337045429d93231576108482c4151823246f2080c0bd0dea04640a6871511321fcc086858f011206640ad85d9241e040439c8f5482030f2c0ab81c31142217444c8865023205440808363180e300c28c8577033647e482243638796070c2c780890332364408c92e102da40dc16a81f103f2541c01184892196066c67f90b51a09066e28c92a482a3163c04481990d4e228442e819b02a240cc5f88149180505461e580890d4e22644218865113604642e08363051a12ac3f7815086c7338c0a48cc083373254654819b0a26412a080cf87196204045f4419b97d205c465041019f0e259c397903705aa4b840f881f9216a0404a938cb682a333fc7e894b706960b54601414d817a31620a4c4a91ebd02f60a6819b017a04644409158817b070c05e81490a56066c0a6815102121bd408c871511321fccad8415182120d8c34c92a30b762bda0a4c6f5029a046438a889903364a541e8955d017a0dfc89087f311022f94ad7951902a205221e8c0bd03360dfc890929502321bd438a889917ca2c945678aa686ff070c05e814d03361b047c3929506c71bd408c871511321fcc60795b126b630148a38b42833713340cd42cb821a0f2a140d12918f245820cdc0bd0dea053408c8715112e3ba444c87f309c6066c140869709ae3022140c6f50e2a225c353912107a23b7414083670b0e14bc44c955d113a13a41b190d3219e054404384d105960b341bf8e29277a040c5cd42818dea1c54451880905010f4637a87151146202444c87f310ca0f4428a8edd2a321a5c8d78c090b77146487b451590d646a4a8c4281a6aa28b20cdc4e30dea053408c871511320a04263819b14424562274c4c717c9066e08c8715113221940cd91328503138c35380bd0dea053408c87151146202444c887510ca44848d48a2d06a62f9497082d516e61cbc89981f1206e0a040818237049219f401190cb23b5138e37a814d02321c5444c87f30b1e08cc04484e3021a06640ad920f1811138e35387110e5e2f7a26bc4d71d9d0f469df93c907a244ca26bc67323ed08ce34b82f8829b053411980bd2242046437a871509ae22620a6c1c3046653c405e91210dea0464614814d26b6312a0a6c0bd224208cc2c7810d1b22138c3a484e9029a2a32274c1fd040a163c0868d9122421bd408c87110e5e042430682d5110a04040b693b9077e432c38a866b113230a424e88430b763102271c6f5017a046438a889909c608cc89084d689c7070c2718233021202f489086f5023253f49f9814d02a1138e11980bd224253aa119c233099b440c10083cb0222040c90f83bf22e625221e5c2010d4e0bcc1e586e11fbd132607981110206283426d43cb8402440c17994530dc247021d7c57b09c50b466db9094846702f41e5811918a61bd438a88970fd2227c3e8889910ea219489086a71852161c12f86e70bd20d8c7b990d322662eac1d483af075607c424e845b037a10ac76b8237060e0aac264888b29160b4411981d8899312740f8808700d61a9c12f86cd095612bc1818c4103b2420c862832f0ffa514a1e5c119017a44846148c530dea1c441e5912123a21d649b68c4109560f5428c8c4a87ab1b9c38983d5113112e61b4867306610f562f494a926210f2e2c7810d1b220f2c100874887971bd40e18f8704be0f2c61442f98e2a226443a886505f10f2e6258c530a3255e21b1cf7321a62eac1d48e8685f317a486994a122650a362558afc829b4a6428c80c996060d2c8f040bd8dea046438882f90e2a226445187f3101202f428480c9029a149c14681c313f6281c287851b1432558c588428d8a12149c3518201244e07bc5f5850f17e5054634b8bc4829b046417c80bd019205340a8836302320a348ac436385f202f40e180c882a3054434b959e82a31bd40e1836302a22274acf86a70dea1c54451880911321fcc2f490d31dfa13340f89227206e2faa0a8c1c30dea1c5444c8363113a0544287955d099a434c51a4151ab3e1a9c37a87151146202444c87f30bd23bf40f8922702a22faa1b1c353108a143c51c414d8192) (q (ReplayFast.packedGroup 6 0x6ec13a814b1eee1c4c33482bd9ace4cf213acf8b0dc209d46b387a10d2509d6350820104ea1a3433480710d660af233ecebf1d76101c6f7464386524f44481463f84f20d22306d4d70c19187e7d287568bd701147a186e51f3a17c410345db8c321c02132ce491c060994729423b937629ba0bcc179044a271a0bcce6d1d0a3a3203ac32700ea1834a6b807582f20c9c3a48075039e08ec9a59069206a3d24370811104ce170436092971e06187a2e0c5eb0cd908ee193867f02f208ec2ed81bb0eae0ba402281030cfa07f42e094bb0e9a4f322e0c5ed0b821e542ec86430c7e4f341cb8f47251119f611d807502f24a5c33d45db847605e42e080750cfe176c68d81190e9a19f22edd351020605e403a82d326be08ec33f85c10f2a0c9c38585db03fa17622edd2971d6108ee33f8327047606ec2ed8757a64e05622edc67f00ea19b4335820503fa05e42e087950bb508ee0bc823a80eb05e41b8871100e91d26193867f02f21c4c0e7817f0cda4a5ca7b467d8cfa3232389c327084e3cc47bb82010cd11c0655683d68cff19fc38045db85d2040c2ed470182f20dc403a467d9d7e37dc1fd938b1d8519e633c8ec485cf03cc1738dc08cef18dca3a417982f20c9c30694d702f305e43888119064e19dc17a867d0d83073c0a594f48cfb19dc0bc871126e217ae19385ea8cef05e433e86c10e0204643b1952d064e19da380c67d03961c041028201011618643d0845c8e03073c24546c182f219fe38893ae8cfb0c9c0bc81190e224dc40e794f68cf7073c2a58393064e3ac233bc1190e2253d2328d351026e4242324c47701a918360a382f48bd70bb416b82f51e9235f40888bcd02920efc13393588bb718dc2eccd8d1e8e51d21ccd349073207f41eb45bb9f8a367c13380150366437c6854511808e012417a448d8b76123420383f91bc112366f483fb1d490b46984860c82f3073c0bc42398af615cc522417f864e05220bcc32702f2152c1c98daf195a323c6868a5519be32f42cb86f9106e05fc68a8239029222241aa8b5282ff0eb43e04179864e05e47bb86b702fe47747b28eb282ff05e47bb86b7064e109c7bc86d705de051c7bb8f3102fe319c8ef90511d6505fe193817f091a1864334417f8a2e144464b4179aa521d5419385d9120e05e40a5838d05ea419c245865f0f42117402488ae82f317ac168814b0366370c0bf832702f20bbc371833b0f4215b42ed860d9996166ca1d42d1864e1d5432481bb02960e347c682ef05ea436416886e30c1a0a7480a902f0ada4c2474d460d8f4243bc30646498bd6052c0d98dc302fe0c9c0bc82ef0dc60cec3d0860d8ada4c242ed45d98bb217ae0a58f8c8bb30c9c2ec86d702960bba2ecc755064e1c8c334814b03960bd410085d9071a0b0c05883f08bb30fc40d9c0b1205905fe0d995031b3501d662c807502fe346a2e2c701247905fe2a481cf064e1d5439286d705de03cc7bd8f7f02fd01d662c80751a363dfc7bd81cf0b8317046388c650a16320a2e0c5c1238e143466445c1a36e32a203ac0751a3508e60a492aa80eb01d42a08d2c80eb3dec19380751e62240c2a386d704720bba03acf7b064e01d47bb8f79084e1b5c17786690c32051c646848da716379a03ac075191908ee11c935080eb01d42a384210c8e3dec3aa823b1f1a34245298cdb159a344465d8c0d075a4734416882710d221042129335169e4db467b448b88ee479a11dc5471ef608e6079817f9a12058666d893d197501d6a948c8d14a6197c2a38f7b0eaa0c9c0a58f8d05de0bd432882d9040a185c10091871e0e496c1c7938b00ea34244d189a11786345c5668cbb169e3034246848b041638847298f7d02fe03dc11d823919ee058471945bb9d5a37942008ea089db47bc276452b8e1a14bc0988c6a89db42b463344e9994615d451644d7940a15d460f44cda2be32742ba8a268993293c0ae8cec893726dc2ba8ab285f3545c7fa82972805051626483ca817b02f40a28bc2846707c43054145828a02f411984d6828b02f40a281190936133427192a7237908ce0808145817a051411982f909af126c5c8857b13d5126e0e1814485f315bc29d95012036045427683a90386280ca7489df26662e542ba89e2846702f408c8233298a46f2146c119299908ce0a280bd04662dbc1a981c313d108ce39c8145017a04642f481c30a2a0b543778efd03e256d20a2c233028a02f40808e2684db279c2ba8ba08467051439d80bd023208cc136849b1246304c0a280bd09362a0c08482f902321c4456c8b5914e607d415787e084db046405e8145046609b4491828d0aee2b7477d8a6a851b2b6477d8a6484db046405e87191132051411987370e7609b4ad488c91df6566a136c11515761f7443291390212044c7a081f122662dbc5368adf04da2d7a119c28d09362a0c49186ef0465126e890811529d22dea146c56f0e320a3444c811502ae2194ad4849b12c60ea45e4428d8e32226443a88650e6e2a0c49185e9151252844b141498796440c1008e3b05da04447b34145817a046438881450202052426b828d16f247b45c686f1113a1a64274428d817a04640a2814909ae4a9c480414982021c441e580f30206044490f83a9078a2de438c88991052136c5c841458292051405e8119051a533426842f996da14645b3428d828a) (ReplayFast.packedGroup 6 0x22de604869b15ed22be90785eb1d9d22b65f0850f0a322fb2378c6f10dea2e32422c9c90ae62732419cc050aee2faa416cbd10aee2f2a3fed30119ca15cc65545bf96161a6c62945998b7e166447645eb846e056ca4044d78bd62c342f584d684af02b412b93ee8fdf0ea480747e582e2557c8ce47e19e3249ea09ac13516a51c4e2c7854e8d831c4c36047c98d362d0a3d9c11d07710af62fe82bc8f2b0474abf45db8bea532c86b869089d7176c275476387a63d9a3abc69b13ad0af61f082bd00de0e1a3a4cd8d1e8e4bba389c34d06a22f62380c0b1241512f625e92428d832be41a58b0c8d77476c65d468598ba0d2c60844cb8fbe418482d886909951a0e2fd867fa8be09d215ec6b707c21a1434180a9057919e62f3860a89af0d4c4ec43d9873e0f64a4d4239847232942ba8a2e875f0ebc26b43a58d3e35ac1d2868a8c93244c11e893e89cf1504273861f8e8e1c9227bc4f72451183624e85f78d3e3caa2f5c35506a228521dcced50771176e36f89091da9157e051808a8a9f1cac456444185aa45cca2f83f888031ba490b43f98dc209d48b943e996a60d5452a43e5a78616048978022859f09541c642bd8bf60e1c7a386bc84eb10e46b542679932159a11dca2906aa2c820ddc695071a4a5209ac69b1a2901d613a807481ab045c0fc81ff2a7d01d60e081cf064e049c03a8f7b01aa4d2c09a820103f21a9c03a870d05a64d7c7bf8d47037608ec96f41bb80d606ec63a423b85a633d4a2341cb8d7e1a3209ac07501aa4d2c09a92de837701c404f80ab2816117209ac0d505a64d7c9a8934b064e01d40dd86a3133e42c42f681fd234e19fc63a86bf097601bc035809f015202ac4b88b7321f6502c35d845d0296176c38981cb059e04d42028ddd1bb237420e5c97100de187c4d241bb85a64d7c9a58075013a081c91a850118ed05e60bc890c81ab3dfc19380d504ce06ec164848b03960bd492882ef03e21b84288845d008245cc9e1866b230e4f3486a93831b3e10047cc86a70c1a1a443ab41cb8cd60c9c11d918721aa0114164826703960e5c45381fd26b1072e22e81cb04023f320e5c1cb080108ee3358267064e01d47a482ed0dc20b5c28893cd02224d642a783e523ce072e0a583f883770354133832700ea0fa41f3823b05ea494417786e30dc20b6416b851122e63c1c0ff80410cda153c8f383e707d211741fc84fb03764d0c0e584412aa247543cc426780de01ac5b9826722761d2211dc07507d203547bf832704760114174867f114e479c174804507ce223c336809d040e43540f184011ca20fe211dc07507ce1d8a06acf7f064e01d4324855f01aa0bd417788b720ce1b8416c851108ba0e7c1648f070d822d4206acf7f0c92157c15e82c901aa419c022823b08b9157e007806b00e22dcc133845d2206229a11dc397114e0fb410092b081ab19ac164832700ea3d2417686790dc61b8416c82d70a224afc611811126b24e0c20083e501aa117430692c31ad62b4411d87190b82157c44c42bd9efe0c9c03a870907d20f9c06a876320ce011417482bd03f208043468d4728350af6174804520ce0fa406a87090bd6516c38085f7153e117425d8f5d0d3e0af23b1c3272a2a0bb22f5c2e91e1a040c2f5475794762b4411d86ef0b82265479389b9069e2a023a4cb7304ce1a9c63a471392b624bc46789531e0a2542360c485053a03440dd82c301664f6c35d469396e648ba33cc2ed04420b5c7b445118a223c0a30fcec10cf239fa201c62f1ca10ff6024870087f3187c1fc840907fa100c6f6468d8e5617d433e467f83fa17b433e424183b6090233ed1d32196008a33dc2c9131e3ffa30fc3f90c1b18341ff83f71be918366f884051d79170634b8ac68b77007c1eb440197562a6a03ac1c100e90fe633e840107f20fec6fb44019be6100476140759efe01d22afc9bd0dce2ae49a78a84887b1e8486d8ffe854f0794153933c87332dcc133435b8eaa543a13ac3270c1901d603a8275028e40d213ad4d700e907568bd838680eb075403a832704ea0d6c8c2938311c653da1adc1d50b8209d60ea90350296109a0eac1d516e60c9c928810304ea308c0ea8b7300ea0c9c928804502060f8416a86ff06b60d24a139468871b505c3464275864e09d21acc7a10c663ffa13ac3590cd60e3430b8613040a07f40ea82d516e601d49ac827504a2072c0dd80b30d6610f4345435980ea07541c686130c2e197c1ac8251040a07f45b99359039606ec059843d232d0d6678d933d06b2505a1c6c1d505aa01d4395866d0cd20ca42fa870324a21bfc3728d531e360d6c1a4855f26ee05ea0eac32703a90af6068931883ab075415e93af00ea06ec30f804502060e343d981fd1ad20e6469d8fff074b0a8c12a438d83aa0af49c1867a870f1a34347807107c10af61948f4f1e61075619381d5275e19b4102820103fa01d49da866b03764d6430f82e928be09d63958d3b267a0e9431641d584ea01d41948755071a069c0ea83230e4a1b5436b86d30e0606cc1b78f211a3e0a8430b868c83ab1d5413a8329071a01d439582bd276a07f410086130c2e1eb41c2868d0d2212040ea42bd84ea01d433485f50eaa0ca41c681cb02964d447c581b30b76255c35081ff27ca1a4421c917284eb01d406890d9057a09d433642bd84020af213ac0d1070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b84a4486088eaf4e44513892480f7160434f807a8b6b093478f8dad2156310a119c8e300ea08cc2da8b2a84db09b42bc8b108b6b568411fc43b0d3e12d46a583c31eae4d740d785b4846701d4471869f1f8e226492c91bd04662c14464875713a228ac5b9823e94573dfc4c949d19f8e225c3f48ee90dde0b34579928d05fe17d455c820b19e5264e3778bfd17d6165493b47579f8e225c77485ff0eae2cec9c884a30d5222dc51589d091931a7c5a18993138608fe1268f1d215644046214233919208fc53789c327823f1c44c92590cde2ccc1198369165a11cc8a042339f8e228442e889910ca2fac28c823315f2445425d86a92ace2fca599cfc71142217444c8865154e2a1428c823315e5270e56189c3180929be1268f1d1a8a4dda4e1caf30ee217d4683423f9f8e228442e889910ca2ecc11f85fd14de14244e195aa94df29bc119423f95f2445425d86a92ace2e72119c43b0dbe179437092bf047e0bcc1d482329193160489791bd1f8e226492c85ff16061f245308b330a1242244644b338b0210ec8de869f0cde3f1c450885d0b322cb445b817514de01ee0bf942715f244541298ea900f65542537c6df0bf617f411f8a6f078e4aea596cfc7112e1fa444c87f30dde0da419882cd0ee2090417f449b893615e493f4b2b965615c42ba8a4a965733942bc8a42939f2cac2b88575139d2cae599857913992c865a1857913ad2c762518a84962315c44f24b059f8e225c77486ef1752538c5d94b039f8e226492c8ae295ff2bbc57eca2b13952be688a8ffd0d52422a579cfc711321fcc1b4929d06611ad6126933b0d6a49ea56ed27328ee56b256bc6a1049a4102515c3270dfd27f64fe8a2a95ab494437f82d51fe5218e85a90e310c52b3e2158924958300ec8de4a6b85c229aa556cee90fd24df254fc6a90ff6230c8fb4a9ba31a2caa546c5f524092a1e0f293a495073dfc5534a6b8bfa525a053c011014d141634e8a6a85bb17e416e42758bf609d225bc4b70a0914f69e3853c95031b8c7784a77869e536a50fca1f1fd929ce5b994308683163ca7f4173a08e0d02053c0a702e528be517935294df54d49bb4a6b8162387a532c0e3268529660639346868f1b9c287913680fb1a848b3945900fa01ac0418347188636b437083e102da400a524cb191929120600f810728a50d1e1269279068e4b44240954a948f1a841268f3b27de55441c646c38d86227251dcbbd169128ce56f877115e528be03680710ad107a63969127096a4812099c13303d128a605d9198944f1aa499b4a2581623eea0d5d09f245643e40d5830e85bb0b74a5549c984220e32318cf8718e5124e05d84928c3b10ec88a85812856526c24380af1b390e761269460873741fc69542a79c9e396c10f8e8082ff10ec88a949b27f611ec6624085810a440c0bf94330dc217c42f989e305e505fe042817f010a512c05e91850bde0e6c15391030e2218744e4872b0206011c9ca910329de278c927839d0c623ffa30ec3cb01090e6e388861c866b0a6c1634085866a467c0868fb5064e288481b82f3017a1b74042437b849e3e0a19ad44b14420cd416a9069206e0b543978711017a17bca069185054e040c0889497249e278c48e8fff073618b433543358d460cd403a83c5064e38e219ac0bd281a0f141d485ef118a362450c8fc71132225c45187f310523ba4404833506f62894513851b16ca2d5cab68ad6944f3f1c4518809144a226441480bd0bde45841b486a9222a2dac56d956d16b528965b38ad92ada2d621bdca211b12231405e85ef281a0ea41e28a191f8e22643f98829112e3ba419a868312b61a8c1bd8a250a360da43548799222a08dc19891e317b5289646280bd0bde0dec7e388a31012226441487f322c20da43548799222a08dc1988aef20d62f3a4d6c4a720490dee7e388a3101222643f980bd06d21aa43cc823706622f2c1bd8aea866b1bbc05e874f0d521e6488a8237144e0cc419a8a251359289e53c8a7714fa146c8b04a2582ba29a2510d3b5073202f250cc647230a0462507d2e71c9d2836395952e940f092ca304a03968615dc59249e793ce2b422e0c5c11599277e9da8f072819187635189df0c3916be05085ae848b47941db824494030d4c9e249e7a5ee31724f1c1030222008a4efd1c90cd5276e94282570f49274699e89cb85aa0d249f78a1e939347b44ad83bf179924061a58fb28de32404378889c938f082c5fc49c3a24e270a4e0cc05069e292a4ddcbed069e28ca1acc66106b126e60fa84008437086c8c39398936f335465a49b3a3fa11724d2d4e5281926862df927d113926561e4935683ab516c0ea498f8c8e35a408c495192a228541a78bd892f71f246804973814612924b5c24d1fe509163538b731e364794111824523fa2e0a4aecd1b0d2e3452042c2f30d3e163c37186d70dc20b642209505010a10ec0da495b8d461b848b983d30c410cce1998c0492a74004767495186a60d2c5004949804647ec0708506927f0b5481b9003032651623cac3c1020919fe1f0867f004504761c3806f07c2318c011410b82160474011839d0f2924be503850f0a3631ca489d32902b11b0e3618400920f121ca4d44e989d215ec2b98a42908b21142bd85751635240e9b1845a91db154c76584ab1925233eadb89ea91931f2434d85191649) (ReplayFast.packedGroup 6 0x8a0dbc43518850606395858f087644548ce817102ea096203dc69b137101ae0ae910e806b1c442ff8035017a01ac32a95a5270a1abc4de807b157215d488b869b1476044c3f882d50d69044e0ae890080f70d4c38885ff270a17d4ad286c7047e0d1c21095b311761fc42bd8a6f24b228ea035c711006a02f4089806b05aa1ad42fa85ff1f8e226444b8ee900f6272c0f281b70eb2153c2b783ab037a47dc7cb942d0d522d440c08add0f922a6a0decfc711361bbc4d08add24ba55aa0dbc035022617fc05e806b05aa1ad403d89cb04a23f1c44b8ee91132219434f86bf0b3247dc3549413039a10d40de80b280f717d434f86bf0e561c442c0843b15f23fe4a6581750daa12d43ac807b036e27ba089c035017a01ac2fa87110d3e1cac7e38899112e210c774828502261d641368d59160a138c257886b24ce0f541a78bcf09561d5a271caf31326270a136c113050a00d405e806b0bea17fc462826d15e64eec45b91bc82270a147e388971dd200d405e806b0bea1c442ff811309c614542758353069647dc7cb8c0b0d522a1c5a844eb806a138c0898285017a01ac2fa87110bfe0da48a086a9274a07945a88ee313ea0d3c2cd8a0889c700d405e806b0bea138c5798f5517ad138e01a84e282270a1401a80bd00d617d434f86bf0e5617fc462868309d62bcc45b91bd09d2044c8a087c5181615d45fe44eb850a233c1d54285806a02f403585f525d64452035c711006a02f434f872b050a01ac3ac8f290b6a0b5478e824d014e1c0468f868f05361134106406b806a02f414286ef0e2a225c77488991086219434f85870b6a0b5478e8a6f049a01ac8018ad712d61c0468f868f03e207e40ff815b0c1610ac77e83a90e7213ac8ac8c411b9a30a22dac0351dba16d47aa803518ae2f5c3b88a908b6b00d428a84e3a2b22dd2142c035110200d405e8711050a1d642a7856f07563fe437785ff1eaa26821d5c03509c62c0a136c26d16050a1601a85ff07560a1416a81bd143e42122ccc5ff139600d405e82530dfe138c58187370b6a286a142c285006a23147aa8035118a0eac4678b02850b0eac01a86ef0e2a226443285ff017a16fc2cc89cb0dfe094c2da83af050916d65b985872a6214ec82c860e8b33231444e8a130aea31021d5c587006a02f434f83ab02fd12be28a8353069650fc94689f888cb3ba41a3423fa11214dc11f4421915e2a7c88a406b849a459ca2c827500d6021c95a8c610e0229621eaca09251a27721d5d1410dbe4ec21ccc08707ad0d1e8fb89f11f2d029e126927a806b1c442ff803512e2195408c807511c61bbcad289bd270a2b0c2fa8579068e1c5c44c8c6d1476029c2da8381963a2ae21a3cac30a322a0a053c5f50d3e1604537892508764f0ca659413284e092c01180a72aa247f4ac4423381e651c20ecc49d0786464489e9165273a3f3422e40359efe0e641198fc71132219489981f104be0d1caac8fc71132219489986ef21a600d443a8f0f0d2e228442e86e9039e568440c934d138224e45428beb145614640f983ab0a9a16640ec83d4868f0e6411980750dde434c1d48fc71132219489981f1113e1a9c2f48871105226f44f58a2d123229441a389ff0e5e40dc111830d01e6290ca6c8a4a868f28b437782cd068e0f8c51c41d9895e1d8440d81d884670e6411981cf08423dfc1c0422396e601d435382230edd0e061c08d0919763f9c67b438196e601d4353936d0446431423283c7048a0e04349422396e60b5403a8497093e310c11193a8884308cc1cc8909039e232412f8f7f1f8e228442e84211a1232ec28c8599181a0d3c5968acc919317fc0e788c9069e2d84a6282d500ea0c9c834869303e20f748218bbe921308cc52948c9976253142bc91bc8edf4314232439984663f1c44c88650dd217fc94a839912121dbc89981f1039e3f1c44c8b21269a556457b476f9efe0e6448482330bfe4a547e386e91132225c46481cf168215e416a86ef16461464193906905de07c4079876f1df9232657a89d5269e4e1c464490980ea0e642ff8233252a3f1c44c86ef0dd20d5463693b3270e15d4484859d154e2ae4a898ac292133f1c44c85ff04664a541cc8355270e1ba49d98c6d00ea073c94794e71951232657a8b3915c2215c591439993ae08cc52986ef0b3a26f2119cfc7113221941198739119226ec11989d1069e1ce44718075073224ac34f89090d7e289a484c9bb046627441a7873911c601d41cc892b1212289e2da8a2a937708cc4e8834f0e72238c03a839912563f1c44c886513761794370860903e20bcc4b58c04937708cc4e8834f0e72238c03a839912561cec34f8fc71132210c38885ff144e1afc2da8bf506d21aa46de93a5085607945a892111375289e4718909180a16d616a85b493a32744119873911c601d41cc892b1f8e225c77486ef29c6290a4e8c8e3149524ae7e3889910ca10ec2c0912f14de4f0c492917312561b7c2f29177207e1822495d42715f2092c7544925810e0f1c495439991c608cc7e3889b0bfe0e644928355069e274492e8afe93a3238c57e8af0924b3f1c44d8a4b24ba290a1ccc39900ea238c11987391f8e2264432843b0b0224941aa834f1686232457c911509761aa4ab38aed02ea01ea492c8e31f8e22644328a4b11922be488a84bb0d52559c51c48c98bca)) (q (ReplayFast.packedGroup 6 0x43e4a394a1d814e3c7c15493e68e8318843a086e482a7535c0a3815305e9275616a927a93770b544ea49ad8ef24da24acc0671ac1215e2a685ac8f2b036c2a8884e847f427c16d92c7063608fc37f41ab86ae0c6c0d5423fa13e094c34e85ef24561cbc03a935126964834071891d047d18c629a8a1e89cf045454184e68bf71d4c77244ed8e064aa2153d1851ad2012434e81fd2b1a072a0f2c1e5143a070c0f28a1d037e323c64284ed0bf60a9c27681bf191e00ec5d581190d3a079450e863117ba507c03a87588c630a9c0df8c8f1fae225c2768c8500762e044dd877310ae2bc2276cc85054e191c0df8c8f00762eac08c8d690752319c27685771fae226444b88291dd2458426989ad18f917ee2898630854f0a9c57644658d520da2153c1bf191e079450e846506a22c5454f82a688cb06fcaab42a7a33e2eaa0f2c1bf191e01d460c835322b201d460c81e5190a06fc647835312b2191c01d8119270646146b48b8103fa528c8e185950a1213b463e8795209107960df8c8f00ea30640f282a70c8e4e0c63f91170af63b4463342a783ca06fc647807518320d4c8de857b0aea319ca808c7c83cb06fc647895903ca0a9c6448bab2a922bec1b486a922d25582153c1bf191e2a6403a8c191f8e228c4048a9f20d62c520f2c1bf191e1bbc54c807518320d4c0c18647007604649c18c7f0bde2a7c58a82af1ce6161c9dc84990d524a240f2933c837f2bb40df8c7308ca28745708c851f2a2a845ee41bf88ca28745708c85054e32243748f871ef6319c60c8577037e2c54aa4835125fa3c220dfc465143a097c2fd8f7b01123e54086832b037e0d9c17a808d2a9917ee54d846595c232141538c890dd2256403a832b183211945c08b7d05a628046338afb2a924294395956118e617ec25e446595c232142bc82a719121ba4a5193551cea16543ff8afb08ca31f240dc32b0a6a43f439f92db29260b4c40d8cf5111d2bc62ca8c7c95c3151c3a982a706563d6c3928add8e0619a24ddc34b15d91bde195852c854f0a9c383832b15c251ec29a8f7b2552306454c8c8b15ba1bdc3a888c3101241ac4dd8b1495db01d460c4ae1854e35446428c7315c242946334ae1854e2b5e1958b7c955b1ffc9094a9ba33e2872153c32b17022b5c5ee82cd00ea0d9c54d8c73054e1ffc7748aad209a3a642a38c84854f2a6403a8c1915ae0d9c5ee832b20e255b415582a695372a6456b807506ce2e0419587050a6a4aa454d8c8a95bb16443a38753190a165c2ca8c7318fa12ec164856495af2b5c5c049c38e06270a1cec6a50bde0e74a064ad78e5e1bec195895900ea3e547c682d51e923e0454c8c19143a0444081820118ce0d4c2bd8f071f6e2c5437584bd055e298c6398e731e12166c354923b16fe31f2153cb1504021a9414f821b054d22f637d88bd05fd2a8699c904c953f080404248638d561a5c4314a9b8416086c72d4a8d823246ea543d13303e2512a541c6e31f1529764e08c5294b32cec1578ab88407080c0fd802294a31b947a180ed2691075e3a2944e805f075c017821f274d28ee32f93948c3b144c90a407f80fe06020bfc5810d3e18740bf4175a0061b84a15407f8b061cb434f843b2a6646740ba86df0b8e01fa282cd3b0a0a435a51cc3c5281a17bc8f686a3293634ec7ff80a5092e096422e804122a128ae3d0938b0e9a116a513c5372869167e506859f22dd1d5e44c889710863ba43ab4a1f8e0a1c9a4e4d0f913924552509c1e525112836234888c93ff202c8b749f9a5e63d0a4facb25055e30a213ec27d058127be5579587186927ae2be932125ad27760588daa8b7700442dd49d586860a6c93d49d184ae05ec94249a78d463bca090c0b30242069ca1c447b88f61af21b4c03b06d1192632489a68f8b3e9402281fd0f8a48324e5cfd520ea0a0a4e1c65f0e45270656382af169108fe10281031f6e08fc30d49bb840235f216ec24905b908fe3309363047e50047ff47dba1f248941a147c58dbe1b642f881338e1a2c9c09980228be71a942f981fb0c4116de3ed845c8993132460444e58e1a1f121e0c5850a7655bc76a83c109c9076624e85870a6e46440ec8e25093216da4dcc6a30bde05fa4d9c72b0d3a16224d0c58108764daa483c437120d264e2f79114927319949db48c1a5aa35a241bc837118124ae0ee9154921353c462c490789822e0c2c092b70ac924062fd955b12d5233e03a83e3290523261ab81ab83561c2c8f548b7a212236c1d4842b23ad22864508aa10ae62aca450c57114b90a5e7fa951707520a5c6bc9108913b0c8c435c54900e9217662585771851132e37484ca90374c3ca2247f18d3629823e4c6ab0e72218a3e2c2df25f5126634f80a5086a1264662476f8d56360a3b0cc37247d1c5e02094208d8f1e848b884628d7f1a7c7fe843b095d1abe3748fe2875744441d5460f8e562a322dac3b704ea10e413c8247136516663968fc88a9f1caca8e45158e561a847478dbc801f003c00d83d7260913ae05883ea89c7162c13a83bd087209e423143d987b2070c01a407f8d3e3cdc3458d6b00fe1d7a257c9070d150f6614280bd0d3e1cac01a871112a90f5621c80228757307c2b88c20830354cc36f8180850b070401a426d893e3eba12cc69f086a11ec6e9423f87ba0f620e6ced5141906f68b4879904a6) (q (ReplayFast.packedGroup 6 0x312069c05929f503462de85ad1cc9033622e82b3201103163d08e5e81870fec0a78dd481734cac1c88f890eed02866ea804b1caa018c9fa94c91cd239247219366813f0504715407988da11ac734931d1cc9016604f8e650186029405080a31ade03447018e5500b2388405c87b100f2097c13180c51ca638cc0cf81eb04aa061406d88e480f302e43c280a1014602946b78e030196375401280b500f102e605080a3014a35bc70180cb0db6375202cc0c305d2028405180a51ade380c0658dd5004a034472a80b9016a390c724805904d21ddc8118078813f027c05280a321ba39540508d6f1c06032c6ea80b926d21ddc81180c30146442c8a4825f04c6392472981e105aa0952062c0c30dc21b5c37180a304be098c06240c7a64215342b0916f1cbd03160b98e5281870dbc0638e5d013e029406280a321ba39540658dd50186398c05c80d31cc24da488587750efe097c1348263101620947248e53116a3c64734866f0d0e4ffc72f40c7813e029406280a321ba39540658dd50186398c05c80d31cc24da4885877f04be09a413188251c92394c45a804922f63c6473486190d0e0a5c2348e5e8187142406285910172034c73080a51af6465427d8e5d055a399c0668e030186031c6ea90d51caa36fc3be821910e6397c9b186251fba1972066c0a5018a465427d80b901a6398405a833b1caa03346ea86dd112a39a478a80d31cc201cc06280b9016a35ec31d84031cbe11a424785b925d1100e2ae939d0bee16ba19dc0c5232a39740698e611af6029415684fb01720aac0f2841b1baa435414b85cf1e6608642368e5f1cd24d8c2ae863a855b13ec20c867720f103160698e61014a02840518d7b1cca11ac06285bd1cc6032c6b780d11baa380c72a829708320ab433b83f0855b106427e84f92a9d0a5e05c80d31cc202d48618402818b034c7308e6508d602e40628e03019603446ea8e55004a0cec72f829714520ab46a4433b8196375401280d11caa0cec0698e6108d602e405a848f1a92208472190231106097c13185ea89eb04dc715433b9cd213d419d46dd90461b6e05c89ac89eb034c73080b91c82208c3bc80cb09e9100e873805886df031470142979baa00940258e5501a6398423580b9016a028c514848f1a92097c131881f1c86394c3ad90d71c660cfc72d40b981a6398405c8e63080a1b7205cc0d31cc202e473384070db902e606980a5017218cc0658296817302946bd86db0e4639746ba83971b8e531c31284030c6e13fc27c8e2b019602e419dc0d11ca902e605080a3013e02e47018043256a2c9c1b78e5a8173034c7308e69051e0aac73281a1009a11b405a80a51af6018c4bf88531cb61ac4337833b1ca6243405c90eb14a2390a391c0d31cc20fec36ec0cb1ba91b6e0698e61232a39741fd86a582aa37520a1c1431c5519fe8bd8e528ca7442c8a4825f04c639242f5d4bd1ca513d69b48dd48757110c72f42979baa39841fd8d751cb906fe2c8829681bf037c2f5885c81bf13d406f83ab047a06fc7cd82af2ae90eae1d5867e89eb568406f825f0756042441943d385820cac74043abab42037c12f83ab023a1ff21d5c1bf07a61a940df85eb01be1cec1d584f50ca61bec45082af1f36466c73946a58bd606fc17b83670d4a0eac27a86db241e056c0df85eb07561bec2ff869f01be097cad0856f0e76228415781f5058239cc72686a92016075236dc5eb0756037c3f9880120d62282352c1bf07a71a9421d869f0e760f4c354950b0d1e164411b8f9720de0cc2352c1bf0bd6037c41686a520d6392c1a341bf837e389a36cce4d05d63a02356c43b0a091a9653f857714f119fe65d85771a11181e21b91a481bf037c2f5c1c12b410cce33f81df1d05060619494ad00e9037e06f8a03030206fc1ec95a10d4e242c6484181ab420b2c1998baf0ca606fc0c080bc866732d42bb8d02830356840c0892324ca0d1c60088bb0fe622ba14bc03b2281037e06f8a02837f467cad0411d8302042206fc7fd2b420b2c2f595750d4a56842b7912f0c0e29cc39b885d1066037c2bb811d197617a40df829728fa21b20dfd5a10aee15bc897864b0cae32e40df83dd0656035206fc6a510ba56842b7912f0c0e29cc41982cd0a9a060c399873b19561bec08e8d090bd22ab477490310eca1d3c3a8833301be12a4356884e823b02240b786a72b060f4c0ff81f90d520472352d5a10ade44bc7138607811205bc396870729260b4c18f81f92172035421b8cd0852f182430381f1052d17ae65985771a0113d627a885e87a71bec39d874f11761fcc19885eb20790da67838084860f3c1c21b9422850f488c31a85ef284e094c1e98a2e843f225c7748fab13e20da20e8d3c32ac1057e383831f0e4621bc7d1404f880a3522001c6d9000608049ca40038e861cb439583070006186413c8f5d1b71000e18382cb2342359436e86d90da21b6c3528741078a0efc47e87690f06000c0e8828680071cbc39591b50f1a013c396825f08aa09dc3c8878f043e057c8b6800282bf471455c815f15090c1e10081d1060d2bee39791f11f792be6332807495eb16149c7463f8dd63c22240d44105aa05b495c863f09012bce25a89a095e336649d14aed8d423c7c12686e107192b860bb8c22953746d49a8831b2696077c8e79472943f0d5c84f93510636) (ReplayFast.packedGroup 6 0x39a4236888c800313d408180011cba00fc731805900520fd41ff8254805300c401c80591af6017473285d50ba639840a38dd5005201e4701405d80ba38cc01f8e63067a3d443bd82b300023974018803900b235ec99593691cc2380c2f080799dea4a4a02ec04d0002397402e8e650342051c6ea80791cc211ac06340798062051c6ea8039039e068c02c8d7b08ee17848df828906e6380c9b480b70eea43a45cf8e5e80bb00c40d7915d28d2397c2a680011cba00e42dc85d3028e39842cf8dd48033110c73040018002030c6ea4001811e00fc01c80011cc24dbc205852d0032137c9c9814c800300047018029807e398c20293690efe20943bb9023016e00e42dc848f08da11a47348e5f00e2194c03c8e54800300fc731803100b24a4c22a844b1cc2397c23480c31baa02fc202809b104620843bc87af0052015c02e8e490002419c13c842f21aa4fd40bc40c3808e016402fc41100bd023e1cb803f1cc600e42dc805901ae03840718e2b1c660134032819d011e380c22a8e61018605cc09187ab104a026c06ed3df1ba9026e22a8e61007e398c01c85b9017e101404d40c38896397c23483f50822103c6ea8e67017e026c411881f0ef2205c02e8289052e316a047c0e11c56038c719819d00ca013400b8397007e398c02c8d7b011e0fd4208840b1baa398405b93690eea403419e937f1cca13bc0d484831b2602cc73482891ab9023e0708e2b01c638cc0ce80e701ca035c01f8e631af605cc0918f510ef6051c6ea9369080a10247308e6708ee3d3201fc0391af600fc06e808f1cba011c27083970032229c07285870d461b1c9e785ed23a5023e01c808f01ba030a01fc059007200c46bd92930d4e00fc2eb8e60807f00e402c80310b0e4a4c244803f0a6e149427094a6807f00e402c80310b0e4a4c0a78dd51af600fc72e80c708d639942e68f28807f058c01f8397081a00641eb801d01ae03840718e2b1c66059c0f0941c82c700e402c80310b0e4a4c6bd85df04fd03762a28038818f00e42dc833a806300c4063409b88960e4a018c147006239740c18039031e06e40e48e33013613d2069ce611baa101427f8e628137067404d85d30bba3994731833d0f463fec9bd85510755026e06e819d1baa02dc02580631cc2026c7338163201a034c091846909de397c20787a082c7375401280b71abd034e0ce900d02fa205c3e1816305120bdc19783651cb5026e012840700a100c601880b7056500c601c80311cc6053c0c18dd51ada023e2ee8e60806313d404784ef09e239940c78e3301ba06742418031030601dc3c0817d02ca1534130408f8062060c3c38f5126fe063c7194051a6d202dc69840398072023c22482b3011e034c20a81031c06026c02890d501a600e40478d7b07ea2e7c885825f07160b0204dce671c06023c01c84750136034c1fa8059032a011410c85ff2216097c8bd82071ca6078c1318e5505860884223928302310886160832d15a108661fa93690eee203c05b8e5d006201c41fa90ff076a0e3c7838abd0826398c285851915564c2c564419587ea380c9b4877720460164724910b2292097c1328e550f3a1d7201cc137011e034c20a8e5f0136397406983f51cce08647318195007e00e40228e031baa3924110860507650866047841301a50656715808f032a13bc27882191cc906560a38e6712e238ac04d8e5d011e034c1fa80591baa00ac23b8195056a1dd4806937f1c66068c9908da123664af4621824528450ad66ea805b26d2435411090671c05065604d8e5d0306358c063c1951c05026e047840b01a5023e09b80c71cba034c0478971081e399a047ce2b01a639840638e5d011e0dbc732848306f613bc677408f87ea026c047846d08d201e47348e5f1caa103c2088e6721aa37549c087770efa408c3b58653056a0adc7014403890633ba1bdc36f1cca06a40638e5d008e39840698059072e103c20884831cce37544b880bf01660a248768e3301c6063c6d091b306f6008a1c9d4051cbd0dbe730846b0296398c2de80d3026e38ac1c982b307ea0dba1c9c4f103424034426833d0b4238cc2a6932086df02fc23585bd20210ceea03932a818f39840638e6508d6052c73185bd026e38ac278833b034238cc990854d0b42051c4288dd50ef24caa19dc0c71cca052c7318e61026e38ac19e8f510ef64cac159c1471ba9031e0a380c6855b37149bf40c7826e38ac7308dd526561dd4806880b018e38cc9bf84ef04b90a5e960822081a7052c06940c3818607920a6c66d2706399a069c14d01a639747318dd504d30ffc0f2425d8b5a15346ea932b0eea202c8b78e5f08fe33ba12ad4fb1ba9086623c8cee829b011c08a8d7b114e08647198019003a035c07280e11c56059c2f691d31aa61c0c1c9814c82cf06741cb82c907de0fb490c85b10cf6397c27780b108ce39949bf85510f463fec3d7816708620cbc12e890c83c30384715819d01ce03941cb8d7b0c223d347a588911aa6119c23b848307de397c7308e6509de13f42a8937f1cc61eac2de88550b41006600c804703c2229a00cc047072e229c00c806f002e02ac4b893b5132e394c1f58e670cbe01d40a48b73288a02f43244219822a011c45380e300da07861cb819fa2e63c2a0b9c4ef09e20fac2418e64818b4cac3bf88250ef620f428f8a0d09de)))) (q (q (ReplayFast.packedGroup 6 0x6140aa8dd51cba00cc028402980164eac7328029001610ac3d080c300bd00a600581411c564eac73281a10002388402680630032397401980591cc2002405d818308d611f43d091bf07ea106c20c82891f9e0ad200cc00b0896380c04d80cc8017006470180290016399473180011c4211242258e611cba0fdc2de84cf005a147c27880dc805b00047108839201a4d0406e40298016399400c8e03085600b42248e608017000400c8e030892112c7308e5d00160564281802904b9002e00c8e03006e021c04480011c42398c2258e5d099e00cc2248e6107ee4e2422780c1001638cc06d839f007e39240458d21142e1e7c20e88151cce18141da408b9cba398c73083f700ca06a409e8e2b009a0674045841d14ae45b472a81c51cd1022e0008e211c92398c72e84cf2712016473386231b6a181465a8be7023205747b58c9c807f00647018037011200047108e630896397426784491cc20fdc9c4844d00b235ec13f90191cce06a42ea8db519ba079465e83e32ae500de0008e211cc60064701844b1cba133c01984491cc20fdc0058e3301b6016401b808b030634843cf8815076a17fc6cf80010032380c2258e5d00b238840058e3301b6112473080370116060c7318d2100660fdc267879f102a0ec41c78071022d00de0008e211cc600dc01f40c180024942005c001018239942b081af0016060c9288fec8017034c7308e630032380c0608e6508fe15842258e5d07ee000471084cf006606bc02c80710166039471580d91a421e5c3cf87d5102a4fdc1d8800b01ce0644a6f40e78cde0a2419782510486394a072c0191c0603047328191267d030600c8e030322030400c8e031cc60004710844b1cba4e242678a2c81830064701842b01a6398401680371cc616f423580710002388402c81830896397401984cf07ee030424788230fce204441d934107620ed42918e2b071e00d423e8dbb07e62c9c6b940c181a6398400c8e0303060004060931f1ca900b66ea80bf0059034e00c84491c05006621580e701a639946ea8e630002006471980e50012060c99f815881cb174c8894019816e0004710818528de039400c8e5c81cf050c20b80e6828703e423e80731cc600047108e610012060c0c28e33034604f47158143029a39949fb85610c1a16ca0a6c0bb08d613c40474143873e11f43d08f5302864574145817a82870e7c23e8f5305921e84038801d002203bc07685070d1a4fda07cc05927f1039e6bd8059088e11f42e840d39baa02dc01640c38892380c05b86a480bf104c20b802d9cc6397c0008e211baa009c0168e61080a16f42358228805b398c6ea802d0002388401380591af611242228443088e380c72e83ff00a2060c0c28e3323660e1472d402d9cc6375424e844304d23972004c0011c423984004802d01b638cc03680c30092017c6ea80e701a6399c86a8407218226f454c825f1b3e0eec58740d381ce395402f8dd50012030c02480011c4200b406d8e3301b238ac30c80d3110e097c131867e81a73754024806d1cc235ec1fa840501a60e5ca648e6307de428c26e917481cf017c0008e21005a0364715800901ce097c07c83f501a60e5c95883ea81f3017c0728dd480bf002402c80c30092017a061c0011c42030c01680d901b9030e06180e79baa0004710802d01b238ac7308887080a050473140c384be01cc02c80c3184e0992016ce610002388405d802d1a65002673080011c4200b472e8d6d234637543c2879b00120fdc07340099cc239748d187850f3635b46ea80011c4200b400480e79cc603e40008e2101b2050a004d1a30f0a1e6c05d84cf1a4200243c540e580023884016805081bb04f471540d789f6399469780c4819b10343d040c7872e152c26e94670dc903160008e2109de13fc9d68e2a818737547248e551c862cd204dc40d09de00047108019273e13fc7328e2b034249347a8877b26d21a9203bd0df1cb500661fa805900ee006406e407787ea0164732809b27be01da04dc3f50f4213bc23e80590886112c7308e03017611ac0478e2b27be034a047c0630002388402c80d903421e4c14491be80ef37541fa87a109de000471080271c66110c2258e6101a6380c05d8e2b030a0ab403b401987ea4e7c73184050031017614d8e5a80ab15444c3403180b200c49fc8031072e16e473080011c42375401380bf00ba0fac23380551cce101c11440559cc200c41cb805d0f42397c1f584670162375405f80011c42009c2dc80591af653247968e5b10461de402a8e430136023c701409b8926097c6c0408f88b2161c6c582c680f30e5c02e83eb08ce39846ea80bf0002388401385b9045a398a02ece611baa02fc0008e21004e16e402c83f5081e103402b8e671eb61dd43bf8971201a209402e849508ce11b463d80b31cd2554408c829d21aa2b4202ece63000238840d48e65268206947154031806239742dc8e610b9e3994235833b0d4900e69958feb141900c60008e21006238ac06c8e5d1cc2398c01c803f9baa4cac3bb8fe5231100e60e18039006238ac72e8e611cc60fdc0008e21099e1e8462f84f11cca172406640399cba398c0008e21099e10747338f5b0072046465e40399cce35a4ad98cbc806304f4014ce5d1cc2398c1fb80011c42133c2dc8dd5265603143bf8429104a283472f93630c66) (ReplayFast.packedGroup 6 0x1934919851b01b622648ad8a5881cb29c412f89e706a202f407288f304be279c1a88647017a0f6452e85ef131e286439083a903ca193428d80db24a62962072c6f50e2a225c77491bd068e15cc52c40dd84be279c53886f50e2a228c40490d081b710ec34f85db0b0253b439582050882518c3168ae10ad50366a1189a681330264040843306c1035e193800081a7086c02640d18cbe4e5a066c32b1f69031e3348630818b0cac27340c187920302061c66527c103063308d68817f08fc14240bb8d56246445f91f6817317c431040b7aa8a377a050c24f24d1027e00e93128137310c1a140999b921b8c9cd8ea8811f1be425484d881170b64783895a81071be42cb86eb203901e629b908903b101de2b187a480bf20dc826405daa561c6202dc6a30e5a0b2c08e8589017a0b6c0e38d4c80b312ac3ab405789423eba02ac48921e10136105800080971c1c969404389560a0201fc083050500e66f582251d1900de13c8db88067086c000403195f2190a014c351055e39ca013d2a31a11002e10082c080130c9c00f8017003a4d62000c0331baa00241fa80011c42009c0148e5d0816398405f80570efe209400584911cbd00a60148e6300120fd40008e2100663754013800b1cbe35ec26780b91cc21054018877726d2016c15a8e0321aa115c22f4031800238840148e63099e00cc6ea800b1cbe0e44004802707ea3e22014c00907ea00cc6ea8059082610642068e611cce397405f932b12e21dfc41288951cd2121403b40098066375402c80091cba00a41ff83fb0072398a014c0311cca00a40048e5d0066375402c8037018a3d443bd932b0073398423b8fd2806f00a400080091c42397473184cf00660564095812f0016397c0188e6508de0e446ea80270762203440a880b0efe10b486393690a9a38cc8a78e02806300a401980010a0613ec0ac40298062398401480371cca06a42e992b6805300c47308029001239740198dd500b20ffc7e98e62806f00c47308029006637546bd803726d20c5c70140378016397c237802907d6007c0048e5d07221dd4405842d218e153471981a302f6070c60d40318016397c0048e5d0066375499580390eea1ddc2dc880b006e45bc2ca8e648053002472e80331baa002c72f84770906398473283fb265600e463987750b2627fa004c0331baa0e5c00484ef26de0fac7308467090639940148e63080a16f402f4029872e002427783eb25421d3401f8141090639940198dd509de4dbc73080bf1cd2119c000800b1cbe01a471581a1006200a472a828f0ece396c17b9251036500c60d080331baa02fc734804b0016397c0348e53121a0a4c84387af0b3610c2014c0591cb602bc05883831b020b1413b89cb246e1c02004c031001200cc6ea804d1cc202fc0058e5f00524fd473484710002388401380431cc6101402b877f104a123c2de8e6500a7140c0ac40438066375473080bf0016397c23880011c42012c02c919509fe399471580c501b206843f390bf12b20a241478e5b1ca639541c18957057e236c0e94031801201347308029072e00cc6ea8d7b0e9a0fac63986370c5e120c2028e651cc6031c32f8541114e05040218e2b1c06068405089dd0706396a004c04d006600c40268029001600047108da3226a014c7018f37001218540c181850b7651947194053800244d42c385b9009a39840058e5f00524fd473484711c4235ec0218459114e014c0c181970322175471987951cc9014e2dc80331baa35ec924805f080a418c2ef8e62806300c429d8078809b35ec02c8477228500a60198dd50016397c0008e2100b2399c0458e6108ee4dbc788804d1c56115470180b700a6102473180291cca11bc0d080c5011e1e8c7198ffb00a9014e0008e2101b2399c4b880331baa002c02c93690eea4034091812526fe068417b8e331cb6399469f805300ba4354a098a96809b3c447338397006637540268e5b08ee399c4b8803300160164184895721c24a2448690d50bea2a5a045ce67000238840198dd5004e002c72f8469017e101c02b8c730efe20940458e2b0f1213fc24a8e650b7a398a045c0331baa399c20380011c42009c05f80570eea403408f924d034239948ca8158806703e40aa8e63011639840058e5f0002388472e803307220fdc26783b1146e2034409854d101620f49ff866f0132107473381190a4614842dc84ef01a1026600585b70117055420f80dd1cc6397420b80011c42133c01980d901fa1e5c80693410f52399202fc0011c42009c05f822880bb01640368d3f0016372c486404d8812398c27f936e806f1ebc42b916e805b3dc42d640298906172c20984a480331a1c04c400b8052380c224807100b211f400580b3034e396a005c00b1cc200b401b93630f4210647338625003239746ea932b0efa21cc3b583fb017e1424144853f0a8a037c02e8e5521aa0ae4117865d0cb60d4401d860314cd00fe0008e2101b2027a01bc155001500b600c8e5d001600b43ba932b0d4900b6005900d09f6031473240298016055401484ef00c6006472e800b0002388402c8dd5016e00b40c28e3308fa0e7c27d84ff237e39947158289018a03640d08f510f261dec239908d1cd252c4733402d9baa02dc01480011c42006472e803301ae002a014c02907ea1e82014c0010016006471080291c66)) (q (ReplayFast.packedGroup 6 0x3f1c2bc80df0d3622644518865101218242f281e920d649f40388c4683d3037c24d8abf00e349840f4406f80de01c405480ab1a9d09763ec812684ab01c41ea424f891a0792122ca93137e2804562423d897e0b7c27281270c7908b62f3864b00f508a64ae82cb2555086e69a84831aee198c79e413d8f4234a422e404d86520132085c61921990136026822d04521d5439486470436109c7bf81cf021607c406f813d1efe24f411e8cba827b109c0f8810b039e04f410d822d0eaa1ca432383231a122ecc48c90a92265086e085821b0eaa1c9436986d70daa0d6c2ff909d0d7e2b5210dc4270436042e7bf810b0eaa1ca403a81cf0cca3402085c04d0eaa1ca403a8665021632ca10dcf7f045a179c0f887550e4a1cd402682290e52191c36b8323048a415c10d4245845a179c37485ff03e21d54392891b009a1ca432386ed0dae0c8c177813d039e2ecc6558c05041612a416686af0f8e25ec3549169111d086e2dc80df08021a6c3aa893d17222fac5168b2509464db4651404d845a1d541ad90fd06462e7410d804d027908f63e492ec845f1434918422d845a1d5439286d506b601d47dc8cb8845b1d541ad90fd19b208a41ad893d039e341a114c7550e4a1b5c82f410b8eaa0ca408542258d2e334a0f0c2250452073c116959f017a0c7412281e10a1e32ea0f0ccdb047a08bc0f080bc848b17a434b9485151908f6116959e845f073c114422d845227ec49741d983ca14740ec42299dc2089608a8f7f12be02f2110d19f017908660e780bc83c3045c44c886502322a1a0ecd27503c9072641f879e838f365478441c584020bb20dcc34b114906ce3b68ec6835f516c0da41a58cc64eda0ced1dd1a09065e53d8add0bf5050e100949282831b54829405b827a2a4402f89bd06a6016c5618579025e079403f8ad10656050454282d51f023e347a48aa703e2145c0a18ac7075a132c3f885c112021a4a0a1c05b158601fc568832b02822a147c08aa71f1a040c08882d50e5e23cc7db819f097a4294557414180fe2b44195805b1586017c4de8579009629c4479832f059a050c07981110206045455386eb032e067c0a4819d028229820cec1490d05065e09781e500b62b0c28b813d1522017c4de83530af2012c5388ac7075a418426d85c1104e20c481887bf115e3eb455c4143865e01fc568832b00b62b0c09e8a9100be26f41a98579025e07940258a7111e60bd47c581f10dc61b5c16c84e7154e1bac28b8143158e0eb426587f10b8207fc4d083f9157208dc4a991608287012c53882cd00b62b0c02f89bd0af223cc100820514c211040a0d0f31599017e03f8ad100be046c19582ef0dc6326a02fc13d009601fc568832b250204bc0f2805b15862a9c28b836700be3a6429a8aae825f04f4548804b14e201fc568805b15860cac0978aaf214a2a9c9e58f8129ce0e044de413d80fe2b4402d8ac30eaa0ca403a8f7b155e3dfc2a48aa702171c9436b82ef01e624f2025c07f15a2227402540dd8f8a17b4906404b95220374557807f15a214d403f8ad129262a4406e8aaf11e6012c96f865f103503962598f430215037602d8ac3233e26f41a98377215e1ffa03fc07f155e016c4558ac280ff23cc03f8a9100ea0c9c4678285158e02140fe820507b64d6203fc07f14e2467c03f8a71007626f41a9915880ff016c56182f700fe1424751851d1f0a12cc0f28035132a2b1a03fc05b15863f5c7ee88a30b2216544048ab926aa26f47fb947f1509016e47981cf038604f454889bd14e20d4c02d8ad10dea00d40a08ac71572021454f81fd040a29841e08aa701ba0dd479f88030b36226c55787150c8e55ec072405b827a070c4de81cf0282050c55c8a850aea1bdc557931502b60b5496b40298df600a2028c07f00b50096012805081374b1c04d4017802e12020cac72d15f5063e379861c830b161c24c417d8d4e138a0bcc5731afd05ce2f68a3a82cf0c848024165a20628820b1c6b32829056637189da82ab195477d414f8bea0af20a6cb732689050e0a08ab9038626f40ae8575065614b498a8aae8283050c542814d02822b420a6c1cf152204f453881c3006a02f456385ef0841050e0e189bd2a022a9c0e78a910afa04f4538835302822b4401a80bd158e02141008a6101ba3cfc2c882868283070c4de9501154e15ec37581cf152215f439683530ea6151c1959055291e1c9453d86950c2e07c438186470f962b1c9208aca827b050409e8d5115a2045c44c88290a562abc0e189bd2a020c7455394c324a105066a88ad1022e228c40481cf1522484c542413d838626f455c8575039e2a4409e8a8502ba4c545578a7701e614bc098831d2896244ca22413d83863544568811705b62ae4479831d1f4a35f458c8ff303be2abca249238825f0cac98588d10e8e14b456180c3158e1c1417b83f506e2031406f812f1f2e528c45d89bd285a3e54530836708460224aa6412f8cc62b2c06185910b2a2ae425d856508563ff42e08fe1159904ae43388bb0c024c1a092c5351d31048e195948e823f467c1ec411780763f1a07ec15d27ae4202021c8291086010a07cc23d1809039e1e7858b1daa4bd2072c64712e2046432682a7270501e61e18d4b093a01e47e681d681bb29c4479825f13ce02f4072869b14ba17bc06e8647131e286439083a903ca) (q (ReplayFast.packedGroup 6 0x25ac96d8107122d05ce4d481c700d2019c7878681128e03444ce40998af201544d481c700ca01a4031817312863fbc42587bf031603cc96d8f8d122e128c4964055838e253c0328067013205dc77f87b52062420402a8a6f127505de00c88e08133015435089a90032078c04c93dd132101564d18055038e05dc0c8c06500ce24ec840894e82ef01a403387f710f23c3c340899d135203444cc41718032071c03280671196420446640998ea6264202ac1c7129e26a42c0801903c61a9c82a8055098613040b84055832201544d481c700c20194031801d0022007c171817725764b148428099034501560c885911352160400c81e30d4e415402a80df02e2160421b84b7077a564c294890680ab0064034806711c226444d1958b02e20d4c3df902110c2266402a85c2832326a42c0801903c61a9c82a92230aca10dc0b841739f3e3bfa0b8c9a900320184034806711c226444d1958b06a615e43dd902110f22664340820302e5006600c89a882d7019403390808033071c0e18018820f01940348fef20ca4a3200ccf950031035616a87e48033035418f80d50032019403480631c1e05ac71f40d580320d9c032806900c6391c0c88e168033035403280190b22041c0b888fb125a245c1a6903d20de3e5a0b8c1070032164406a806500ce05c4132913f0df624a20b8c06500ce09dc47c410782e2006488987071aca0184032806325b6041c18f82d3292637ec1d38f071f3105c600c911300ca019c0b883671c6d05c60328067064a38d20b5c19325b50066124816b0326006496d832b06ce019c738416b8032018c0338e0702e20d9a00cc24901aa411c00c82790ac606640f640198492064400c824900c6480470e401981aa09241418019132205ac13f401988ea1a2400c87a7208e45ac14387030c8a198c4b99378850f45ac3448019208e445485d86e50e0a4d8a141c28704922644900828b05062642145c063051616f470d428b80c63862143c19104910a0e29a859712f1092603280670492264413f894f1276160c84b913f0df225e2113cd430c4e089c3e64249932209fc2cb8583212e25e20b7c2af00b5035603480d500c602247ca80671c124bc470b40d581aa02248e58f9502de41dc48f416f811205ba06ac0d503331c14381936281ab3e5406a81991faa092485d916b04f21caca604249811201940318dfc83470c7c6fd41999f2a03548f9808900c247c4454858f22d2068c8d2819882e3018c03383251c0905be03180671c0d0356044806100ca018c03380d502e237fc6fc82490c0e40aa06ac6a7011205bc0b589cb01aa01a4031843b1c2d05be2c18061033237fcac1843705050356030872d02de1a9c9ec816b13960a1c2b1843701aa1c6c17c8f4321350a1e03480631c2d0a0e17580d4850301940348067128a25f46028cab23ea42020b9c173133909fe032806900ce253c49d89890ff242020a7c14f285509e68f892031ddd0656034806300ce1cbc3968d65011234e40ca8d4084b7496c12d82d705e509de47a86fb227d0996496891514c623aa0cad2030329078e8d08d64838f26a40ddc86b009904ee030806301120b2c01d871126be4d4418d81071c2a34f4a368666814304ec7d2403784ee34647ca82771a3209e4050815f0e8e1d14383872f05a6524c0fc8d5525b6011418f87db062a038401183a7217200dca4981f925b601146aa92471aa20b4c3978707063e1f6c18a80e1004642e418881b125be241a050c27904ee3464a4992db008a07c4383831f04ca287c39782d30582081c04e917b1a4602847b081e3062a48740dd8f9513a6354484780df02be04ec3a28727071a191c0e38a5d25da345a13cc2771a32524c96d80450e0e0c7c6aa872f05a607f406e87db062a03843a44277a33e045c13b826504f22d34157804a84f3228c4048a1f04ee274c1ba826484ef467c54f803b022e09dc44c88651aaa0b4cab0895f289624040f892df199e44cc66b4277a33e045c13b8279163233a213cc277022e0994169827912d6257a13cc2790d2e09fc58c8a3e84ff0d4c0a8857519e509e658c8cf084ef29bc6878d17022e2264432803b150d099650f8c5684c70c7474542618d461cac4aa415585aa525208ec2d514390176289805c80b30f6478b805881933c5c01a40718caa016a02cc0c900b201c412f815506a20d34130811d180a52bc94c42619416527c502411d819201640aa8351281e3f5c12f8261185e2c6408e8c3884c3032402c815506a2097c4558c1d1fce0474616415584c20f62064c28504be17fc9a5935126be07c48bd909f01e600ec02c80df00e21a6c3778117237a3bf444c834d0d9220a445684d5233e27ca02cc25f0bfe0f6402c82d326960c6c9b08fb080b31c441ec807104be09841a882630eb2016450589b109ee05547f3914b1ff2282202cc71100e20f64130835104c61d641a682d300761a6c13281f5151217944b6869b0e2200ec038826106a2098c1a6875904ca07d454485e502aa1c6412f827701922c2494c8bcf0d3e016213bc7112a710996a2a8a7484c7467ca6842618076037c0f4c69b237901c60c180350d3601c41aa803b03e207a48de4071830600d401d83550d36097c2ff86c304c2037c7bf807084c300d401d83550d361b0c0f4c96101bd01c61aa869b006a00ec36190432ad2) (ReplayFast.packedGroup 6 0x5ae21c8a3882831d4c29c81412131031606281152125050e2ca859b172d041e0088008820b270c3a2829e81cb296462040c999d2150c67040bf8a92013204cd4251da902560fc821304963802049c32b032d0246105832b006501a6193803280cf0ca40c0803280cb140431e406399fa2af41058bac80c31bec8d64055815a0d7c7df830e80a30d44116404386aa08b200cc043116e21647b64017811a53e2003d20d0109001600c80171132045c02a88e900aa014400b88bb1002039405f91f71f2e1aa400280611a2643444734005802e226400c8edf0fd603943378007000a025404880930d6221fc3f38d37041e361417e40618032005c44c922111e1015600c80bf002e226449480e529aa26742fa8051117620048fb906b0d523cec4874051927624a40328067017e00643778c2b002e22643f580e50cde001c04a809326623e6c1138fc6802f015416a801700a21f740308f4103e202fc031806702de243a030c0bf06e20064031806700c22204487899900b6021415781f104d501860648018802f0154028953101ca015412682d527de0144a128f1d00c207e40349251013216349f380170a9e0aa4a1481cc8133015402881f905aa041400f942500322a7c3db8f1701310416034925101ca093416a93ef284a400c78e86a100c23b640e6817b055250a4883406985aa0394030811b1202041202ac0510fe61edc00c806102862a7c083806911d6195402a81f903fe3b5408a81f10fe6041c43280e5003201840be83d922c6183c1d486791339015600c892700aa0bcc16983d880ab039405f806500c603cc08d88cb15e60d4c02a818a8287050c3f981070fba02fc031806911f209cc4754107817e0194033810682871f7405f801900c6019c04281f100d223e48ec88ea80d31fcc03440ed8d3e10d412c868a813302fc00c806107b22364ab78eff131901a60b580be80a325a402888430fe601940348dcd013203b40a1898101ca02fc00c806100ca019c0fc908107b224c412682752939050e05f837100321c4403081f903fe4db4754875901ca17547fe40ed80d201944218dcd0fe6039405f801900ce03b44c0908107b224c416d824d127e3fcc81b40ed81ca0184537843b028605c4a13824b01da1b8c754811105e503b621d858126ba4dac95f80ed05e505c636f86e1257e0bca0a1c0bf06e2560a04cc051153e0062028c84301ca0064030806500d2050c2f7809903e205c46e68173120a16044c994270546435c02880db137105ce0f887dd017e018c033816f86a205bc13541718fba02fc031806711fe0d4413582af11dd050e4cc87dd017e018c487827300b5041e840893481cb039400c80bf06e202f408389a281cb268c00c80bf06e202f407288771136045a072c019017e0dc405e80e5133a01940348999022e22643f9884303221cbc16d90b1028626246e6855b12d2267c4bc41438032018426184c106d1039603480670d0102fe0a180bf129e006407289988287006405f813b80b61bbc38a8659131e0f140f240e5822e0a1205fc94f113221943db884310ea05c400c806100ca01a44cc8ed3050a1cac03a82d326964d4405f89891b9a3fbc2ad8969132225e429b85850e1a039205fc01913320a149a5935f017e018409d801d03f20cca09dc01913320a149a880f326964d7c030806500c6081c75481430e721cdc0c5813b11c105c644b8ee91132210c44d801900c205c403a8a9f010a07f410281731312518c0bb90251322243c00c86e7134604248a688e082ef1cbca9641738032018403280691b9a49744b483b9132105c649d8019113205c442187f30fba0194034806300ce2a7c9a581f1121e0d3419b82710d9a1cdc34c855913461ab44c4417180322a7c3f9893b02e605c447a417380ca019c1a68337059a24a20b8c06500ce0ce20a1c143003200ec030806500d2018c9af831b05a64d2c9a881f903e242d4304899d0bca1c2c37281231c7e383c0c98a8082871cac0ca81e282471c2c6a98e8f0045041e08b8f011e1d026604280198032071c4a740198032243c02d817706a601940318067055e0264137873703121ef4403906a81fb1d4c2a3812281330e54402906a80ab232c2ba89308033026402a89a900ca01a40bb801912fa15d40a18cab01fa1ee43da87ed1082156c2ab8559232625bc2c886c50d9a1c142948f1702e103f604c801900aa05dc0a18cab12fa15d40e389451352019403480670a82041c602908101fa4c543fa84a70d8a1b344b787ed227e1c1478b859102e3141c6ad8920820f26a404c801902ee071c4a2806500c60d4c02a897d0aea041a0a1c97d0aea071c4a28353135201940348063098e3734140884b0f7e041a00cc0190285041e7c7818a80331a844d48019020d050e4d4875302ee0154032806900ce05c443e887b0ff621240b98143033215d46e681a306a640844cc41a393521d4c00c81e3038e35644a0419980aa071c032806900ce250c4c0835321024084498856f294905ce0328069130a15d46e6855b0aae2594789897482e33b4c0a1c9a90ea600640f189a6820f078c809409980aa00640328069013223547f78107108e212c46388790ff605c402a89a90032050c18f88d915aa3c3c46e409980aa26a400c81c700ca01a404c834f06a624b44a182d51fde211c43c81731296))))) (q (q (q (ReplayFast.packedGroup 6 0x16c2b7807919da021410281fd0d46039c0bd83c5260a2cac1dc84e881cf33b4351808503fa081406e80090d0606ac9da85ef01ce47b41e280df059e157ca1e40798e6e037400486ef006a045c00988991146048440480590b3a01e49de81b32ada238c1d741ab81ba00c40f2807500cd03760d581c5022e228c404800917fa484c06e41c5835600c45608f1709d106ce0188a41270e32820d5ca9f006a33b20d1c2370d2a1aa43398fa719d5056601d915881bb067c6204009801217fc01a80dd02470c7456a4121939e211403cc079144d03760048035022e228c404889910ca06ac01d80dd150e2ce455b906b187d03760048035022e225c77480dd006e4abc67b40dd801200d408b889910ca004c01d8b730062037467b9133051a07c4274903705ba1eca06ec009006a06ac01d803122b200c461f927d05190026676800902f604647e388971dd233dc95780d7a3da33ca004c009002601d406b81991745035e03a81e500622a7c03340998d9618aa033c05b1882296432c915706e900260338099010a07f41028a390012095204cc08503e217bc54f8b731676016c62091ed024205ac67980dd22622ea2033cad500ce066418e8ba280cf0c9c56a403180ce00c46764067813233ec521835306aa019c1978031006a035c7a48ad51192068c61f40d7863a00d2060c31f2536004a04cca4303760d4c6204067a87e02641a78a7d179e03045ff889d00ce06044e38b5a818302641a78a7d00622fdca1f8bcf1266056406b87390dde00d432a935126964d7c0f881a303f23bf48218bfb251617945fc86a102461194345409982b250fc018873b0e72235c4da8a09147a030452286ef006a195408b82d326a24d2c9af889901e607c40fc88651dfa410c89985e5147e2904346870b0e5628c437293250132288a060c9b5113a019c0c089e5041628fa018c0c1287e056454f820103660d3c5048031148906ce5e7803117fd056606b89cd069e2bba06bc34d06aa27da060ca43038a05641aa835316722c0411f869d00ea2b6c0e38b3d010a551c06b81b30182234c1f18b1b07524cb459440d794be082c06b41c786aa0d4c5808711030207340d941c582b20b5454f8201038a0e745208cf906a60ca461f4159838e0564521835319f60b540e283291881071e0ac81c70366290c0e6c35506a62cf452f8b01113a019c1058ada838f071c1aa8353167a060458041c7939a29141a881811411056633782d50e5e1bbc0428a9f023208140fe89d102b21c5444b8ee9255e06cc8588009017906ce59b8355147d068e08b889910ca19bc08c81f12266068c5fb8a3d06a606ac61d41a385a6045c44b8ee90cde2a7c0fe8aef0e5e4abc0ac90b1006d068634a8363033f4d2c100819f223a4d2c0fc935f020e008c1d1934b03f24d7c0838023071e067c100831b26a20684312859911922a6c46781cf03460b442d68db11cee048c40e8ea6834722744ae803b119e073c1688c5483434d2c0fc935f020e008c1008a1f2786227418d935f0d2a0b4c9c286671b660c347f485ad05a23ad20cfc1070d2a067c037934b03f24d7c011835f0b6a004a0cfc06f06364d449af8651033e2724a39419f97260f8209ec5fd003a094c170813d284e486a0ccc2f7006a314c17b819f06a6498c17b8199033e4d54401889b1dbe0bdc01a8711270a4e0c1f195b91626567c2cd950119d9067e01a8a4e83330bdc01a86f507a2293a034c20b00d106562fa816322d2284c3cc41939e5e004a0c8ca9d136d062e12682d50692056c9724189822a2f2200cc595003105f6374869b056105b60b683e082f701d400980bc82e71eb43d38318827b0b84a28400d8a360032032c06515ed04c60bc8ecb192d003e2c3800f093a35c2094c0270a324b2a090c6470e42193206ec2af036641aa067d15720d500160d080048197082c45e40658d323032001c587000655f2024c59b13dd00f616980950131003628e8caa800b0014006401f890e366a00bc72b05a608140fe8613276a3fa2009c1e505a601d400b839722fa004c00f831d1fe20c541528ce6803f007c00b803d072e45f4169831d026204a409385d900920bc200fc017003e004c1cb917d05a601d418e813111721d345129584803f0e5c00f8013072e45f403a8a251fe1004e5b98397293a0e5c00e801316e60c747c0819f07ad007e1f683eb0426511200bc06507460e8400a801f00360084169831d04ba36347f48ab107e24e2c052801702f61232032c31d00c902ae33e85ed040d01968be82d300ea02ac6948d870196049c11e806527a6033c693944324a23e7402286df0a020de40ee8314819f033c8be8d871a52032c093806500ea4f4c23b82d3042a048431e40cfa2fa361c69480cb024e019403a93d3047a0b4c91a8501019e3e7417640cf80ea3472065c0cf002d02ae05580cb002d0196169902900ca0c42055c48d024e05f409e866907de0fb405580dd292504f60be848d024e45f416980751e9618e47d4923527a606c4280953d09d642740b980a506d64944949813c82fb1234093917d05a601d4335866d0bda42c431c81c523563ea416093d31bb60da44f3417b8e0e18dc33541779f86079a0a4c149058105061e7814082e705c4ac881f926b105c60ff90e482df1fec198412b859a1ba437d84a90b2e4134285812b0b89) (ReplayFast.packedGroup 6 0x5442ca800482a3024438884bb07c63ff408c957682931c4401a809109a229b41f18bb70c9e55da0a0c03503322dba090c03506e2066426889e906fe3f5a07bc711038607048cf80bd0e561a7c4aa40f58a1a0792069c2f701a63462073d2d1049a1a8434790ab036d0396258923f060a22ec0ad8843159e05d206ec6a90329036e78b8cb281b334044558cd281af041c193807526b20f941db822281ab07e483440d1aae2037a006c0130019026e128809a819f0d6421e40ab8b020012024cb8f13c2453456c400d81220124080800c8093079432c805a801b024454f81650dde1c5444c8829019e01d416080d1001a3a2c4fa8aa6801b1c440488a9f02f605940678085040a110482b80750e5607f40f286190cd618d4055935908720364006804881a31c4454f817b010a0814220905703ca146c06a80db01a1012600282c10a9616b474480491d5d03562f7817f0cd6230400240d1aa1a0012067cfc7112e3ba444c8829012202140b2817b05ca01d40f280d1000a033c614851b22c20ea4048817b0d3a17bc30d808503fa08143958165153e01d4388866b01562dd461a859b0ee5033e067805a81a30214a319024819f0244042817b05ca0bac7e388971dd22264421808503fa081454f80cf15c62c947cb91f7068e1aa40028fff0b3610ac12a8b2f1b9a12fc583409187b2017203cd25f1a45017603c8075017a1cac388938300ba1a8404880730236363c44985df0eb1024605e811d00e5017602e80750e224e0c7e388a310120344573809081a301d4388938300e601d405e807901aa3e1c0e181d924123f7202ec0750e224e0c03c8b6f0332070c7c38c4500ba30c203cc075017a1c440f2938300e601e46148b6f151e146c37a8fc7112e1fa406886a1023a3bb45e986a9059a31a417f8c4f041217d49488dbc81a3225c3f488990fe6146c5478b6f017a3bb435480d117a62b9c1988c69046e4ff462740d1817a03540028fe703863112048c9c106e901e604880750e2207949c18f5500f10246048835100ea1c4405e938300e62c7c57380d5000a3f9c0e18b3e81230d2c03a871103ca02f49c18073023a0d9c5f3851b2aa501e603980bd171629b47e3851b11462024776906b06ee1aa456f834b27ce2d7a039c1990dde27a41e88b6e80cf45cc3724005812231040398ced00ce0cac002837100f23e541b380cd029208040728e808187199434e861a80e700148cf80c300ce00140398f9516b501ce002919f0186034419780050dd217fc1b88a6906ce2b6c34d82af03ea55b415888010ade1f7413982c100e6393436c81ae81a30cbc0338005213a043416c834081870dc417b806701860d9c06880e507a5034600280671f2a0dc400280890b1e034416c81b505d2560a068c005213a019a061c0051f2a019e67d8067012201e405e406781a217bc0488cfb1882016c0618b3b06a241ac401889b00ce3f1c0f286470e41034603c866f012233ec0028c4100b633b45d486550dea1c5444c889711461fcc77487e9101247dc7cb906b08e62cec08e8bfd0ee23b3c120933081930e2458740c3953e33ea048c1c1000901e68cf800480630b6c1b08343068a09440b480b28013310c0a64005800a030c05f80c3018a01e400280c31486024406480090dd2150c01880d11516297c559869b140103460188a430122030c00280c90a8601e40048c4101be05f459d400980122e8a064c07919da0344521803101ae032461e83af00862c02064c0d701a20244521803101922b6c5d28a1b0085032606b80d1148600c4064857b108a1f4c64f40c981ae00c40be80c9166d035e097800481a3031406140c9812200c459d8ba90fa63102048c0310186001403c831f058203946cb81a5018a1c1ca4992db008a4b7c4fc82068063030c19580c3000a4a6c061832b0062016c67980d3175100c60618079063e0b4ca4992db03f203cc0188ad71946057c3a98ce5127a48e4661403181860c7c94d8004801318940c080c9187652cc1f18cbe800b002467d81e500f2001401885170656065c6724031818a328a002c0c51946016c52181e5012201d401880d118821bec2bd8657075a498c9aa88011006219441487ed239a136c26980f501ee1b2436684ad0c160c0418181f3000903460098ba88123031403c8031147a133403a8c3b00262e8c55a86eb065607949318e7526aa164440088030ffe1edc3f988290fda3ba48fb809101e63e345fb833118d2068c6744091845e06340c384d5197e01cc0ad84a70e0a14d470981370a0d01e60048cfb01ae004c03c80d100b633cc0488ba881af01e41e6832b0187002467d4079801233ec03c80310a7a030c71791ed13f64ab406f8ca3198633dc67982d10dd61be43b740798012016c03c80d7020208e206bc05b00f22cac0a084e880f301d4620800900f2035c0808ca481af004c59d8ba91946298ca7085270a720b4203ccb3b0012004c3758cfb0d46079401882b120d64ab4400898b17521cac2f787f3105200a453186a922d24cf4045823706622ff409e901319ca0b4428b87050dca0de478682e728ad002606e803100f200249568150801306ac02d807901ba00240188bfd01ce00d45d48ced0ee2035a073cbfd16761a7c08b8ac111461a6c4048ced2ada02140fe85ef23da310449582cf06364d441ae947280f3)) (q (ReplayFast.packedGroup 6 0x32ac6808179010a483416840078076006c7f3818f1966001c64b403d801a003c01e8049078a05ac08389de80ab02c404d4049807a2a7c0138049169a00f4013804918ae01fc8358803113604ea024c6ef00fe193ca6a889f112e21c43f4804904160262024c04900fe00f454f8ae3055e2dd2024c07f007a02140f88a9f20e62b8c01e808503e201fc83994d5114620248358b74807b009c00d8d0f00362eec013807f00d20662013c149003600f402e800f0e2255c4013804903223f5c44c884300aa3f2ca09405581be10ac21d8005241223b2024c149007a006c0e781c303322eea01ec2d3001a55c4007869f007a009c2fa870b0e561b940a4804901a211942fa879929da4bcc79c84c528b603ac81b81728093052400d8027022e225c774800f0bea012488a86a916264462024c00d2ae2037c007869f007a009c2fa870b0e561b9425381171132210c0a4801b0e22001497992090aa61554215815b074a48ac4aa8122807b003c01e93db0d4203dc006403d801e009c0a493db0bea1c2c39586e5094e045c44b8ee91132210c00d800d012a00f402c80df000a48242a9842b28261aa488c402787c60032007c0651efe009c0a4800e804f015403180df0232009c02480d71cfa1bc40968b4c8093009c02a8063001e01fc54f81191f8e227c44b88710fd201245a7809f18d22b8a024c119009230343b88bc280933f1c44f887101be1a6402486f0813f2464569404992322d8a013c00f153e012402a8063001e046403f81091f8e22640138ee70212059408c95970176027c68340278212037c3738819004e244404fc72f001a02140908fe7078a0014320809f060d012602a806301be046403f86e719563f1c44c889f10e2035c08480490d764b2c40c823b0c5227f202ad19f00ca0034007831b23da287c9a880f3010a07f40908a9f00c6045c44c882901be1b9c54a8819122204a4965912909aa0014253872d278616041f2813301c6038402a826680cb003c351800f00c601942b78a9f001a02f408b88990dce55c42c78581000a0364440881881b3009c7f392ca80cb003c54f800d017a045c451880911321c4403186e7044255c406f875912ee231440c890924260192031c063001e161c006849d1eba524206bca9f001d018e2be800f0e5a1a8c0318dcf0179018e007800d0a5627ea007c00d2ae2006c0a8800f01b2018c06b81cf15d10366031811901b246f40a8801b0af6293a06cc01b1965035e00d8a4f01be006c08c91bd06aa2d22031d295001f003c00d8d10801f054406b800f001a04647e382fb017a3c5c24e889900362f9434a899b00c60014862956080c7006c58c806319a5003e0a880d7001a04647e388990d4e55c4007821903a2210c00d8005099a036c06c944b28924b7a06dc0050b3613249ea40d980361b9c51a8bef044a4d3a06bc15102b2035c08c871101b63f9c00295110036293c2bc8fc711321b9c0cf934d1812059c06c40db82b2054400d80db01af006c05e80d7000a3f9c7bf8cb281af02f400d805d02323f1c44c87f30dce293c5dd857901ae30241a784b92699035e4cd822305aa0f1c06a80d682b3006c6804151a33e070405e4149a3da00320a0d48700090486102808481231cac85b860e806b1a9c230839908b5006e048800d2ae200d41ec81171132219401d919f063a512c0f891330036558434988df12ce24dc0d0952280370f6401d81171132219401a944b03e244cc4af80f303f20c740b8919f01220034ab886a70e22006c1db814102922e0c24e81208293078444c8829000a44a4524414187c62c5a090d36d01ae1d62048c00d006a0f64048811f8d4e01bca25956122d209d42da80af293103deab080d1893a161c21c956481231cac01a86a707b20b4c037870b0bea1b9404a949d08ca145202cc9251d5500d602c8035050a4d44079803b233e275c7bf8b250af6233c9928b2e80e71594002405980b2073c01a4071a2f2001201ac07100b20f648cf803480e303dc1ec81171146202490980730b7201c400680910bfe16fc06891bc80e7047c03940f781ee2bda039c141006b01cc0068035022e2264432803b024205240a889c513624e8421287ef142105460a480f713ae00d408b88a3101241ac01a8159135d052601a81171146202444c80f702920544835942d0af629e40acc11711462024ab6804a82a300d40908149022e228c40480f702a215ec5758a5b13ea41c20a8c117113202442ff86e710324a5410f8116829330a42bd8b0b007602440f44121800a00d404885ff024200d40488158828301645a141218b7e048461440f781ee047c01a85ff16e60c74a258fa52ad204f44f140f7823e00d408b88a310122264432803b01ee512c78b81f1185244cc591906b154904862b98ac081ef047c5b985ff006a0c74a258fa503e255a44f180350076045c44c8865226617fc048813d252a4e1c52940918bfe0f6401d8117113221948cf944b118a07c4ab48b732266527409e914a80e755c4006406380c6004c1f1831d288a4b7c58b9483289a3d241088ce680c703dc03181cf006a0664048807314da193c1f18bb680c7018cab8809080c703dc0908141064e00d40a4815100c600ca0a8c3e30121052607b80910a6604840a08327029200d40a883e3154600cc1058cae82a31bd428c92770b22) (q (ReplayFast.packedGroup 6 0x11e02e809f0b26407c4138047030d003e9da86950112003a048c0d1001f08041e5800f13c502262f785f303f6281a042c59b19b101de1ab82db143e0c6c9a8870b026e0c4a028c12324d50106aac8029811200a402082db20060144a2c808501c6011403b408580520144106824d008249a499782db0d4201bc3978085061627746a783a72ac102167d2804080ef0b6c801824d24d24874350806f07c2053c1c680770121014601486a100de0104997824d01020d8421a84850d1d01060428051011200a412686a100de02f48b38041027a09d495a80232006029c35a80ef01d20aa434787990892113422586d30a9e1d6435085df0baa141c48140f19092413a05ec029049a26ea042c051105600a419a820c80a33c74014c1ef017a022401e81210dd2026473a807e80230564008401d8156059422d4011803a003450f805b007e0c9c003400d803a046416a8b73007a1cbc08380db0582063c02d801b0132014409085ef0d3a0044006920d139229ac7f4400da242009c375809900360b0406d811905aa055401f820b00523c243548e570252021400682a10d7212fc08180f0831f046401280d701b21adc6d290f4803b0b5439781910bda49ac8e98123031e065c00e8194832f0b5434e801104a6072a0cac0db020e00f489080d7004e18fc04c4191807a448496e80f7032a041c0c84195832a1cbc16a8f6f0e122dcc00e86e50bf2278ca38401d897e048c00e9558832b03dc89092dd0e5e0b547b787090bea474c3728123031e08dc37f8253064e2dcc01e810701b606547848062832b00f40838ef903e2278c81b418f85aa063a0c8c05b003648b404c401d85aa221400e825726e9007600e82e11ec2077c9f79374831f4fbc9ba8348831b06a40b8418782321bf43e04181841604620acc94d038654e2099c13302b205a2044c1c30111051609d814527d102ce071937481132dcc16a86a70b1e022492a9441257249b4a838181092e127c0a68187016642f414d891e830f255c9f7418180ea3e543ac40fb8596048437486a70132015c07d81c300ba255439580d5242602f42b888b2808f210477485f500ba027c023842b0d161aa491f412981ee4cf406b404780ba3b3404f4015825201ca008c0150022515c02389de82ff02ac0b2816a81730fd405c417d87f607920bdc40703c905e632b81e482eb10140f241738a9a13120b8c54d0b6505b62a68eee800b159c002416b8ad200120b4c56b0009059e2b6800482cb10ec0024159887e00120a8c5a7000905262b08004828b16a4002413b8b56001209ac5a3000904ce2608004825b160c00241298afe0012091c4bb00090356396800481a30b5c06a40958a16025202ac0a300a9030e34f80d0813717bc06140838aee020a04ac5770ec102169f181bc80d302c47084059802600fa01ec06900b2540401e4069800a15d403f4059804e15ec03f403d80fe15e402e403180ea079401880590136528c04240318a2e00c401e806906a63e84882403d8a2e131c06f86fb214d00c628b84c701be00c401e80951f2e298c45d807d1052048c0a283ad0241048e28b84c701be134c36290a681a7192c4314007800e034a090c0071a29047e0038244823b001c1144119800e346208bc00725ed04260038950820f001c26b40fb800e1a1207bc007026903b60038b4a81d7001c1f440e1800e1b0206dc00713cd036600381f681af001c95540c9800e4a1a05ec00712b902ee00389aa8173001c290409f800e337a04dc007189902660038c5c812b001c4df4085800e293203fc00714a901f600389d880d3001c5bb4065800e2d12031c007161901760038d0c80b3001c5da4057800e3042024c00715c900fe0038bc6807b001c50a403b800e2cc2018c00713d9009e0038cbc8007001c001895c804b001c68d401b800e2d4a007c6a3077e02e2006c33f2401002625a8004800f002454f8711001a001c2dc803f0eb1001e00381c302b100360038009001e1cac9ec4009801a00ec00d8bbb001a009c00d8d0f004a0034004800700fe006ca6a87711146202483581c117a50096006803b0012009c03f801b14662d1a006c009000e003c9da800d0d060324389400d800e070c00780070e220982004c007001e003401293b50d3a17bc0428009136604840fe816b078a03b402b803101f50026007800d004a1c4400393b50bde1a74a4683c501da09b40048758804b001c01e802503820b02012c025007f070400340258036009c38893851f8e227c3e88667007a00ec00683f5000e0cbc0c1800f0cde01fc38e8a5d05aa525472c92d903e2516c11a80251e36275473782a90512076c12187990fae0f843bc953726d2382a012cf99004a382a01ec00f049a1a840038183004e01fc38893850cce01bc7e3889f0fa200f403e8c33009200fc16a900300aa05b4523404983e2093412f866f05560aec13d8231046a2bb41be82911cf100f6007803b023a001a01dd19f000f003401e8027001e047c007869f00de003401e872b000e0c3401d85ef010a48344fd403b858200f401d802700361c443338a5d04c5001e007803d004e001c0bf843b0b021b7c0df8564800f00140069571001e006c00385ef0091001e002800f0d3e01bc0069571007a1cac00d8007085628e4024cd011fce32ca003c005022e2264421801b000e) (ReplayFast.packedGroup 6 0x3e00182d51f161cbc03a801313d64152004c0090126000a004c00305aa0cac1768f8b02223e54062807500262dcc3978f2324f6077c8bd8f9913c60024392810b074e1d1c6dc400980060b5419586d50da63c82003c0c50007000c0808003002a55c42c5800f0026001c0148367012e1d64794400780064484ab880130036005400380c9001e048408380110d360022008c00f00fa018ca5180488013000c89085a5002a001c064801b007a0484374901c800f003c00d803d000655c42c581212242035400480070052041c0098b732a6205540f8956928b601e492f80230da61c3c8bd813d1e362754012870105524bb43239288800f0484374801b007a003c08480150022009434b87df10d217a400195710b164484009811f0b4a00740bc8017203a258c0368019000d00460019571002a162c890869f002228aa00ac0150d4e003c00195710b1644841b186c7010e066a00ac01b001e041c01e80032ae2048408a8af50752007c00a8024803f000c08a8abb2ae2006c890818507d5006e0e180032ae2009c00d802d0012007c33a402d800644840648857004a03b4007815901c20484374811b0026096c2d283671cf600b460b80f880371a7c395801a805b000c890803b26060192013c1570005007e0878002803b05e403d40198752062200bc0030012162c374807102d216440b2901d0d2e009200ad3831e8900460b1858b224200240b2802d02ca002400a400f9efe000a003c00700c900360568f92800f165c01d4003801a0c9c001801901d601fc1a780570d26000c00c80eb001a01d403f834f00ae016c02a803f07ba001a001c01d001e017406f80270dd600340018889105e004404f82332165004601386eb001e037c001805d0fc600740088055007e428405d801d002201040f88055007e1a9c00780df004e1bac00187df10d2003403a8201002e0484012913307c64e1200ec00f00ba037c01386eb001a000c02b801900fe1cf440c87e30ff622ec420806b0156020c04f801f02b640f400e401f801a048c00285911f2e0076467803e80330704006400f839e0036001800d007a009c04c86eb001e00a40dc8056801f000c006803d004e01fc04c83530dd6016c08b8f08801b467c0078099065e0d9c001800d0032036c1608af080330cbc07d400d8386037a001c00d00ea000c07b8027001a048434b80250d2a0264014805701f601fc02d80130cda00fc00c815b02ba05fc2c8803102ca05fc39585870266171c01a40198e72446c03080dd0231003600680030242009c07b801d007e015402b801f000603dc04f802702421a5c012873700ba3374023859700320594028405580ee00a2023c00301ee0cbc0cf804680a31cdc46d8cd109120ea4722404780ae01745508098803f000c0908697004a03dc05d80c32ac1007604f86f9095202ec34b80250e561cdc34a8739003a02ac0b2801f1b9e12740148f3700ae020416680471b7a1a3c08c823702de1b3a023c2cd0e621a5439c86a923ee018445d815b111605ac2f281510ebe1a4200fc1650156027c02e812b00ae00a4073942b24f21b7c00f8072803b1cac00e805d0256015c01480e50d52039a00ec5871b9e00a407d8057262e01fa006c00302421a5c012872b0d2a1ce400680bb01ee00fc00b801d0b0e373c014809901f6015c089807e803b000c07b802702421a5c012872b0d2a01740c58057094601fc00dc1c112a9005e055812302ca05042a78169026a1d640ad8017048e01a434786e10d5201540308056802f050409a813b015647f40b281412b120512006c00307b602ecab080f68007011c0018695002e003400d80d50156048c00e83cb0e961d6409a8a650009007634a805101ad006e006805700fe057402d809900fe02ec34a800d00ae29dc07983cb0036035c08b956d0d062004401808b0fe61f3c00e9207078a0162006c0290019005e023807f0176000c0488075078a47b434a801101ae015c02888e3134a35a402e8017094600fa023c0030d2a0564165800f008e02ec08e86831366014402e859500ea017c58791ed0636046401f82cd019501462f7872b02ca050469d83a5095e07ac02840478d2a04743958bde803b17bc3958d690c42277c32381f1002e474c1188181007d003e0ac80568007003c01286990036000c02b8029004a1a6400d82012ab1000e007800300ba009434c801b013e02ec048801d2099000e00780250d321cdc3988027013e006c001802900ae1be400e874f0ce203648f682010796004ca6980f3007e0ea4166808e803b026434a88bb11861fcc4048201244e512c01f400f8e6e1a542f7800f004e027c25480470b0e007404486210b360254354918f1176210c2a9842b08c6116c0538504812b003c013809f003a166c37c85ef0e6e1a54345842b01e204c2044c00f004e027c00e873707520f1407a901f104e2104044842b2421022639b809f0752009c1e280f5203e209c774800f003a3ffc354918e803b1cdc34a8165011200747ff80f507521be4354901f11ee209a023c09f004e003c34a805d008e05947ff86a9003a0ea404a401d82ca3ffc2f78691054602ac310801d08c6435c053c1590e2d02260b28a38808f337402e8027013e12a42c9804723da046437e84f3106a216c825404799ba009c2f787370d2a011c1d480cf2799)))) (q (q (ReplayFast.packedGroup 5 0x121435e4011802e100c0018625002a4d8c02680050022428c35c8e3d1d2a3a6c2a8816702d61b5430f4011802200540118e991c5a13c474d40219c623adc2788eb28023000c31280110a92000c0028017009a1af4665847b0e02121c01240118022005c2014011802e00546658003009a001401080111d3d0086001804d000a189410e80010c4e008420a8023004b3a6ca5f8e988047000c02680050021008600280111d3900562a480028023069c1b640058006005c0028009017e0d9c7ca8f22801b005c0ce893d0d75002603a800906cd001600b801d1e46000c05180171f6a001474d800d0c6240640018017001a14d40868052800b000c84e86e10dae1b8c008812d1f6a035405880a3002e1644039800514a23a4c00a929b02a612946ef801f82fa3a5a00ad36300060434711818309de14d474c84cf01fe0b240e480b88023000c05880ad014602a400b81710042004400f8da91d36008c01380150e0a18c4a3c85350e8e3a64014810d1f6a427454186e105b205b428880248053005c00e8f22804f00440194023816202b40518017230649440a680b2803f007400f40118006007406280b10146005c94d800902a6004425283671bbe3a5c0be817b1d26532474e4015802a082c0424021800600847bd8705224202b405180a90c6251e429a873f0e8e007c74c80231f2a04347da909d15061b8416c816d2992009680c900b1d26377c03383db04d1008e00180171ef63c8a00fc01f0005008600180ad0162005c0b881431d36007400fc36724a20b548428f95016500760dd8002803722740014019800624e400940178006073c00c852d0a8e17ec38180170012054c1b3801a802f000c2fd86d7002e051c7c54017800600740e78019002e17ec38191870da204bc00080b704fa404a00ec00314f6199400b85fb0da2151c2968753003a12742f180030ea6086c77a9568803b000c00c81cf06ce3e342fd86d713d5006e6ef8e9904d21d3474940199aa2000a00bc0fd0005004600182f50222002400980110e0a14d4a3c874505da1b8c37082d7002e141c09f8511129218841f380c6802f000c066807503a60632008c00300120bd408180c502a601d4093801306ce215c0088e9b002b166c2ca8aa88023000c507800f1ed2462c14c80210e0605cc4c1400f9bbe393c1158e808013000c1958003001218c400182d505da4944022800900ea004c0aa8b73001e1c0c1f8874d27160294046824e801f1cbc6c6905d28ea4a84057912b2b1d002600180090e3e052c928400980060b545b9872f00ea004c1958f8b1f2a040c176800904023c1c30b8613097a003c79180cf0fc1) (ReplayFast.packedGroup 4 0x3c00580171a0d00460088005001e0874000800900064c2c7bd9409083a02da008c12f0011003e001929b001300140bb800f0012054c03a800100223a4c02d80b713ba22e2008c00902a6377c00b817d09163a5a007c0030012054c6ef80150006001400891210012007c74980230002054c09380750016005c6bc845308a2115463a800f004a009c27685ed0ec63942013c4551c1a44840a98ddf07fa097c1cd40259c1a3a040178e4e8047000c7e18217020a447a007c00902a6001405b800f1f86000200fc0030012054c0118dde8023000c00481531bbe004400f8e93004709a4092401f800600240a98ddf00223c4400ace9702ea0492008c74d2716007c749400b802200240a98075000a189410e8001002a3a7c31382c91d3a19a47ff8fdb141e002c05b40158c4a0052008c003000a189410e8001002e00442778f7b11a24c2c3a380231f2206a483e8e9f052a0f7c20e8d75082a140c0b893e91bbe3a4c74b8e2d016a4cac23690ed0eea38f4405814922de3a52011c003002214c47bd8705000a0f6c01186b927a60db41b38d1d1e6a06b47a48f61008a0de2011c0030c4a00440118531261623447bd8005043a000474f8e991d360f7c20e8d75082a11cc6ef8e931d2e00ac2de804f141e02dc83681d6804700141ef86bc802b)) (q (ReplayFast.packedGroup 3 0x11409c8011001a00e200ac003000a006c16987070c4a00740af94930e8a005496d806f008a040c1f089c9062a0c440d88011055222c437f838c80230014037801b00260e1c0ea88a900223f5200ec019000900560018005001e002400380131272000ca4981f125b603cc00a80d302c1005666990a51965003e001800500264c2c33192df2925002e00180c10009002602580058006003c004800b000a031400e854925361ae49e9870106da0d9c7c886bd035a3d2492882d527de3d84079810313c60f6c66c8021001a004600186ff123a026a007c003001e002c0088cd900120054062801f8a923a642858cb8802b) (q (ReplayFast.packedGroup 2 0x340028007003a4b6c022919f0016005c06f8009013a00045258d0100862d0a006cd7d0009002e0018015001e001c00280130002002c66c8fc1003d0006001800505a61c1c18a80010142064a000c003000a0b4c3838311062a06c400c8001001e0024003801b19b200dc0af88b120ea355c3a292db01e6) (ReplayFast.packedGroup 1 0x1832b00060014009929b00060034007800505a61c1c00e815f0e7e4b6c0228103000207e43a440018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33426 : (runProg 6 (evenMask 217) (s33426,get4 s33426 0) p33426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h76 h80 h84 h90 h94 h99 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33426 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),Z4977,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,Z5566,Z1834,Z1834⟩,⟨Z2566,Z6928,Z2566,Z2566⟩⟩,⟨⟨(R u102 Z289 102),Z3823,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1124 u94 94),(R Z5109 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5687,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2745 u61 61),(R (R Z7688 u28 28) u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z467 76),Z4216,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5239,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u99 Z2230 99),(R (R Z5840 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u57 Z3034 57)⟩,⟨⟨Z651,Z4627,Z651,Z651⟩,⟨Z1639,(R (R Z5451 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6432,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z5012,Z973,Z973⟩,⟨Z1858,Z5610,Z1858,Z1858⟩,⟨(R Z2611 u122 122),(R Z7097 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5150 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2071 102),Z5764,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z2807 126),(R Z7743 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4343,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),Z5272,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2266 u12 12),Z5976,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u7 Z723 7),(R (R Z4709 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5481,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2423,Z6524,Z2423,Z2423⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5032,Z1046,Z1046⟩,⟨Z1923,(R (R Z5629 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u99 Z2658 99),(R Z7357 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z344 7),Z3885,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5174 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z5792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2936 57),Z7838,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4431,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨(R u76 Z2284 76),Z6080,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4922,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1746,(R (R Z5500 u56 56) u120 120),Z1746,Z1746⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6596 u31 31),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨Z194,Z3764,Z194,Z194⟩,⟨Z1077,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1077,Z1077⟩,⟨(R u102 Z1974 102),Z5665,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2695,(R Z7592 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4111 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5218,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5817,Z2177,Z2177⟩,(R u121 Z2962 121)⟩,⟨⟨Z618,Z4564,Z618,Z618⟩,⟨Z1590,Z5427,Z1590,Z1590⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,Z3321⟩,⟨⟨(R u65 Z845 65),Z4956,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1797 99),Z5542,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u80 Z2500 80),(R Z6840 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z4983,Z917,Z917⟩,⟨Z1838,(R (R Z5574 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2582,Z6976,Z2582,Z2582⟩⟩,⟨⟨(R u102 Z293 102),Z3833,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1129,(R Z5118 u84 84),Z1129,Z1129⟩,⟨Z2030,(R (R Z5695 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2764,(R Z7693 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z473,Z4228,Z473,Z473⟩,⟨Z1373,Z5243,Z1373,Z1373⟩,⟨Z2242,(R (R Z5847 u56 56) u120 120),Z2242,Z2242⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z676 u16 16),(R (R Z4639 u56 56) u120 120),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u80 Z1651 80),Z5466,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2390 126),(R Z6460 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5016,Z980,Z980⟩,⟨Z1870,(R (R Z5614 u56 56) u120 120),Z1870,Z1870⟩,⟨Z2635,(R Z7141 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z325 71),Z3873,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5158 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5770,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,(R Z7759 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4359 u56 56) u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1433 90),Z5277,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2271,(R Z5996 u31 31),Z2271,Z2271⟩,(R Z3123 u122 122)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4723 u56 56) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R (R Z5485 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2438,(R (R Z6536 u28 28) u31 31),Z2438,Z2438⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5038,Z1054,Z1054⟩,⟨(R u102 Z1954 102),Z5634,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2668,(R Z7491 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z364 71),Z4064,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5181 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2141,Z5798,Z2141,Z2141⟩,(R u57 Z2945 57)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4448,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1498 u94 94),(R (R Z5300 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u76 Z2288 76),Z6184,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u80 Z800 80),Z4927,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1752,Z5509,Z1752,Z1752⟩,⟨(R u80 Z2484 80),Z6672,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3780,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5094 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7596 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4131 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1322 90),Z5223,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2186 u122 122),Z5823,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z628,(R (R Z4579 u56 56) u120 120),Z628,Z628⟩,⟨(R Z1602 u127 127),Z5434,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2345,Z6284,Z2345,Z2345⟩,Z3325⟩,⟨⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1808 99),Z5547,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2512 57),(R Z6846 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4987,Z954,Z954⟩,⟨(R u99 Z1848 99),(R (R Z5584 u56 56) u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2589,(R Z6996 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z308 7),Z3840,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5754,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2770,Z7728,Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4244 u56 56) u120 120),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1389,Z5249,Z1389,Z1389⟩,⟨Z2247,(R (R Z5857 u56 56) u120 120),Z2247,Z2247⟩,Z3071⟩,⟨⟨(R u80 Z680 80),(R (R Z4663 u56 56) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),(R (R Z5470 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),Z5021,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1895 u38 38),Z5619,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2644,(R Z7256 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z332 71),Z3877,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,(R Z5163 u84 84),Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2848 u56 56),(R Z7764 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 Z529 76),Z4391,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5283,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2276,Z6024,Z2276,Z2276⟩,(R u62 Z3188 62)⟩,⟨⟨(R u71 Z748 71),(R Z4908 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u38 38),Z5490,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2450 u127 127),(R Z6560 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3445⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,⟨Z1064,(R (R Z5048 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u102 Z1961 102),Z5639,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2676,(R Z7529 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4084,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1251 57),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2154,Z5803,Z2154,Z2154⟩,(R u121 Z2954 121)⟩,⟨⟨(R u76 Z588 76),Z4484,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 Z1515 62),Z5308,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,(R Z6200 u31 31),Z2310,Z2310⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u80 Z804 80),Z4931,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u102 Z1756 102),Z5514,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2488,Z6729,Z2488,Z2488⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1101,Z1101⟩,⟨(R u7 Z1993 7),Z5676,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2720,(R (R Z7643 u28 28) u31 31),Z2720,Z2720⟩⟩,⟨⟨Z436,(R Z4167 u84 84),Z436,Z436⟩,⟨(R (R u90 Z1338 90) u122 122),Z5228,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2196,Z5828,Z2196,Z2196⟩,(R u57 Z3020 57)⟩,⟨⟨Z635,Z4596,Z635,Z635⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u62 Z2351 62),(R Z6368 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3339⟩,⟨⟨Z864,Z4967,Z864,Z864⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5555,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2541 121),Z6861,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3663,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z4993,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1852 99),(R (R Z5595 u56 56) u120 120),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2602,(R Z7004 u31 31),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2058 102),Z5759,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u62 Z2781 62),(R (R Z7737 u28 28) u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z484,Z4324,Z484,Z484⟩,⟨Z1393,Z5268,Z1393,Z1393⟩,⟨Z2254,(R (R Z5866 u56 56) u120 120),Z2254,Z2254⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z703 u94 94),(R (R Z4683 u56 56) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z5475,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),(R Z6497 u31 31),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z5026 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u102 Z1903 102),Z5625,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u99 Z2649 99),Z7339,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z337 7),Z3881,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),(R (R Z5780 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7792 u31 31),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4409 u56 56) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5288,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2280,Z6056,Z2280,Z2280⟩,(R u62 Z3192 62)⟩,⟨⟨(R u80 Z788 80),(R Z4915 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1740,Z5495,Z1740,Z1740⟩,⟨Z2454,(R Z6580 u31 31),Z2454,Z2454⟩,Z3454⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z1073,(R Z5060 u84 84),Z1073,Z1073⟩,⟨(R u102 Z1969 102),(R (R Z5647 u56 56) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2686,Z7586,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),Z4099,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5212,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,(R (R Z5808 u56 56) u120 120),Z2161,Z2161⟩,(R u121 Z2958 121)⟩,⟨⟨(R u76 Z596 76),(R (R Z4504 u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1581,Z5421,Z1581,Z1581⟩,⟨(R Z2320 u61 61),Z6244,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1792 99),Z5519,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u80 Z2495 80),Z6827,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3524⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3806,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,(R Z5105 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5681,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2735,(R Z7650 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4199,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨(R u99 Z2217 99),Z5833,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z646,(R (R Z4611 u56 56) u120 120),Z646,Z646⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5444,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u62 Z2364 62),Z6408,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3353⟩,⟨⟨(R u90 Z895 90),Z4972,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1830,Z5561,Z1830,Z1830⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,Z4979,Z909,Z909⟩,⟨Z1835,Z5568,Z1835,Z1835⟩,⟨Z2572,(R Z6961 u28 28),Z2572,Z2572⟩⟩,⟨⟨Z290,Z3824,Z290,Z290⟩,⟨(R Z1126 u94 94),(R Z5111 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5689,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2746,(R Z7689 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4220,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1365 u28 28),Z5240,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u99 Z2233 99),Z5841,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u121 Z3046 121)⟩,⟨⟨Z652,Z4628,Z652,Z652⟩,⟨(R u80 Z1640 80),Z5452,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2384 126),Z6440,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3373⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3691,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z974,Z5013,Z974,Z974⟩,⟨Z1860,Z5611,Z1860,Z1860⟩,⟨(R Z2612 u122 122),(R (R Z7128 u28 28) u31 31),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5151 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z5765 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7744 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4344,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,Z5273,Z1427,Z1427⟩,⟨(R Z2268 u12 12),Z5980,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4711 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5482,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2428,Z6528,Z2428,Z2428⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5033 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u102 Z1951 102),Z5630,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u99 Z2659 99),(R Z7358 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z361 71),Z3886,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z5793 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z7844,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4439,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1495 u94 94),(R (R Z5295 u56 56) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2285,Z6124,Z2285,Z2285⟩,(R u126 Z3198 126)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4923,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u102 Z1749 102),(R (R Z5503 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6600 u31 31),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3775,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨(R u102 Z1975 102),Z5666,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2700,(R Z7593 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4112 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5219 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z5819,Z2180,Z2180⟩,(R u121 Z2963 121)⟩,⟨⟨Z620,Z4568,Z620,Z620⟩,⟨Z1591,(R (R Z5428 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2339,(R Z6260 u31 31),Z2339,Z2339⟩,Z3322⟩,⟨⟨(R u65 Z847 65),Z4957,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1799 99),Z5543,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2501,(R Z6842 u28 28),Z2501,Z2501⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z4984,Z926,Z926⟩,⟨(R u99 Z1845 99),(R (R Z5578 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2584,Z6990,Z2584,Z2584⟩⟩,⟨⟨Z294,Z3835,Z294,Z294⟩,⟨(R u7 Z1132 7),(R Z5119 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R (R Z5699 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2766,(R Z7695 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u90 Z476 90),Z4236,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1374,(R (R Z5244 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2243,Z5848,Z2243,Z2243⟩,(R u121 Z3059 121)⟩,⟨⟨Z677,(R (R Z4640 u56 56) u120 120),Z677,Z677⟩,⟨(R u80 Z1652 80),Z5467,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6472,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5017,Z982,Z982⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R Z2637 u35 35),(R Z7217 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u71 Z326 71),Z3874,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5159 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5771 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2836 63),(R Z7760 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4360 u56 56) u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5278,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2272 76),Z6008,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z742 71),(R (R Z4724 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5486,Z1720,Z1720⟩,⟨Z2440,(R Z6548 u28 28),Z2440,Z2440⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R Z5039 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u102 Z1957 102),(R (R Z5635 u56 56) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2670,(R Z7512 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4067,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨Z2145,(R (R Z5799 u56 56) u120 120),Z2145,Z2145⟩,(R u57 Z2946 57)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4455,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 Z1504 62),Z5301,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2289,Z6188,Z2289,Z2289⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4928,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1753,Z5511,Z1753,Z1753⟩,⟨Z2485,Z6680,Z2485,Z2485⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3782,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1097,(R Z5095 u84 84),Z1097,Z1097⟩,⟨(R u7 Z1986 7),Z5672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7628,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4135 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1328 90),Z5225,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2187 u122 122),Z5824,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z629,(R (R Z4580 u56 56) u120 120),Z629,Z629⟩,⟨(R Z1603 u127 127),Z5435,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2346,Z6292,Z2346,Z2346⟩,Z3326⟩,⟨⟨(R u65 Z854 65),(R (R Z4963 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5548 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u57 Z2518 57),(R Z6847 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z4988 u56 56) u120 120),Z958,Z958⟩,⟨(R u99 Z1849 99),Z5588,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2590,(R Z6997 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z309 7),Z3841,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5125 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5755,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2771,(R (R Z7733 u28 28) u31 31),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z481 76),Z4248,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,Z5251,Z1390,Z1390⟩,⟨Z2248,Z5858,Z2248,Z2248⟩,(R Z3092 u64 64)⟩,⟨⟨Z683,(R (R Z4664 u56 56) u120 120),Z683,Z683⟩,⟨(R u1 Z1677 1),Z5471,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z995 u28 28),Z5022,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1899 102),Z5621,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u99 Z2645 99),(R Z7322 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3878,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1203,(R Z5165 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2112 121),(R (R Z5776 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2863,(R Z7765 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z535,Z4392,Z535,Z535⟩,⟨(R (R Z1470 u31 31) u61 61),Z5285,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u76 Z2277 76),Z6028,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z751 71),(R Z4911 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u38 38),(R (R Z5491 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2451 u127 127),(R Z6564 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3447⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1067,(R (R Z5051 u56 56) u120 120),Z1067,Z1067⟩,⟨(R u102 Z1962 102),(R (R Z5640 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2680,(R Z7568 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4088,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5208,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,(R (R Z5804 u56 56) u120 120),Z2157,Z2157⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4488,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u62 Z1516 62),(R (R Z5310 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2316 u61 61),Z6212,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u80 Z808 80),Z4932,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u102 Z1757 102),Z5515,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u80 Z2489 80),(R Z6796 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3515⟩⟩,⟨⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1102,(R Z5100 u84 84),Z1102,Z1102⟩,⟨(R u7 Z1997 7),(R (R Z5677 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2723,(R Z7646 u28 28),Z2723,Z2723⟩⟩,⟨⟨Z440,(R (R (R Z4180 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5229,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2210 u35 35),(R (R Z5829 u56 56) u120 120),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u57 Z3021 57)⟩,⟨⟨Z638,Z4600,Z638,Z638⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),Z5439,(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨(R u62 Z2354 62),Z6380,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3341⟩,⟨⟨Z868,Z4969,Z868,Z868⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5556 u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2542 121),Z6874,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z4996,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1853 99),Z5596,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2607 u122 122),(R Z7005 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5136 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z5761,Z2061,Z2061⟩,⟨(R u62 Z2790 62),(R (R Z7738 u28 28) u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4332,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1421 90),Z5269,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2256,(R (R Z5869 u56 56) u120 120),Z2256,Z2256⟩,Z3104⟩,⟨⟨Z705,(R (R Z4684 u56 56) u120 120),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5477,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2413 63),(R Z6500 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5029,Z1028,Z1028⟩,⟨(R u102 Z1905 102),Z5626,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u99 Z2651 99),Z7349,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z338 7),Z3882,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z5170 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R (R Z5783 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7808,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4411 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1484,(R (R Z5289 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u76 Z2281 76),Z6060,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4917 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1741,(R (R Z5496 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2455,(R Z6584 u31 31),Z2455,Z2455⟩,Z3455⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3760,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1074,(R Z5063 u84 84),Z1074,Z1074⟩,⟨(R u102 Z1971 102),Z5648,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2689 u56 56),(R (R Z7588 u28 28) u31 31),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4100,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5214,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2162,(R (R Z5811 u56 56) u120 120),Z2162,Z2162⟩,(R u121 Z2959 121)⟩,⟨⟨Z599,Z4508,Z599,Z599⟩,⟨Z1582,Z5423,Z1582,Z1582⟩,⟨(R Z2321 u61 61),Z6245,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3317⟩,⟨⟨(R u1 Z823 1),Z4952,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1793 99),Z5524,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2497,(R Z6829 u28 28),Z2497,Z2497⟩,Z3525⟩⟩,⟨⟨⟨(R u102 Z286 102),Z3808,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1114,(R Z5106 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5683,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2740 u61 61),(R Z7657 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z462 u12 12),Z4203,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1361,Z5235,Z1361,Z1361⟩,⟨(R u99 Z2220 99),(R (R Z5835 u56 56) u120 120),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z647,(R (R Z4612 u56 56) u120 120),Z647,Z647⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5445,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2367 62),(R Z6412 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3355⟩,⟨⟨Z897,Z4973,Z897,Z897⟩,⟨Z1831,Z5562,Z1831,Z1831⟩,⟨(R u121 Z2550 121),(R Z6922 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z910 90),Z4981,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1836,(R (R Z5569 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2576,(R Z6972 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u102 Z291 102),Z3825,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1127 u94 94),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5690 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2758,(R Z7691 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z470 76),Z4223,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5241,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u99 Z2235 99),Z5843,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u121 Z3047 121)⟩,⟨⟨Z657,Z4635,Z657,Z657⟩,⟨(R u80 Z1642 80),Z5464,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2386 126),Z6452,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,Z5014,Z976,Z976⟩,⟨Z1861,Z5612,Z1861,Z1861⟩,⟨Z2613,(R Z7132 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5153 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z5766,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z2816 126),(R Z7746 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4348,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5274 u56 56) u120 120),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2269,Z5988,Z2269,Z2269⟩,(R Z3120 u122 122)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4712 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),Z5483,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z6529,Z2429,Z2429⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5034,Z1051,Z1051⟩,⟨(R u102 Z1952 102),Z5632,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2661,(R Z7359 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4056,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1232 u120 120),(R Z5176 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,⟨(R u57 Z2940 57),Z7851,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4443,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1496 u94 94),Z5296,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u76 Z2286 76),(R Z6136 u31 31),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u80 Z798 80),Z4924,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u102 Z1750 102),Z5504,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6656,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5092 u84 84),Z1082,Z1082⟩,⟨(R u102 Z1976 102),Z5668,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2706,(R Z7594 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),(R Z4121 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1316 90),Z5220,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2183 u122 122),(R (R Z5820 u56 56) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z621,Z4575,Z621,Z621⟩,⟨Z1600,Z5431,Z1600,Z1600⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,Z3323⟩,⟨⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1802 99),Z5544,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2507,(R Z6843 u28 28),Z2507,Z2507⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z4985,Z938,Z938⟩,⟨(R u99 Z1846 99),(R (R Z5581 u56 56) u120 120),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2585,(R (R Z6992 u28 28) u31 31),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5120 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R (R Z5702 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2767,(R Z7696 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4240,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨Z2244,(R (R Z5850 u56 56) u120 120),Z2244,Z2244⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z678 u16 16),Z4651,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R Z1654 u94 94),Z5468,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2393 126),Z6476,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R (R Z5018 u56 56) u120 120),Z986,Z986⟩,⟨(R Z1893 u38 38),Z5617,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2640,(R (R Z7248 u28 28) u31 31),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R Z5161 u84 84),Z1183,Z1183⟩,⟨(R u57 Z2091 57),Z5772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 Z2839 63),(R Z7761 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4371,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),Z5279,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2274,Z6012,Z2274,Z2274⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z745 71),(R Z4906 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z5488,Z1726,Z1726⟩,⟨(R Z2448 u127 127),(R Z6552 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5040,Z1058,Z1058⟩,⟨(R u102 Z1959 102),Z5636,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2674,(R Z7513 u31 31),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z366 71),Z4071,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z5800,Z2147,Z2147⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z586 76),Z4456,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1509 62),(R (R Z5304 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,Z6192,Z2295,Z2295⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4929,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1754,Z5512,Z1754,Z1754⟩,⟨Z2486,Z6688,Z2486,Z2486⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3783,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1098,(R Z5096 u84 84),Z1098,Z1098⟩,⟨(R u7 Z1987 7),Z5673,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7633 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4137 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5226,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),(R (R Z5825 u56 56) u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3018⟩,⟨⟨Z631,Z4592,Z631,Z631⟩,⟨(R Z1604 u127 127),Z5436,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2347,Z6360,Z2347,Z2347⟩,Z3333⟩,⟨⟨(R u65 Z856 65),Z4964,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5552,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2535 121),Z6858,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z4989,Z961,Z961⟩,⟨(R u99 Z1850 99),Z5589,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2598,(R Z6999 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z310 7),Z3854,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R Z5130 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),Z5757,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2772,(R (R Z7735 u28 28) u31 31),Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4315,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1391,(R (R Z5255 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2250,(R (R Z5860 u56 56) u120 120),Z2250,Z2250⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u80 Z689 80),Z4667,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1678 1),Z5473,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2404 63),(R Z6493 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z996 u28 28),Z5023,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1900 102),(R (R Z5622 u56 56) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2646,(R Z7333 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨(R Z1205 u56 56),(R Z5166 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2864,(R Z7766 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z545 u67 67),Z4399,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5286,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u76 Z2278 76),Z6040,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4913 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1738 u38 38),Z5492,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2452 u127 127),(R Z6568 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3451⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3757,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1070,(R (R Z5054 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u102 Z1963 102),Z5641,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2681,(R Z7578 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z370 71),Z4091,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5209,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2159,Z5805,Z2159,Z2159⟩,(R u121 Z2956 121)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4492,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 Z1520 62),Z5418,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2318 u61 61),Z6216,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3303 126)⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨Z1758,Z5517,Z1758,Z1758⟩,⟨(R u80 Z2490 80),(R Z6808 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3517⟩⟩,⟨⟨⟨Z268,Z3803,Z268,Z268⟩,⟨Z1103,(R Z5102 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z5678,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2725,(R Z7647 u28 28),Z2725,Z2725⟩⟩,⟨⟨Z447,Z4195,Z447,Z447⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5231,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,(R u57 Z3022 57)⟩,⟨⟨Z641,Z4607,Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5440 u56 56) u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2358 62),Z6392,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3351⟩,⟨⟨Z877,Z4970,Z877,Z877⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨(R u121 Z2544 121),Z6876,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4999 u56 56) u120 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1854 99),Z5608,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2608 u122 122),(R Z7006 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5148 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2067 102),Z5762,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z2803 126),(R (R Z7739 u28 28) u31 31),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4336,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5270,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2259,(R Z5918 u31 31),Z2259,Z2259⟩,Z3114⟩,⟨⟨(R u7 Z716 7),(R (R Z4699 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5478 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2415 63),Z6512,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z5030,Z1032,Z1032⟩,⟨Z1909,Z5627,Z1909,Z1909⟩,⟨(R u99 Z2655 99),(R (R Z7353 u28 28) u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5172 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R (R Z5786 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7810,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4412 u56 56) u120 120),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨Z2282,(R Z6064 u28 28),Z2282,Z2282⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u102 Z1743 102),Z5497,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2459,(R Z6588 u31 31),Z2459,Z2459⟩,Z3456⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3762,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1075,(R Z5064 u84 84),Z1075,Z1075⟩,⟨(R u102 Z1972 102),(R (R Z5650 u56 56) u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2691 u56 56),(R Z7589 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4107,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5812,Z2164,Z2164⟩,(R u121 Z2960 121)⟩,⟨⟨Z609,Z4556,Z609,Z609⟩,⟨Z1584,Z5424,Z1584,Z1584⟩,⟨Z2332,Z6248,Z2332,Z2332⟩,Z3318⟩,⟨⟨(R u65 Z840 65),Z4953,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1794 99),(R (R Z5529 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u80 Z2498 80),Z6837,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3528⟩⟩,⟨⟨⟨Z287,Z3809,Z287,Z287⟩,⟨Z1115,(R Z5107 u84 84),Z1115,Z1115⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5684 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2741 u61 61),Z7680,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4204,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5237,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u99 Z2223 99),Z5838,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u57 Z3032 57)⟩,⟨⟨Z649,Z4623,Z649,Z649⟩,⟨Z1637,Z5446,Z1637,Z1637⟩,⟨(R u126 Z2377 126),(R Z6416 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3357⟩,⟨⟨(R u90 Z899 90),Z4975,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1832,(R (R Z5563 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u121 Z2551 121),(R Z6923 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),Z4982,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,Z5573,Z1837,Z1837⟩,⟨Z2581,(R Z6973 u31 31),Z2581,Z2581⟩⟩,⟨⟨(R u102 Z292 102),Z3830,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1128 u94 94),(R Z5117 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2761,(R Z7692 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u90 Z472 90),Z4224,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1372,Z5242,Z1372,Z1372⟩,⟨Z2238,(R (R Z5844 u56 56) u120 120),Z2238,Z2238⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z675 u16 16),Z4636,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u80 Z1649 80),Z5465,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6456 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,Z5015,Z977,Z977⟩,⟨Z1863,Z5613,Z1863,Z1863⟩,⟨Z2620,(R Z7133 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7756 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z519,Z4356,Z519,Z519⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5275,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2270,(R Z5992 u28 28),Z2270,Z2270⟩,(R Z3121 u122 122)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4716,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1704 65),Z5484,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,Z6532,Z2431,Z2431⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z5036,Z1053,Z1053⟩,⟨(R u102 Z1953 102),Z5633,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2666,(R Z7364 u31 31),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z363 71),Z4063,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,(R u57 Z2941 57)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4447,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1497 u94 94),Z5298,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u76 Z2287 76),Z6172,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u80 Z799 80),Z4925,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u102 Z1751 102),(R (R Z5506 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2482,Z6664,Z2482,Z2482⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R Z5093 u84 84),Z1086,Z1086⟩,⟨Z1977,(R (R Z5669 u56 56) u120 120),Z1977,Z1977⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7595 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4123 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1317 90),Z5222,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2185 u122 122),Z5821,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z625,Z4576,Z625,Z625⟩,⟨(R Z1601 u127 127),Z5433,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2344,Z6276,Z2344,Z2344⟩,Z3324⟩,⟨⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1805 99),Z5545,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2509 57),(R Z6844 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z4986,Z940,Z940⟩,⟨(R u99 Z1847 99),Z5582,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2586,(R Z6995 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u7 Z306 7),Z3839,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5121 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u38 38),(R (R Z5705 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2769,Z7725,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4243 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨Z2245,(R (R Z5854 u56 56) u120 120),Z2245,Z2245⟩,(R Z3069 u127 127)⟩,⟨⟨(R u80 Z679 80),Z4660,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1659,Z5469,Z1659,Z1659⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6480,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5019,Z989,Z989⟩,⟨(R Z1894 u38 38),Z5618,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u99 Z2642 99),(R Z7252 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u71 Z331 71),Z3876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R (R (R Z5162 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨(R u57 Z2093 57),Z5774,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z2840 63),(R Z7763 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4376,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1447,(R (R Z5282 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u76 Z2275 76),Z6016,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z746 71),(R Z4907 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z5489,Z1732,Z1732⟩,⟨Z2449,(R Z6553 u28 28),Z2449,Z2449⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z5044 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u102 Z1960 102),Z5638,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2675,(R (R Z7522 u28 28) u31 31),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z367 71),Z4076,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R Z5188 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z5802,Z2151,Z2151⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u76 Z587 76),(R (R Z4459 u56 56) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1510 62),(R (R Z5307 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2308,(R Z6196 u28 28),Z2308,Z2308⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4930,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u102 Z1755 102),Z5513,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u80 Z2487 80),Z6708,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3784,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,(R Z5098 u84 84),Z1100,Z1100⟩,⟨(R u7 Z1992 7),Z5674,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z7641,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),(R Z4151 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5227,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z632,Z4595,Z632,Z632⟩,⟨(R Z1605 u127 127),Z5437,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2348,(R Z6364 u28 28),Z2348,Z2348⟩,Z3337⟩,⟨⟨Z859,Z4966,Z859,Z859⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5553,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2538 121),Z6859,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z4992,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1851 99),Z5591,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2599,(R Z7003 u31 31),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5134 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2057 102),(R (R Z5758 u56 56) u120 120),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u62 Z2777 62),(R (R Z7736 u28 28) u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4319,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨Z2253,(R (R Z5863 u56 56) u120 120),Z2253,Z2253⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u80 Z693 80),Z4680,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5474,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u63 Z2407 63),(R Z6496 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5025,Z1023,Z1023⟩,⟨(R u102 Z1902 102),Z5623,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u99 Z2647 99),(R Z7334 u31 31),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R Z5168 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z5779,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7767 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4408,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1472 u61 61),Z5287,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2279,Z6052,Z2279,Z2279⟩,(R u62 Z3191 62)⟩,⟨⟨(R u80 Z787 80),(R Z4914 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u102 Z1739 102),Z5494,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2453 u127 127),(R Z6572 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3452⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3758,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1072,(R Z5059 u84 84),Z1072,Z1072⟩,⟨(R u102 Z1966 102),(R (R Z5644 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2682,(R Z7579 u31 31),Z2682,Z2682⟩⟩,⟨⟨Z387,Z4092,Z387,Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2160,Z5807,Z2160,Z2160⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4500,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1580,Z5419,Z1580,Z1580⟩,⟨(R Z2319 u61 61),Z6224,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z814 1),(R (R Z4934 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R (R Z5518 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2491,(R Z6819 u28 28),Z2491,Z2491⟩,Z3521⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3805,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1105,(R Z5103 u84 84),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5680,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2726,(R Z7649 u28 28),Z2726,Z2726⟩⟩,⟨⟨Z458,Z4196,Z458,Z458⟩,⟨Z1341,(R (R Z5232 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2213 u35 35),(R (R Z5832 u56 56) u120 120),(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z644,Z4608,Z644,Z644⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5441,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2360 62),Z6404,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3352⟩,⟨⟨(R Z885 u26 26),Z4971,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1829,Z5560,Z1829,Z1829⟩,⟨(R u121 Z2547 121),Z6879,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5000,Z971,Z971⟩,⟨Z1857,Z5609,Z1857,Z1857⟩,⟨(R Z2610 u122 122),Z7029,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5149 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2069 102),Z5763,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7740 u28 28) u31 31),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨(R u90 Z1424 90),Z5271,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2264 u12 12),Z5968,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3117⟩,⟨⟨(R u7 Z720 7),(R (R Z4700 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5479,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u63 Z2417 63),Z6516,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5031,Z1044,Z1044⟩,⟨Z1914,Z5628,Z1914,Z1914⟩,⟨(R u99 Z2656 99),(R Z7356 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z5173 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z5790,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2877 u127 127),Z7813,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4416,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1487,Z5292,Z1487,Z1487⟩,⟨(R u76 Z2283 76),(R Z6068 u31 31),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4919 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u102 Z1744 102),Z5499,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2475 u64 64),(R Z6592 u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3763,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1076,(R Z5065 u84 84),Z1076,Z1076⟩,⟨(R u102 Z1973 102),Z5663,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2694,(R Z7591 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z405 1),Z4108,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R (R Z5814 u56 56) u120 120),Z2171,Z2171⟩,(R u121 Z2961 121)⟩,⟨⟨Z615,Z4560,Z615,Z615⟩,⟨Z1585,Z5425,Z1585,Z1585⟩,⟨Z2334,Z6252,Z2334,Z2334⟩,Z3319⟩,⟨⟨(R u65 Z843 65),Z4954,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1796 99),Z5530,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u80 Z2499 80),(R (R Z6839 u28 28) u31 31),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3531⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3821,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1121,(R Z5108 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2744 u61 61),Z7683,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4215,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5238,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u99 Z2224 99),Z5839,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u57 Z3033 57)⟩,⟨⟨Z650,Z4624,Z650,Z650⟩,⟨(R u80 Z1638 80),Z5447,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2380 126),Z6428,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3359⟩,⟨⟨(R u90 Z907 90),(R (R Z4976 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1833,Z5564,Z1833,Z1833⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33426 ok33426)
