import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34867 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 963853889986805784) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 7896125297933001785398) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305045) (lf 7305604282303086018568) (lf 15101305045) (lf 15101305045))) (node (node (lf 900803498022609030) (lf 3539285) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10846928735012479320070) (lf 8265123215508996046876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509461699) (lf 8043699256020504772672) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307497435301) (lf 7453277316283856453644) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10403094675) (lf 1105931) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 1053952271081848904) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856929871) (lf 7305793443383040573466) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84122774184073) (lf 981902375571374166) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532058) (lf 864785693300752428) (lf 1532058) (lf 1532058)) (node (lf 122609976631447) (lf 981902373356781654) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712122552) (lf 999910174259609674) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 53330676293649) (lf 109961632350236) (lf 53330676293649) (lf 53330676293649)) (node (lf 113812943986883) (lf 8412679167994082541622) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025195735) (lf 936849886690279432) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 774704907479523460) (lf 3375457) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204227498147) (lf 109962706092076) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939107644646129676) (lf 8265105220901695832128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098341) (lf 675621313871790100) (lf 8121098341) (lf 8121098341))) (node (node (lf 117108525670547) (lf 954848891969896476) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 123159530176596) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 8855401037858544992332) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584210993) (lf 765702102512386084) (lf 7584210993) (lf 7584210993))) (node (node (lf 85231410240267290920763402) (lf 125354526933016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 8855355984270085161004) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287348761) (lf 8634103167064992415834) (lf 53332287348761) (lf 53332287348761)) (lf 16510730462))) (node (node (node (lf 9463472261) (lf 3309887) (lf 9463472261) (lf 9463472261)) (node (lf 106113677861009) (lf 8412535038512355262492) (lf 106113677861009) (lf 106113677861009)) (node (lf 5973286983) (lf 9150611981338590085174) (lf 5973286983) (lf 5973286983)) (node (lf 53332690018337) (lf 5682263784414951669772) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1302663) (lf 3457387) (lf 1302663) (lf 1302663)) (node (lf 33538124898317) (lf 123157516910646) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 9150611986836148224064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411962027) (lf 936830092259754004) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517546408279848181766) (lf 16107044871) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12349374612) (lf 128657491050586) (lf 12349374612) (lf 12349374612)) (node (lf 14698602707) (lf 1053954470105104460) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 101166478983210) (lf 974947) (lf 974947))) (node (node (lf 981886983952621714) (lf 9150404799263056248856) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13356277955) (lf 8412697176895033917484) (lf 13356277955) (lf 13356277955)) (node (lf 51133398212635) (lf 1080992560946430054) (lf 51133398212635) (lf 51133398212635)) (lf 3195149))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 15235063971) (lf 900805694226759708) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 9150539925943575281722) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 109964048269376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 8043744296414825070664) (lf 14027448519) (lf 14027448519)) (node (lf 7315693645) (lf 82469278171158) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026205551422750854) (lf 963875882433953856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 136355146301546) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 108863999901766) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682645) (lf 8633977029991542095896) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 9150638997438796218412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999919527894007962) (lf 96764875489328) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3260711) (lf 155659) (lf 155659)) (node (lf 10805829783) (lf 9150566928849641881624) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 8855355989767643299894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 720650713075810312) (lf 14832803997) (lf 14832803997))) (node (node (lf 614411) (lf 3490135) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 1008892085283848220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173398221003) (lf 8633995066380284166208) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1062975421309026468) (lf 909828289194442764) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161240211) (lf 10201653272) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 9150639012831959007304) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143398363182) (lf 828753601639006240) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 101715094462601) (lf 1117015861950873696) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 7527172396562072010796) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568553951430) (lf 9150593984532266614870) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007675))) (node (node (node (lf 1597603) (lf 3260721) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 119857237147676) (lf 88521357631641) (lf 88521357631641)) (node (lf 927851487757353094) (lf 9150548930943806783542) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15101321431) (lf 7305793433487435923464) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129205167055019) (lf 119858310889516) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 9150548936441364922432) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445350457416) (lf 747678907909849108) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 10268876933) (lf 12214919222) (lf 10268876933) (lf 10268876933)) (node (lf 1080961229026328720) (lf 131955623329876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855378520966094717072) (lf 981896875798642764) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510795824) (lf 936838888352776228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120407194837147) (lf 7379472332187444281368) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 8265096202707324796972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287332425) (lf 8855491117547673960538) (lf 53332287332425) (lf 53332287332425)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 7084274890716363292816) (lf 8043618171436002656284) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5436416069) (lf 8855491097756464660534) (lf 5436416069) (lf 5436416069)) (node (lf 12986944728738600517712) (lf 6272559594774731063308) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651596) (lf 131953610063926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 9150639008433912496192) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 720658409657204758) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 118207768879251) (lf 819749699241558060) (lf 118207768879251) (lf 118207768879251)) (node (lf 65425170161703) (lf 15033221216) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 9150666036628746534988) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 882802289893998640) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 7822284261949826400280) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 9150566939844758159404) (lf 13624729795) (lf 13624729795)) (node (lf 104576584825608357357961242) (lf 666609718516678668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 40133852209157) (lf 40133852209157)) (node (lf 1017906985415508131) (lf 8043699236229295472668) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 110514207752328) (lf 9150566947541339553850) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772459235) (lf 7305586270103599759372) (lf 15772459235) (lf 15772459235))) (node (node (lf 14026940557) (lf 3539321) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 9150548940839411433544) (lf 14966972619) (lf 14966972619)) (node (lf 15906726117) (lf 882787996242837526) (lf 15906726117) (lf 15906726117))) (node (node (lf 48929945346069) (lf 963880280480464968) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 7822239236948668891180) (lf 12953526425) (lf 12953526425)) (node (lf 117112082825364) (lf 8855446078252865290324) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986667575) (lf 891820483057057854) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084564) (lf 8855355973274968883224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571876035) (lf 7379562420672666271798) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241869901) (lf 5460866824533992112136) (lf 6241869901) (lf 6241869901)) (lf 3490073)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 9150611964845915668504) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 819750800901554310) (lf 9150611967044938924060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 8043735284817523802176) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 7453367388276404027404) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 963853892201398296) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 123158993305676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556937) (lf 8265096220299510841420) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090799) (lf 792721501253402656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349897) (lf 9150287705672744402968) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244535) (lf 8855337969871575646252) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108007568553853078) (lf 1080981565830119510) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14020074998952721350716))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 128653330300956) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 8634058111277509328950) (lf 1646665) (lf 1646665)) (node (lf 122610245099679) (lf 891787498916200456) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 128654404042796) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130306155323589) (lf 8634058116775067467840) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076801099) (lf 7305793440084505690132) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117108525670533) (lf 13422878792) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 132507124990160) (lf 7305793449980110340134) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 102815008776339) (lf 8633850929201975492632) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953518256) (lf 8855392013067104190508) (lf 12953518256) (lf 12953518256)) (node (lf 48933972287513) (lf 1117015860944093280) (lf 48933972287513) (lf 48933972287513)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 7527136358968959959068) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899512329) (lf 864793389882146874) (lf 4899512329) (lf 4899512329)) (node (lf 123710025212065) (lf 7231790286609372577804) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 116560715481146) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 8265060189303468556360) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 747680007421476886) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 918834388602028086) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 15301656676) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 963886875335639124) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 108863999754302) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736230924) (lf 8633941001194523066392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 1026915279886385196) (lf 15235375299) (lf 15235375299)) (node (lf 121510733373595) (lf 720652914447876108) (lf 121510733373595) (lf 121510733373595)) (lf 3178773))) (node (node (node (lf 9740205143286557491204) (lf 3260753) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369281699) (lf 8855355975473992138780) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1053944574500454458) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442787) (lf 693631314334793740) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 128655746220096) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8855419050058031251528) (lf 16040845519) (lf 16040845519)) (node (lf 16175177933) (lf 7674755344256643710998) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143619751945) (lf 1053952273028038728) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 8633895976193365557292) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232775721031) (lf 9150611997831264501844) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023639) (lf 111056580591678) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8412580088802280210486) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 666607515802435592) (lf 6510321693) (lf 6510321693)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 94568469331996) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 8855392018564662329398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12913153249393756520526) (lf 792708307113869320) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 9150666010240467468316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8634031095177303195712) (lf 42336231399437) (lf 42336231399437)) (node (lf 6913040457) (lf 999876089399148556) (lf 6913040457) (lf 6913040457))) (node (node (lf 86321931657363) (lf 83571944243224) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 8855392030659290234956) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 882793493800976416) (lf 16040943791) (lf 16040943791))) (node (node (lf 828750302635278472) (lf 116558433779736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732417495893935505438) (lf 8265060173910305767468) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426882133) (lf 1008926170144309338) (lf 66526426882133) (lf 66526426882133)) (lf 16510730462))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938201) (lf 7084324429206577840156) (lf 123705863938201) (lf 123705863938201)) (node (lf 40136939708425) (lf 9150593966940080570422) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 8191291192222633558024) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187975) (lf 3342697) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 8855446067257749012544) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 7674737328758622568468) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (node (lf 1507492) (lf 136353804124246) (lf 1507492) (lf 1507492)) (node (lf 14430150867) (lf 1026932872072429644) (lf 14430150867) (lf 14430150867)) (node (lf 132506990543024) (lf 936839987864404006) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 837756402579759250) (lf 7896026202248525037592) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1597507) (lf 8412679162496524402732) (lf 1597507) (lf 1597507)) (node (lf 66526963769369) (lf 1080989262411513956) (lf 66526963769369) (lf 66526963769369)) (lf 3260681))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 918836585410691130) (lf 5973286921) (lf 5973286921)) (node (lf 123709958095008) (lf 666609716570521612) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 3288473609) (lf 3506547) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 12483084346) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 7896161336625625464904) (lf 6375989319) (lf 6375989319)) (node (lf 7315742765) (lf 891813891356016662) (lf 7315742765) (lf 7315742765))) (node (node (lf 6715326495144419672198) (lf 1116992772206690358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135252279746726) (lf 15704342630) (lf 135252279746726) (lf 135252279746726)) (node (lf 102762974726246480931749908) (lf 8265123246295321624660) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 909834889216999492) (lf 958565) (lf 958565))) (node (node (lf 86322065875085) (lf 7822320290746845429784) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1053936877919060012) (lf 55530505183301) (lf 55530505183301)) (node (lf 999920078253867210) (lf 87969185333280) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162391))) (node (node (node (lf 684626317392527492) (lf 3391829) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369281669) (lf 954848889755303964) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 7896107289032050409536) (lf 120410282221763) (lf 120410282221763)) (node (lf 107598678076771388835266596) (lf 738667310608580620) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 9150593976835685220424) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 828750302701420570) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573015638421454868) (lf 963886877550231636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 94905178124558541550665770) (lf 8412553061706957799468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151174) (lf 9150639019429028773972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147481) (lf 8191246189211708604484) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375612447) (lf 8855392002071987912728) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 7896107283534492270646) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305051) (lf 666607517547266056) (lf 15101305051) (lf 15101305051)) (lf 3490077))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 8855401009271242670104) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 8043699250522946633782) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305037) (lf 693629115311538184) (lf 15101305037) (lf 15101305037))) (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 8855419025868775440412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768067) (lf 8265060184905422045248) (lf 129207314768067) (lf 129207314768067)) (node (lf 129757741859012) (lf 792710506137124876) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 14161191059) (lf 117656804573195) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 13422608456) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 1080973869248725064) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503521126143666995246) (lf 7674737332057157451802) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715094462613) (lf 1008923973335646294) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550750362) (lf 8633941012189639344172) (lf 12550750362) (lf 12550750362)) (node (lf 135804653068487) (lf 9150566962934502342742) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039992) (lf 999913472794493008) (lf 2039992) (lf 2039992)))) (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 112160655638556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 118211393167559) (lf 963870382661222454) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025195727) (lf 101164197281800) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918820095555379332) (lf 3408225) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167038635) (lf 112161729380396) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114897932) (lf 8412679173491640680512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584129097) (lf 8781325800401094754324) (lf 7584129097) (lf 7584129097))) (node (node (lf 14295408787) (lf 963856091224653852) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607889) (lf 125358553464916) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 9150548943038434689100) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 792723700276658212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 10201382936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047702576) (lf 9150503889449974857772) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526426882121) (lf 9150612001129799385178) (lf 66526426882121) (lf 66526426882121)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 8855256896282189807644) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 1053942375477198902) (lf 48933166964745) (lf 48933166964745)) (node (lf 53332689952801) (lf 5903624713299868942348) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433735) (lf 3506539) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1080969471202213952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411765419) (lf 1071938082557329428) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279781031942) (lf 16107233392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1080976068271980620) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 7674737340853250474026) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 7379535382582227583000) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 981879283612598316) (lf 13624713411) (lf 13624713411)) (node (lf 52232909840411) (lf 1117021358502264934) (lf 52232909840411) (lf 52232909840411)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 114362699792580) (lf 9150548933142830039098) (lf 114362699792580) (lf 114362699792580)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 112163071557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 8265105225299742343240) (lf 14966989007) (lf 14966989007)) (node (lf 7315693613) (lf 7305793441184017317910) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 1080969472745799744) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 136355548954736) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 8412724220483030745172) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 936859785516154954) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 9150485864056349065240) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 9150666019036560490540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810525) (lf 8255111230) (lf 1810525) (lf 1810525)) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3309863) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 1008889886260592664) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 9150503894947532996662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 6272631650169745866760) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 95668720124038) (lf 8855446047466539712540) (lf 95668720124038) (lf 95668720124038)) (node (lf 1053962173263995074) (lf 8855355995265201438784) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 129757741613220) (lf 936849886958714892) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 945840594210685075) (lf 819738704125280280) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35737416605713) (lf 116561923440716) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 9150666034429723279432) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503516619794991923246) (lf 747685504979615776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575917) (lf 7822320301741961707564) (lf 4362575917) (lf 4362575917)) (node (lf 999917328870719638) (lf 1026938369630568534) (lf 999917328870719638) (lf 999917328870719638)) (lf 1007709))) (node (node (node (lf 873787397950718084) (lf 3309873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910173) (lf 123155772080156) (lf 106113677910173) (lf 106113677910173)) (node (lf 963880284776317062) (lf 8265123229802647207990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321423) (lf 7674728314962298044424) (lf 15101321423) (lf 15101321423))) (node (node (lf 253969) (lf 3539297) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 123156845821996) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 8265123235300205346880) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361843396968520) (lf 765693306419363860) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 117108257235077) (lf 12214255627) (lf 117108257235077) (lf 117108257235077)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906966672) (lf 8634058123372137234508) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107185) (lf 101166210334758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102814874558611) (lf 7822194189957278826520) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187618913386528) (lf 8412670155297269645356) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 66526963769429) (lf 9150639022727563657306) (lf 66526963769429) (lf 66526963769429)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 8264866511433774596240) (lf 8264979100320919928860) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120437257) (lf 9150639002936354357302) (lf 44535120437257) (lf 44535120437257)) (node (lf 12986944728738600517664) (lf 6493920523659648335884) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (node (lf 90673421238057828838834188) (lf 136351656640566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465227) (lf 9150666030031676768320) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 6272631657866327261206) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985504407) (lf 1080958476085460999) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578662) (lf 128657893703776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 7674737344151785357360) (lf 811059) (lf 811059))) (node (node (lf 18143888187405) (lf 7896071238244798824472) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8634085127377715462188) (lf 14161600707) (lf 14161600707)) (node (lf 104576584816600607743361050) (lf 666609718919331852) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3178833) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351717) (lf 8265060165114212745244) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 9150593969139103825978) (lf 114362699792520) (lf 114362699792520)) (node (lf 15369789635) (lf 7453160222693544607756) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8265123239698251857992) (lf 16040714443) (lf 16040714443)) (node (lf 15906726093) (lf 7674737329858134196246) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143619768329) (lf 981894678989979720) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 8043600165833586163756) (lf 16711688377) (lf 16711688377)) (node (lf 990909030104334484) (lf 9150593983432754987092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2040055) (lf 107758045659198) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489084556) (lf 9150503878454858579992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 7822284278442500816950) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241869853) (lf 7305541231908302716936) (lf 6241869853) (lf 6241869853)) (lf 3522841)))) (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 999887088878043286) (lf 1116976278525493272) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 56630151028807) (lf 8412670160794827784246) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690034767) (lf 747672310840082440) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1116978477548748828) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 8265096213702441074752) (lf 59928820162635) (lf 59928820162635)) (node (lf 61029808136231) (lf 7674737324360576057356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190509573) (lf 981868290710913048) (lf 46731190509573) (lf 46731190509573)) (node (lf 91882494649641645491191824) (lf 125358016593996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579145) (lf 8412670172889455689804) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 891813892027105312) (lf 16175194319) (lf 16175194319))) (node (node (lf 6789122479188201341064) (lf 94568200896536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244511) (lf 7822338316140471222316) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076798001593970114710) (lf 1117010363385954390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1941725))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454623) (lf 131951865233436) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 8855419040162426601526) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070927) (lf 8191246156226359771144) (lf 14967070927) (lf 14967070927))) (node (node (lf 647199) (lf 3506533) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 131952938975276) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724033677) (lf 8855419045659984740416) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 7453367392674450538516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295474325) (lf 14228185172) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 14362132566) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 1008918473562914892) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 882796792335859750) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120407194820755) (lf 8855211858086892765208) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953518240) (lf 9150539918246993887276) (lf 12953518240) (lf 12953518240)) (node (lf 66526426865689) (lf 9150639026026098540640) (lf 66526426865689) (lf 66526426865689)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671490523280) (lf 8043645193033766928412) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5973352521) (lf 9150449853951027707962) (lf 5973352521) (lf 5973352521)) (node (lf 123710025113761) (lf 7305577262904345001996) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 117660227125306) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8633995070778330677320) (lf 5302214727) (lf 5302214727)) (node (lf 7584194667) (lf 6494019608349008805910) (lf 7584194667) (lf 7584194667))) (node (node (lf 118208171532435) (lf 954863185621057590) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 128658162139236) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 8634040113371674230868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 12348751934) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 8855301930079440338968) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8634103141776224976940) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 82471224541206) (lf 122610245066955) (lf 122610245066955)) (lf 3195157))) (node (node (node (lf 9740205143287027277830) (lf 3293521) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 1116994970223165498) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1053967672365564066) (lf 6272613637970259607564) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 131954281152576) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 9150566955237920948296) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 909809594007109654) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945329673) (lf 1117002667811340360) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 8855256905078282829868) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 1053958868151615572) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023607) (lf 114355115524158) (lf 2023607) (lf 2023607))) (node (node (lf 2214846491) (lf 8412670144302153367576) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 8633941017687197483062) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 7231790284410349322248) (lf 6241820749) (lf 6241820749)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 9150539923744552026166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 105784551419033653416149022) (lf 101164197068808) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479093893) (lf 3277151) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 8855392024062220468288) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121098343) (lf 6272568606372032331796) (lf 8121098343) (lf 8121098343))) (node (node (lf 10268876947) (lf 1116976279532273688) (lf 10268876947) (lf 10268876947)) (node (lf 132504104607919) (lf 136353133035596) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 9150539935839179931724) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913600174) (lf 891800693055733792) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 828750302635262088) (lf 117657945423896) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11732417495893667069982) (lf 8412634126500250615852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 48934106603545) (lf 8634085152666482901082) (lf 48934106603545) (lf 48934106603545)) (lf 2015470))) (node (node (node (lf 2483200005) (lf 3162431) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893777) (lf 8412490002516081475612) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 1026920777444524086) (lf 48933703852103) (lf 48933703852103)) (node (lf 8265145767599913156766) (lf 999873890375893000) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288167125515646877738) (lf 891794095985967124) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (node (lf 1507476) (lf 123159932829786) (lf 1507476) (lf 1507476)) (node (lf 14698586323) (lf 8634103159368411021388) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 999890383050309670) (lf 958563) (lf 958563))) (node (node (lf 981871590655615122) (lf 8412535036313332006936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4765294659) (lf 8855401020266358947884) (lf 4765294659) (lf 4765294659)) (node (lf 66526426767385) (lf 8855491123045232099428) (lf 66526426767385) (lf 66526426767385)) (lf 3293449))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 7527172387765978988572) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 9150503897146556252218) (lf 114912455614661) (lf 114912455614661)) (node (lf 1013431976714698912) (lf 8191020978444014092300) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957257) (lf 3539315) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 128655343566906) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8265096218100487585864) (lf 7449731143) (lf 7449731143)) (node (lf 7584194661) (lf 101165136805910) (lf 7584194661) (lf 7584194661))) (node (node (lf 7895918115861830975622) (lf 954865384644313146) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135252279746710) (lf 16107044966) (lf 135252279746710) (lf 135252279746710)) (node (lf 102762974726248130400518164) (lf 8412697198885266473044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 936856486981271620) (lf 958549) (lf 958549))) (node (node (lf 121506572230805) (lf 7896107267041817853976) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 1080958476085936172) (lf 55531042054213) (lf 55531042054213)) (node (lf 999920078253867162) (lf 1071944680097038368) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211543))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1026915284114751620) (lf 8855392004271011168284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 9150485886046581620800) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307497681093) (lf 7305658327697637818380) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1026930673049174088) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 720660608680460314) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573015638421454856) (lf 1008922873824018516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 94905178124558541550665754) (lf 837764095536480300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 9150666041026793046100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 936856480538820676) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2080595991) (lf 9150539907251877609496) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 900819987877920822) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853205) (lf 828744803935240200) (lf 14832853205) (lf 14832853205)) (lf 3522845))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 9150548914451132366872) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 8412634131997808754742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304989) (lf 828750301493461000) (lf 15101304989) (lf 15101304989))) (node (node (lf 221195) (lf 3408215) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 9150566931048665137180) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300482) (lf 8412634137495366893632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 129757741858980) (lf 101164465504268) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 10403111059) (lf 123154362793995) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 1117002666804559944) (lf 114912858317001) (lf 114912858317001)) (node (lf 110620845065368920025317422) (lf 891797394520850458) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88520954929289) (lf 1117010364392734806) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362575931) (lf 8855301941074556616748) (lf 4362575931) (lf 4362575931)) (node (lf 122609976533143) (lf 8634085150467459645526) (lf 122609976533143) (lf 122609976533143)) (lf 1007723))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393151171) (lf 8634040096878999814198) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101321435) (lf 891787497708175368) (lf 15101321435) (lf 15101321435))) (node (node (lf 918828891648401540) (lf 3440993) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 116559775957036) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 8634040102376557953088) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121000009) (lf 693635712381304852) (lf 8121000009) (lf 8121000009))) (node (node (lf 10537345173) (lf 1116978478555529244) (lf 10537345173) (lf 10537345173)) (node (lf 864788446912544912) (lf 14227914836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8855446076609906966728) (lf 8265123241897275113548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584194641) (lf 7674737337554715590692) (lf 7584194641) (lf 7584194641))) (node (node (lf 87421711769747) (lf 131951596797976) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047702560) (lf 7896161321232462676012) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 48934106505241) (lf 1053962166686498906) (lf 48934106505241) (lf 48934106505241)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 9150404801462079504412) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528713) (lf 1080963973644075062) (lf 4899528713) (lf 4899528713)) (node (lf 53332555735073) (lf 6051198665889813790732) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1695879) (lf 3162479) (lf 1695879) (lf 1695879)) (node (lf 33538124849165) (lf 12214648886) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1116998268758048832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129207851638955) (lf 6272586621870053474326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 87421443301523) (lf 16107044875) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307680295) (lf 136354072559706) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 8855491109851092566092) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 891809487940730928) (lf 974899) (lf 974899))) (node (node (lf 18143888236565) (lf 9150422813661565763608) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 8634058105779951190060) (lf 14161584323) (lf 14161584323)) (node (lf 50033349713947) (lf 1117024657037197414) (lf 50033349713947) (lf 50033349713947)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 7822338307344378200092) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 8265123232001670463546) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 116561118134336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 8634040106774604464200) (lf 16040730831) (lf 16040730831)) (node (lf 7315497005) (lf 7453367393773962166294) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143619768341) (lf 918844284206678088) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 6863008545114027376684) (lf 106115288719513) (lf 106115288719513)) (node (lf 120960574963908) (lf 1008922871609426004) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986798679) (lf 111063023157322) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 8265060162915189489688) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342723) (lf 7084387493895012302902) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321755) (lf 108859906261062) (lf 6510321755) (lf 6510321755)) (lf 3408153)))) (node (node (node (node (lf 548875) (lf 3326247) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 8855446045267516456984) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 7896161326730020814902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8265136760400524181660) (lf 7305649318299359805448) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 100066766635142) (lf 9150593952646429409308) (lf 100066766635142) (lf 100066766635142)) (node (lf 1053962173398212802) (lf 9150503900445091135552) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927751) (lf 76971720032268) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 900803497418096664) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 117661435084876) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595529) (lf 7896161338824648720460) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 828755800662294560) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715631349909) (lf 7379400274593406222360) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362575901) (lf 900814490319781932) (lf 4362575901) (lf 4362575901)) (node (lf 1108007568553951382) (lf 8634103164865969160278) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 893021))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 125354795368476) (lf 123705863954589) (lf 123705863954589)) (node (lf 963883583378350214) (lf 8412697182392592056374) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15101321375) (lf 882780299661443080) (lf 15101321375) (lf 15101321375))) (node (node (lf 385041) (lf 3391845) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 125355869110316) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886871749) (lf 8412697187890150195264) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361844068073544) (lf 101165002588180) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 14295441557) (lf 12483354682) (lf 14295441557) (lf 14295441557)) (node (lf 1080969475564880016) (lf 119861129461846) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8855446076609906933904) (lf 8855419052257054507084) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 891813892429758502) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407060603027) (lf 8264916047727113371672) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 954857685848326188) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287332377) (lf 9150666044325327929434) (lf 53332287332377) (lf 53332287332377)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624773784) (lf 9150422815860589019164) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5973286981) (lf 9150666024534118629430) (lf 5973286981) (lf 5973286981)) (node (lf 12986944727638820388896) (lf 828743704692031500) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307602444) (lf 105565599039546) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465223) (lf 7822338331533634011208) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 6493992586751244533782) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 118208171548823) (lf 1080958477629521964) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578646) (lf 131956428636256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 891809489148756016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736280084) (lf 8043645190834743672856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235342531) (lf 8855446056262632734764) (lf 15235342531) (lf 15235342531)) (node (lf 122610379350219) (lf 675616917771436044) (lf 122610379350219) (lf 122610379350219)) (lf 3293455))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 8412634117704157593628) (lf 11611185315) (lf 11611185315)) (node (lf 114362699776136) (lf 8634103149472806371386) (lf 114362699776136) (lf 114362699776136)) (node (lf 15369789603) (lf 7674521151578461880332) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 981894676775387208) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 891795195497594902) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233367) (lf 1008916276754251848) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622809) (lf 8412535047308448284716) (lf 16711622809) (lf 16711622809)) (node (lf 120960574849172) (lf 1026937270118940756) (lf 120960574849172) (lf 120960574849172)) (node (lf 16712130775) (lf 936857579513495614) (lf 16712130775) (lf 16712130775))) (node (node (lf 990878240020267148) (lf 7896161310237346398232) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 7896071254737473241142) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321749) (lf 630578720528236552) (lf 6510321749) (lf 6510321749)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 9150638986443679940632) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 954863183406465078) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690034719) (lf 765686709349597192) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 8855491083462813499420) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8412670166292385923136) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584145509) (lf 891789697939456012) (lf 7584145509) (lf 7584145509))) (node (node (lf 10182728842672787832836) (lf 1008889888475185176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333678096) (lf 13691043916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724066449) (lf 954875278034370636) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194287) (lf 909828290536620064) (lf 16175194287) (lf 16175194287))) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 7896125292435443646508) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287348821) (lf 9150639020528540401750) (lf 53332287348821) (lf 53332287348821)) (lf 1933532))) (node (node (node (lf 4630585349) (lf 3473723) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 136349911810076) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933166964805) (lf 9150566945342316298294) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070879) (lf 909801897425715208) (lf 14967070879) (lf 14967070879))) (node (node (lf 647215) (lf 3228009) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 136350985551916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510062301325) (lf 9150566950839874437184) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133265261609034) (lf 7674728321559367811092) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14295408773) (lf 14362402902) (lf 14295408773) (lf 14295408773)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 8634085144969901506636) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 7674737338654227218470) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073901723) (lf 9150359763266782461976) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953452704) (lf 8043744281021662281772) (lf 12953452704) (lf 12953452704)) (node (lf 66526963769417) (lf 9150666047623862812768) (lf 66526963769417) (lf 66526963769417)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 8633941003393546321948) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 900822186901176378) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709890896033) (lf 7453151215494289850380) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125925) (lf 119859250413626) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 8855355999663247949896) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 765694405930991638) (lf 7315742821) (lf 7315742821))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 131956697071716) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 8855401042256591503444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510632146) (lf 122058139484222) (lf 16510632146) (lf 16510632146))) (node (node (lf 88521223397517) (lf 9150449835259330035736) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 8855464070661142249516) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245066907) (lf 82471627194390) (lf 122610245066907) (lf 122610245066907)) (lf 3227925))) (node (node (node (lf 110511187370117) (lf 3342673) (lf 110511187370117) (lf 110511187370117)) (node (lf 15369347237) (lf 8043735265026314502172) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 9150639005135377612858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876069) (lf 828750301761896460) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1008916274539659336) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 936831191771381782) (lf 15906676941) (lf 15906676941))) (node (node (lf 48930482233353) (lf 963882479503720524) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 9150404810258172526636) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106488855) (lf 1117009263874326612) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 7674737355146901635140) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 954846690732048408) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 8855301946572114755638) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 7305577260705321746440) (lf 6241820701) (lf 6241820701)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 102265050841116) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 8043744286519220420662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12913153249393488019486) (lf 882806691161735176) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 102266124582956) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584145481) (lf 828744804740546580) (lf 7584145481) (lf 7584145481))) (node (node (lf 117108257235091) (lf 10470088732) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 117661971955796) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 8265105227498765598796) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 909815091565248544) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 918828888829296684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287348809) (lf 8855446081551400173658) (lf 53332287348809) (lf 53332287348809)) (lf 2015454))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 8633850931400998748188) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416071) (lf 8634103147273783115830) (lf 5436416071) (lf 5436416071)) (node (lf 1843297) (lf 1071931485487562760) (lf 1843297) (lf 1843297))) (node (node (lf 1433745) (lf 3391851) (lf 1433745) (lf 1433745)) (node (lf 33538124898341) (lf 116560447045686) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 1026926275002662976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407546245291) (lf 7674755343157132083220) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 84022336846697872777953286) (lf 1106022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12349374612) (lf 125358956118106) (lf 12349374612) (lf 12349374612)) (node (lf 14295916739) (lf 8855464088253328293964) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 792726998811541546) (lf 958547) (lf 958547))) (node (node (lf 981886983952629915) (lf 819738701910687768) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5033730115) (lf 9150548925446248644652) (lf 5033730115) (lf 5033730115)) (node (lf 103972048137830297584074776) (lf 9150639028225121796196) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3326217))) (node (node (node (lf 581639) (lf 3293511) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 8412670162993851039802) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709957996704) (lf 8781316788803793485836) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 131953878499386) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 954873079011115080) (lf 7449862223) (lf 7449862223)) (node (lf 7584194637) (lf 999900282413105174) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026202252887867526) (lf 963872583899070522) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685179542) (lf 16643981414) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510330785989) (lf 8634058127770183745620) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 107764488273988) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 8265042148516679974936) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 1116987273641771052) (lf 55531042086981) (lf 55531042086981)) (node (lf 999920078253801626) (lf 91267720216614) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227927))) (node (node (node (lf 900799099506311300) (lf 3473749) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 30239724199971) (lf 9150539909450900865052) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314784459) (lf 7822338327135587500096) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307497681061) (lf 828755799320117260) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 8855464086054305038408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1957999) (lf 6494019610548032061466) (lf 1957999) (lf 1957999))) (node (node (lf 10330573015638421438472) (lf 1080980467862077524) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 94905178115550791936065562) (lf 9150422824656682041388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511405016791359471638) (lf 8265123247394833252438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2040054) (lf 936857580050448454) (lf 2040054) (lf 2040054))) (node (node (lf 4228112411) (lf 8265105198911463276568) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 8633977046484216512566) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853197) (lf 7305586267904576503816) (lf 14832853197) (lf 14832853197)) (lf 3178785))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 8265123213309972791320) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 918834386387435574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 7305631303900850290696) (lf 14832804045) (lf 14832804045))) (node (node (lf 352267) (lf 3424599) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576194228418) (lf 918839883945574464) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 125909249589412) (lf 882806691430170636) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14161207443) (lf 702645113813434392) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 8855491107652069310536) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666798638) (lf 738678305724858400) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 101715631349911) (lf 1117012563415990362) (lf 101715631349911) (lf 101715631349911)) (node (lf 4094124077) (lf 9150449846254446313516) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 8855446079352376918102) (lf 135804116066455) (lf 135804116066455)) (lf 1007707))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919787536) (lf 117658213859356) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7896134315035445444742) (lf 8855401025763917086774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025195679) (lf 74772696776712) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 918828892453732493) (lf 3490145) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361715875) (lf 117659287601196) (lf 129204361715875) (lf 129204361715875)) (node (lf 121510062301387) (lf 8855401031261475225664) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121098313) (lf 720657310145576980) (lf 8121098313) (lf 8121098313))) (node (node (lf 117108525703317) (lf 11543830572) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564880044) (lf 128657088397396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8265082710607389065360) (lf 8412697194487219961932) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7583965233) (lf 891802892078989348) (lf 7583965233) (lf 7583965233))) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (node (lf 11806208975238779502624) (lf 8043735273822407524396) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 66526426882073) (lf 1117012562409209946) (lf 66526426882073) (lf 66526426882073)) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 7084387479601361141788) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 1116992771199909942) (lf 48933703852101) (lf 48933703852101)) (node (lf 53332287299617) (lf 6124985642184786214924) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433759) (lf 3244399) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 128655075131446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 8855491103254022799424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690250) (lf 828750302432985110) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 100615582834835) (lf 16644104312) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 9150639015030982262860) (lf 14698569923) (lf 14698569923)) (node (lf 1007699) (lf 7305793455477668479024) (lf 1007699) (lf 1007699))) (node (node (lf 18143888236557) (lf 7379562404179991855128) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8855419034664868462636) (lf 15235326147) (lf 15235326147)) (node (lf 104576584825608357357961290) (lf 9150666053121420951658) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 7896125283639350624284) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 8634058113476532584506) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181492323) (lf 7231799293808627335180) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456909) (lf 3506553) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8855401035659521736776) (lf 13893198023) (lf 13893198023)) (node (lf 16175177963) (lf 7674728322658879438870) (lf 16175177963) (lf 16175177963))) (node (node (lf 13745439023113) (lf 954873081225707592) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 7084369473998944649260) (lf 136901614297241) (lf 136901614297241)) (node (lf 120960574963860) (lf 8634085149367948017748) (lf 120960574963860) (lf 120960574963860)) (node (lf 7986798647) (lf 114361558040656) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 8412634115505134338072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853827) (lf 9150422830154240180278) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869909) (lf 122054045843544) (lf 6241869909) (lf 6241869909)) (lf 3424537)))) (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 8043735279319965663286) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100067236438150) (lf 8634103132980131954716) (lf 100067236438150) (lf 100067236438150)) (node (lf 1679437) (lf 7896161332227578953792) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 7305793435686459179020) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 954846692946640920) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908654132681342992) (lf 119860458373196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353743) (lf 8043735291414593568844) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 765699903489130528) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715094446217) (lf 8633778871607937433624) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 8633977040986658373676) (lf 4094009373) (lf 4094009373)) (node (lf 1108003719927611542) (lf 9150611998930776129622) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 761917))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 10469818396) (lf 106113677910169) (lf 106113677910169)) (node (lf 963883583311200390) (lf 981884781170737206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14967070935) (lf 7674737322161552801800) (lf 14967070935) (lf 14967070935))) (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 11543560236) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121510062301381) (lf 981890278728876096) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 81369766543380) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 12886007872) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564863632) (lf 123159664394326) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609772716176) (lf 9150566957436944203852) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 101166210547750) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073885339) (lf 8412490000317058220056) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115221553312) (lf 8634031084182186917932) (lf 106115221553312) (lf 106115221553312)) (node (lf 66526426865737) (lf 9150612004428334268512) (lf 66526426865737) (lf 66526426865737)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 7379562406379015110684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166948361) (lf 8412580091001303466042) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025212113) (lf 666609714825691148) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 109963645616186) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8043699260418551283784) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 7305658333195195957270) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118209782161559) (lf 1080958476085461003) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 8412679184486756958292) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 936845485422542896) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280076) (lf 8412580072309605793816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 122610379350171) (lf 720652914045222924) (lf 122610379350171) (lf 122610379350171)) (lf 3326223))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 918820092736274460) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 15772442819) (lf 675616915825278988) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 3375485) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 12885737536) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8634058121173113978952) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 8191246163922941165590) (lf 16175177957) (lf 16175177957))) (node (node (lf 48929945346057) (lf 109960223309896) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 819749697026965548) (lf 136902151184537) (lf 136902151184537)) (node (lf 1761367) (lf 8634103163766457532500) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 108857557303358) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489035404) (lf 8043735262827291246616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 8043645207327418089526) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510321741) (lf 828743704423596040) (lf 6510321741) (lf 6510321741)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 9150666008041444212760) (lf 53330676293663) (lf 53330676293663)) (node (lf 98530627489893313900199942) (lf 8634031089679745056822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690001951) (lf 7305703361494888349704) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 9150638988642703196188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 954868680964603968) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121016421) (lf 8191246158425383026700) (lf 8121016421) (lf 8121016421))) (node (node (lf 83418980732527781374738436) (lf 1026904286984699928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 128656551526476) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 8634031101774372962380) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943823) (lf 101165807894560) (lf 16040943823) (lf 16040943823))) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96111964126363120197550110) (lf 8043699245025388494892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 48934106603593) (lf 9150666042126304673878) (lf 48934106603593) (lf 48934106603593)) (lf 16577847519))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893785) (lf 6862963500321660567580) (lf 106113677893785) (lf 106113677893785)) (node (lf 4899528773) (lf 8855446061760190873654) (lf 4899528773) (lf 4899528773)) (node (lf 14967038159) (lf 936823495189987336) (lf 14967038159) (lf 14967038159))) (node (node (lf 81605370723245044590002182) (lf 3309929) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 8634085138372831739968) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261609002) (lf 882786896731209748) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7822122132367603810436) (lf 14630838362) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416491669) (lf 131955757547606) (lf 12416491669) (lf 12416491669)) (node (lf 6107619411) (lf 9150593979034708475980) (lf 6107619411) (lf 6107619411)) (node (lf 132507124760752) (lf 891803991590617126) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120409073868947) (lf 7822239225953552613400) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115221553312) (lf 8265105209906579554348) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287234073) (lf 1053967664244637796) (lf 53332287234073) (lf 53332287234073)) (lf 3227913))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 8855301932278463594524) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 8412634134196832010298) (lf 5436416009) (lf 5436416009)) (node (lf 123709958095056) (lf 7674512144379207122956) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 2214731785) (lf 3424627) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9150503904843137646664) (lf 7449731147) (lf 7449731147)) (node (lf 7315742797) (lf 101165136592918) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782210711) (lf 1080963975187660854) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167352037526) (lf 136354743648356) (lf 101167352037526) (lf 101167352037526)) (node (lf 102762974708232082422267924) (lf 9150548947436481200212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 891820490707484740) (lf 991349) (lf 991349))) (node (node (lf 121506840682651) (lf 7527172385566955733016) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 9150611975841031946284) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245001371) (lf 101165808132128) (lf 122610245001371) (lf 122610245001371)) (lf 3277077))) (node (node (node (lf 110511187435657) (lf 3375445) (lf 110511187435657) (lf 110511187435657)) (node (lf 125905692565637) (lf 8265096193911231774748) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 9150666026733141884986) (lf 113813212455107) (lf 113813212455107)) (node (lf 6778560549) (lf 720652912099065868) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 112163608428616) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 8634085142770878251080) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 1071939182068957206) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330320810210796666888) (lf 1117004866834595916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 7084387488397454164012) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641372183) (lf 8855491114249139077204) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 891820484265033796) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 8634031073187070640152) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 9150449851752004452406) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241755165) (lf 7674512142180183867400) (lf 6241755165) (lf 6241755165)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 8265105215404137693238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12913148743045081579550) (lf 891813890416492552) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112711552966797) (lf 3342687) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 105564659515436) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 8043744292016778559552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121016393) (lf 7453160227091591118868) (lf 8121016393) (lf 8121016393))) (node (node (lf 10537312403) (lf 819740903148535836) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 119860995244116) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085524113) (lf 963882477289128012) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211025) (lf 936836689329520672) (lf 7584211025) (lf 7584211025))) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 8633995055385167888428) (lf 1581121) (lf 1581121)) (node (lf 66526963769431) (lf 9150593986731289870426) (lf 66526963769431) (lf 66526963769431)) (lf 1949918))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454621) (lf 9150359765465805717532) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453641) (lf 8855464076158700388406) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332690018385) (lf 5534689831825006821388) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695889) (lf 3441003) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 119858981978166) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8634103152771341254720) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962059) (lf 909808494495481876) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517438318590189256710) (lf 835595) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1343636) (lf 14630568026) (lf 1343636) (lf 1343636)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 1007735) (lf 909828291207708714) (lf 1007735) (lf 1007735))) (node (node (lf 981886983818403986) (lf 8855256894083166552088) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033746499) (lf 8265123224305089069100) (lf 5033746499) (lf 5033746499)) (node (lf 1794139) (lf 9150666049822886068324) (lf 1794139) (lf 1794139)) (lf 3178765))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 8265042150715703230492) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 954865382429720634) (lf 114912455614601) (lf 114912455614601)) (node (lf 123709823778976) (lf 5903633720499123699724) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 5436088337) (lf 3375481) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 136351925076026) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 9150539933640156676168) (lf 14027448523) (lf 14027448523)) (node (lf 7584194605) (lf 891795194289569814) (lf 7584194605) (lf 7584194605))) (node (node (lf 7896026205551489900678) (lf 1116994971229945914) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135252212498582) (lf 131957099724906) (lf 135252212498582) (lf 135252212498582)) (node (lf 121510330785941) (lf 8855419056655101018196) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 936857586492899398) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 900803495203504152) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 8855491092258906521644) (lf 55531042021381) (lf 55531042021381)) (node (lf 990912328639266970) (lf 101166881873968) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277079))) (node (node (node (lf 900803497552822404) (lf 3490133) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 56628540203047) (lf 9150548916650155622428) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439491) (lf 7896125303430559924288) (lf 120410416439491) (lf 120410416439491)) (node (lf 125909316706469) (lf 765688908372852748) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10134659219) (lf 83571943604235) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 9150611991234194735176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929895) (lf 7453250302382673575962) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954929301) (lf 1117009264881107028) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532074) (lf 8412580083304722071596) (lf 1532074) (lf 1532074)) (node (lf 122609976631495) (lf 8412697199984778100822) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712122552) (lf 999907975236354118) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375596059) (lf 8412679151501408124952) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 9150485880549023481910) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 675614716802023432) (lf 14832853149) (lf 14832853149)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p34867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc4829486391da218a86cc2fd01991f1602b80b70f8a23ac3d9806f000a415286bc321019941de05b9077027d435603182ff019943460fe808521a1434e1a3880aa1a303f41a39090812700bc04948138f6e204a3d4c0d909a61ea2867c4cb00ae0efc21f8418a19b036426c86910f511f263e480b6a19721ac27f47c98f921edc03747cf8f9e02da864c33706b5431e02b816b027d431635984749f93190c7e447a9888a015c3d450a982d642a2861c7c5016d415682a828291ab23cc46a874ca183015c019806aa17f1edc41350bd82d6035c175880aa1770d8c1ad50b980ae00d4228806ca16f0e8418a505d8c861402405c057210222744058281001e001482e508180ae1eec3f09080a0eb41d4142483f919220fa40bc89d102d214e46e885290bf210c42f47c78f8e02da832c375016e41940d04fc9816e14047e487c4a16b0c0439850b390920eaa111d095044542c63db87c2a15f03f409e429786ea0a5a856c5e50a6e18442e448cf80c6233a855c087052d20c64798830a153015c06b81f5044604f4853c7dd0ffd422e07382d7211521264718848a14b09ac19f428985fe0a22851c79111c223cc478507d8176030483e477b8eae14d42d985e70ef51ebe3d7887e919f0bfc467452f8a5e192a447c8f3111d42863ee881291c7239447147cd8f9a02da43cc8f310f131b6092833a905f1a5c63647b187461ec4417509f847e0ed284ec3b720970394825509b84f60cfa84cc0eb030a01e2831c4e501991eae07187aa902302dc8318810901f23ac407509791ba201a84ac7ff0f6f23743db508d80b64232849c16b0445424602c80b720ee050a847c8fd105d2096408882506213fde0218ff6a11b00c403547c191da1f027d2d04f0621234e3a687911f4a234a845c04b014142164768810a0eb41d44035071847e0eda401c05b21091eae02080a08f4b200c40587a50f561ecc42e907090b31f2405b47a9816e1f143e487a50f521ecc42c9071a0e201ba844c8dd10b1421e405889d10b9421612d8282a1070efc2bb841ea10301ac001813ca0ff074c19d408f811e0c3c3e0882591da209283ec04300f141ee26f80cca0f341dc05b5073a0e602da3eec8dd0fb941de3ee907591ba1f22839c7cb1fe604f2415c7ab105541c60038418a097077c82547d991d61f62837c0590066035c0b5904d80d602dc82687b28fe723243f95059a0b2200a836c1fb027941ae4758802a0d3017c03c47ef91da1fba42ac8eb10a9419e05b90658fde418e47687c6a0c302ec192505f81fe05623efc7df1192202282ec13d00d6416e3ec905991d61eca3e9c8ed0fa5415e3d5880a917b23cc45e5055901602dc3d587cca0a7096c1405051820a0702827c0b71046413647587c4a097012405048cf84ba0a2203fc05f00fd1eb63d688ce9f7f011c7df504987e2411e3038564a08b09943aa477b8aaa21fc3bd87af8f5e239a821c5f10436192a820c097098d40fe0cf81cca03b08d40f74579a03a20ba20ac765082a15e281ec78f074921167f6802a8f631ec4422503b84be012c13d5035824a40d281cc5390c1204cc2b35037908a20b647e882ca06b0db419d503390f223cc45150318a7240be30481270acd40b61b4812d067540ae3ab877aa05317f43ca434d82760d3246bc8d70e99409e3fb887b91ca21ea812c76b0f35408e07983b68fd31ebc3f44837912a22a441b502190ee223647e888ca03f223480ec8fd11bd406e0788324a03317243a6889111ca235a441c8fd1105405e191831b0199405601280270ce5404e1338305055d40463b485a1027615ea807c303055d403630386f507fa12f2805c6490a5f238c47288a48a4b149405f852ea0131a0c3c98564a00f00640138406a00b16142bf810aa007017c07680788b230f242c8500189ce0f242464fff9ffe38dc21e8e309fff114c2208e2e9ffb200c47588229ff702ec05f863b0ee2163a3c0c76b0f010e6627682110b0a18ea189c2ed06260e64411883b91d620ea7fcc0bf0192092a7fbc05f01d6062c03d4ff590b63fce46487de9fe303140154fef8f2222bc47288f49fdb09843aa4feb80ca139c2134fe989d212327f3c7310e720c0427880cc9fcb040c2a54fe38c06130a7f0c74f0ea616327efc4e31fbb082c31d4fdb81d6017c0c88078913323ac44c4fd982fe3f5e07f81369fab180c263425381720304127424d84a602ec1264fd38df21e527e8c32d1f9f031c1274fcd80be03b403e4fcb90aa3f26475886a8b23139c242458b8b221d442c54fc78caa1e527e2c64f0f293f0e105824b0ca21e527ddc3c31f753f06270806508b60f042144fbf80be03bc230807c9f7b017c270845f08513eee2528fb989be12127dbc4e108be109a7dac5430a8a3ec419c4fb38f220e8c47888f3108d3ec613c827100553ebe3b185b90ef53eb637c8fab8c161e527d4c5e90f0e11c436b85c71f4f1e444468fa591fa23ba158c30505613e8e13182ac915b23cc4564fa18f0e17a437282c71f3f1e4440f88d111ed3e7637c8f9b8c061e527ccc7870bd211c42e54f978bca17227cac50b0a3e03327c9c7570ec2169c3bd4f91821206ea64dc7570ec61dea5d8cc9b07162ec27c7c53d0a7e00aa7c6c6d916bd3e2e3c4833107220e141bc4f8984c60c0c1484f878bca1e1c30885370b8d3e1618686df058d) (ReplayFast.packedGroup 6 0x21041cb51998c0a07ba7a3d1991e9a113c7a351998872110c7a4519786021cb48cac4e50e3544160829104a32718ac31280cd003e06ea8c8c5410bb1463e10681050371463637c84c4a31717547c847058e3e1a3438251898ee21e6a8c3c201068e04f28c2c5410bf218842ec51838202081c0e981b8a2631ba48985181837206f408485d8a2ff0ae412c8824a2fb0ca40658528a2f715cc0a151798ade1872884c671221145de3398754a2eb18243ca51738c52195a1e6c3cd07961d528b8c4b10f2945be42f8416a0cb021c17990648f97021c17983750f9545b682c8282a15f0d1c85787df050145ae25a81e3014545a625d8406a2cf138421451658c8218728b1c7130f314586276842ea2bf194c128515d8ee218a43ce515b842205628acc6eb0d99455e3758faaa2ab1c5c3cc515381da44728a8c6690d05453e373870d0d954476021911ca29b062480150f380c243ca8a5c72f0f29452607885270a521cbc7e351478ca6093a3f6c6070f2906861ba82f30fda203c0d0800f05354516378879483430dd40fe81a0a2870cb437982e2a2831bc47d550498a72412289fc64709f944f638780cca27715bc0ad513981fe058289bc2830026106289ac343050944ce2768585085944c633486cca25f1f4c08b5095a12a0892843c7b70faa1f74843806ca25b115c037512b89c2109a894c4e10a4d449e07481e5096a028a892c3c1080d448e014840890a322a43e787b310be2142890cfed04f521460378007082d1aae09f87d90fa10f8e1418805101a214442f88b907c6106c2cc86aaa23f15dc0a150cb9152432a88ec18f20d1446e1e0842ea2330ddc4694ef38ade10ba74fce9f02ce05cc7794ebf8f6e01ba74fce9f02de3afa88bc4ef078210a288ac04520d1444e270842ea2231dc43cc510f81fe056287ac84d0f2143be28e8738a1a313bc06650cd8a261ce2412c2e9104a0a62863c6eb0f29431637a8faaa18722243d350bd81d212cc05250b78782102a843c1170b2e04fa841c0f3049541d63c8884d074941be301824e89770f1c1e2875485b7012c16d84bb01490356075818b008641a2047c8f5114e192201cc2eb01aa00e4161808ea0bb03cc293505582d641b27e8d0870831023e041808e9f2f016c82a4f8580b641d23d4c0890f5123f617590cc8f4b01743d248fb83ea41ba403c05b100d0a5e043829691f3133c82e48f785da42da479c0892189187e26e861e91e30bdc86848ed89aa420a475c0f11fa1239603290ee91bb07d486348d783ea42f2049c083012501be02b806e80d7015c035407180ae01c2036c05700d901ce02b80728d731e1435c46bb8f0a1aea35bc7850d6d1ad63c286b48b8f1e1c2e346798eb219e20d0c08503410a0602d82808533021c14c41a3810a068a20dc05d0835106602e841888e70224239441780ba105a20fc05d083d107602e841c850f016c143428380b60a0a142c05b0509050e02c8142827f016409f414180b2050209ec0590279024604180908aaf1d6c2ab455b8eb6156a2acc75b0ab115563ad85548537021c14d4475811211d21bcc78906f1172e3c385ca8b931e1c2e448d18f0e3e5a1bec78906f90dee3c4837a8aa71d6c2a948cd87163e1203cc06100f1232e0c390f49193239446b488791ca221a3f3c8e50fcd22be47288ae918b23cc478481b91e6206a00ac8dd002922d646e88b48fab23743ea48a991d6430a3d1c8eb0f45218647588c4909f23ac430484d909e213241cc84f1071208642788208ff7213c3fd47eb909e1faa453c8a9114d22564548894911322a4444487f915221fa434c8a910d11fe645487f891832344460486791a2219a458c8d1116122ee47e88ba9087210c46648b9908622e244fc843113d222e421888a90eb210c43a489d913a232a45bc89d116d226e464889a90032324400485191da21423c8c8fb0f2123d647c879091e323c43c848ef91de1e4246dc8f70f21236647a87908e9b236c3a647a791b21d3200ac7a700291e8e3d180148447035c02b8222a1b7016c86d506d81fa0164836510d81c60104834428980c60a22856c7872159426602f90989f6f01947db429180c60a42146c06305190a2e031828a851f018c147442980ca10a20acc06102b1057e030815e82c301840b0407b80be01ea040c05f01010576030815c82b701840ad407d80be01f2215c065085510b6032842c884f01942134feb87923faa7e6c0451f993e260318f88a2170184104818702b1088e111806aa0bf0824030817f20bd4426337802a903f234440f508d81b24232883c7950dea09ea882c061041206140ac51038df20b7a880c76d0ef943fe17680dd07420c3a872c0610412061487250af83fa016c1a390ae9fbf194c7ef4fa78bca3e9a217c065085d43f6386879ea0a74204420c89d1081201e17b81fd06ea414c1ce880711ba20f2432c84310c9400e022900280f3010c03c50fb8a2612f23f6c8eb0fd943e6013840ca1ef083c87450f580c608241a78158a1e70824066481184ba09ea3e5c8110535171602f804500f917062e285c111a502de3e580b6a1e301147ed50ef81ea43b627080cca1d714cc46950e981ea439e27180cca1cb056400c909880f3060403c47d791921f5a871c72309fd43862388afca1bf021c84850dd90aa1eca853d0a7044d41d683a80b6a1b7)) (q (ReplayFast.packedGroup 6 0x11547085333a66616542d48968a66725b42cb8982921b243499989830b6e25a2999c5a10b4a25b2486c915121a1674488533180ca018429c858ea65f181c863532d8ed61df2995ce2302da37ea994c2870fbe050a993c0c50172149c8149325818a02e429686f10a4d4c8e2ff81af03d122864509010a64312bc3ca531f859e0c9298ec5ff0f294c6e031806106bd4c664848935027624a2861c275067110563b290c30829228644188a0a62f018c0308356872f07dc1cb47a58f4a0a0a81bd03707494c561c082b4a62717fc0f75311877610d420b530f84ae4c3617c82829d7f3afc437530b9fe210a2984c4ef08514c1e1e18484a60b1dcc3cd53038b86068a980c20505f60e7207ec1fb01fa050a97fc54325fb0f443aa417f82fe056a97dc5d70b214be61788286a5ef01442358408a5eb08040a14d91a2ba3642979c6571dee3e52978c2470a32196a977c0f30cb14bb60f5919902020702975c4eb0d7e0f4424352e991b6230435a4d918ec21d7c6c852e79182224a972c15b06bd4b8e03080cc937b018c06649bb937a1a5c4dd50198bd61e1c198819f20314b1e046838f258d4b8629c92df8eea1d52889c469222611b296ec04300fd4b6e302865aa5b30d8c19d52d78ee61e722a7c7490a9e19e2967c38f259d4b563c992d383d607a402480a4a5a321a445952258d0a1a0c0299224a59f1b9404684a391b6219c25152cd82460cfa965c6ff0cce1ad2964c3e907f600aa963c1d1204e156287cc01921f14b1602680a8a5870fdc234516da2da01ba960c7570b6a17c495152bf90ee220c2bd529b8bea044494d52bd8c06431a95dc7670cce234a94cc10d0aa93b9e36b92989cdb198c3ac88d29ccf3b9c73684911ccd3b9e24a84991dcd023e27c808ea5730ca41db52b7a4a6192a95ac6fd0f3d1e9e3d3887f0aa54ace2f992a2a5631bbc3ca52af8c16130a956c3dd0aa54aae8f4864aa5531e4c17052a78c024822952c4d70e1222743e652a3a36a23628f3c5ed0eae16ac47a88d910fe479a950c4710b8d4a7e2d6929d8a6a15526f8cdf102de0d1c7544df19be205bc757434d8ed20d3294dc5330b36155294cc665052a11c435d52978c1e17228d0c6d9052a0df435b8835918220d23d6c4d323411ca646d87ad0e5149fe3c4927ea52b3f341db529390fe239c64d5291805e01b48588092a3db47b446c528fa446154a3bfc76d0efd39de0e48e76a51b1b84469528b8a8218bc2f052898606098c1455287a0b604f2942c2ff24ed4a0e02680a4a5032c8c58583d915f149fe36c829511de423c1bc527d84ce1d5293dcf870b3e184444788a30c9549e604382e90f9949de12e828aa4eb03d4295527381e20eb4192527189ae0efc349841ea4df1a4c20e526d890e12342fe9232a4d7022426a88a8a4d30bdc10288589c7319043238e38a4cf18fc30e526581e2082c066526389de10b292fc2fd059e47de12f82aca22b03ac88a4fb3808a01ea681c6a50d42340a67ec69b0d3e1a5c67e4ef780c2497a76ac54123ed3b0e33286789d5712542488e509d47326c1c590a29d3f0e2c1868fb29d373a7c74d816702e63bdc3598ed49d373aac0b78e9b0d663a8a755ceab0d663b0a930ce5902de38fa92fc0650b1549762778798a4b703cc0728e56a4b31acc8bf525788aa112c774525590c21c1a929c8a711e949463598706a49f03ec07e8e40a0ef016483b4813902642aa926c0530055492e174825905720a62924c4db0d1a1062923c0cb017e0a2c00d807ca48b1c8c18a5243841a04140b0522989ce48a283cc1f520f20502920c29306fd48fe16c832f81ce0292193c32f017a0c9a91ec60b013e07ba91dc245076548e629985950aa948de3008794a46b18042b252338a82176a918c101037148be3a98682a45b14ec2b2522b8dce1e52914c3c90851103e3778738880b101400e840ea44f03a405252258786101a911c87f11e948862f2864aa43f17ec29d8566a43b14ec2b5521b84ea0cfa90cc14f0eea164a90bc77506b548561fb92138a7215a2908c3f70ad9483e28e865ea41b236c46086baa4171d4c342868300a60f1420352098a72159a903c3fd0d1148163ba814f06b5480e33486c6a40308fc1d951ff8bfa11f42ec51fd8bfe47da3fcc7f911e947ee4518648a3f31dd40a7858ca3ef06bc2ed51f587ee40228f9c66d005547c643f88e7205547be44891ed90f615528f5c3f3098d47a645188a510f2479e47185550e8640aa098c1310ad54796336866b0055478e3b891e18cd21d528efc53b0bb147762fc8794a1af0c6486b51af8bce46ba8edc7150e26033411685230cb5212638a80cc847b21241d2422d847a08b406651d982660cfa8ebc6e90f2947563a8879ca3a718943ce51d1863e0ed28e7c70d0f35473684787f4a397183c3ce51c9863e1ce28e3c6690d0947164338892a3870c148e0c25f055d46fe37e879aa37b238c45f51bb835e0e020e7c21d039d46e685691b7912246d6471902aa367138c29180cca363199435d51af8a6a172a8d6c05b10ba422482b885900160a0a8d5c08909ae22a28d4c5fd0bbd469e02680a2a34b0dd41ce51a3891212341e18fd4a28f03cc8a351a1877e111486ec41921ba01ba8cfc20b01e6439a476c0590aee23b47fa8142872f0bb41d08396a33b00d406c845100dd466e17683a10f9a) (ReplayFast.packedGroup 6 0x38340f18195121e2444304920883c702e416d81e30f291aae02f806500c237f407d8e111c0207ec3558df69c2300dc02f806500c237f407d80631c22030400f81bb0386045c3e887d9230e3892719c06500c2487c4bc858b0c424cb44bd85b512fd260e02f8065130638bc2298e309bef00dc0e481169beb008c00b860126e9260e4c1805f00ca01846fe8039021a37d470381651bea017c03280611bfa38c40ca85730b46165c719891b121e193c3be87510acd37d602f806500c237f43298e330ae638c26f9c6830ea615aa4c1c05f00ca38c44bac59d0b464cb44c44927818a02e425b890da6c614a2482cfab0495235e1a388d691f705ac84a806a86570a547c540398862031405c8023002e00e419588fb120a243425784070c02149a486c06500be243470f844f1ead243622184351c39241647d832b007210c4032805f1d5a388c7b0937108723d7247dc03911f6180449989270c1e3bdc01c85e311f617e430186010c0a10c40118017080e243400f8905026e0db41b189750a66155443f88e7128e26063b0902a92eb25e44c0898512aa25d429a8c9b07ae25863d78552921b007c00b890d026e0db49bc89790b5e2612486c06500be24346fa844f1d61243622184351be523ee1958039124e183c77b8431018a02e4030805f0a4e12bc303860b11f624144868df7032a0dbc129490580ca017c6fc8ebb08723ada47dc0390f2610c419580c50172149c9939345096a182c30384af091e13cc2f189270c1e3bdc030805f11f64d740b1836d06d237dc48289610aee37fc21c8ee892c3260c4bc8923130a25848f4821d0c9937de218933326f225e2482c06500be38c478d8e951e0a035c9a8432b8072249c3078ef700ca3d7c6fb832b11f6241471c8f271efa3c6c32189389e4f10c403280612666113c22a8f751dd6158c2b98978920b183c19588fb1dee10c402f89052666110c21d8571086a25e42b18e2a920b183c77b806126fa10fc9b38ef491f7030405c81e1031a092a195c01f002e19743028601031a04da01cc92706564d546fb937f1ebe183c77b806500c2111401c845526b23baa01cc065266a183c0308f7d1e9a3bb426782eb066e3c9c32b80391e36190c48288faa6ab4d542229382a70b11647765383a6aa10c4032879526f74d1c7bf490389b20154101857712064dce06c82eb115241dc3d9800300d54d9e2bb8934a6b315cc49a5355924e019402f93551c6201846ff85770c1e3bdc49a535588624dec032805f1d7311042268e288657019402f832b1d7237d42208df89d730cac222806526cd37de0328df71d72110c21f8ec09bef019402f8df71be90cae493860f1dee10c406280b900ca018402f832b1ebe4d5470f8dfb1c4610d48a58e1d0a5a4d1c7e3819926b238127afc06526e63d7c221843f1ecd3d7e7b084551ebd0cae19589269eff114422c8f768657183c21880650f2a0cac32c93251efe4e06222937f80ca017c7ff537d8c1e3bdc030805f1c1238dc6ff86430aee260a7bfd3691c73183c77b806500c2017c7038e311c7237f42b9898286571e5406280c3018202e40c683ad04a2195c8a4914b0df20caa493c927088a3dfa998c25b1f2d3dfe4938f7f00ca4da27bfd331124e3dfc21880650c9e4df4228937b1eed200e1788802a6fb1164493537b8f2a4d1e06280b909624d1c29453798b46165c4bf4f7f80ca11647bf53778402434a493c06500be249c7ff53758c06101a9b9c06500be387c711843b1c41249e998937300ca018402f8653124e387c6fd8e231c0a06643149358924f4cc49b98431018a02e4032805f124e14a49ba8441089a38a49a38fc4a6eb02e421880c50a52193c02f80651c6210c43ca934726d94d8e00b92271c2f1bcc3ca4927a6624d8c9b9937500ca017c4938e0ba6da38c2493c3370a2e11047e2805f00ca030c05c80210df21bac25b8329055e37ac70b8e0b124d4dd625893311f8a4dca705c2bb0586382a9b9c06500be38ec2208e32a6e3008c00b84af0ac6101a98dc77326354a762f3929ca6df008c00b840b0dea101a9b6c4371c5900e606080b900ca063412582510386077c1cf80391d294cc69988938a6d70d1c7b6533580ca018c79b93351e693c9e79384551e494da622b84591ef93ae622b8eb8a6c74d8c02f80651bea4d9e22c8ebaa6c711149b15351838e4d429b1c44100be37e29acc16d0aea24426fbcdf9087637da998d3310c7a4d64032805f26c638c2998d32d26614d9644e8708a6c74d64220936100c6017c70953618d2224f29afc7530e9e163a9aec01f002e3eac09b535b85ee434a9acd34b0862031405c8065088a11642288f771efa149c9929320a6af181c904535580ca4d4a998c5b50b5216744bf933113094d4e22c84451ec14d2e032805f087a4d2c22b8e1ea697115c9a55351805e02443e187b700d54d3e3ec813c9d4305ac750534d88fa1b1a83cc34705ee41e29a5c43d09ea4cb4032805f269616d42d485b70c8e16744bb898512fe246c7038607031a48229a5c43d00be019471853498df2027c26353478046005c37886ef08114d16060801f1f5606ea998c77126614d0e2fd8794a6831bc43738486a57f1da429992bf0aad4376009800521b94cfe3778682a67b0c7c1db533b8dee1e5299cc5330aa54cde1b58780a66b0194031805f0876))) (q (q (ReplayFast.packedGroup 6 0x3a3e1e984669cf71d0435d4e7785fe0a3a738c25d051939a68de902a9c7319a437486849c6705ac9ad4e2581b21e9270fc3bb083538460af91390335383e07480a69c1b0ae487f4e0789d60c14361871a8f4b43743d24e0384b64be2700c7710a8218bc2c44dfd8c5e48ca6fbc8790aa929a62f38a689beb0f747614d3d9a7a37d436e86db1a7537d669e8dbb0dc2351269ec6d30dae1b5469e4a698bea17cc5344039807239dc77d4deb8c02159a67ec0f501e21972351c6a319f93416584869b160533fe7ff844526d133f63538b5699f70f741ed8af693131a5435186a11a09260e67f8cfd19f525d63ef8140924f095c17b8280922b097c13d490d8a76176a483c20f246124162f5903e91f70f0489548dd8d8649b21f0c263201d00fe01f84490cee0f82425c6eb0cde11ec36348138c0a385a3edc7db1926166465d47db8b2a167c64e47d384ba0a423e1c2ff05151f0602680a08f6b166c2d085a71ad500ee349930c802b00ec00a844500c2017c2208dfe8d57182c0f744a98c0e15aa209c6f51f350dbe2f385350aa50b4643c88a30c990896929864c8393175c0dd411783ea037483b40d3918e1c2202ac54b0ea900e60e581c51ce100de4308708802b0b4400a84410075005601c803b021a018402f80d3006e065400a841312310056069805f007204340308037032a38240318e13007610c406280b900aa045c21b8e2d0f6a0dbc71a8ded077e00540e5848f120e4664293411780be00e40868061032a00ec2188e3708664d2c71689151bea197a01bc03b2702034c01b803b007210c40e4822506d2045a112c03b017200e406981c9086203142938225264a1e5213ec3ab0c9a229c42541c981f6030405c805f003e005c31e86531dee38ec10184d90aee078c48887e30472227c491861b0b7e06ec70181c90b8637b471a84a90145034e02f803b01a64db208bc0c5018202e429393251209034e01d84310072017c0b28e0927024d1c7e39347018a02e49908526806f017c16880631c1e4d8401d4015806e020c07d81f5022e034c3e187bf0fba0054454827d02790dbe9a380c5017212cc2938df50f290b46222803a83c7080c2bb813e807700ec032935303c600ec03282d106de11647a6436f807200ec355845902ce0dba3dac023002e12947dd921f080d1aae0328061270912d6186838b07550dbe06c806500c601847768f371ede0bac9bb42d185a210c4032937b26d10b460328431018a0b448a4936885a30eb4112806508624da406280b91f8e452c2964225818202e4305906e83c700ec0f1806508b23c6a0f1c03b00ca01840f1822505a20dbc0fa84571dd50dbe01d803902e2035c018806500c601841b78f351dd63d2c07d908d0f6623ec3ec863d11ba25d47be42d186de0b4411281e3007600e4032806300c23cd477580fb096a0e7c9b590a8896b043403080651dd603ec0b880d7006210c406180b90046005c192923d08a23dd403584070f6a153489742d1844a00ec01c8171021a018402f86aa844b078c01d803902e2035c06080b900ca018c030801f002e070c0e581c506de3cd47758e931e0607d405081b9056e0dcc112908b05a23c947a190c104ae0bc4409422580c2019477580631e6a08948698f6c86df115c01d422580ca0bac17b8f4483c7078c0fa806100ca07e4777803b007205c402f810d086208947e2864f06de065449381ef120d0896030806502e2035c0188431018a02e4293848f08a23b8c03584b30f6a39a43e0811683c700ec01c8171006210c406280b903c6149c992848f044a12d43ca84af08a201940308e8f1dc6045c07d87c31ed21f748c344b5818a02e421893250a4e12d43ca4225818a02e421885270076019401c8063044a39ec25984511e610896030806500c63b3c07d80c50172149c247817101ae00c40e58117121a1f0a0f1c03b007208943ff87d303c61edc0b880d70062019403180610fb63b3c07d890da10e3cda3edc1e302e2017c0868431018a02e4030908d032a241c3ed860512191f6e06180b900ca48f428b84b306523d1a3e9c03b007205c4086806100be46641b786ab832a241a112c63d007600e40b880d7044a0dbe03280390076078c0e58171021a10c41b7934708a23a3a1b7c06100ca39a402f8fc51d2e065474a8ef70d55078e0e281c302e2019402f810d018202e4030801f002e028c25984a9096e078c0dd918506de3b8c7e28f79032a3ddc355c57312210dbe05c8017014612cc30180a1021a018402f81950ada243c19f83db04ea245a0f1c0651e02113c782403b80ca017c01c8e1f130600ec71841178396034c048403d8eea0d7a01dc05f00ca10c406080b90046005c01d854d0b5215442d78e29080e045c01e81e30c06093c125836f131100f602f806500c237f40b4810d0182007c0ca803d12222454700858b0c4206ea0f1d36f0f29045e218803b0a9a008c00b806500be1544714840726de3eaa01dc05f00ca01846fe8169021a030400f8e330d5637ac01d8e01037607740ea8195121e4824488403b80be01940308dfd02d2043471986ab1bd602e400b803b0146028437c879500ca017c25a84b91c5e111c714403d80be01940308dfd02d204347038195038a241a01dc05f00ca01846fe816901f607ec09f87db0fa61aac6f5810d0386045c01e803b1c52) (ReplayFast.packedGroup 6 0xbf40738328a7f726d42d08bbca7f328242d08d82a7ef16e42cf85b513b54fd629c92cea7e700ac9f8c1ab07014fb61c081ab27d94fbe9f785a70b76338a9f7c9dd0b4627f29f6c381279e069c0ad53eb817e18ea9f4c6111b2d4f9e5e490ad17794f960f781e9250606ac05c802aa7c736ac3088d94a7c308d40f780e303294f7e81587630ec22fb29eec0cb017e0ca2922d001091249142c953db9f3242b469153d99b8e0c345f053d78f0e1e146d553d58f0e1e14618529fa53e13129e9c2fd055d4f46182879a983f1d843b18c1ea79f1dcc9cf835ea1bb43743b993cd86fe3bac3aa53cb91de22347cc53c98ea20d6a047c5ef011d4f1e1fe93c58786121a9e1c61123f63e1a6a2cd450dae1b643698ba0a78313e427a8cf0a7634ec436c86d317c54efe9df86d70db22e8a9dfcbe10dca351a093c609024e15b29dec23b07694eee1af835906ca056a9dcc19d1f314ea627784268edf1dbc1bf838107c2069c0d593a8903b20749dbd24111994df63c3937ca76b231442383aa8f571eac2334c438ebe1d8c62153b19b8e1b7c5f04d45a76235143728bdea76722444439010a7631b7436f8b9ea75f221c4485087a10e0dfa6ddcdbb0dbe1b6c5e94dbb9b761b8c5ef53ad83a606ea9d5c1590b2507362f881cc951f167c2da8ce4947b2a3c3718a3c9cbf04ec72f53a986be0d641b3815aa74f0bfc39953a5a74a17a42f28d36a74b367c2f78d2ea747039c05053a1a742367c2f58a8ca74317942f88a84a73f0f841bf536f87164dba9cec52f20554e6e2fd853b0aca487c1e180510811073e04681ce94771b5436c8a3aa7334e6453985ef15194e662fb85f11a6d2a1e54385ef0be229b2698c5f714552a1e69885f7150d4e5e2fd853b00a6013c2b553958dae1b546894c11981e179460853938a6e2e9287fc6f321fd29de9c985e50bd629da9c9cd590be229d2749c59f1d254e4637188c4a717179c9c5538f8a6a4e362998d82950317d454050418c1641029c5c3dd20414e262f385f31a4d4e1e2f385ed1b354e16370938387ba4a3a540c5e70bda2a0299ac4df26694e060ce937f85260e0a9bec535251d4dee1c592a2a6f30e2c47a53778bce17cc2f68d24a66b145c24448c3803a41a245fc293236122de45b885c90d34cd445942c587ba17cc45f88c3115e21a46fa82c509414dd60da91d50bb54b0636c92c0a3e71a2c342840123e54dc610e83aaa16b42d439c536f843e0892947c75b251d47e62a091f89103145c32d47eb827622043f58178a6db145c398536b8ed61e62968c4a125a219e29acd359090d4da602580a8a6cf0f7436b875b11ea23648078869115e128415f8df4a5fb0f3c97e4b9b8daa2e6a9acc0cb017e4d629b1c51d0e614d864578df4a6bb4d7437186e1173d4d765e986e51a752e6e36c86d717354d661929332a6ab023447a8869094129ae535935514ca17bc53b53558be217dc6884a6b8be617b42fa8a6aa6a7012c051535194fa17dc68d534b843a41d29a4c4df0cad4d1e36b86d51a7d4d1607480a2a66b21fc2ad42d185a2156a999c4df09d61cd2993c549036e176a992d02b11c222b443c854f0aa54c3626f8486a3171b5c8c55223a446156a981c3c909ce121a97cc463008e11aa974c7850cca1b54974526f817649ba976d0271e4d4b3e3b88754a5971a7c5a852c78c224ada94fc48d09be131a4c7c21d131d49be0dd80bf004e1232098c60707fe04c2934c21d24cf0e4411e5253906e0df2922c0c902b13ffe3b08ffea3f7223c8fd523d918246c291cc515019948ce2a1802aa16742cc81551b18daa46c2906c229019943763b987a08e9321fc459473d89d60c14906473b8e921cec39e86bb25ce172a3a4c8ef21ba22343a4520d856a00a42464e698ebe39a479852038ea61d3c2c451e986b6471e1068105037546f6079852ca36f166495151a583760e028d0c5110cad464e97f848c83a31fe40e8518b8cce43728bdc0f5065940fe2d6903ea2d7167c2da8cd8a2933f943aa5147805644e62a28754a04314d48d790210aa544be8f8855aa1eb16ac2ad4e119c2206621d3d0f5074d232646488bf0d7508f611e8c9aa24f081c06650ff863e1cd23a5c74b06f943763c2920ca19b0c1439b50af802a259a84ac759201d073610e81cca11b1d848da50879c0e1e7a837c76b0f3941962d485ab0b2a33a281fc5a90b2a276a809c59f13d9403e3c286d50cca48327ffc59f25453ebe2fa92c69f4718149764f7f8bee4b3a7bcc1fd20c91f2e0fe87ca91bb13ac46e4f6f870e46827b6c0e124893da602d92689ec3133c93348ed840623b27afc2f323491c1626d87049ebb083c8c94f5785ee42ba6fac6d51be924161c489049e9b11147bf4f4b8bce4a7a0ffc1ff26053d1e101917a9e8b136c9374d038d2e340a7a1c6f121990a5e179829691f3037c47c48f781ba23da30fc2050c3d3a562fd8e948393083c0e44f358c164d220bfc20902fd3b0e36a8ec29e631b4c9654f278bda48e276ac5ff1da93c9610591469e371bbc8e34f0581ca45aa049c0d101253c0e3ab8fae9e031ba49014efb824a4b62777c20f23153bb602491269dd71b048094ee386063e8a767c6930f491d263a485ca9d7702f405f82af0052121a75bc4f1060a0332758c7af1f253a5e11f92da9d2b06bc48642c99f3e0b22749d1b71f0d)) (q (ReplayFast.packedGroup 6 0x2cec35c8b1112ca4ddc32486b91a8a2aaca0e875728aa2baa4d9c5431f611ae635c899d8702069c1bf8963055e097c19f81d3076a0ca405f903492c7032c1828b168edf14d473d46b98c9235144b286b9164e2d045588af10f0e16ac3ab896526ee0e2c46c942f188646d235cc6491a8a25949bb87850d72258c58f876f0d3634a23b7caa909f22ba42d587570ede3a8c4ce8efb157d258e35c86491a8a25949bb8963161625945528ae509f21e143ab872912fb1bfc59249638d7219244b18aa30b5611c429a84f923f6183c86e85ab07020674a10889111c6326c54d49638c9235144b1878515c616ac3ab896526ee0e2c751942f1575258e23886490b561ae4734896315dd1ae65a187850c921d5ca218d4512ca4ddc35c8d1912fa2ec4238941311de22347c38d55259e14c49ff8f988d731e1432487571a8a25949bb85ab0d722e84645838b1d4650bc60446b98c9216ac4b2937708e21ae45c289d313652e1677d8d2116e5274ea21894d28262e1410f927b17764b3c2a2854309163ec41c0833f03a63c7235cc6b90c9216ac4b189d31df62fd4690c3810ec606748da88912841258e4b293771a8a19243c2875728a91ae632485ab0f0a1ddca218d4512ca4ddc0b186b912c6504c69093cf27da4b3c2c091d49a43058c1b88d211f6a4b3a35cc5ab0eae35144b2937707163a8ca178ac88c93259432486b907024cdc0ce8db51b66367c69b916b08e2224c4608f311b611ae63248965265a1ae2880c4f10c751ae6a0e8d4526ee2f3c6b58cbb0eb60e2c477888d27fe45aa324c6491682192435c9337168940d638d8b17a31226c631d879e8d731e143248d4512ca4ddc9968d2f179235846d68cb509f21d6c39486ff1b4d19264b293770d721924450d33716c119263c38d4512ca19246e38d7917c2351c664875b09f24f641c5876f142a049419f826b24823e823b7c75b0b5a4dba324c9650ede40d45af8b270c9213e458b46498eb61e1c6a28649136251744e846499a8a2ac42d685350eb61e1c9b78bf32202329430888a10c911ae66a2896528824eeca298381033a0dfc149933728c21ae468d89eb181614d4a31877123121e7418284f10e35518e69193db0c224eca35cd33706fe0a4c1c0819d28a62cac238853528422244449888711823cc435c86fd23121e7c3078a13188e40446c954619a9211c4a308d7b25ce5082a30c6bb0cce3712a2fd2410e75517639486fd20495106a20896528b74cb45955457861a2b92a20d441265a2ad2a20d4570eb651043c38d4512ca4ddc996945b191a27ac1c581250f220cfc410826b276d516e57a875b0f0e3514a2a54598dfa1ca2a2bd44112ca4ddc2d6932d28ae2e1c5d1821f08e213e432688a3117a3cc45ee54579a8a2c6c2d6875b0f0e13e49b78af4a88325949bb9441165151262a192cea8831e1c6a2932d1a922f8ca2b8cca9a431d6ca2087871916512469054418a6a1e1c238945717ea329c30894408e530c341c58728a8af1d6ca2ac38b11de22349ff9420a3f717948fd85c6a8a70da4636545189d21222a27c5430ea9513637a83810356510ca0986830d0a0fb47d8544b911a1722a24c38b0c22087c95b54478b2e16c44fe4fa987163ea2a22c59d0b6e27b2a21c12f04f20cfa5dacc9f07162ed2a20d3b31f0d50fe448887b06dd50f6a11804d03d927de60b8d5313ee50ee29b8611202150e62388f308edf4f3c1bf92d7204a1dbc7758581259d50de2cf8ea2a86b13a424354338e261434398543184be4f4a73dc4711f32224444991b5118239eaa17c78712ca4ddc1c093cf06fe06740d3941b1a8a23d444a88d10c1e43768ea90dca6ff4dfc8c551b78ec246daa0cc6ef0d154dde9bb9418a85b1dc43ce542b8a6a11c42d483d709ea154c24f886710f950a618683aaa84f1d8c8f8d1f106dd402e805902aa84b509437286d7175d509668b86d917254eee1c081a703564eea468c53511a145ae69b916b1b3e3e646d9542383d207b407280a4807b053c01e54218a6a3e62a0fc01b0052101a9ddc37f07c21dcc9e792d7260a4eeca0d8637060a1c6aa0ec7870f0a366aa0dc77325ae4c143898eeb0c7616043aa5417a832503c6888d591ace505c238873aa83350642f785e51a1d506668885e91ab134d669a86d70db22e6269acd350dca2f2aa0ad4151649505e68886d71acd505634f8af8a82719b433593f29dab18bc76a496b802a25aaa04d40920c950462d585af0b662772a07c7870f0a3572a06c7630ebe3052a05d0010b114a7e30586f5003a026c200929ea81316b42d88cf8a78f17b42f38d9ea2d7367c29a8d6aa0cb283c4f185a913f525ce299928e92e325cc832916b12e143d66af90ad1aa940862f690f49d2b179c8104973a78e3a544b954018bca35829f2d40127e54f1e6a68d6b0b46336a74ac5990b5e338a4b9ccf90b2e36224b8cd570b3a337a4b6c9ed215a27ba4b4c381034e056c1ab49658c12500c1fe83ef0806259481a813306760cfc1b5827107024f949f981a7017209424b2d4031d2a100c1fb83ef07fa1824099833f04e24f949f98215002a25944b8896d12e625ac2f7920908e249ec4b44e958c1214ec74a81af0bbe13a49e3536b89d213ac9b554038c12500aa03c6670dfe1adaa02c7572545500e099856ca803030c15753ff833a0e029fec37f076a) (q (ReplayFast.packedGroup 6 0x514c9f6903518351f6e3ac87851aa91ae637186d5175d153e8dd854f283a1d649968821103a450469a9377110e1f6c4568efb183e22cc1c0819d0d7216646c28bb71162347235ccd3525460e2c5e586b9173122b69bb8d35283a1d649f68965183e46d446c838b135a2f2a3edccb719421f6c64148879b66367c5e78cbb116234da40ec8212376153ca0e864917aa221c456881d1df6307c4b085e712db1a846ce496192c21664597481da65a46ec2a788210c922f5444388ad27da49044b2896d0bce35f4615881d140d25b64b28c1f283a25863ac8961254525962d9859913f925861c586a1179922ce5df8d7d1856166475148ad8d4232e2443c54f265a2d3a410d1bb0a9e50743ac8d67192635346ac86d50a6e20846b4914126ee2ea46884821a65a153c3508d6a903b04ec1b88eda8a9f46ec3ac932d0c9220748a08b9b26ee25944108efb024a0cfc1358381033a153c44385ab13964f545b58ab1184a22fc6004887a7ae221c45685951a4636545de88b18716403a456c8ad1a4622fc6ca48ad8eb218448568e69112a0f7447a838b1745221e6d58d831a5e1654459454fa6ee221c2d593df17da23843b188ad10f22ed42a7855307ba32045588c7e910f32d46548cc9191a1f6c45f48218eb24fb441088870b560e040ce89cb27aa2dac5588c25137222c460048878eb24f5c4b0853512da16b410f89ab0c22192c95b88a50716221c8088b749357348c4588d9492db27ac50a8a050b2a22fa4b0cbc91b064fe4697838b12e5208641085ab070206745f68961156231fc45f8ca492c316ac64f89cd190214cc78183dd12c125968dd881d22824ddc3248b9b0eb24cb4a07896d1df60e040ce89c9135627bc5ca8b410b3e354c5d289651a192d067518c9b16822e925cacd4b286e2e9a4f7cd61176635e44b28d1a939332746478c91193231f43b084711d2525b6a07932d27da25b44e489ef172e0e040ce89ab0ec62e525cbc5b920252e568158ea311ce229c64549ef9a962e9c4f78c0f0f6a3a8a4e4c9fb1aae35845d9821f0f6a34824b6cc9d191e32444e48beb0a6e184478190111106237a40ed1bb265a19245ea881d26ee310c77d8381033a25b45cb8b9527ae2d147d3853527b64f8c4684b97994e2bd25cacc27139716ac3ac8763176a043419f826b264a0f744e5878715623a8c5ca49cb972e34ac3c28ea2904332d466489cb191920763248bd523764cb4305896d18863bec092833f04d60e040ce8821194e2074613d3d5184d20762d5833f0702067413585ed0eb220745548ab10d422eea40ecc9b11c63a8c40e916a904317b49eb8af5168a3e9c9f388d1235e42b49f188211b2d3e9e3ac889511ea0e2c55a4c4392da19245ea91bb265a4fb41c0819d188616ac7d393d517da309e2d585ed0eb22dac5588c1d8d42309a5b5cc1d16d60e2c8db4c43833a17b43ac90f518864f5c2f6935d26ce285450290d113694d9e29a85ed0b5a087c8128d9717de2ef2812c769027640929aeca09179236b410f8bef871636ea5f6cbef15622fb287acbf718962dd461490d118693e9e3b18bb5021a32ce1b8833a994f16ac6598ab10d42329a659c6a11965310e2f68cb513aa32a430885350b5a30463b4935c976b17b42d5902b11c221e479385550e8e14d45da91e692db46ec4b68125067e0e040d3837f04be0abc0658305136125b68dd86490eb24cb49f68381033a310c4b689ab9822303c6068c1721a22da24b6c75917aa503c0ce896d21ea40d24b6c9ab13de25b41c58fa6a1eb067478188e1111e1a8487a50359aae35844fd87b5206940963089024a6c304941b8535d82764092968c715202e4a7e9de80cc8e931d246fa5025a04a17228e2c7491d85127e8e2849ea1bb11c480f500f8f0a4372160c2c125a132ae9cf8358975323bc238888d0b964e0480749ad977e2e645d48bb7135a166c45f4c83995622fc641527b82764afa649cba90716324a920d243070143762389366a14b043485249cb939622fa112c4f9044922c62d688be8e530c34394864307552086237830d07161d643c88821059a022c46688db11623b0c35983d321ba1ca26ddc8c5108e50a25eacdbb0da61b6436a8bd4982317b460852398cca1ada6afc5ed0bca357a8eac5ed0bca356a8b5c7870f0a36a26d0c7870f0a368286ec4f3097d310e6218c90a1a342b444a8b849a431794690503582761da429b8611215a40969d7857a884718dc211858a995b13a431d4bc1995a0e2c5e045058a0a48e280fd1af1f0f4b9c35a4f3180ca434274ac0290a9539ee812830506fd39a6a1f88d09aab4d8446c4d218c220e2c95b48bf88e20f741b78e9510fa067446088bf0705346630481330ada0cfc02984bb081125ce1ee897299c70f749be4b9b97364d72645c9ab174a087c308864a98872fac4e48c8f181314dc30893b321592fd61e6842e91671e143ad83dd1bea22cc458887f11b6154c2998bb49763511466c85a113b12e86a238ce30b362772324d1bb0c91272e2d6859513952e163c286d926f12d2e2db8cde9683407c8564abf8a6214cc9678d7c95631d848dc46498c924a7ca26802100464f941bf49d38192149a324c6490702069c95881db067e09c44cec37f12c60aba4b2c4710f0a0e2ca2f476f8db22a8a35cd2410edd19264ce86b916961ae44b28b210d72) (ReplayFast.packedGroup 6 0x2443b58fab0da245043c3875906fe0a4c1d58dc719962e141c5889511b61724460860f256a48e21d5c7870eb227f41c5830d118a23bc423888d0756172410a860f0f3e4b6c1829194956314d429b8d56858b0b145f149cd812246ec9f889cc940f35ec6268a171b2e14d460849fd8d2a331204dc12f01360cec355823906e127de288846a93df123c8dd809127e226ac4e6c38103aa27269e6879a935b0abc1bf49ab8ed60b0616086951b4d025e0d391bb012239ec4d5833f1fda09ec00e8053012e4dac24649ab8a0e18140e9865e83ab069c3a8854b004612ec1e7809727a20dfa04bc6050a0e12fc0ea809725b618ac06645078a32141c066499da5ce3e624bdc3d308d125b60ce888692d31d5c7ff48d19df64fb2459d451248922c680b83b6915b1c9c7d248878f0a17a49e548698de20fc487d48218b66267a40fc05308121d06014827a81231d04048454f8a9e0dc240ec59f15611d06099833f070206bc0d387408f7f14dc8124741933a1ca612f837e8d7332a41c58bbc8c9332d41c58bc88a9f182490493ec861741fc1c04267a8a64fc413342cb87ba21a46fa42bd8dc61b545f0426786fe0d841f08cab0eea25a2048c09104ce19245a342678596024432482bd070206bc0d391d5061616ac1bf899d04be099c19c833f06c204342a7887f11ce40ac358c75f0ec630ea2a7c5551e4e14c429a92cf1afd0c2e3248091057a0e040d78d5b23aa069c0ce82cb06fe2674a29825f04ce27cc19c85b906c2304c3b18f03237223846a7888f0ee24b3c3ce8531252d0af604882bd0c922ab215ec2cb0c920244591864916a616ac2f687570c921e1436c830b0716153c3b9838106fe06740d7829325462cf43a087430579153e3ab87850db20e2c46d881f170a225443f88d91d46153c61685350aaa043419f826b07020674a108c0522824edc61f454f9daa4234610430b8c922bb2165c091265a19246b88649265a36bc2f682cb0702514c0ce81af034e0dfc5088da3133a16b429a825f06720cfc1b0810d18823d2c81288771b1e22343b891cb11a10b2e324932d17ae36f436c87851b5e17b43ad8cc107162e144628895108e46ec6d185350596363c3b8838106fe06741499421235e234415e8d3f0d6245043948dbe85974ffc85640918a9e02443b8879d0c6e0e040d391891daa2674459837e81230244555830b0596153c76a8091283a1dc43ac86e307020674575838b0d72366c9c388b08d731ae42f39377228225b235cc66507160dfc14986e30eb223bc45d91bf0d6d0c2e165854f01221dc44bd86b907021e748c481a70c6e4b4418546b98122324c165854f1daa0e041bf819d0526505c8a0830b8d4235a2165c54f1daa02443b8932d1b6635ac6cf93c70daa207215ec38b170a23bc44a88bb0b92208435b40918a9e1ae476a877113560af404882cb0d2e2f62165ced5057a0dfc1c081a701221a84149819d0b5617b43b886d5059614d4443869711c2326c5b793cf28362aca165c6971785024615e837f05260e040d3819d0b5617b476a875903861b8c35089ad071622b44e4878726fa23d446d83dd07aa0f7c33b8895103e0b2c16391af11a20c2c309809108e6213c3df49c99b5227344e548ad87161b8c2f687710eb21e1445649ad857a1a841c081a706fe3b544d689c9198e2736a0d93ce935b1a842d58ed5139a22fc34b89ac939b1a5c65749cb8dc61d646188da919363a8c8a088e10e8e34ac43c92ac939316ac6588cc717e645043b18c8907ba47c23edcc332282300a2adc3dd0fb642942ad49ad9986450464342bd9daa1dc49968381033a0af45f08bc90daa19941628be322821e6c4d68ba2858b1a545ee42bd86fe0a4c1c0819d265a3b549eb85ed0ee21d6437182c5057a33246d5838b116314d447a879d112a4a5a15ec6e30bda3b543b8875911620af24d6c6fd21b90b163718381033a3b549eb85ed0ee21d641628cc91b560e2c29a88c511ea211c44a85c92852183c32194590f410b1676a93d715ea1c74371837f05260e040ce85ed1daa1d641c58b8511de236c44a88bb103e48e446686fd04d6444419f860f024a23449ae42c19b5a450469742bd8cca1b8c65a8ccb2282323423883dd201e0b1435d82bd05811ae62a78ed50ee21ae44d5c3810f3a069c3cd837f0c6e2674459c30500424b4438d46b9a8b6153c76a86b926ee45043508d5e8d73516c2a786b9154a22cc34b8d7292c31a846bb48b386fe0a4c76a940f0ee21d6457288b1871622b647788bb237e48e2443c88f117a172491c88218c1e1bf43d0481d87021e740ce879b06fe183c37e93cd052614c491c92e70b911d7634b8b488a9f208440e854f0702069c0d581af265a0dfc4ce94530052097c133854b067e49f4086875d169e259481588e110f2221c2aa8535157d221e2f38b3a90432c8440ec381034e06ac0d7881d104216ac2f6837f133a00a412f854b067e49f4086875d2056238443c8f270aaa14d45964821903a0e040d381af033a4cb41bf899d04be0cfc0868b391e4e21dc44690ad168920762a786b9103a0e040d381ab035e1924a29837f133a4fb45cb829312c6006c014825f0a960ce419f927d03a61d741da902b22a6238446f88bd1106208437e923913ee3572410cb170f3e02fc2718329228210342369414903b0e040d7819d265a))))) (q (q (q (ReplayFast.packedGroup 6 0x273613a82e49397027c95749c78eea0d624d5cee102ce389a4bed03f176125de081875492db02fc064825092c318242b3494f8c1647aa4a6c235241923566828b0691a317fc2ec48bf84b61f2a2d8c4f50b6122462a485da8e531d5c2cc92b28d7313ec9e08cce8b630f5c2d48f7a8b2f0254170455b8a8e121a160c0170046017c032840d08d1025e04b8091047e27241da837f05fa156a04bc2c1012d141e276846a88ef1ae42cb85b10b3633a204dc09b1fc50b06048837f260a2724182855a812f450404b409ba34611dc7f4409784ce026c04b41318b5e16ec4f6409b8262024430289c905821ddc448809a858318a48b989cd1dee141a04dc9c90eee026c16085af0b321a8467342c18c0a2be42d185bb12f227b43948239017a0b02448c0910c0a144432f823912ee0e0225bc5350bce281a160c12503d201f40ead2430329025e04889c9012e18a44e68ef70e51025e04886050f2a46ec46a82c117aa099c3ac80970cbe196425b860f03d607bc0ce810d024a075446888bf27ae2ac435c85e70b92224444a887b11ea15641ed838b18f51ae66ab89fb0b4a337a0eac1d512d9025e16081d50d721dac1c0809703a6008400b909a8d73024411c821511aa0b0413388d10d7235e450a85b11a11165e4f185971409252e8e0837e91ab024428882c104ce18148b9865f042a08e499688d10d7235e46ca859b142923465d98bbd0b3626d235cc2c117aa099c3c291bb0eb24cb445f89f70bce1ae42cd89d517de285a35ccd9719521ae46dd41d5a3764fc404881d5070122fe6b08d830b36282243fc58f22b616223edcc7917d204ec4e347d188d64be483447a3835e177a3bec0d508c90a966258d9502762852098c0910c0a27241bf855b054a0c143cd87510aca04c41f593e48ab7156c394c6050a0e153e32b865f0c5608b2199c3c10855099e13380910c0a04cc19f8333047e07bc02583ff8e5209ea1eac6991b890cce13383d506650f7e28e846a87ab02448a08133067618146f587511a321df490782390a9d0cce13382c182660cfc19d80910c0a1e5437d856d05820ffc258862b0cbe08e42a78e7b04f6008411642c18ada12c432b426786660f7c1ea809106660b0430287950df646ec13389608ab7008415743d586660f7c1ea45198aa614cc59643df968202421ead1bb06660244302879505821bec1ea826784ce024411f860522ba0dfc1da82fd055e2dbc9fe83290052238405f851910f2123425f83d30d2e0dbc59f43d584ce2af464d88e1117a1b541bf8293247225f4594433386660b044e491bb01221c7430288d10f2a450436883df07aa156c3e887a3173e2dc41ee94268f47179c3c387590716338c3d147d1978a34ac2f989ca8ab718143ca86d1228227243ac87850ab6179c45f8aa30f470e2c75188d912a246d43d187611801156e30287950da2450438e8aa90ab617cc587455b8f0a1d641c58ea3170a156c3ed43d5812218143ca86d1228223448dd8759281e1f445d783d51d46305a3e8c6050f2a1b448a08b1f10fe1f442f48b0a90ff2e4c5b484711936238444788bd0d4a46c45c5829310fe0e0c35593b88fa31d64751869718290f7e57283df15e11e8e314877113dd0f7e8dd8ae9228222fc571433397aa0b04048860523760ccc37d879487ab345c2f48d5c86672e5419983d50bce1a846d443d5866623443ac83d50d4245ac6248ea317bd0f5619986a1198d0cce5ca83330bce1a845a14335867e4d8419c43338cca1e1446889c9172a1ddc3ac809103862e943508d91178e25344a5894f16e614d464d88e110f22354352836f0aaa0ccc19a8b9107be0f543d1887f0fa22eec1c08115033a2e644d54ba58f0a1d6404886a11b224dec5794b998c1e30425cbc5350a66327a5cac6a116512346048915d11a12dbe81587610ec630725b5c62523f92d065a086052296427a43fc6050c5227244e692f2858321fc1604b4181222cee11f86050cbd2afe8e2836e90ff4574048455b90fe156a503d44b11dd22162f385330ed204ec608857b033a22140f48879253127f604882c58c0a1e52160d1bb058a0b04996896b92d6179c2f48d1a92d735842f98d2e85830b144b582c10bce45044fbcd750d2a35ea160c48f23760b024b5d1bb01224fc41c081d513fa017c03289f712d6179c85749fd8ed6025a4e4c1a7070126ae4e6850725b608e44bbc1d31965192638a879a858b024430282c50c9208fc1c083b5034e0dfc17e82af00421e5437d872b202e25ce315879e92db1dac4e44649858a2e6c8dd896d0ed619245588a0723761dac9eb875912ee25cc45f8b1a92e7327468d8d75071611c4443819d26fd19263b593d7135619246b089731b0525b616289fd0efa25b4503cbb317c222fc5d1496d93fa0b143be8ab10f0e2e6c4b689779af233246a3838b270525b64fe82c50efa2ac45cd80910eb218144b688bf191a25dc5c287950702225437d819d034e281a4b6cab1193a346c1c5896d0701281e2e4860f13dd27f61628b9b23761df432493d71ac2360c4b98d2e93df18148ed8798939b0dfc182879e8d5714d49c943ab8ed243aa162c9ef012218144689141058a08fc1c0945307660ed40ce837f06d60bf419493fd15624bc4355860f021a281c2e4889110f6155434a8d74858b27343b58ab10ed645041628381033a) (ReplayFast.packedGroup 6 0x448a999c04901514cae37b86849e93112c7a453258c0e0ff42b252f993ee00aa68cc4f11a314bce3b886390f394bc61078380a40b481486052ef924a1d645488fb1067d32be2fc8605037501060208caea44f012c91352e78b56509a950c53725414b6e37a868aa577040408185daa56b18242b552b38a721592957c3051a414ab617b828480f303bc03c52a58d22447a767c4db1d9d4a8e068806ea5331c6c278879ca52f0c1415a526589c210b23d8cf8b07221ec2922c6070ad9490697786569d4f1d6c2fa88c49d4b007403e41c79cb23a940e38ea69acf39447238e5309b6095c1dd84351acd1a565aa8b5716c61a545ae4b55a4822d5434d8b50a4831a5c3508b5aa47300cc036522da65605d40b58eda851f0a3c14583512089488693e82aca41b13a49835207878e1022902d0bf061d12c63ca84b1229603d429451fd8176032429451f189be4f128dcc019237147ae198837aa3b7083c0dc51d58422057a8e2c82b11ed413e177904f1b7546fe4f58d230276302a8dcc0270811429e0fa90a7027946c617483149e5b3cb41a38f50a3471f4c02280bd20d12fce0828bf2a33703ac128519589ce0f24217516b9022456e1b0804f067544fe22f807ca2731a3c987880d11721aa288fd1ad083243ee00680131f2d43d621d913ea0c341842ef85db0d0e0f0ca1a4eaf8dd23aba6c6c74f0ee21b246c6470b89ba1c2a875c6f305bd438e2fc86250bb5060e0c190dd81fe0572868c307051d188e31193490bb142f61bf90d9076142be2d985f52809429630892208f5f1ebc4c0509b899613fa83fc5f1256d41e6015811b067541ce300851d0cad3f661b1877318da404480e902d009e0d6c7ec83b2a0cb04b42b450618ea6176c2ef83d1286940fe2748484a06b04cc90f5027a6661c3c36350258906176280ec361067540461b08338a01f3fa4a054fff80a62f7a5b9c363240920de3178b728b9320dc2e44fe380c20e04082802a9c4b0bac7124fd18da61b5c58c4fa78dc2351a7ccc2a9053a02427b6c20703713d7e07090e28f93015c3e44f4b892200fa791c4cd0aea4c42790c30301993c6e26983bf082d072608281c89dc3080c88f4eaf8cd21b22756c70d0e653a8e38686c8921b17ec4864ea19e5e0d1c7a94e9381b201ba73fc7b900d939ee03280610b16255273cc6c3090d24862f685f1124139a60cf90ac9c470fdc99f4e0b8bda16ac9ce45938ee2019403085410c5e164a1a5c33107220d2a704c70d1e0137e6379831f0e6537d62e686c69be313cc2334dc589121bc499a91a2839b0e340e64dbb85de3db260bc1fd1ebd2a062ff8c168f4717fc3d148698c0e21a253bca8114ed1cf6361873c9b531bd490348918bfe2242137c6f704dd36762fd922c82ff03fc0bf4d9b8f0a4aea2e0c7870b81361602d90789aff02249524d7d80b241ca6bbc1671be113060fb919a897f13043c984be9acf1a4c7e8803a9abf01144224d5d8eb24e4218ec7890bda1d6c1c29222862f0c7418b80cc9a2317e46884d5980a2401c09b4d55843234726a9d1970f3d352e02884069a57124478f4d2181e6418a424c713109134762f585350222155481389049a330c049324d17848e0ed2688c6250cb5192e10e85f10c9534366868dc70dba351a686c6d30dae3522673cead1c46059c76d4ce3808e01fa667cc0f0651331e7a68e0a998705549af4cb982aa163c5e2858c996f051c1ae4cb18ea2042a644c02b023206ac2a28c88995f038c0524cab8cd60fbc3414ca78d161a143358406994b179c9be4ca18e9e0d6a64fc23f233130ae3778669244a30aa64cc5ef12d1324e29d853f038109be336826f0d09322e10381c08a4f19b461040c5817203142934c898292042a641c775289d0c6617182e506320ad263fcb9103dd31f61a9875498f31c446078734858f0a541634c43a7f62f3a619c5e5278530c61f7853d0ad530b637286d919112f3612f8bcc98572efc78d4c27984e35ac2f78d1a984f17b42f98d36984b049480e4c218dde1a1260fcc1f1e7a3a0c15f8f22983f307c15c82c31cfd307e73c82bb1e4130762f6864c982f047c0d681ec912306b44484c118a824b7a5f6c0cb17d9303e17e83010d91300e9128f0098030bf415649d38176274a5f9c20d02b516bea0a85ab0b5e2bfa5f7c0c720c12fb605f832497d7097c1594be9841a04140ac4be18a4e1cd25efc3c300552f761e1933309092f3606582ac979705947538ea11bf12f1e09f8009115105c618f82e482cb05946ff81711d9105960b281671c110a663598298879f0f3c24249b3a5be27dc4d94bc589da10a25e1c21102152efe33486ef1e021b3412f8b949777120c78048d18bfe15240d688d1176f50d42ef48d18bfe23442ed8487035a3fc25dacab1271a35825d8c1a90bb52ebe999848896df1ce45b78732935726ac7574ba99f62047c19d4ba791761ada5d2d3f727dd2e7e083875497331b649474b958d9a1c441564b938d0a19ac336833f1723047c0154b8b809a42f25c2c0c908512dce2a088d096df13942934b6989c6149a5a5c01512612d06183828a965b2cb44ec85b919b52cb62d985ab13b92c3e02d937295e350248328b4b1ad52b9636b942a95c70e441c2823c845306a411481e8957b069408c822903cd2aa60d281e693ef1dd489c49ed8c123e3c01581210acd)) (q (ReplayFast.packedGroup 6 0x7d4a35d35b1c9d51a60b1816b02b238faa33c56f1c8639640ca86470b0a396c26781f90c394f562b7857727a9519622c80d90f6621ac03981751c86496ca31c4cf0c7e0382a30c5851cb53f262678fc8a8bf10c40678e5724b603bc7218de91cb251760ba8072a8b703ac72180ef1cae03b472580771cb21c9c0b68647134a267c39c8793241d51661a38e4ea8ab4c3c2e28e44a8a30044009813f0fbe0a0aa27c85b10ba3fcc82b813f001e0a0a5e3c86f10d61f745e3544d80be03b406641c9a3320722a25c3732143070c0dc4aeb83ee0bb44544365810e0bcc42c414b82960d941b3c1871c99052e0c283671cae052c7274367829e13342658e53232a39521b2c14f0992066c1a98e4f0296395c26693648297390c0a7814b00c2396485080bd01ea03bc725819b07420d941b38af515ce167c2d18aeb1f2a2b82850c14f029601840b18343099239648508de903360d3c1a98e4726ca02bc05a84c90886136c72e80cd060a392412d828120b201ca7dbc3c91f6d511e726834f1c8d493625d924ca88b018c860806b1c8a00b412e8035005612ec72854419c9a50fe1a78e3ea86f08440ad51438ae23962882c26304ba395c266805d056e505c72180df22860b8c3c981ef22094f560b08e3ea20b098c724808704aa0094727837f0766441417981b90f8e4f54720542f89a239728a1c26304ba0b7407682ff228550ae12e833ea85339247228e4b05ba0ae4556542784ca098c724826b017e03ac07780ed1c960b7415c942708ba1a1c33b8aaca84f098c72482b91cb2395c72186470052109c849865d155550761d68e4ca837036c037541781d61044279941708c602040c8c1911c99505e0238fdb1c99038607087270a01504e21d8e58a8230c1427586c31c0e121c24480290ba2385c157510583ee08040fe8e431c7e39041a79104a7f30d3c72648b78d1a394433b8437249222dc35453c58fa639129b2cbf51ca54cc61df83bd1ca6394422e93b4a3e3021c99840d381de034c21885c4a2db43c472640d38e420be426d869301a6434e34984db2112425c20c801300753d7e07082f9087e3b3a252c4a523e1372e2eb90008e071c8434782eb0e0536ee34793c5116b0004005916c8f8b022426587c490231ab472747058156080471f858517e6058c0c280731bd11ab671f926121a5185e9fc8e4c87c34a24724400da82200346dd42178742393a006c68d087a0bbc39184cd001a085c20c400d8e460bbc346843d099a003420e8217a6ca2172006c72305de1a3426680d3077639440098007001a1c8c17780e128220c441c582b70d1a10f4266805d1b92372c3db9097116a01bc14186a90d5a37a472386750dc6011c4088e45057239241f086af0e0a210c43087cf10d63d7c28085ef042e185c2cf92b6a8231a341778723099a00de01b8822a81f110472c540b9c9a50260c493fd9bd24fee2218e58a7f34fdc721910b25ab041496a53f783ee393a96ace4103fa393a850c1891c99355634983bb09b6107a693c09503dd319e37892d488730334424916309c61cd2219c4331c5a10fc7bd4433886610e471b4b2d8f0a319a578caf1165a50442dd85b513e129b6027813693cf279c5368d271a2632146aa8c569ac716cc2dc8d62a12715fc2c190449d9b3c5c702816f1d8d399606b90929cc30a5c85080fc857f12ac3ca42bb85760afc15c8e648577398415d8ecca7e3161c3aa4bb18bfe2ec29f7c5371f0d319e3c3878918cd3ad67558eb49d7b4fbc75e84991cad4fbe24e84911ca94fb61ba829a9d7f036c75f909aa7cf05ac0a053e589de2d04014842ea7c707d42ba8140a7bf1334323843b0a014f6e00e8428a7b318ac8b153d5a10a0a5a9e8c05308194a460689290a79f124484d86b3279721b44318472a137124484d53c585f21f129e1c14502154eee107810aa7730824103810aa1970bcc865525185ea494213ec38d0be209f29dbc1b5070108c6118865c8cab195482e51ef846219624cac20f0b9e06f24c5c9951315171e29a91ef0b8d28ae2f685f1144926564ca821f0436287a4cacaeb043228aa4c5c99f132a08744c54c0f8dce303c3888732a76b011c03e53b3a44a10129d7c5f50bee3452443c6d7110d49fe3028239241d3a060468e80a11b0e14198839124fd1ca63b08728844b17bc11248a58c9a42344524f8b8a6616642aa4579993615e47c541c78dde48da01cc039038d4e7e2178462a6af180490843a7870a0e9a974c12d26ad3e1e23886d71f0e171a18ec3dd06392e9e3ac92e890330a548c542c7858e0a545d388189d3f1b7c74f539da11e3e2a9c9c5f107121e2410e93b48cef391433b8e50a3e71bd48f951db8dea1a0a8d4c7850dae17dc4624c65804e151c8d491db0bb1292e53e85ed151929265258c650be22922525c5eb0bca292a9c8c02b036e0e029c6c2e301ce028a9c3c62f22214e0e19c833b009e4d229c0c38f0be223129bfc7930e614df680183b69f6703ac7d9537ba1fe024294fc317253d4de611f865889671ecc03540e388d211ac07184b3234d4dce31b9162a6df148c121536b9aca16e44fa4a0b8b5616cc50553678b5616cc50653619a321cc24ffc5b313fd4d76290873881c703a4071846a8487090c32f504f81c2413a9a4c2a3055609ea99ac20707013bbe77793cc858f0e1c16351238036) (q (ReplayFast.packedGroup 6 0x1ec21882571cae02ec72c93b5088e39420a6c07b04ae115c72b407b9cb250ac72382571cae01ec2678e5b1c9e084471f83470416390c107924f030a394c2658e550792134472e80df0c8e05b48c390a70fc6053443a871d0a06123c2c8863121e5053605d80c7073e0e841968e4a80f7095c72b807b01bf036c06f948a80f7061472982571cae20446f489c71c8601ec22e8e511cb2191c35481851ca6095c72b942b1c8e016c0f8814d232a15bc45c80b71152226c43584fd091e16442df86310c36396a0a6c2571cae50ac723805b03e2031c72a8ebd077a13f4437886d10d6214c43188a91e9611cc17882eb1c8a1abc7248e4b04be0b3c157407b938e390c0c28e532856391c06480bb085210b4914801d0ade395403d808902c6053471f8d851c9d204640888b9a856222ea4b8e4690233964a3c8e3300022042354c0891caa4bcc8ca45bd80da001c20c418584ae395c26681851c7e0834720808503e250ac723805b0412390c06f8e4f05ee02dc44d82111cb639642b88f60830b061472c44618d22391a0c2c2571cae1334a158e470aea11847218185040e37a47208e4f01b623c2230c57504ae395c21d84cd01be191c0b68f570fc6217c43a888b083a4f7c34d85bc84af41b472588dd1bd2271c721942b1c8e02ec3548e5908c21f8c12b8e3f11723d5c729845f23fa51543968e5c9eaf05b4a158e4728b24f8a45cc8dd1bd250ac72380bb0d223ef4729801d227d095e8368e4b11ba37a472686a92856391c05d914d0312393c722906905ee095c00e8fbd05051aa672c880d08c3217c23088dd1bd250ac72380bb1f7e01f4354801d1f791aa646e8de920da392c42f84611f9a22e47288677089a1aa438e91fc88c323746f4942b1c8e10c422f84611cb2394c72886911c3e15c42ba8f571cb541b646e8de9138e390ca158e4703e20bac06e906d0862117c2308e591ca6394434883bb223e4fb426c880d1cb6217c108841b0aea38fa7dec6911f7a394a836c8dd1bd202ec7df85c51ca219dc8fe941920d947f646e8de9017601f400e80190b8a3efc33b8e51018247f48f9906d9602113472c4f57842238fa46ed42b1c8e237406b8e430412081c71f8e411c9e0d1ca3c906d1eae3fcc00287b9290d237646e942b1c8e07c4a498e530d22111488f949785ee393aa4ad05b00e5524ea3c94931caa022446e8e331cb11ec61c287b09c6750ac7238e331cb6116403987b71ed33da47275493a856391c46e81f1245210c422d8e51006a524472e881105e20bac7248e4b0d86465a408d4792856391c02d81f1209a0214720820d1021524617c8dba91bb02bc7198e5b09b213547298e5511ba10c491448dda92239740578e331cb6136472988dd0f6651e40394e33a856391c0f88211041638fc7198e4ea92302bc05a942b1c8e07c426e8e5b042220429f6c0b52856391c34884d9050a396c10894591c7d237640780af2856391c0f88e4f11ba396c108820b1c7e38ce7198e4291bb02bc05a942b1c8e07c4064860f09aa39541e491950d5a0834720926d11ba1abc724825b27d9520622b9480a91f1e4c39c548d81ba0364a45ce43138e37a2a44c0d92181521e035807101b611442228e571ca23f04729506d8412081c71f906d1c8152164e38e43290705b472c5481899e1f22a15d42b28f951fe1948e4aa8fb031c145547b9136216aa3cd4771c860824930547782ea3962a3ac577083915ce2b98e58a40b37a472783a105da035c3e98e45240a0ae47a350539f12021c724439b81ae0e84829839aa8e70b3c19454179f82394291cce3f227315d472c50f389de10ba872c2e92472392a84cc2ed05f6392c72e80f509ca43527a3cf891c91398607890f2916f39441dd88b6938f3934878833e87c7117c7528fbc83230d1c86d880d10be15d470f41859c8e03ac0c28e5d07c6392c0c89003010241a47228431008e19dc89c8e590e3e359c22f8e5687c706441f18e530e4203ac04091150862117472286772271061672380eb030a392c1f18e531e8e39240c88081222a117422f8e450cee0b7472b82b928521c9c34586ef15650f8e0c88e59282e395c7df8e510776110434882eb01d641a488a802d1c8a19dc12b83e2830b391c4e38e61075a0612730c9c70686396402f8d191cb60c04075832d20361cb415b8e57282e394c2778f47289a43cc7248e4f040e38fc12d8e410ae639824e3ce5900be346472d830101d6439471f8573283a0cb480d872d056e395ca0b8e5309de3d1ca268e491c9e081c12d83471cc239020c2c3570412061484c8019138e056a8b6c43108a210a41e08e509e8f13bc075805f060a393c06690f305ee082c1038e3f1cb60d1c9278f470fc2415c8b6825705013d1e7a38e58a8e300749d4516da2da3912a36c37503450a1e1008059068e4ca442c9091212e003c14353298012002c99440fd85ce0bfc7238e4f04b60d1c14387df01f948e60768de901e2390c07a8e57019e02f4a368e47247251bc1455239819e03b46f480f11c8651b472380bd2472394ca38828aa47303c472180ed1bd205ac0fa805701ea395c067843f24721edc1b28e4ea8e3033c0768de901ea395c0788e4328da391c014816b03ea02fc214842f086215bc8498e592472396c32387b311321872a37c4cb099a133c72a8e531cb6424c8ca546d82d6) (ReplayFast.packedGroup 6 0x3fcc00087b910d90d263ee8ef302850d16848829b86860a3214bd19d1bd107fe930807282931fc484b825b016f0d1c140403b911603e40138105020e390404280b725aa00ec72e8301060a0c1c7258e4f1c92391ca46837500b6052472988291cb625d472a81ff09aa419a0a4c0b7007639741838e4702920c14724825b11161a441414149816e00ec72e83071c8e016c0828e411c9e0c14724837504b60c04725948d25aa032c042888b01f2009c4029097210a1fbc42c829b0346134c357829680770d1440280b70292392c17f8e4705fa392412d83490076394a1a4c0b7020a1bf40658027085e40148884345820a390405b81491c96393c17e8e4906ea0bfc723825b25aa032c44580f9004e42143f7829b03461abc35982978b7e123472a41498292391c7268025069e0a320a4d48d25aa041472080851116052472d84dd068a37a44e38e4300b652343e6882b052e393a1a2d2d52922116472c4149902a016ca4692d5020a3904042888b0f9a20ac72781491bd2271c72182978e4223da0a4d2d500b6041472080851116216405b80cb004e052472993fb21a505262c2842e816f393c66a8e4700b604147208085111603e401281fd029216f405b87f3052e132427784f109d61f3c7298e5b1caa21942e181ff077e0dd43e38474852f007c03d80cd016e1fcc0a485bd020a39040fe8cd51c8e041c07c8027004a35542c382971caa361498a8fe91c9216fca364297804e05242c385bd020a3904042888b03fa3354723805b020e007c03d80cd1aaa1f3440b80b7107e1fcc07c80251b921b0498a8e490f2e096c1ba8f79182e0a5c3aa87cb03460e3c1a483450cc21b642e046c180b61abc3cb87550d8222fa2c3c1490b7a04147208085111607f466a8e4700b6009c083801f00f603346aa87cf10ca02dc3f980f9004a396c7198e550b8607fc1ba8e49262a1b04357875508ea0efc729858721e538ce7208d85091a121c2fe85da9b0b016c35786c3117f22fc7244d559aaa396c26c84d51ca639544bad0f312ea4fc26aac8291ca6133472b8d5509a639526aace330a361c34a1a48298b0a43ca05bc1490b7a041472081fd19aa391c02d80851116009c00f807b0f7202dc26480cd1b0a396c41484cd0996394c72a8585232920a6013810702921ee40828e4103fa02144458cd51c8e016c2de80b7003e01ec26480cd1b0a396c4148e5724b643a47218e4b07420c5438e8d551ca6134c72a8e338e361afe35f87970ea9361626784d91ca63556a2f93088b7b007c03d80cf01be03342728e56829304147208cd51c8e007c03d8e5d0292033c06f80cd1cae138427184df1ca6396c72a85c3228616f23e3c6af262a39222ded27128f6187a0a4ce5d020a39040fe8cd51c8e016c042888b102a02dc42c889b211216f42b781490f8e394c6aa8f451ca210c467193fc8f8f15bc0828e4103fa009c00f807b0b0a396c72c861f1ec216fc2e18e571caa459c28285908b7b04147208085111607f466a8e4700b620543e6889d0b7a396c347888b0e161abc3e345bd902a009c8b08e531c9a3354723869300b604147208085111607f442c87b7211236148ea8163031250242de8de89b0b33547238693020a3904042888b03fa0d0c7c24815820a137426d84d71cb6394c72a900523291f1e0828e4103fa3354723805b1116009498a8e4904b60dd43e3829b0d6639548f88105004e007c03d84c909ba134426d84871cb6395c7298505200a44aa3e3c085111603e440a90850fe61f1c0d184db09ae16fc72990011ca933569fc8025052131f60a18ff51e35222e173888b178f00941454aeb8f321d3c363497589d61afc93648f1840a393a30ccde908aa18fc06f8073099e037c3d987bd113221d427e848f0b2216fc30c48dd89a213cc72a8ebd0d521acc1de93ca91730804727439b9c8607d41a18e4b00f6019c0b580f71c9e42641cd422382d607d407c8003249e428411148b784021edc02c80df06ca39243d9800911520bdc9448e4685f7080402c80df02d6214c45b87b30f6e1f649f3813d0ade002417d8e5d27ca394c26683e186ca0f8245bc0df10db115c036485380664a1472242fb89a20bec42c4811a89a119a2c1c85f1ca2191c06f807b0a06394c02e84cd27be3c8c98890f50e3a1c8c71f856f0ae2123c72e8e5b25d6381c7248e4f010e07dc1d08aeb0ffa089c0b1815b23aa39340838c7c8a0710c432385031cb6133c0704503879210c432380df0e4e038428184d1091e397497585910ba643cc2c187548d53037c2798e551d7a132c27e461b89de01ec220c301289910b6180906285e32034835885f0f66106400380708533232c726425785ea0a6201fc03f1cb1037604382b91f4900fe07784e3007e394c4e38e4300be01ec22080cd04ae392c06e82f1060e0c147278e471c9207dc1d086911006202484b8801104e089c8d8863d0e3a14b2178ce4b01de394c72e87211f7e171445b425789c603bc03d8e5321aa391c3488b02807f2f141e48e55078239441dc82571cae12fc75e84cb1cae112406f89c71c8639643238cd109fa21bc429803f1c8a3f34725872719aa523c32f4257978a03bc75241f189a207c20c2c07b05ce0bbc0c241f183ea016406f86470e3e114c5e38500830b5134725416d868e25d4956414da0ae380a03dc14d1bd2)))) (q (q (ReplayFast.packedGroup 6 0x391c72783470602397434782fd1c92200c83587b310123fcc06f8e57015605b409e856f000601c4218845111f63942143c07b019e037c72b948d1c9610b472e88e5019a394c26f8287077e3952179c0571f121f4c7248e45010e0bcc019904c868b1bb4172429b83823902143c4452491085e03d80631e4239243d98861019a43541838e4b1cba1c8426b925083e307e493541a388b6394401a843109c2019403d80cd11ca14140678e4b260601bc35787b310c21c0a0bac6410742089a0a6c07b00ca137472e81171c9602bc22d8e51006a10c403787b9100202cc72c8d211c8605d43208217044d050e07c8e5b1c8637a40b581391cb20654320899e822f03d421640f99c8637a40b580f91c9e02bc059806301fb4d6c72340f980f603e418090e881f3390c6f48e4b01fa132403d80cd01f2391c1cd8de901fa05ac90240fd860e391c07cc8d71c9d00ee01381f11ca603f472081090076132426d84d909a6397472d8e550bae1afc246403b81fa390401d8e3f111603e400f807b0536396c1f08143029a39740d184f1019a0a1c72b925b21ee03bc7218e4b1bd205ac08b4287868a0a1c721434583e2394ca09814d1cba0a6c72d89c71bd200ec71f888b00b20f840a18365034622e442842878286053472e81a30536396c1b283e1007638fc44580f903ea105a0a6c1430536396c1f0803b1c7e0d147238365111607c41438e5282870f841a28e4703e2394c01d8e3f1116050c2b982871cb9050e06583e1068a391c0f88e53007638fc07c80ab01be523472b8e4b06920c0417e81431cba39243f08693029915ce1f083451c8e00ec71f888b01f20c147278e4904020d1c86f42878d260a1c7274345807638fc0f88e5322722f1c17f8e4b291a00ec71f8e4f04020c0c7248087111603e4012834487c307c4729803b24710d9600f807b019e037c06684e31cad0a6e14d8e47004a160c72783e103e2394c07c803b1c7e15cc77087dd0536391c1018059004a0d94724830305221dcc1ad43e183e2394c07c803b1c7e15cc77087dd0536391c101805907c203f47208109291a392c2c3c2ff051d15ce14d8e4706860094146429b807638fca2c829b1c9607c472985731cba1a4c2c3803b1c7e080c2bb888b01f2170c99490908b0f07c4729803b1c7e03e417e8e491c9e0d1c2c38ee08ae70a6c725803b1c7e080c0f88e530aee222c07c83010b7a15cc0d1c0fd1c82009c0128087011239240d18e548ae751648484417a90641da0a4c69302910a6ea46803b1c7e080c0f88e530aee222c0fdc6910291068e27586c3056a06dc2464149a35a43ec20f40fd829203f472e829b1c8e00ec71f81fb010a07c4729888b01f2007c03d83010b7a068c066944d01e203d46f48e431cae05ac26694591af9068e07e8e5d007638fc0fd808503e2394c02c888b099213ac27884e50f9e395472d8e5710be0efc2bb9413082d052601d8e3f0536391ca2c8e4b1c9e0524a46829b1c8e15cc0f88e53007638fc00f807b099213340668e5701de496c6f488d71c850526a4680fd1cba0a6c723803b1c7e07ec0f88e53111603e401380cb060a393c724834706ea05242b981a309a616fc72a8719091903f614d8e47007638fc07e8e4b291a1aa207ec7c303e2394c14d8e470d2600ec71f82fd1c9244e407e47c383e2394c14d8e470d2600ec71f87c328b2170a3e1c03b1c7e0a6c72386a9a8b207c472984db007638fc0fd888b010a0a6c72386931f09170e0f88e53007638fc07c801f00f6033c06f80cd1cae138c26f8e5b11da395214dc0250536160ea4687c31c950a6e2c18025053615ca2c1c1f11ca600ec71f801f004a01ec26484db09b2133472e8e5b1cae0c1c69090e905220334077839b1bd115ce0f88e53007638fc04281fb01f2222c89c90908a07138472b4349807638fc03d858283e300ec71f80f9004e15cc21784290ade07c472b845f1bd249841a480b3015e04fc82d87ca869307c472b8573069200ec71f807b0a06392c2c1c0f51c9e43541a38e468a07009c2b9842903e2395c22f8de9007638fca4688b90b0507c601d8e3f1172009c2b9842f007607c46f4926101be10a4218856f1c7e03e4a4a813e83e3009c2b9842f1cb210a4218856f007638fc44580f9138e1174a428e431ca207d432381f1027e39743f1861b10ea392c28186a88b07009c2b98429086210bc2b7803b1c7e222c07c8583027e41dc7f980011cfd160e01d92608ae70d241a1803b1c7e0094065829128b2391a1a4c03b1c7e222c07c8349099213b427384e11cb6395472b82030112037c2b990908693009c214803b0862170c7f987b90b0637a41a48e470f8e392c93087cc8fbf467472847cda91a01ca3e5c45b24c242e472847c7804a1f0a1a4c5831bd2170c7f987b90fc2415c218888b0d821f1c72580af0691160e2e187e310ea10c44e3845f08ba390c72b8e511cb2191c35485831c960d2430d942e8f8f10c444586618cc201ba360ce930cc3001414045c39c9e00ec71f80f9040204f4a4285c1a4c237a223ac8b51f090d2601d8e3f00b2222c07c802708ea0c0417f82fd1cba391c7278e490402021c1a4885901be395c214868f1c06415c22f87e11bd249848c345878fbe380a23ac03b1c7e222c07c801f00f60334472944d019e03c472b8de91c8605ac0fa813d1afa) (ReplayFast.packedGroup 6 0x216c844880110de089c27e81631d56011c834405b807e394c01b8e5d138e390c02f807b060e4a245a0927727ee392400d8e4500b60334834807d09ca058c2188e57220a017438e872728fd01764e38e43006e39742728e5709e2396c32180df0992021c01f8e5300ba14047e4887105d220047258227073e2fb202dc087007e394c02e80cf01da03bc7258e5705d20ae426688ac807f00dc72e861b1c9600fc0778e570e4e271c7218441006e397430d8e4b007e03bc72b8727291a13bc4e38e4300b610a4879843128b623e40e4d4611c7d034e015805b87820f247288e550892426a01fc0371cba13bc02f807b019a271c72180371cba393c0fb83051c92021c30d8e4b060e391c02d82e7291a00fc72b872711ee209c41190971152436c26584cf068e395472d8e3f079220a201bc05f007600dc347868d1c8e394c9448e49007e395c06f84d10e3e0724722804504ba49dc01580bd07720f041e480d31ca2395421893ce839300dc3468e530d1e391c0e480bd284e0a2a0e4c0370d1a394c01f8e570e3e134406f868f1c8e4a2472482f5138e390c03d80d3086211747288e590c8e140446e887309ce20ac86a8e4b030b0ae418840d380fa491c9ed403f81de0f8a01bc037030a395c7df8e59039200fc6b38e44807f061472b80371ca6136c7df8e51086e0eec20c885d20ae00fc0e48e4701de017c03d80d31c9609544018e4884ab436417e82cf0a1a0ca20e4c93f007e00dc72984db030a395c7df8e51086e0eec20c885f01de01744e38e4300f64a2472482f527ee1f3ca468e4b21aa0bfc942850d0516072413783288393061472b8fbf0cee391401f80371ca6136c72884370776106442b908501de01ec724942904b2435417f84df0a1a395419482b704ad00fe0c28e57006e394c7df8e51086e396426d83bb0832216c44d80ef138e390c0408163007e396c0fc857122c9061672c893f006e394c21e871f01be136c02e89c71c864f7c43788752112106420e83bf0ade15c42ba8e551cb638fc0e484e9030a1f3a01bc6fd006e138472b871f138e390c2768e5b09c2395c3218b5b16924dfc32d403780f6095472380371c9603b486a4037938e390c01b8e5b1c9e07dc1d0845f1cae13442de445f81de117c0408163007d16f639083090dfa395c39b89451282413a01bc721030a271c7218e4f09ba00dc47b4255830a271c72185bd1cb607e472785bf1c965234390825511ed16fe2de8e5b138e390c0fc84dd030a017c03d80ed21b2392440191f11012203406f889b1086395c384870b08be1c74359852d1caa18f48bc8fb68b7b271c72193f7030a271c72185bf1c96523439085bd04ab016c02f803b104e208c84b91ab05064c3c72a82551c8a0f24022802a8b7f061402f807b01da436472488031c9e202441f889b0b7e0d1c7268e3f03120a6a2dfc803101220fc402886301da00ec03d8807073a39041b981c10b7e175c72a84d7266223ca1aac355037116f647b8e4e8b070bac266843d0d2203844379089212e44da220ce4f238a21ca0f9c4eb08810726721807b03f207cc72d8e4109d207242eb863a8ae7271c72186471cb10d267298e4705d6037c264800d1cba13ac2788e551cb6504c952803b00f607e41018e431c7e271c8a18de91e36217442f90570f7a01cc33081630691037672e84f11cb6017406f84c904ba098c7228e4905d223c439380dc88c3392c393948d09de139c72e8e55051609741318e4524b23922216c3971cb6133c06f92851c8a00cc21684ef1cba115c38f806f0f7a21d4280863f1cb110b61f0807b13790e5e03d84ed072e396422a84ed1c9610b4217856f0b0a424c71f92610f9a1ecc3ec828d068622e40a0442d9cb2115406f802907720f041e48e511caa132c9448b411c92397439193ce882f01ec1cbc3e121a90d561b983968447105c9fb83431c96523401d807b1c9e0e841aa8e4d069e0d4471f944504464a1a1aac41727ee0d0ca46803b06e60e5c41e88410f6e4204a2283551c7d105e0b5944087c339dc0788e4301ea395c17dce4d06860d3c71f82fb1c9d0bce05e92771c8a1eec415803b1c9e0f8471f834f11960bcc0fb8e4287c31ecc72780bd24ee39143dd882b0fb202fc10082f306860d440a0856f0aea4d92179c0cf017a0bcc1488f8928de392492d8e0d1c850e6e01980cf00dd0d96175948d007601ec3db909700e61b040b1926106930d0c0ac42f19c7e080435640af8cd21a22056c5290c0614b2055c0d71c860d9ca468e4b01be395c03d806702da23947298445019e01842168e5d0d1a035c7218e6105e225b47ca89de80e3523472580df1cae01ec033816d11ca394c71f913924c238fca468e4b01be395c03d806702da23947298445015e02ac05680711cb643a40318e470d225144a27841880e3498471f948d1c96037c72b807b00ce05b44728e53088a02bc038828728ea018c2304071888a216c42f8ff30f7a078c001807085e3523472580d7283a390a0b6cde9291a392c057803b00f60c0417f82fd1cba391c724868f1006203442f816d1ca611147a282f10ade058c0ad926082db37a4a468e4b05fe391c1808e5d0d1e0bf472488031012226c41f8e4f01ae390c0b68367053700ec03d815b02b215bc2c283431cb64c0430f880706e616fc14d416d9c7e4984a468e4b05fe)) (q (ReplayFast.packedGroup 6 0x1c120bac18502ea395472e802d1ca6016c0018e4705d600dc6f4948d00ae1c843478d7f0343393c10082051c7e44cc72d41859cba02ac02d80031c8e0bac01b8de908620d9446387210d1e1c220bace5d015600b4729805b0006391c17580371bd252347279195245210c41788dbb0b0a081472d40ab80b6000c72382eb006e37a4a4680ab02930bc472740ab805a394c03280371bd2016c0018e47007601ec055815902b60d0c2c28e5b099e137426a8e571cba395483d83051c92436c83587b301bb4674a0b40ab816600b472980371bd2016c0018e47291a00ec03d8163029605842c28e591cb611641b28e4f0ffe39340c381751c8500b601d807b015602cc06e802d0ade056c0a58160815700dc6f4805b291a000c72382eb0d2202aa016c0dd00c20524269802d1ca9052602d80031c8e0baca4681fa805b00b472b80371bd201ec83d93fb00b6000c72382eb006e37a4a468ecf1cba0c143488e4910062034835885f0f66106c0038e9281bb38fc02d80031c8e0bac01b8de9291a015c06e8e5d0d26136c0a4893f1f2e3e144548005027612ca06ece3f005a395c02d80031c8e0bac01b8de9291a0c2403d8691088a24fc71287a911fa395472d80f901ba3924401906b0f6607fa06ed2af1c0e1b0c011896f1e8650d2016c41100b6000c72382eb006e37a4a46807b1ebe0d2421f84cd1cba00b47248305019a018471f88b91202015c45488590f9221443d99097000a01cc09d8280805b393c0018e4704b6021c26680371bd210fc02d82eb291a015c01d807b005a22a442c88510f66425c2b780730502058c1a3815b1c7d00b626680371bd210fc02d80031c8e0baca46803b00f6080471f800d0502203483587b31d2601cc003816302b615bc8b7400d840238fc1a186168007003400183071cba016c06e8e570e460c2401b8de90e6e115c583400d80060c1c72e805b01ba395c39184d1060639240438e4f05ce018ca4680371bd210c40c28e4504ba0034729802d01a70e5c72d402d806e37a402b803b040a5204454802d10d6034a06ec00300b603741838e5d0e420b9c1838e5d0606392472782170862523401b8de90076068492a87b3104601cc47b8e4d1c86232c93041a185ce0c1c72e83031c92393c10b80371bd2523426d84d709ba394c72a8e5b08b639448ce87b30f7620ac47b83151c860e7c79281c3034239046e592fb1d5e144c9968694842f00dc6f4948d0862021c02b803b0d5e1acc72a84a51ca200d403787b30f7620ac390831111ee0c5415b82951c9a390c1cf88cb1c7e080445484db09ba394c72d93030ca63c94289809115b90616043805700660ae412c806f0f661eec407882b249642ac0c2830f07261c0445440dd80060c0c72483071cba016ca4680371bd21c8406e8e4522fe061435786b3104e39543db84a50fbd037600183071cba00dc6f480630076097406e8fff1ca211449148b030d1a394a06ec25d00b600dc6f48003060639241838e5d0196018c01d8e550d66085c8ce8e5100a600ac1e083c71ca61b3c2228b048007018c03d80031cae41ec72a825501ba394a12ac0031cae018c03d90ec81bb000c72b806300f603748738e5a81bb000c72b806300b600dc6f4807b019a139472e868d05de23c43d4400380c6016c18480371bd201ec22b80cd08c2394c0068e5d01ba13c427582911cb639541a188f1288215dc63e8f1b0006217c3de80de830b0ba40c2405b80b6392a113c529015a3f4a0f9c2fd28e5064617e931e82db0bec72140df887e506a038c4f308963af475f83bd28361bfc3d9884f08e50176a348e4280b700dc6f4803b00f6016c02e8e47082e4a1406f8e45006601c4729868d088a397403784eb09e21ecc72a8e5b10aa3c6c7268577287e4f52038c2ff006e37a4216850280bb016c03d868f0d22397472983011e61016e02d80371bd2018c723806100e2393c17b82f080b700dc6f4807b00b6391c20b82ff250a391406f805d1ca623942168e5681bf00dc6f4803b01ae01c414c8e4280bb00dc6f484450066132401d807b0f5a01bc72a87b309d2215472d841d28ea51049ea405b80b6397401b8de900f60be402e90d9019a39240b688031c9e2024835883f11361ecc06f8e5309b602aa06fc0371bd245b401b8de900e6058c14d926080bb0be401b8de900f6032c264805d0156394c47284ed09ce395c72d8e5508ae23c43e240ab888a1e9202ec0371bd200ec03d8071050e02ac42e816320ae44d40ac405b806e37a403d81170602395c06680df099213bc27584f11ca6395472d90cf011242243d680331c8a4a147b48e46808f0974926403f85da393a01bc03f1ca6016c723803701da03bc7258e570ae6160a01bc03f1ca6016c7238691006e39744e38e4300be01ec023805d1c96045c18081f31cae033472a84cd087a13c41df8e5b08323f2c47c405d9c8e00fc01b8e5d00be01ec02e80cd09ca0d2472b405d807e394c34880371cba271c72183051c92393c4018ffd11ed011e01f8e5300b6391c34880371cba271c721805f007601ec38e80471c961c9c72b84e51f7e03347288305086e39247278803074239644068aef0322217c1d78e3f1c3e062489d4047807e394c01b8e5d138e390c02f807b022e0c040f9832d1cae033472a839f01be133421e84f1077e396c20c81f90c86) (q (ReplayFast.packedGroup 6 0xc06790c10f7620ac0168e491c1a393a016c00f1f11004e00080b3000a38fc00180cf006e37a407a80f11cae390c006816b28d6391a007c0010686003c72380b3000a38fc00180cf006e37a4930880a801f000c01b8de9001a395c92d80f50446390a006c00b1ca600dc6f484cf01a5002e0028e3f000600dc26684db09b2395c92d80099cba03e472d4001800a38fc00180cf006e37a472782010002392c0788e4302d6003407e40018006033c01b8de900ae001471f8e4f0402002442c90970fba22a43fe87b3000202fc0058e51001a391c1a3935b0d8202dc0098069001e037c97a8e530ade446a006c001006e37a400680331c8a097400180bd0521003600080051c7e393c10080371bd2015c00180cf001222a43d9803b00f64134a348e43005a496a005c0371bd200d400180cf006e37a401d807b01ba01ac92d805c801300040028e3f1c9e002472383471255002682980019c9e001c723800b0002394401d80871c92098c0448e55000602e47ff8e4500120d0c0028e3f0402033c01b8de924c20032016c0371bd2000c067912c801b04f482d90c08003002c00480010686001471f82010006033c01b8de9001a392c07a80f11cae390c225816b250e01b2006c00b010a39040448e55010e39240048343000a38fc1008003006e37a401d807b001a496c721816b074204f485487e1038621041aa400d86120d0c0028e3f0006033c05f80371bd213cc22580f7001a1f6409e81631c9a0d4401687bb0f7a20ac43a872701c20c5427f83110c7a0e7c24782b7049a3aec77191bb0d8a0f3c3aa402d806e0a5a006c0371bd21ecc8ce400b8686001471f82010006033c01b8de900ae22a442c87b30ffa1f74009800b001a1f7c7254013800a38fc1008003019e00dc6f48057007601ec72b925b01ea390c725905507421304720944b1cc900360028e3f040200dc6f48003019e02e401d8e4d06a2011c722803308ae1f22005c003006e37a4078816c800f001471f8e4f0402000c06780371bd24d6c00280370b81001600180371bd2001c0788e4328ee003472380050686002c41d8003000e03c4721801306e6393c0fb82f70739004e0068e47001641ac002834321b63924003925f1c8a249c727400da7f200160038003006e37a400283e11c8d0016001800701e2390c002800d1ca6161407a8e571cb2191c67e8b490006001c0788e4301ea395c002800d1ca63964323858519fa396c005856f019e00dc6f480570c3239540f8827f1581003600588550006001c07a8e57000a15bc01b8de9087e1334348841c80171ecc001800701e2390c07a8e57019e00dc6f48e5908aa5172003c005000600dc6f48e4b000e394c2c28e591cb6519472c80371bd2002c22a800d1cad002e00280071ca6161472d8e59006e37a4725800b1c8e0d94437800d28c6395a006c899000a001c72985851cb63964725800b1c8e0bac01b8de90ade000c06780bd00ae03cc72181f90c8207c472a861d029a48a2003ce4b0016391c17580050ade001c3d9885520d6503c34882830026106a003c0371bd2000c067803b00f6001c0ac8163281601ca003c0371bd2392c0058e47000a15bc00180cf017200ec1a18775000e396c2c08e5908860e6c0378e45006a3fb49268e50800f0bac01b8de90006136400681f91c86496ca0980df0d82001c8b7880c801b000c06781fa801700ec03d800b27f20562005c005029e058c7258003019e02f401b8de91c9a1f4c72c8e4505e64302002c03b00f60584a2380051ca61a440058e4b05d600dc6f480051ca600ec03d816102b6052c00180cf28161e92005ce4f000a394c01d807b02c2056c0a583430016391c3488003019e00dc6f482f701e2390c0fb80f51cae10fc23a400b807601ec9fc8160800b00ec03d816102b6000c05f8037000a496c0054005807601ec0b0815b000602fc01b80051c9603c4005c19b06a62fd2002c03709e600ec03d815b00060c241b380f6800700b4729800b000613b44788e5a8007002c00188b91c7d000e0ba800d1cae02ac0168e5300ca016c0018e4705d600dc6f4803b00f605840ad834302c606143d9906b21b60a041428e49000a465488d80cd1caa394418280711cb906160ba800d1cae00b472980371bd2016ca4680dd00e6394421883c1084d05d6727800b005a394c10082050391002e0068e57015600b4729805b0006391c17580371bd2523401d807b02ea394401a844b01ba1f243d98089001641ac44c8e55232a0a041a18e4f068e393471f81592216519a0bac1851c9202ac0168e5300ca016c0018e4705d600dc6f4948d00ae01ec1e0817510b2022472a84e7019a0c1472e80031c8e1a3c49f4175805a394c0ba842902ea00b4729842b0ade016c0018e4705d6523401b8de900ae02ac0168e5309ce395404487cf113e003472b84ed1cb63d8472c4185801a395c055802d1ca6016c0018e4705d600dc6f4948d00ae021c93c8859113a1edc06e8e51078205d491493091caa397435987230e0d05d601b8de900b6000c723843106c9037601a844b28350036055802d1ca6019402d80031c8e0bac01b8de9291a015c03d84e102ea03341828e49010e003442c87b701b900360ba802d1ca60194270807b019a393c1828e490006391c0d0820503fa07dc00684311cb6390472190db20b2) (ReplayFast.packedGroup 6 0x16610d85b90f121d5c0cf8905050a1fdc3fa87fb11c61f9c446908f115640ac02c817d208619343a187450e4a115c06d86150c26172c1bd837d0112124c865461b81d6171230cc02b0ce24b8230bc3910b811726145928905fe0b7213bc2770d05171e3a981550215170e5e2935e84ef479413b868a8b8317d40cf85350b9247aa2dfd241049219622d4c5f12695128e1c891ea85e33a9c451875b07ae13d42d482f10c9a072c25145bd89f609f22c8c5170e7116362a0862f1bfa1dc48c7858c8b0718bca164573931a293c10f8a5e8a5f193481990208a0718dc92e45019f023e0c74c8e3b09ff125494842ed85da177a095c6072289034e30884f501a5047608e812b005513f630191a0885b455c21644ef8bce171a276c47918c9139e2f492a083eb07d473244dd8416457a26dc5f90c45135e373902688bf009422f44d58dea253a04bc675012d099e33a826689a7031c4b144d18df240a2267c2d32075133618f90ea899700bc95144c98dce3a8a0b8c6f302e113162fd91de84b3077c12c426383a6098a260c6e922a112de3b89372841b083482844b38b36221224fc05f1abd12363ad91b688ef1d6c3d344758f0e1cea239c6e717290c663798318839f0e2c0e7446180ce35da22fc01911a10b2e2f982ca88bb1b9c63c4131826211da114c5ff045111562f38ae4889f18d49ba44478d4a4b2a221c6d711a5050e2eb81428877013c42244358c06197a219c75106b903460688433088610ec21a8e2a81a3034422a844f088e38ba22acf7508aa38a2068c0d11eed116e3a78254888b180c37a851107e612f2220c4410436087c52a4441931e27421d3c789074d09f610e827c887f181c7e9443d8c5e17ec700930323bd10de3799174885b3eb4048441f8ea21e742ea8380883b04ec77a441b85164a14336868488330c8c20bc6ef26b91046297898087c718cc8b143e18c124aca04ac077012a03da1eac46d223611aa1e8c53b205d0f2609583f90ad10d36198834c877f1d6c8f643bd8ee647a41c043bb8bd6067c50343b98c0a4de213fc5f502223ac47c541418c06220206fc3dd0a6604447d740d181be3df2041c53b272e448202bd2410a52195a008c0d1005e01ac3d987d910aa020c02b820309b2078c2bb904d0022050413f841e87430d8c83c812906750e7606686330e2e0e743c98aea873b17643a887a0873718c45d842cd871e02342fb8f9f05990e5e3b9835887271b949c0437987e64cfa098c3790b4604c21bcc3790b4e16cc66c437993b216644ed4367a6c21ce215dc97d1742336c4f885a51a99022e04582bb1cc50d962c780ff10fd0d561b5833886a3067c1c48219072224148e691ea8693157c3ca434385ee1e720cdc125033505ee31791f8815f1ba4057405980b2015c0bd4311a02e0ed2187c72b0f290c0e33187650e990bee979884885f30fcc96d42f787660ec468c879a85eb0bd451c8385146d0bd61c58387148d0bce1c7838916f90bc63ad922285db06e40df820f0bb10ba67338ee485870ba41768b128117022c15d8ecb05863b4a177c01b004a04da176d28105d20f5c58042e999f64a02053c0e5014d0b9e26385fd091a12fa163c36906710a6e2c88fb908c90a66027804b03d9021614a8084852f040c91942878d6e20d41bc4071a3ca09d4038428587121fe44824283820206ea140c0492689098e08082070375096607282578092028a12ac3cd0855088e2a485471f61085e386918883fb1ae49e08d2c8007000c35181fd0d4a1a7c6dc41fd8d4607f46df41ff8dd64d320fec6750d460f520fdc029055a0acc182884a83f31bcc63341f7804a006413d41f1808a01fa0e8d1e50d0d0726657879483470f4424541a18de23e6a0b4c12f02d10616097833e82eb1bcc8e441738e2244f20b7d15b202105b61b1833882d7013c022819682d309cc19f414f8c5a1e720a4c7b5029216cc2dc8d4c829b282c9b541498f6a05246c4414b8a223f520a4c7b50b5a355a07ec0fd141e27ec2ca8a048287083c656413d99ce04f474e81731bf504f60b781691bdd03f607e896513e103f62d5901281f32d0436440e1863e0ec206fc433089638c206ecdcf1ba20742069c5e90dae11c424f92a0816f1b9c78092070d8d02d69ec936f0199011e0318046816748b476640b18ac60cfa055c11f2435021e1c786e526a90216369940680f70fc4922407387ee15a43a9933e80e31bdc34440698dd20aac964915080bb14cc1ee85f30aa5016e1c58d5c807f006408f9422807704d49cb833e806f09cc09a833e806b292c2fa85f11ad500b69e394011ad5004e25e84c501d20282007c207067604049d6400d8f0e1d6c25b400b8df2272a004c6df0dfe199c163400781ce012c0528fab211500162fe84c68007260c68189891a1500060058343000e391c0028e3f0002000c00488cf1c8a43947a340098012392a005c0010016393c00180f51cae001c72380051c7e00dc6f4800d1c8605ac00080b50162033c429806b0f6622dc9a7400d8002000c078800b807e392a004c03f0003001400180cf006e37a4000800924b600340a48e468013000401b8013000603dc0048e551c86002c72980051c7e02f46f4800f1c8e48a428f81a302863972004c0051c7e00dc26b84d50011003e0078003017a4f140028e3f006e37a40b580131c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b410a8195021a035c2cc92931f1501b649484fd123a155c49c806d0b32035e0328061075224d2036c5f5125e0e34008876302c60054032806300c2017c11e8391072a15c40c685751d523cdc7098ed10226043c06b806d0f661f640f1813f1e7610cc3298e8e8aeb1d8c0608061003e0d1c6ea9405125a1b440e483808ae3018c0308f0b068e3b222abc92f071a018c030863d0b5608741298f0b0fbe3b2227ec193128d137630790fc89b3019402f846a886716643d783df8bea1eda1d2c06500be0f7a0c9c36d0021052e02f8061025a0652008cb4b00ca017c23487810296004448d8b4b0326243c1fb89170d2e24620e6c3850945004600880c101721f2c3e740118e4e04b40e6819312f210cc00841cd80be01840cc82390e4e04b40c9892f018602e498b89530f8615d41c881cd09b2256a0e6c06500c23b6476d85711db9064e0a58b4b0f0224bc032806100be064c48d81cd09ba1c9c0cc810d024a0854492838d0bea0e9429a8533130e2614310858a874b0e94032805f108e21e44bd855889bb1e040c9814b1236018402f84dd024a065a26ec7810326052c48d82530f9d0736060806300c20d5c4ac839112be0cec19c838106fe0434092819d050624942c9898509ba24e497681cc89bb030c06080b9003e07247ae82d50f3e1af48e041938296064c484420383a60e020c9c193127224bc031806100be1c9c0cc810d024a085498b80110b3226041018edb1e5e23841a388790f8a247a008cb4b0e4e049402f8061033224bc0608065003e004426e858b1cf60e444ae879d0f3e0e041bf84fd0ea232bc14194110bb1137649780c3017245744aa839112ba13667ae8380875318a42c5401182962d2c032806300c2017c76b8f511e56386c071846b1d0a3c940088f54840716644c088e111d221e4426903d1f15064e98b85ab0c7a155c0c9820307521e9c26e8c6d029624bc032806300c2017c12989231d8e3c4c7848e05071a240c85943a98b5617b403280610b161c9c307810d2555080e0c985570b5618f4497814b018202e4032806300c2017c47f825112163b1c7898f091c0a1d8c64d83471c1623a426c8203109a2c3c1d441938aae16ac497814b042a08740c987cf1216326c47088790c46052c94e85931225064e030805f1222248c09281928aaf16ac2f6814b00c2017c4c0853311c221e42aa810d0aae08540c9890b0aea3b6a2abc5ed0b562604470887926720f4c47388a71696019402f8df10c9913763d38e0a81af035c06c90b283bf3a8476d414b8fba058c5a587810172019402f814b03be261477b84dd08d5077e3c087e1029625fc0ef813b262e25620efc59b00c23b6a0a5c0c10172058c12487e303a6043410a87e1125e052c0ef855707021d8c81588e70fd205e409d8ae312b9077e06080b902c61eec128414b818202e40b182510f76030405c816304921f8c0ef810d04a208543f08b4b0f0224bc98b814a8aaf16cc2d3897882971e9c4aa89530c8240ac29988e111d221e44268f8b0aae17cc1e98951029606844a484b512ad1f8e030805f02791f860b180c10172018402f87dd049204cc09e47df868e08f23eec06100be02ca3e7c06100be06623e6c13306751f2e12787c9824a1c9a3e3c12d0e4d15d63e1806500c63cb41a385751e5d1f0e03087c31dae15d47a947c58bea3e2a3e1c06500c601847968ede88670184031843300ca18a490c47c1a6920dfa3dec6010cad1eee3148ef68f6f166499c47b5825a487a3d6c601241d1ea629d8f908f4f1d843b189548f4b0e1c1c48a3e8efb2c245ab869916b9034e5a78b6116722c245a280d316351c9e02f87268e8b1b1c366830524411cee0ba80028e4f01840cb47258dea0ff43038df28e470424a1147218c1215b206dc77101b6163a38fc66d04ba1a1217dc2fb23111c460f3809103811c2e26093488ba7174c27483ce8e1311c49c547078eb21d6c6b847058de643ba35cc6010ad9052664192f881fb052407e41818d72060435c8e710ee642ea381cb412609047608e85688e0314dc648400d87120032362c7550d8715242a3802a8d8316ac59446bf989a332c1c88c768d73011483480bd24ed1ade87787930cb50ba673382e91cd61274778414b8df2052a356ca6514e6299c534848c869f16642d58b2e830306041a746a996c62ad41868af4869f0cec0c4834f2345082e32f820b0cad1a8e2b08fe48d2717a433386ff1f0d1a46907851d0ef91a3e8b084648cef12e48d344cb8bde34c2037c06f099600c4000467589d639e2338c549021515ee3088537215a42942bd819d042a04e41094661946a1a5c51745c38b863f82323c5f70be62972321d3510bea17cc53946418c82190c4e085991371190e2cd85b3185119064db8c0d0b4e306a31fc20907662fba318c79b1a321e72106c20d03cd188e086833a841b4c4c106452d81ea14b230ec56f174a33e42d089e285ef4b5c1b082f68987180c28b87390986039c30e42778dee09dc13792c88c3f2e945028ce90b6e362230ec4c30f8212f230ac6151a7e1b945eb46158dc61b845d142bd857a2f5c36c8dbc8c271dcc8e94503854209a2249d3250ea636a220ac59d0a6e184420a437b843616b468e4285833e128a0bec1870499003629a819f0f1200348f686410509036e3b883c10a0610a2044c3f30981) (ReplayFast.packedGroup 6 0x1d4426d4575a51e1d0ca0245738de240a22b8c3230e7115be12f84c88acb1d8ca024557a52e1e6a2a6c70d0de20b4425387308a5f028400e8fe889b34cdc0014441872216a21efc6f9013e0b8a1e7c3311b350eee99683ba83fb453c0fe84c887772c043be83778d2e2c0a17bc66508e214d41ee85e90e12017423b887d06ee48f2168c6e70e1a1b1c160c74f239d094e008877305ed072633284710a6a0f742f98385251e221c84a87792231065e0128e9483271d441e785d322a9052e35e8794822702a4962804b015d02de9968785160a052c16081c9029619a416080b70a824b3a05bc193016e044c96b879f06fe3e241c092632486065a0c9c14b0cd21ba405b82c10c4a17e43ce875123fe48942ec414b8582044c0c982530295064e87e8002829748ac00140d780221b0c812802a816f02dc90f82c0816f04b4160811323760b042fd853b0aca014408983df016e035c3b5819302960b442ef81b709fa1d52168c53b08fa47849cd414b849a1e144f08ce519ee11040a540b7858217ec29d8193022604b405b862516d6113c2df40b78582044c8dd82c10a7604b426c80b7072a064c3c2824d1bb215cc220847d273619a43aa877321ba37541dd87da816f136409682c10bf614ec0c981130f0a13143d185df0c4a09340db83951bb2159401d844109fa1d543cb81ff016e0b4227ec011221111062208cf689b30b04089803b002217ec3179327098a1dc429d92ff005649f41bf43df8c5e13149148e008777087410c89dc875318943cc43a5a39e085c87e874f0702050c36342c18f0e2bf20fec66f207d064e008819303fa189499b87870f0a33bc315862d02260dfc15480cd048e0ed480b8d0519e107f63c382c1266e33cc3c28cef19d6064c30781130f161cfc1d2874f0ee21e5c1c08ce10286167c363900b0dd61b9c0fe43a58f0e0b0499b8cf30f0a33bc8e78cf10d3633b21cac61d0c3d0b0699b8011032618d4319878505823424168901706d90b460e48002858300440c986350c6618bc30782c1202e0ed410a82d106db1b9c75642d18f161e1467b8ce5151e1042160c78500060724680869b1a0d072608986e904a61e520c9c113039205e40c941c9a0de1e143c38cef19e633b487e869b19e1064e08992d7285a41bc3cf92630702490c1bf8f89032e06d42628193210d065e4b88de71bc637746f28dd50aee0d1c5fc41938022044c96b942d0702490c3cf906f0f0a1c34424832319ee33946848a8f17fa0ed412089e1027637520bcc79d0ea21e7c1bf8381036e06d42fc85d90392421c378941082cb1bac814414b8b423762089c789159d035e312906e818b322c0f74061871a17ac503405f87d6411a011c011025e2e4200fc0ff02b5005e5cf815a8023004400b836b0f02005e01189471212017c0868017127216e498d89291e06238447388790fd2007c49a93191e4e05e4499821b0266247200fc0171272008c4848947263624a478188e7114e1d8c2dc805f021a007c06b8932803f24e477b860f0266410c48e40179696251c00b8933032624ec1d283a8802f004402f810d004624244a3801f002e153409b8605047e01841b089290ec61dec49b80c18c4a1962030c0110046007c02f80170a9a04dc11f87dd1211017e011890900c2017c09e81130046251c48480c100220eb40a580c51265052e030805f254e24d42d38bca818b008c4a38909018216cc06241138046251c48480c1127216e406240d78ef60e52062c01100c2017c09e83ad179502e63a38df680cb14cc1df4023928e0044032805f0046005c05c8369205a052c49c80c501ae102c6638930818b019402f846b08d20b04061c4af22e102e60088369218640b40a589390182017c06180b900ca24cc2d583292562044c4988cff198e12bc0624113802240b41b487c9029624e4490806500be11ac2798112827f0da491d40d78b6a16ac4b340c19696035c49c894707760044060836106d224a44848f0311c2239c43c88a7127213cc032805f08d20f4c0b2893307ee04fc49d41658b72018402f85ed2042193410a816481830eec4a380d7127213cc06080b900ca018402f8197121216e423480b3027a48b41e9824b021a04cc49985ed0a5d065e27987c90f8e28ac49985ab02270194030805f08d2065c0cc83d3021a085416840d7928e0eec5a580d706da24242d3851d1286019402f89091f26238443c846907a6136448e83df12660fdc08944d9921215bc008806100be41c411f83b906c22f2c0b2860f12524c6409992bf12650eee02f806508d62d2a1d4c6a112850e562c9893686db00441b4814a84a7173c1c0424f82760ba211ec61107120eea02cc38900b1078e09b833e82c737fc1a38e2682970044030805f048a0662031c5f9245500562fd921c80230054008806300c24cb41b881278ee60d7a036c0a503cd008636988d2802b00441b1801512620044036816300420cdc49983f7024e052a010c01106da251c00b802102c609ec03681e312661bcc06080b9029648dc8ba824e83c7044c4a14127824e1ae4129419380ca017c961416380da24cc096833e827f1a5c49e41138d4224ea087c6d91b3501b60c9892900da251c3b1810f042a08e449c85ed0b5640ac47388a70c9a13cc26c410f824a018402f819480db13f4494806100be24742fa85571272)) (q (ReplayFast.packedGroup 6 0x87c36a8935120a24da49ac3770de23d0c1848fab126105ee49a8b47260a2d5438686fd02fe1d5c56b8aed16a22d4c3c483850cce24e458985ef0dae32644778b31117605ec35a8471167924e69828b550e262b5c3868b5316a21d7c0bf8aed070a0ddc7a1830912721b645568fad0f8a28b4979821d1662167c85949398eae4e4c77d8a2c926f0e143c491cb256d24d69828b550e1a05fc37e869715b22bbc5ac8789070a1b5449a8905162a246c5d3847102f62cfa49ad30502fe2d5434b870d16b21b541bb8f4306123bec49849338de61f1439c42f7965a1a5c4888b1515b22d6459f82f7164924c63bb87570d2e1d743308ad927262bba497c92f0d2e1d742dc89a2925f26842dc8b46925b16ac591492b8d2e1d74494c5ab16490bd617a88d107120e3c5bb49278052007413d49258eee1a5c330821d15dd248e34b86e116292486272872d0a42202c1da46bda53a1af46c0491f848a483a48ec91b16622d1c543896892371a5c3ae891119322c520bfcb5506c203840bf49198d2e1b8c5574917921a13a448749058d2e1d742f78b1482ff0d84808901d120a0ecc8b5877502fe0d5a489ca870d2e132c58a49118d2e2cca223c22b0bfe06a4969439b8a820e6a0a6c14d0d2e358c4d04377888e0ddc2238b00921f14ec2fd890b85da04042ef4909817e41a2482c361202245ac1ac452f8de214bc261421384660eca0abc1570425240e2f685f3162124062f48a748d6f1ebc06682470d6d23fe2dc859f133523f611d81e886930d243aa47a9870202443d448fb8a761d522b6c3f908da010c2b648f98a1a148406640958fde03343e2809491ef0d640c4835e869f0d3c58e859f164123ce97b846691db006c47648f183ee152a476c273067e012418c45478a8e15242438f6d0bb923965f9838085ef1d8417b48dd99fe0eea327c7930c9e1cc2456c1351159235e1e093a891a72bec2cc8af891a30e3417a409b8de21644073809a919f008c0f748cb8de24db2464d395164d231e67e8523291e490245fc7930e6515ae21d856a902b1e14a02477b8ef6205406648b9820206fa45bd19508cd222e3c4888a916b22d46c385a7141922d62dc859f140522c637282cc915b048c015424390ca1dec12148ab8b4e16644f948a987022fcc1af48a3835a19c244ec0ff0071191e080813680bf1de402f45938b26227452e461d8c3a191c666489f94c20e3c5c645918de2164244ec5930be2336a44dc517086922661b4833a91170e1c6ae488789061b1a436c29510d922163089018910349f4159487d843a037604680dc888302dc570844115fd0e9638686e7074921d63088537203121ce8e8870d042e43f47ef90fe90e30a5477f486f852a2322430c19f0a6e2182436c4710a6e067c92985ca816b18046f5875110ca02d2435c0530ef102d632480b490cb18b48f74863833e2072430c99d1dcd217e96b885d8f86153a3dfc19f0f7d216e94c879a8487090c066485990b217dc2f88cd090b3297c2f78a5a90af15ac42ac33f10a714fc29e827304da00aa428c0bd1f9d092605f80c9049101360f7804d247d126631b80cc892b3c646958f1c89231264428849509223a1a428cf59093a3a22427c7190df512667458f6309323d6a424c62d03db1c6c3cf40c5818a07b2423d121067d0d361c8821f206e0d32422cb85221d210e0998cb29083005c1af483f81921c6a41ec62d1046345c3fa483587020dfc41a8323063e1ebc3fa8829107718cc3cf4835876a0db412580f3017a05d48e082af10570bbc19f48238646208a414c1bb050607dc19f48278de647447e38174902f4ef417d91bb076a4ef411587f5102e2c5c3cf874f09c6135c9bd48238f5e1fd44b948178f3a44043cd416b86d205ac3b88342883f107c1ced0870bb105ae129837f07020da4163924307620ecc19d82cf02d6097c17e822f0482046c131802b055e120c1ce4815848e197a407c247019905e631281788a9f18142a7480d817e2fb421c401180223ada405c011224d1b1600886c4829300440a4411d8022047230cc0110c3110ee008843a8c6300443184277802209da1cec01107390e8600883a0868700441a1436780220d9a034c01100d1074600881d0844700441114071802201c214bc011052d0c460088310816b004405a4173802205ca17dc01105f52026008924c900f00447ff41178022045a21cc01108712016008929e900700449c84801802247923fec011228d0c5e00883168ff3004485e47f7802241e23fac01110911fce00893f28fe3004464447ef802225323f4c01117251f9e0088bde8fc7004463f47e180222ea23efc01113651f7600889ec8fb700444f747d980224b42282c0110a091f3e00888b08f9700448f947c980224b223e3c01121b11f1600890d6845b004411647c3802246ca3ddc011233d1ede00890f68f67004487447af8022405a3d3c0111fcd1e8e0088fb08f0300447da40cd802203323bdc0111f2900ae008802a8ef300447c7476b8b361832393c33f05aa0dfa384c66f28911b0e8708b048823184420846bd8ec216648da454f8022153a2adc62521c6156c2ee41ff8e1a0b040ff463d8dca3262311d3031c0118861c394048c3f17fc915461d8bea17cc52d459b8c5e1e722c9c5f50bda297a2bbd1810bb9136e312865680af17e431291d300ae) (q (ReplayFast.packedGroup 6 0x4da47bc9830d36261242fc4690261204653489ca8eeb012c02781ee808f216c18380c7002d00665348574800f106c01e8019000e1dcc982871317ea27c43ce880d008e084497188f91022105a003c0190836168c01e87730dde09c44af8279129a009c4be8949128e09d420d93050e262fd412989f10f3a203410880170cfe4ac40038cc725d62bdc57087750f86217c3288495043228823bac211004e00f4982871313e2072420d87730c761dd422f8a210152227228dd44d07a90d9e50f8acd033e2ba200cc03d0dde506400c83fb184219b44af89a1067d006601e816d2832338c20d85a30dde3084336895f0ee64c143898bf513e21e741af821102b64b8c00c90070a361fa439c836719fe2884073889c808f1dcc33f8755260a1c4c4f8879d101a041c108815b008e23e447b83d4901b49dc1af400793e207243b993050f3a1c4c377933f128619ac10880068eeb1bbc406901b20ba103a20dc03d08361dd435383f7137226da3bac03d0ee6106c29c87751fda2504201867f02911dd63778cab0a7250644a783f70ee9106e01e89f3083624fc0aa896d060d277e1c583851539260e4ef898293e7106c4f98773007a27d41fd89f902aa20043aa85818b021e724fcc41b13f127d601e8e3922ba0be43b989f513f300f471c83078ee6216c183879a883727cc01e86ef25e627c447c8739083627e44ff803d13e61bbc4f892f311f21ce425b80cd01da11b2500cc2d15461b5c5c149f98ee6256c4ae49f3807a27cc4fc89ff8cfe1f7a4fcc6a70ee600f44a0c6ef0d0619ac4a081550f4527ce353803d2832308433589f31a960cfa4fac79d10b616144bf8462860f0c1c1af49d993b21a6c7e88b5e93b327646e086d71a8527be4f792eb270d1f2e37a87ca93e71bbc61087cb0ea61dd2003c93b12661ce400382e693e31c5498249ef8c5e46424f6c66b0a7a40224f0c6d92809277e36986df17b1276636986dd1a81090e1218d330be635924e8d3671ad216e44fc49cd964a266e34d8b288b33266c34d8b250b322cca4cdcb290b322cda4ccc99b163a169c4cc499b8b3216cc4cd49cb961617dc51249c78be6288a4dec101070124a637b89cc8d831b0434d892916911b063608b4c931f263c57949b9a42a048c49f49b78d0e0cfc4d9c66b127926863a7898910010d4e1a98151002d26764d1869b1349263e34d8aee92b3256434149578a0a255c233498d8dee09bc995921b12ca1d3c4c4c0ff06bd0bfe14582ff05bd261e4c3869b169217b45924987969a17b459449859f1a2aca4c1cdc10db22f6a4bfc0bd019614aa353c6a70eee2352353c6a70d3e2d6a4bec363196e1e8a4bdd275204614aa4bccad1070e2a924bac8ad2435189e313865a92e70064201856b129d234e68086d9171915ae65586830ea61d3c2b5476f8f0a1dba30ec61d0d3e4eba3b7c8c523521dba2d1c5a311a525be3ab869f155e28bc7bf8b148b471a7c2d18b328243048495a496d8cd227da07cd28901f1259e15782fd219922765f9889c92cb1f24400868292c7258c3e84903920617b42f78b0a9207240c5904963a1e61cc24afc28b16824e9a4aec6ef0d16149c3e4495b82aa0d7a410c821164216e44cc48218b56208208ec3f70239256665081471001255e8ca84be8eeb1dd465c4955866e352c3454953a6a60b824a8c2af05fa02f45b749418dde250208eccab0d061d4c336811c929f1a2c3428403100125364008809267d25260f88ce30d15251e4cb869f134525161fe922f2649250e37792db0d061d3c4a0c66d06be2d049428732927f1e8c33587de8f971a2c1f687ca927b19b445645c38cd6170a49dc51b0a12033249cc69f169124de0ba84af256124d65cd8bd10716362c6db8d391ada1e143944925a02a25da0a7c773029d22ae45589ff1a9d2466962804108d919863308d510b4e27d2330c5b30b322802324c5f314dd153e31a879c89e32dfc1c38c4e851f23e449942438bda17bc68a422d97020e1c62841c98e1a4c120bfc611039105ee80a89f6807b05fc5aa875706ee00f428e877325ae4c148e7915d0c924f64307862d0c4a1bf449980cd013605ec5768b3116262d4c59e8aad0a6e3ea20bdc69712222c545ac8b3f0bd219949f7403d82f60ddc0bf8b550eae00f4497877325ae4c148e786490c1e13c497888f91266024411689a1168e2bb410f8b53155a28b43c286d9039108b63bb87570d2e1d7448c8661124a2bbc5ac878503930e3483f403d82f60ddc5aa877325ae4c1432484f125e223e43fa807708da11ac88d85850afe485c147803c82f705fc5aa930502f6072438687130e2a090c4d083770a3a2b5c5768b5116a61e241c2875f03422c4c36b854f145a181411691730f5a2cc43948b228a9f17dca02915d0b4e2cc2121cb55260a05fc0bd81c90e2a1c341bb851d0eee1a5c5ac8ad913462bbc1c281a1162a090c2a7866084871d5c8d488e122ba3e4c48841c982f64c1437e837702fe2d5493f81a10e1a1c4c38a877323a6090c30081c9120b2c4c56b8b51145a2d4c59e8b230cce1b5c238819f203d072659687570d2e248c5ac8b2515b22bbc58a81c9167d05ee982817f16aa05ec497870d0ee624144d08b4706ee2b5c5768b5116a61e2410f83850ebe42cc1848f43162617bc36b9404920b24bc3ab86970eba2b644d18aef16b2) (ReplayFast.packedGroup 6 0x118c0c488a32001268e56b869715b121a698184a508d11eae34b8b250b66268a263c6f10a26412430383f110d2131c8ca87aa8c93250c324498195da1a5c577493d8dde388c655893d00e525a613c8271070206dc4b2492d94461b5c518492b925624b448c494b84960c424a3d30d0bc23f0c1d941e38052009c00e827b03c524de918833a92331d745a3439b8736150444893aa91a70f7423b489f80460cfa437c02306752166115880f84e21e8c0118aa88ff71fec1c5838516c91fee5f2838716cd132e2658b110be2288a313c2330c4d1dbe43c88c5267250923b0c22303662f0c2f046c38d862db436a8b708d871b643718c3c8d3f252c19c4649871628622c8c591039e0a541c945af86720cec0fb8a6c8b4728ec51e4593800e286a297c0c71359082e28e920f0416203a261c6f1098608cc6e2852f028116460038ab688ab001c55d4441939617d44e34393800e2a6a178ce0f1231073e0038ac6810f1a9c0e78a1f039e021c324809107764ac42ff86090bc60bc44fa875712d22bdc58285af07262a8456786c3052a0e1c8c543938ec602dc5c6862118a90bc630592b107750b36198886e839f021c510864915420e3c1788af70bee25a43b18b05039e0ddc377876f246e45742d141cf810e0bc442c864913ea02dc3ab8a2112d22bdc57f8aa1071e0e4c3c888e10ff63c0c4a382cd15c211040e793ff159d0b3655080b706d20ce413582cd06120ec2178c3770dde3e6c178409b91961c542c8851720360c940a08d1101350bc60038649010e0ddc17884550ebe164c05b8aa114422c142d7838f13c111562c980b717f6234c44f8cf519ba1d8c2d59404810f1924043869f06ee4ac430486050bfe1154a0a469f8c92021c3058a0a8c93001c3bb86f306ee09d413790c326565064335921b00a222b4653802b126e046c1b84087810e289c3008a0a8c3b1e243c28c708ad71d843b18c2285e3181c37883fd0e4a5064091856a810f1a7c52580870c3a192453c40879496021c178496f811a260249ccd411472301a043c69f0eae50545578a2f162a25bc5ac8a3707ae1e143728087194a4a3c2378b3f0a66461459942f194961a7ca0a8939155e28bc58a8b59146e1b941784a4b8342289e34f8a27146f2abc1c78a2e944f289c3b18a36944f1a7c51348158ec62052523c5e90bde366251ccb9d190e0f2c62c496f88a6113434f8b590f0a25ba3b7c75720561dbc4704a378d3e24e45ac8aaf145e1e149604a27800e2b1250fc60514174ac41bb44558d3e24e45ac8b1508aa2cfa503c283070127e63008deb186227e419f4a0384e21de24ffc609026630c48ec856713f314fc3d149f593ea2e2436b8b8e93eb1b643728cd293e727cc53885e9150527ce2fb85eb1a5926e61c3856493430cfc19c812d06e126365538a271efe2c324c2c1b12785260e1b78b4293030444000497d8dea40a24b6c5450f4515d602881368aa7154c2ba42f18f0a0bc24b4c0071571257e59d8b8b193d25664ac85538e8e154a4acc57526722a9c36c8b3492870e3c1c68a9e90db0cc44364811818e252a35ec389070e286220dc38507162de21e5c2950af10e8611591d080f309043e7403d87620ecc11787ae800f00f4003807907ee1dcc0d1827104f21de43aa866b115a15a20d1c3f7136d01e63538079000e1dcc01e86ef195609c413c88ad0ef21d5433f856880f300f400386a70dde4b344a74047a33601040f7401987da476a003c773007a25640d18007007a1a9c00c8079083619f402341a3800e094c4c7803d03461a9c00c807904ea106c45489df133223dc1d091dd165a50142f187948743106c3b0875f166501e6138877306c601e433f8809173e0d6a03cc36304f209c43b989430cfa0e8419d87550796118c23480792791006600386a7007a006437b826f12d9125617182df01ce095a00cc007007a1a9c17c89d9083605b4454899904a6263c0d187730eae277c35e83d307f6184c24a8b2d0eaa19ec3f4881111b2238c00c898116391af6003803d0d4e0be44ec841b02da22a44cc81a3029e1d5c343833f0ea619ac336810d004648c48718b2d10222364a02887b0ec21d7c35e8b1c83471dcc01e81a312b319a43748e3909821d54138880901f22526083835e91a33abc89883bd8e2e12120d1c0070d4e106c01e81a31292011c01e81a30ee6106c00386a712921d54298827904e21b1413a88f7130e094c4c7834f06c63bec96c83bd11a2043459683bf163a25a4590494984f219ac33e867f1286444c83480ef017e4e7a4a1c36312b1068e00386a708361dcc01e8949092a1d540d1866d0dee1a2c1fd898d05ff4a2417f44958ea61a1c1f486a3067d068e4a4841b007a05b44548b2d0eae001c4c386a705f22764129898f13be2364471834f0ee61d54440866b0cda068c4a1867b067e444c011804320d203bc075898b280a260424a875f1a3d252620d803d02da22a400386a70ee6257c3aa89490cda1bdc4b6d21b0d161f2407f830692bf05b43a980478ee6011a454c77306fe4a244544949807a1dcc3aa866d0cd6001c35382f913b2106c0b68253131e0acc4ef89430f2619ec830833f2226008c080907d0371250e0038253064e106c01e816d0d4e0be44c3834f0eae1a2c1e983fb0fd24b144c5824d183e376446c8aa510f64ce4553494192ee)))) (q (q (ReplayFast.packedGroup 6 0x90c02c89810c92021c03a84c71736001c3bb805b0f6a268413381f70702247497981ba80b7244c4c086491736001c3ab85a300b6268c46d87630ebe1ed44608455039e0e4c6178ee71875016603a808700b214748ae87ad0c02084c105856d1fb60f5202cc08700ea24f4263891900b2167c49782f1028a0bec2908241064601dc07b414592222cc202cc08700ea131c0a2879300b20e04816837f03ce20a499a8311841e0ed4395879e83cf079c389883a83cf1e4c227853b1296079c2908ebb0e6e13143cb93cc80b32e6c2d189a3205a1af448c8913000e2474a029209087a1d8c3af810d0b2626ec02c8c2e83cf1cac3d786350f3d05160438075098e244ca19814505f6079c1c0934306fe134c066880b055e083c1da80290f3e465c816896284cf1e1c3c28da10d2e36920f3c007010e051417d856b00ea131c5cd85a313461af4a0241458a4215c203ac0750dde021c01e851d22ba50cc0a2864d07a9051604380750dde50cc01e90ef0a3a082c3d783ad0c5a197201ec0750dde051401e80872866001c3bb83110a42105c07681e706e20f543b883390676510c138811f1299079e04383110a4201d40a2841701ce135448186ef13fa001c05d80ed01e250cc133856b069e40ac4708879024a30940f385ff03822cb4013842f08ce0f4c1bc897906de14621bcc0070ad640ac4708879280a2564a124311828a00f403a86ef010e001c3bb831106e20ce419d944304e2047c4b24311810e01d40a2831105f61bbca19812525620cfca2185ff04e202944b28abd0fea26c2188c6ef1f5505160a2803d1042001c3bb824386e209344c58f16828b021c03a86ef2866026c0a286ef04864ac419f89690c1906ce2a48635036617820a2c03d05ea021c03a86ef2866026c5358007028a148403b841701e20c24133856b069e40ac474884d029a50145008d3526e224b2133c7710f3a11ac2c28243032905160438075000e00f417d834f0ad640ac47082f50dde50cc04d8a6b0eae099c207873309e61fd40a283d3029a1dbc4c64267807a40ac4708879010e01d43779433013629ac5f783250fea42d43cd879f09e61d3c307933f20160f4c5908d350aa5090e3778129023625741388964828b4cfca0c87530e9e19b413c894d0f3a051408d93ba807b021c03a803d218a08ce20c86ef28861fa40528271101e25943fa802710b108b61d883b304561eba01ec075010e00f43779433013610643ca822d1296183431a879d0e9e308499f827904e20cdc1f48965090e1d82116c6ef2866026c20c82fb0f2a0ce419d894b06860ec41d9860d200609e409b80c70ea2202c1ea8027128d00f604380750dde50cc01e414d8f121e1456d409b8dde144c17c83f306f23d0c845866b05cd01d60438075029a147493f915d045a026c11991bb0486099c9c48d130bd2356a133c08700ea053493f915d0a3a08b404d82330486099c8dd80070ad636844558b9b000e40aca0288e111be2f0445e888307960e2c5518b6d135e2f4c5dc86ab06210f2e4e78c9519462fc46428cbf172e0c4609d866708e215f434686b484cf24d465e42438d2e19841334233800e15ac18888ab048640ac4708831083608cc2f98aa3180a32141e58d3a883731742f98c5684870c4445585a31736090a188cb9b000e1a5c3308939062217cc37e43118b46090e003856b00b5026e04d822d9d2e20f4316862b0f5e1cda0a6c22d00ea02442d191411736090c0a6841a848701d41889141173602442d1869704861a5c4d18911155e2c941c3848c862308b40a680750122168c3b8831109e22e6c30e800700b61b0c3b187fa89e3450403a4311896e01d417d80bb04760c4220dc0071346240c3618387155908b649586b70c05016e81588e1280a016c20d84f080b71a5c116838500b62dea37ecc5f1ae6305464b83cb17591adea2980748c3b166c9bb460380ea02442d189a313020e148a08b9b12061d0a2d1c7890f0a20bc30e4233982635bc5d5832b192901d60038777046601d40c5c3710b5d01d611980870b46084c28e915d07aa01d43268793241e3f6c0c5833a8987245419f4233810e168c109851d09861e4c30187370e2a20f435b82330cb5180e3d7872b0c5a1e7a261c0870b46147430188c706fe1eac26187950e724d8c2fc83230dfa0bec17b8904918f259c461c25f10551eae3d588ab106b18a446382fa8e7f1eac455464d8e7242d45f7944c842718ac389879e8417084c3c983b10636082a109c51d0e72084c3d746038a3a247c12287930cba20f49b144c38a3a1bc4301809b1e8650cc19187af0c4e130a2d1c919125628ac2d18b9b1186268c41a89810c921d0c39f87470f0a40ac5188b2711c2239c10e8879114e19342aa84f306fe04344b3825f067d20d60b588350a5e204441548c38f121af43a1c0070d8750143a187630ebe503422a93851875168e04386f11e86168c4618bef0f2a17f441483808b47021c7a18309123228ac49580071346230c17a89811262168c93486c2926326044d187891232001c3ab940512624e4c3b18a4091871bc4a198f430a260c8c17d88c3007b0da401e456b8ebe15aa461c3d51186258a090c6ef0c12388c1fb89730ea60484400480f8dde510c3f4827112ca009c3f087310e66143418d9273101e1eba451c7c9267d046608c8c6d08da) (ReplayFast.packedGroup 6 0x1d544bb872282331e3c89740a3800e028c34d8ac5023204820c2c2711055047605d84468233028c34d8b590f0a021c0058277030a2d24188899d02320474096879324210466051800b0d3609dc0c28b590f0a1d8c08c43118ec616e408c940507ee17c41d0826684ef1b4c5ac41858622021c0c283f726ae48d44db8123039f14f43d1418581461a6c00581cf0c0a09dc11c812528a607a40ce8b590f0a06141bc439384de02ac3e4807086f31d8c4e6898f1936501447085e710622cfc251932315b109de051869b017209dc3c28b5884ef028c2b2869b001627342f984131629073e051869b0016099c5ac89cd0f0a3a9c4708c9b030b45742cc40b9a2ba2662051c00b0282048405c8763062227fc051800b04ee1e1408cc9870d82501205cc12101721d5c18882770f0a002c13380a3169a17c446288e10ec61b0481540a3a2ba04840058d9101460c440e782390c0a27fc0c280a3010e002c59b89cd04ee1e143948b190a220fcc8ed8445023220020e7c00b0eae0c4405c859904ce273413b902b0bea1e1485140a380160f2c0e787630796028c1bc86090016021c09983931a7a2f541f888568727021c00580a306f20e4c3048133241222d459b8277169a1e14a028c990bca2c641f8801516850f2e0518379010e0fdc1d0c13323b24ad413c8a0287270de405180070eee0b6e30481331086476435c823f193e257c3ca8d2705b50de6005877706f21a52197c2d7065d0de600589cd0282269413b85b30ec61e141888379130e50121bcc2770f0a002c0a089a50ec616cc18894050be6104c58c41858eea061217bc00b05ee0de419f811f03a10de60a083d3067e04341dc860f0c5249ec59b42f78c0a08fc005814122ba2cdc17b8e971a22183c2598b4285ef08fc9139199066e4802051c121014602e604383f7136e09c413c877907ee15a48fa866b1159028e00582670016028c6c8812106220bdc4e685f50b66044485780b920550bde00589a481470484188800b000e028c4e882f71486205454a42f782420c44005800705ee30dc60c8c49137e1e1408891e68623002c04389d911ee09d417c42f78ec6002c4e880a3139a269464d8111280a02e605c88e08487144412142f1804e121a13bc00b16bd099e519869b145d090e1f8807b08da035421a42158dea25120d8ca69036217dc2f58d0e8147002c05141cf800e30fc34b8c448147028c34d81cf0bda17d454441cf9aca17c453c41b18f161e3c53489010d5905166a983b48283001c564412180162d52051c0a314f617c46b440a38bda17d4545400b810e016400580a30c1204cc42b83f907ce0cfc13687dc8147016400586f3010e001c3bb812b246e4d0c05181750e7204844c0832105f609dc133891d070a268c0fc89a08147002c02c812b0de6021ca1985210362050418f8df9039e474499a9297003609b405181708283001c043800b00b21bcc0a0856b09e61e542f1812b268648dc090898104ee24641338145123a167c1c6900b0c2228a20a0c52105f5027e1fb941880170854043814100b2144c79a83f507ca002c0ba809f0c16001c3bb833504da1f9c43787e315023f6c800846a842b050402c8087048605d40908981042a268c2d1838504ee204c481892b0e85085637994330429090e0a08059010e14842868213010e14744818059024224ac4c082431346168c1c2874304ef248c58986d716a5090e04380590a1a14840a089c90361069e1c0837f034e3e64066422b8ebe2b1210ac9c91265084e1d081b083cf0e14361414180b2021c0a080bb017e14844994121800e1ddc861812106e1050602c86f3010e50cc0a041cf8de6254c266414180b2021c0038777036205040f381cf0a3a18b4118820a839f021c0e7805883cf06c441381ce8283001c17d80590362021c3bb821303ce1474382862d04620dc439f814106fe064419c414180b226044d183850b46021c38283090a3a001c2b5902b216623a410a884d1a2205041d182f713ce11043a183910dae2b1a0f3c0590de626040a280070ad6021c1a7891920561e5447088df11ce223c44188a703ce4edc978860d0af63d0c5148309043a0e3485941e7a056239c4538a2b00b21bcc04389a30b460e14a0281e706123d0c39c8923119213cc5898c1d0dae087451841e7870a40ac474884d074642cc1c881e68427051418f81750e0a3d0c27991d1069e246422082151149082e1b890c283f30b3c1bf41e7843a164a0e7c2772562026c0138487036618320d8c6f30f8a1fd4399412184ee09d408d833e81ef09cc094833e81d715140a981b1021501d628687130e6d016e3338f6e80b301d404380070eee016c02c80910c1204842d189a3123203dc4c089df039e2e6c07590310ee214e49599209125e0dc444083651e823f042c88f670aca191493341cf8de2144c1f88f43216a410419240f7810e01d402d8059012204cc3e680f722ea073c3788609017e14343898737075a07e40f78c9325064ad207bd175039e04cc3d780f7277a1fd458b41cf817608ac18881f881ef14ec4b040eb828a246448d8c99162501de25b82fb017608ec3e74059810e01d402d893d00b1016e28e915d0f7a1eb410983d50c5a03ac06a87f51bd61cdc3a8863080b301d4043891900b224bc2cf81450ee214e41e4812d108d016602c80070eee)) (q (ReplayFast.packedGroup 6 0x3c02355c35708ae4cdc1d98337026223945e583b506fe07cc07a8cff132d13663ad88b088af05ac1abc03d08ae1aac1b484d904e209d433486e906ae0ab418286b30d8e4af491246ab88ae00f426c90c30cd21ba41d880f181e2333a22bd337007a000c138827506ae30041da435789821ba43349131057e4eca03ec4fd0d9100f601e807d06ae4b7419f435788ae01f401e82bb0d861aac377840f06ae1a2a355c2bb00fa00f41aa86c302620eec35583bb05761b4c20286f126411b4e03e803d06aa04c421346c3807a115c1d683388d7305d40b88eed1c2d1aae39c86f1080a11fe161844a88af0aec8e8847f076a00f41aa807d05760c8c22b447f80fa00f41aa901105761bbc3458c2125620ccc335833f1a96104c2578cff08fd115e09883bb087633fc1998cff1fd6112c16186f1097e1cc4a3880a088973dec22b8e2c8877452c21d8427a4ca331a20ac31b13590a2614483b483c701444a041df8cce0cc420a403d80fa07c403e82bb007a109c0ef83ad08961cdc20781e327522372225c1df066e00f4213807d0576112c35586ef04f24cfc122875327722002355c07d007a109c99b81310576112c932869f998e0eea225c0530d721bbc1abd2b1048a3f1c25789d283bf109c03e82bb03be1bbc2d741df889601f42f68427266e04c415d87390e624a141ab81df24c633fc02c8bfe88970aec225872f0761112e01e807d0bda109c99b81310f2a09147e389d3076212bc2d791db250a499465081df198e2ae2213c03d00fa0aec18f817504da09cc3798e171f8e3c1412286b32552081c98a42459f8e420a01ec3b505760c8c225803d0cbe19743c9862d0f4d00f622582bb063e01f41d9836b0262091480e869f179605740af8027019200f42138cff02211a7e22583b305760c7c03e836b06ee1bbc398926319fe01aa225c3b30576091403e836b203a1cbc396914b08963f143cf444ba4ca1cb4191831f0262112c663847f80b20442225c4af05d72da43cf406b80b2278a017c02f08960bac035444b9e923d3a122c337076501f61b486ab058e01f444c419986d20eca03ec3690576046c03e822f048209143c180e107620c6c34f89370f5e06641bb86ef25621e8c263920b0f4e183423f85e083330aec1b483b106361cb43d9879e80fb0da415d933d033100c6018807c81b30364709443b895e101218ac04f1fda1d5421d866b04f50366799844b1e7101ae06c8315217e01aa35ec3690d571aac03e46b98e82102a203c4070a4a0f0467f416fa03a05bc35bc64707011ad6013801d026d1ace05e80c704951aae1b480308577002c15d463f898e14920cccfd903320eba1dbcd051a15034621380d080fb0d040218ff700fa03b41db461b8496031c1944199833218fc70840318c364a52017c031005e0002351ce151c7a1acc71a468d80a2014c1a044b1875a12c427186588cc303d48be464d8df64e8c25f424f934e2ce4565824f1635168e2d18457089238722d2c5a50b6e167450245a5941e16946c44649a5ba07c419f4645819602fc7fc92b88c7322b419d42bba66e0aec58446319aae04ec60d4629959604ec59c4627a3aa1e7230ecb1b08e22d1215dc2bb266e187215dd33716c5044615d8ce914c6337c67c89e317fe086c94d81110fd5187634e8b5c8c070a545d945e78bea179c542434386d20d0a2f9c52d237a0eda2f6c3390676013c7eb45e586021c6a2efc263070116e686193b08b3322842cc45b39ff246f22d1ce2108a23d6a2ccd32d1991164e5238d290bca34ca2bec57d190217ac52845919452179c51244a38a76128c1e185de8b0b04b439240c18bf203022bec5f70bd2294a2bdc801259d025647c80948ae31e8c2b6c8012891159633f92ce898b08e409281e924861312020c2390c0a04948cc804103d1154e096921a83631e340d84549833e073228cc275067e13ce08d84c683ab470c3cf404180820752278c21d15c513b605e931481732e5c05c44d581361832263c0190f461f2a262c239024a18140f781952436104c02044a38a762edc486407184ea0fdc03844998bf2385a20dc21908351236138833488bf079418c44558c0e385a227d015259d111e4928136888b18e424c44358dee10d2220c6ef2562510c3058ca6887b05740af9243004a031c98a4435a8861fa2036c15f2486437405d820900d9106e52b821f151501c6966803700e109be37b8cab04de25d21fcc5f90c4d0d361c2834c86ef0ddc3be43c5878a1a8a1f2c5fd09d90f2e013845e803319ac00c43938eae1c1a1bcc75725dd0c0e3ac830285ef1f8419c41afa1ba0cea0a0c90f090e03249188916824312ec08cc0510819028e051923481731c0464740a387f20f9c45680878ef237aa005c0870016028c090837901721bdc861827506d21a2c1e983f7243604340d78141139a04644d241af800e1a6c562899d164a04663b185b3023102e61bc81210146002c003877706220e3c1c3826728a602e44d28add0122510c16d90c5139a16cc17b40b980160de409080a306220e3c1339453070e001c3bb869b158a2b645ac876301220b6c86280b9164a2c5481588e1111e0e040ce81af28422cfa1bcc1210146002c04383790dee09d44c7868b071a0fec1c9826686f3028c005898f07160c46559869b155d07ae11f8605193e04040f542778f26) (q (ReplayFast.packedGroup 6 0x36c249882b0dea4b6c1f6840100560cfc07f85c30d0903a63a9874f0cd6170c19f884506c9036e19f836901d2014406d8137004e102a074c36906d6036c57883b501d216cc11640e9876a0da4359836b01b62bc441580810de240a42ef83bb0d72412c1568c1f155a1a9455a40db81020dac0958002816702cc27a84fb163102ce5a684f71621020619f83b506d23fe482e825906c2417c359836b01022bc44158d59051202cc49480af055e307c5528aab154616c455040b385863dac7748f33068e2ae456586a5158502061da83691ff241741b0905f00d614e496681350af601ac29c80db06d20dac1dd81d70102269c2da899e810316ec2db8b4e80d701ac01e8081024a4b72040c08100d600f41a08fcd075e08dc7d9408180d600f41b48081047603b41da406ba66e01aa036cef524ae37fa035c03d00da01ac862800280db094c088803d00da03ec4ff806b022a014c0cd81310d020b142039007283e201c13a815d01d2002c0b79131132e0c14059813d040647da088c03d00da03ec4ff806b022a014c0cd81310d020b142038525200e0d844cb815d0d4e044208ac06d007a03ec4ff9007033604c403590111c72057408a92010d1a101c00580e98a4a03a208ac03d00da04543028b3b0962427a08ac03d00da03ec71c806b0a4a0ccc67f839481f702dc202912302664764435856680670e7c0b98e371dea3ca4760803301f604543ea87d70ffe1ee40fa94891e3e0eb47a7406d84a608bc260803d2806066c098806b00da48040d782f7004e006431f81d7001603a608889e280db08bc01e90c5007a08bc0f5827904ea500c0cd81310482130403580e91676265c036800b022107ae343833f0cda19ac01140e98a4a0ee4271852901d2327c0f581d1825e0cdc0e84241884e075a0cdc369046e066a088cce917fe044420e422f80d6000a116c3bb03af112c22484511c6d04466858cd709f233e2035c111266e0ccc03540b78c12182c202406b822200f403592b1016e04cc8ec86d30acd02de9588111228a1012035c111007a1e4c30485ff0c161814a0f840500d609d418f84cd17ba205c2698e09056901ae01e860b0c0a1e4c03580b70e621c4c11640b787620c8c39682ea80d700f4a2986090222182c803825302ba507c09886050bfe1e4c0eb8337100e0b444fe806b179602dc67f8b8b13a61c42035c6050c161e4c1d6806a83af00f430481110c1611042024111845e04440eb92b1077649942d1422f807a075c0889453266e1f3409892b10d3d075e01e8111266e4ac4a2981d7066e1c840988e17124e0eec2158cc683af00f4a29933723b204449588795077604c466386f124ca11fa088c03d0c0a182c3048793045e02c413a8279266e130499f920b12e20244335845b04a6514c17b89550f46331c036810b016e075c5e540b7816e26a44e189d713c627744ed83870c7902c63c985270d1219ac44f406b84762dba01ec03d205a192420180b100a6090419b82bb007a01ac2b3853d02564ac4204406b848202c419b803d08060aec1b5902d0f261804303811105220fbc13a87a30dfa4b1422b8cff0e721cc41d6870d00d62f2c02c889d14c5115e01e84030aba0904058902d06c20aec19b921f0c02181c148879307de1e8c13a827113a63ee40af810b037a0b444a8837e8523207c6fc817509ca19548e840b184820aec1b580b108ad0a2614486b3052102c601e80b1080709042018337057600f42b48753267e08ba201c03d0576100c11746fda2564ea439846d38a7a014c09584088d8720443d445df8bbe0ed235bc3810a5e0a0a201c6ab080518a631489a68d571bbc336868888071bbc344866b0d6d0aee120840306d60aec1388002857709041b580031c720aea201c24108060dac46a440384820dac001803d0d56100c1f783fd0ef222b415d8deb0a4a33fc7f593a91e011aae120836b007a1aac96680030d7b0cfc09a81d08d6f22b419f46ab84820dac01e83370c7209e400146398ef215a20b9c173141a13dc4f245a59fd61b0a24ec78300050c6e25f831a85d30ba45398c5b174634bc14a819f1d89115e9588376887712446a343b7855e0acc05e80c701961fe21cac00b076d0d5e845909c8483090419c4355a74226d45e48b7516fa2f3c5de87bf147d0c6e2488c0a84830d5c01e812b04820d5418d881e86ab0d5401e4357807a4cdc1aa831b00050d56117827113da18e2088c11107290c6e13883ef0c71090619c8275045f4cdc1bb417389ea13ec4f44111974a1692070ce2d1bda127471b403d807a1af4324403d81c20d5401e8e3906ed03860b9803d022248ac373824101c20dac1d68131117e1ce438792650caa12bc260869e81c30ec40b986b70222038401e922b24be08bc931872d19fe0d5a120c3b502e600f4088831f06360ecc1b5870d04810d5e1dd84c1185612ac5df42418dce1cc412083810f6e43f2120c13123ee3abc21d83ba845f3abc2d741998e1a1cd20b9c2c70222226408d812906d200f43738199048208bc070817302df01f448a84fd098e300a088c03d022205bc088835482df38e40014111807a4cdc00184c106660d5c3558457007a05bc99b80030dd21e541c08207048a130467f86d3200e4af408846d3995e044635381108d6f0cec02786b68d5700f499b86ab1fd6000c361c4c111ae) (ReplayFast.packedGroup 6 0x18ec87e4117a39e3ee408b436ba07e1e7a074c0e911590d9627e802b25fa1b1c366871905590cf606091d3067a0d863a8918321c50d1e29d85fb0266242a1a0c6e70e1a0db43988c0100523ee210fc5fb0b19079e3c481e682e718942fc817301ad086610f821915190cce5be89b5069a2ef2197ca11188231bc1a68d8e82a7054c175821f151907ae9a38fa682c7058c0f58b8685e713f447d41eb82c607aa175c9d502a62962164c6970b250b0e95d8136857f35e45d98c6118360cac64e42bb843228fa148c08d059107464d581d085130f9c456422d861a1ec2113c22d044d090628f865e814704d4051423798de0a545eb420d841a316a118c3cd1fe22fd2117c0c5014a02ec0e0422d870e0e2c629414b87020dfc0ed814a844f2df41c28b86841b32346058ba30656351a101cd790c0631820fdc0ef0a5500ce33781fb006507d617181e50f2907ae1c68a3e83af4bc411841d19d1a3dcc7b884ff1c4d066e9c682de830b06140cd8d708387179c6b085eb14f9045e3a7811683370f5c1ed8d3e830b0f641ed8d1a82e717e4993416f8a221bac7ea4163871e0e2c52c41538436086465d40a38ef2028a09dca7318b6302c69783511919045e37384730d8d03fe50a8991140a28244e28a1113d621844da40fba71e0efa075c7170f3d03a6241890e81c310bc23240db8f0e1e2463440d99af6313454c8dad0b8231da03bc2e9092204ec691403388f64562018ca991af636b463b8a1706f636d2001c03106d2192400140318062000a008c3cd0b1d000e001803300224802035c33904da21ba019c003002201ac03b80330006004417b866b003a009c03587810f9a1d543b688d50c7e131c070405b8dfe016a019c03300221272001c0db002201ac3bf800280db17b41ad400384a6000a026c7a505e62932001c0110762013400180d900da004407580e9067503ae27085f281d30044074804f245203ac1e090b7085209c413a87f70c8903ae00884bf027a09d41ab400380220ec40268011067601b4008806b0006131c3c0811b0ee20d9206cc06d0022036419c833b00d648a43039145205a04d409184c701d610a4985826d0c8903ae30383eb124e1094075918d0132089a075c4bd097e1be4375864d21390366008833b205a048c03585390ee221fa036c01100d61dfc008833b006601b406c812901d2000c08d857100d503a6008833881b314946ac80d911a901b6008806d0675030e3d18cab0f2630c2036c0330a4a004419c806d04ea1cea036c0110672048c03585390ee20c52019c033009b0c8c17d806a80670ec4008c033002243141b580330022182c8a28002806701ac008804d006601b40cd833e80db047c09980c2806701ac008806d009a058c0568661167600ca05bc11f025e02c64008754815b09d421a403380d60d841b58369002201b41d6804d02c602c429283a115e2070c05680b70f2607bc0f4923f17d21dd45e58033132d02de19f9443065e08342e18682815b1304048404d80da0eb400880ad016e10143ca8133009902b6008806d015a0eb4302865f0cb203d48a584e30a5102b6036836b00d600441f0836915e2058c07f406d815a01b4035819b015a01b4008806b067e476480380c3825e15b46a540ad8022427c008806d015a0dac29280d909820e52058c11f03a102b603592b10c0a02c440b82fb066e09d411d81110b86103c913820c80db004407d801106d20dac0359039015a2cec578806c815b01ac8ae8011277a44a4076402f9166009c2454011805e0eb41b4836b06c201ac0b980ad0186045c0b7900d098e006437a841312fa10040c28af10f2a12e4074833704ea075c67f801103d600e451040118a8a0dfc0758fe327a6162c7fd80111e01045e25682be815b05cc017806b015a131c00c897d09824b6c8ed854521161d3c2e1900f02a612fc08b9188815b04f401780ed09c201ac056914b22ba14b2056c4e1005e03d403582fb015906be5958ab512de2c6a0b9c06b02de05cc0cd81ae83d72fa44ca858a83af0f0488b84290e624f720d7c17302de0da41b0806b01d219ec19f93f51ab1066e33f811081d303a4342417382e60364035816f005e13041b58163072905ce035836106d205bc0cd8275098200bc0b98661232e4ac499f850f0c9e19ac2149202833703a43434173805e03d403582fb0a4905be017836b00d6000c0b1c32305f504f606c83ba81db029c1dd40818c3a2d82017c02f01020da41b5806b076a03b413c827104ea006420991070d663fe4214813d0b6633fc46a413d881e24ec25787bb04123f848ed4131814e0e5208ac261259d0446967944912d9038667f912501b3075c22c844d08a638aa053ccc71e9a3ae2017c06b22ba020419b836906d60d8403580d9014e0ed43598ff920ba00bc20780e0805f3fe482e86b315e203fc38e8175005d03fe292806c81c31c6c8c440a780d614e404080a70aca020403583372425029e040833700d6029c139921308120f1ca2440a7903e484a017c4050fa60e7c0fb8927014e442c243802f07750366040836906d601ac0888af1076a3fe482e806d04f213043b8916880db1014116402f80da0364070802f08c2059c07f8aba81c303840b18aba822301ac29c91e301d903fe75e8eb51d6503b61b583768103020406dd15d00d502061b4806b0102))))) (q (q (q (ReplayFast.packedGroup 6 0x29f2174cdb30a1e2852160c9270a120d520aec1f7037e057449381a10a3a4da428493d117d6122c5b0862905d106be1b88003083209e437792b120d250cc0d7837100061bbca19851d07a9016e1b8800300b607dc493854b07de0e841609145093e002a253c2e7097e1c4c274879e81c3443402580e10141127e28984c9229e1d3c8ca84ab093e11921f7c1a105831424005405b86e2000c37792b12866016c0d7c16709a9016e0d082d1001500c634a833b06e20cfc02c82c107420fbc01884a7035d00c601880fd14ee22845a7852500b5129e19d83710dea1e5400183f3067e44c48ca84a708ca12c68789003076906be30693690f2a1ba40d7845287df0dc434a800307de0fcc260800a87df18348eb800a85831a5402c833b06e20e7c19f841326d20b04005804d0b320b940d7805b9322284c4e289c11412016c4da41af835e28d21cac0c701922122160c33b06e2104c19f827904e2000c37480c30e3247dc468802712c9042e1f78ba30dba2f8a061c6e91d5e47dc92f80bd0f3e3f0c1da405986760dc4001833f072a0b04085812b01860b241aa8059009a03fc25884e10b422ce2270c4e1179d0d561648059009a0d5407f84b10a4a1382287cc751b2a312c54b87bf1b5513866c48c6b1b3e36cc54688611a6d030e13882791c461de427080c282171a541608459067e143c294810a88b3475422c410b84e209e43bc810b018514a60de899508ad14965a28b39159628d43df8ade85830cfc19d837100060e541d082c10a4a1a52164d39905922a1a292c33b06e2000c1fb84c08a2f1e1c3c48ad48a231b7c36e8aa28743134c8fb43958c0248dc9ab8deb04861d443ce862b0c5a1dec3cd883d109d059e38682710cd23abc1d081670729143e13882790ef2159a284d1cf022e1d3c2b745079862249a1d0c1170742132422e91f689ff11c478a44fb958e2a5c2a48daa8817102c52c838918a51186646846113d513de1c0828301924bc40f644f5805a03f447a80fb1112306c4fd8d571ad650ec6b044b98eb6374c25ac63113f508b66d38c69179236ac18680088407318460d8c9d176635ec101822c878f1ad417783c688970e4c01a84b5057a0bd41dd84498d32331406d87590f2220e425c400d801a102c2248c52801b036c01a88d90f22003447a4449806a112c52c441b9522368c6c78e691b5d003643d88951072106c27d84f5001a112427b44fb94fa29fc7938a8c801b13d427b800d033e073461c44f79b063c9c6cf44f59aae35847348d6a883731846318f2718d5016e198819f00b50afe06d88d90f2221ec41c82bf271e15620abc0cd088a055a042c4510dbe1d6c47788bb00ca364c63180851b2904ee09d8b868803473c15842bb85ea100419582bb0835081e8e9862501821d442df82070bb513863a78627041e042a266c50707a9035e2ff862f01ad12f64858487286a032491885da860729f46528a84830b061417a864308b612c4181938f0ab221dc84784b98d320a1223acd8f1ae23c9c6d7428598e62a4c6d38285188d08de5cd82f51a7e36f46378a911b4608dc0cf847108e912d66608dbd18de31048468bd6846f08dc6de44b19a7e36f46378a911882368c5eb886d1b1d12be36686c70e3247da256c14125fa243a199c24d06650d6e3b9835b093b50dc3ce449188164e7447743bd80fa0ef4366439ba6060e6a240c2ef0d6d11de06d8c27198227545fb8cc5191a32746298cb519760f743318767066214d42d68476889f0eec21480a6880f1514227432b844e41d420386be8607036c60d8d611aae35d46b88c6106562ac4198883906050cae60d8d7917660cac630447f8cf23b0c3318dc288f7198c29988d288a7285c4f58a13140a28245078a150a6e18443494249849a2e1c52c8bf7049232321a0c21914fe2a3454285a1258d0cce22989d4849332a4175808d1cbd04ee5ba8333179d037609d9399049a11cc10c80dc80c7018c06086250bf209242a3855b0bb20bc61788f6c85a30b448e783410e9e1322239ca4514fe29341a68a8c88c334dc62d8c0b069a348a22dc163170e29645fb8c8d1952314c2be8cb510da332222cc15f08af1e7c063883e88a74e644da89eb132221f45074405849a4e640b1840485cb371c6a48c4d1b2e2f8c54c89f31b5a21b463b41e59c2e1bcc0f282e488a31e243c28c7485630ac43cd4401941e264420085a8889b2bc45e5432f865e3302225ccb5193a11260068cba88170e341c28a4c87c30f846ac4405880a2e1a15dc40b1d3e0aec83a444189f209f2213cdaf1b46363c5088c091881109663b8a17199631346cb834d1b69102e2058406883b3bac3cd440b84321002203c79120ea213425a8b7d07222dd2202ca59191a0bac06e4351970e2df44da8b75147e0d445e4432f865e36ba06cc6bf01b1100e00e874f07b21e7c00e801b0e321c5c15684850d99083e0de820f0f3910064e2839113810aee15d89b487df1b9436f8d4887d718d45d8416789021c5c36340e1817e0382000cded1cde059c00043e187de22b21edc3d911a20ab438c879e80ab12ec02a43d98f2e40fc36340eb890a4834075405f826a017c45643d788d203b21e3c67322910f0627e888700550ee62e68798822f1b9c3868117075f473c39a874f180213221d0c5170a120e54160c2c109910e568fb80c7071f) (ReplayFast.packedGroup 6 0xc419b805b01f6000c16381a303621bbc958841905f23084a19860d03f61d3c2a741b181fa060c086820d0016013422893b1097206c44be84f4844b48c448384568363060c07e93330361083619b8e388363042c4d386291baa06c20d1c031066e03ec0d18002836318a45b18b1b169e2ad451a8b39011a086c2d08dcd044903ee018833706e204b402d80fa829b200461040fb9c7209f202dc031066e104c02d8003058e03ec35a814d03621bbc20c851d12c506c635a8395246206c4101c00b038b013410641b18c4a17e425e855b0bba1d4427583a8829b0bbc35a84130cd21ba405791dd07b6078a07dc003066e4b3409a923701460fdc40086e9246a1d44158826921a21e6a02dc03108260dc40c6812d018206c40a6805b001603ec55a414d8062104c1b8818d018204b40d8811b02520bd419b810d1c72002c9d8820310021d6c15f83d30d0d00c6018833a8227002c0e2844a81732d8c5ae869d161101665948b37086628ca004c00916c500c602c81130ae608f4089803100b202e41b487b501b329ac1b7832b00160af40a68af501b22ad21b7c34f169e2ce42ca8b2a865729ac17a832b16ae2ce456f8b1b165614cc3c49384865729ac2b589192056238447388a70656260426e864a865728b450c888b143908f60188059047a044a178c801114508f605c8369047a1614172c1ff04fb002c0a68b6115ea2ad401a86d901b108f605c836905ea08f45a78af5146a2b2c55a8adf16361e241c886e50b521d6c90f8b2a847b002c0efc70d0cd23abc60791f70a4e0ab20c3c6ef2685044e34a803100b202e4089836900161ed407540b3969e2bd451a8b390d522c24059859d04f9044e02c86690dd2044c0bfc47d095e38e2089c03100b202e41b487b5022603ae57a80eb16c5044e1338059006205fc05c87b502260d3c37486690d0638e41f484af0f461e542e88671030e00e20bfc6e90cd2016471c84af243e489205cc0b902fe077c28e837683bf17e4958417f8bf2136a05cc6950172104c02bc5f90c4a015c8e980c110ca195c3a885770a160bc487140b98dd2477202cc03106d2016405c81df047a0a140bf81c58a261bc40e28f4282ff002c1dd8af5057a2cb45a28b4f16ae28d459c859d0eb208740bf428586da2fb45f7838e847b0bd4116800b041908b6373870d239e1d3c26486c721fa13a481f863b0052031c15641df80b20684018836900b202e40ef800b05ea083655a8b45146a17ac11641df8e1a232c069c6e7239e1d3c20184c3099102e602c803106d20bd405c820d00162cb406985850136071c65a8c9d17ee33146548c53197631ec664875b03bd026e37794330135071e5a28b4f167218440e340d38172016410680d30c1a4ac2069c07301a60cfc13882790c7108b65a28b61146a2ce45658adf10da2c6a069c00b07a6034a106c6ef02ce38e205cc4130171071e5a28b2b146a2b2c30b8ade817300c402c80b906d2016c0e38ab5038603ea0e5c6ef0a3a1ce40e2d0b528662fbc28d40fb88b64efc06d80d996c22cac5658adf052a1d6c24840b98016104c02dc70d1e023abc33486ef21fa483434491f71f8a117202cc69500620da417a833f00b2016c2c28089017236b406c93e91b6902e60758b870dbe02e2075cb4f165628d455a8adf0d521d6c36f93928113002c043c0890d4d016e1b4826b05ea016c04382e500132d845ae8ab515be1aa4004408780b6042c9d0836905ea19a43748075095e11bc05c80eb01f6021c54c40b981b632d464e8a591952314c65d80b90eb608f2075c0eb01f703ec5468a7d0b2a29fa07dc10b2742036c17a8b2b0eb6003446d88ef065615440e581c510ce223410e84a1235e3492075c10b2742036c17a8087150a1ab45468a7f156213e430891fa810f036c595875b271e03ec477832b038a223410e85cb1b3d016e13c8271001619a437484af00ea48944b284c1004e016a03ac6e90cd212bc2608cab00b74c1c5e688d080b30cfc13c827104d600c41b482f5082601640058b2d2762116c172822d010e080c0e1875b11b61e444608839041a0a14a1c84fb18e9016619f84130cd21ba42579237244a13041f480ea80630cec018833f00b615cc02c83710006057449393d12226400c022807520d210bc176c52108c50ba631285f90a3a196c1fc82470fea1e7a104d1f724be057a0aec003083209e44be82230dde4ac4834943307aa057443481fb018e18d43cf89210bc107ee3fa87af117d057638680c280b71a540188371067e000c4be822300b60574104919505d2118c23484df03f50ba61f484a5090e02fc3e8420980620dc419f80590446016c0ae800b114211645f580fd134e082474d84b10d4508260d793dd1ff20ed20dcc79f21e606bc05f84e50fa106be38d85e502bf1acc1da415d867e030c37487190f2a47dc89884830ba21e8c338815f0176082419483b480b725f400186250bf2477487185d90d021ba48ca83950372009c9868d11222a119a02cc371000617ec29d80152686141c1fb83f103ee0bb434a922b2682128c06481b880630cec19f837104d6000c02c803100b6070c0d781f7124e152c0ae83a101fa0b048a28513093e0ba45a283ef06de0f4c07084a687df03f41f789fa894f1bc4253436f86de2afc20dc87718de223420d43ef9ad6318460d8d570f7e)) (q (ReplayFast.packedGroup 6 0x3456f8b4f011630a461a8bf7148a14dc308819f00c21b8436d8c0b08aa3132045cb4f009a01c60388b4480ef087417540718eb22d7459c8a350cc621d202dc00d007a016c02f86ed246e0adc0388697158901c62b586af0eba01c42cf891080e301c456a8a49159a2b4c50e821d082101c6038902b11be23a4416884d00ee0e141c8857915c60d2c1d186a104b60884412407786ce2074573407195d213c4514405b801a00f4376923700b5017e439869480b72cf45168ad71662218c5a3403d80e2154c13a803d06e20ce2026c04d18521d94623404d8ece1da46c94031969e2c6c55a8b39165628d45ab821b01bd0036018810d00b6022c0068003067209ac027835700be01dc09591450ae6178c1d080dd0726249c13d826109922cb4005804d057a044c7f785130de211fc1e9943305cd044e20d847481e32d3c5ae8acb15be2ce45958a3516c22d143338533110903763788167013501de02f800d00b600c419c804f0116043403b8a6b01ba245413d826109922e6c005804d01d703ac59c40dd809e000c95881170c1a046c0ae407780be003402d803106720d5c0278003011640b40918209022e249c13d826109920504245807701fe083427080dd188616846918c631b2a0a5408940dd80b6003419c80030062013c02f8123022e249c045902d041209ec13084c902820b0203bc00d0116016c19c902d0412017c018804f0006048c08b827b04c21324005405f8d2a037403b803100b60034045810d12fa017c0058a77009a021206ec69500ee022c535800d00b600c408680dd009a017c042c36f16c62ad40428b2a81bb016c006800b00bf19a402f40d98dd2002a03bc05b001a0ce4001808b006240b432280f100ee08541f8892701ba10bc28a846680ef00c402d800d067240b4078808b0c8a000c4bd8077124e10bc479407781b20034045805b205a19144bd8031067203c410490dd02460d5c027800310020fdc02f822500ee22dc1a340778912114c21d8077063503c606a937c81bb0ec430d83b281b31a54006805b067200c4091804f1002002c02fc6e9076203c41d9400d8116003402f813f05ca017c06e8031021a022c006813f01b22bd430a836f169e2c6c56f8b57063a2caa06cc00b03fe036209fc69501bb017c006808b006203740ef827c822f09c417840eb86de2b7c08b8b2a81bb043406e80ea82771ba438f828c81bb002c33486e902fe15ac17a8a6b0186037208bc78900c903761b7902b280a23843c4874710f2155456840c38a222acc3728b1880bf0034045805b006204b402f818701860cbc09d86e302560372074c24d131618a476340dd8276093486e82f5021a4ccc2308333049211cc10c808d1ce9030e018805b011600341a3805f030e04d4091800b03fe1c3437390fd01d213f4264939b0c6a0a9c47c873080bf1a541938123025a017c00584512762109409d80c307ca1e8c24940c3821a4ccc202939905760c346ef405f81d209c471c400d80be0034045828504f9017e006808b006204b409582f5021a4ccc116800b08b60d449df80dd0665003634a805f0116016c018810d0186046c08b813f001616e4006413f80661e8c19c411780be022c018810d022e042c006c00d0eb62caa08bc0310186046c094805f00b6002c33486e9067209c4257810392ca4892061c05f01160bd4018810d21ba03f4061813b084a036c25c86df09e9030e018805f05de1ad4044820311a20ab40658719090a3c0202fc6950062030c249827100bd030e018808b01860fdc26082028187048c09692dd11aa085431f8cff0b4a080a045c0310116028e060836123a5022e0458031020604a4051891504f6098406181a10992080a081c08b00b616bc91b80c303421b9c10140c381161a52051c05b0671022e02d80310116000c19c804f04e2028c09f8647026e030c08190e2818700c4045800300b60ce413880a308261ad410186690dd2030c257867511a1022e209803100b6022c10180c1067a460c11190e281f72cac58d86a9156a136451a408b811600c402d833904e219a437484af0236201c260408b8826022c07d41139cfa3cfc23881fa81f7080c2fc820681171ba48ee86e90cd2016c0188339009e12bc91b86b5128223441ec873d0f3d016e018833700b603ec0898003058e06c408b8573038a09049998337058e060c13482ef011509a69998337058e060c0a0802901170acc3148b6116362d3c55a8adf146a269c045808d052a086c1d68e728483044c08b85730006002c0e2c6e726861ad41778119038a1434290842f223a11a208bc1130006043408b812b0de2144c1778393038a2cb4005804d057a13d2106c4271b4631bc0cf8a90838b1c341d74117838a1ad417780fd022e0d520e2c11300060cdc9668135048208340e24241826a044c19b92cd00060834005423d91fe2cbc2d3899e841b1b9c386922b09fa1b1c364856309a60ab401484850536454c26b41859ff23f743cf411386e204b40c286950de21e542fe82850225061606c869481f7016c018833701f6000c16381b103420ba40c286b505de045c101418581f6000c28e81350c0241cc0c284cc83f72a140468d2e8363016c34a41a38b2217ac2fa8b1e830b0354120906881f704341b8818d031e04b4060869511360b44005818507761474266865c80b7) (q (ReplayFast.packedGroup 6 0x4e945ae8adf16362d5c55a808116c21d6440c401d801a00b4019801d24fe0dda03ac033001a00b48a0801d024a034a019c00d015a00b4377800d22820b14019800b256218240354033842e08b2016c695003a01d401980db082616140168af50b0a146403e40758d2a00cc57a8075001a0074092921b006601dc9d280db00fb2d8c5658adf16562ad41c8875b1d3d01de4ff800c80eb003400e860522ba1312019c69501121a544c7800d003a002c045803300ea4ddc06189df0a2e1d5c46288e10d8240ac64d822a80eb47642a98074806701dc005401d803a00340058033228201f405883710f9a2cb423b8adf070a0e4c4b58b5d15962c6c5958b4516c2028c3b383310a6a110a058c01d001a002c1b880330f9a4504409806a80fb00341b880330f9a450400e800b25620bdc014806b243609d422f406ba77e05fa019c695003a002c1b890c3067209ac004401d80d6085c34a800d00d6210c3b883710cd21e0437490c305ee00cc3a28029004e0074081406b86e20034058914124561b9c3868605045a01ac013801d066a01f4167836c816301dc058803c8067022c01982f681631a5400683710dd20bdc0148027003a01e64b286a680ef0034030c2c5005f1ba434a400d801a02c401780770b06018203bc4b705f60da405d807880c300340178077001603949748b2b0eb6002c5ae8acb168a1d9c29a806081cb02c4006883500ee03943068e1704f90396006802f025a484c29c80b1106a01dc00580e516ae07ac07883bb07920f9c19f8407022a00aa078c00b2742102c22440e5867e19fc9fa402f801a1dc42cd80e5000602c400682fb06463d0c05880e5001a0bec19180030a4203c4017841922ba183470b8b9b02fe02c4072800d05f60c8c0018521001603c6373819881cb00bc0068077165a002c20581c31656457456f80f104fa082c5ab8187150a291454b853506621d9c36a8e6c81bb230c2ab40778162085c006402f801a087c058800d0ee2083c29c8077000641248e7802f034603740058adf146a02045a28b61156a067c43840dd85f60c8c70b92a901ca0ed203bc0b1025600348ae824d06e214e43b880b1041e085c0058b2d005e102c5a780dd21862d5c0f5818300ee068e93e85568307314c62d8a4d18d231d410e84fe81bb002c5a7840b165a0dc41078401277e037403bca35049a01dc77c8f0d1bae067c1ba85a9196903760058ade8163037400687710686037400680b10b06457400190490d2a060c0058a3515be061e5958b4f134e16b45a789a7168a086c68e418381ba000c05883f3001a19a408880ae827f04649e8833e816302c434a40f19b4e284c6ba8a9306f636c2058c0dd001a1dc48ae80b101e2160c306879526761b4409f817f88a22d745658adf16c22cac5a28081156a1d9c333875b0a6a0b3209fc00d01ba45743b880b1001603c63b886e90ed61e52058c0030a72485409a81230161037606e8b6301e204fc0b3c69502bb1464105413f81ba2bd406e840b01e200345ae8acb15be28d458d8391066217dc36e86950dee09d409f915d16c22d3c33386ff050e087414982e305be039c18488eb065a0e9c1808dda827f022c07840dd81e2037400540f181e2002c5b1800d01e24574005815c81e303c45b180f1027e05761938ab5169e2b2c56f8a350d522bd436f83910be208746f083a681e304fc078875705ea2bcc56e8b4d159228cc3c483910b52059c06140f1801a160c09f80f1034605742654167810e1a520aec00d209205041bb40f185ea04fc18886df01e21e243ab88d911c6003434a81410d821a6c64d8ac4828319a49fa413fa2ba0032078c69b15b100f601e89a681bf037c54285e914e5037e2fb85eb1a5d016e6ce8289243d015e1c9845116c22b2c56f8b3916562d5c33283310755013614a8f3c807b2d3c5658adf16720d3457a4021864e2ad45b08adf146a1aa45a28295033e3bf2006c00d00b600f402b80211c2e178c09f80df02820134228839316ae03c45658adf09a20cc408b4141801a015c4138020827f0c7c379800304ea106449481138cee1a2a051c6650cce2d42010c03d00b6037c56f8b2b146a17d41c4802080af00f402d800d00ae385c2f180a30016102c5b08b5d15962b7c59c8b2b15ea0cc4299875b038e13446cd86d71635028e005804d09322cac5da875b00c3002c2288b6116ba2b2c56f8a3515ea2d143338331033e1d3441c81cc80af016c01e80570016102c01a8021809a11445b08b5d15962b7c59c8b2b16c6199c19885330eb6008202bc03d00b600347ce80610c4a17e402b837106720cec13982c280e3028c19d406180163434321840b16562ed43ad800b16c22d7456583cf15bd00f6006803d01be044c70b86f3246e17ec030902d041a2d3c0388ade80c300340898e170bf61bcc91b80df007a01845ab4113801a00f434a40df8016016e00686ed00b6037c0898e16822f2d7459c8b2b06de11ec58d41138e1a473c87e874f1be9037e06e800c80b7003402d80dd81161a5202dc0dd00b6003470b854d0c19037606e805b001a1a541bb870d257a1bb428e8735239e1d3c26486c7059e46541b5833f06720f0c35a818f08c90376006808b84ea38e2038c04d00e22b2a02dc00d007a016c2fd805f9c2e1a5202dc00d007a1bb491b805b16ae017c030c75901b6) (ReplayFast.packedGroup 6 0x161434a401d80e20e0200ac00d002a0074039812d0102385c306807d06ee14740eb8a0680fb1bcc08d80f700f9020600a8073003a03dc08d86950dee01f613a88010d0901ce0068015003a03dc19f826d00e6385c03e860d0ef2419419f826d01ee385c30687790de6486c04083e703f200ac3998739130a14843fa4081a37207e4379873913a6469203ec00d003a01cc90d833f06ee07e43824073803a016690d8694809b43cc365401d802a003400e804d025a4ccc02c860d256248ac35b800b0052122c08c807280b30054026812d001a0dfc00e80590d6e00a412f83390a4e06340c7811900fa0eec21580a680fb1474347865c80e72cac55a8a35163602045ab808d07ba3a4202cc00d06fe0074373870d06da2fbc5f680590f8d013600e800d067e01f402680730c1901f6958922b06fe0e0412f80718a5e20a2026c00d067e007400a804d17de01c41c0882904e24f4c1bf4071801a013419f86e70e1a01c2026c36d06fe0cfc1c0825f055e14bc41480bd0e2a1bbc0e585c50e6a3f1c0264073801a0dfc00a801d016a01cc19f825f050a4f4a039c00d06fe003400a801d016a0cfc12f836d07020abc2978829017a032c38a86ef00e62f82038c37f032201662918730809b0e048e38194803b0054006801d06fe04b4149804d02c6042c06f8ab5165628d45a28b1b0d521d6c3c38290809b0dfc094812d00160a4c02b826b0e160f4c02640579c721a5200ec00d067e4da434a8271003a14bc1c0800b0376009c245832701022ad451a8b1b0d523a0200ec00d067e09ac02c801d0dd219a434183d300ad01a601c826680b3016437486690d060fdc35380b280b3003437492370cd21a0c1e9833f04d6007402bc33f04d60dfc149804d8eae263c02c826706221a6c4a1830d162a3e8459f4015801a0dc419c837f002a013415182d500160e041b8833b21ba0ce40278647246e03a2026c00d06e20ce419d837f04be013c48a86b70dde1c34780870b1f761cc200ac3710672005401fc2750d290056006837106720cec1bf804f122a097c35b8015137a01a200ecb450f0e03ea00ac25f009e0f84385400d801a00548a0801d12fa1a52016cfed22ed0056016801d001a20dc311801d001a00b43178891002a15043b88125045217fc0268fed01ae1dd411a805f0f4100b6006801528a600742ff802d1c2e00fc34a404d801a0054a298334807f003400a9453005a049490d402d807e00b4038804d0016309c11393bf00ad013601f802d001601c400e800d0bfe4ac424682b3064e2d841b78ab515be1aa40264071803a00341e8801480d70a64a11402d805a01c201fc00d002a049400e82391a2246649138334805b00b4006801d007e1234035403f8bfe06b401f406b8cd21ba4006801d0bfe0054092822902c24f8402f8bbb1e020f043d1922507f602ba02fc7190e2e0332019c26d04e61b1200ac033001a00742ff805f002900f6376931c8067003400e85ff26760052016c01d206a003200ac03d0066003400e85ff0f2a1b440168b4f15962b7c58d8ab516ba2d5c19887670f1217bc1c3807d00d62d8408b8295026600541e9943d033a47641be826b106622bc23f407d807a01c6006801d0c3e1a5201ec033007a003400e85ff0f2a047401689ff0dd2309c1e5806b02b203f425c8acb15be2cac55a8b5d16722d8419883870a66043a035c771106e18bc1cd403d805a00740198583007900ce006801d0bfe002c91586950dd24c72016c01d001a189401680ab000500b600e837100e10076006801d28a600340169141218a1a52017c0c3188100b6006801d005a02b4001869502ea14842868212805b00b4017800d003a0224035402f801a007403e8089000600bc3c980d30066473c386874f0d8e1b2426982ad003600a409f848512120a6a069c69500fa007400184c11c720fa41d088d08147044419f402f8f2a48ac0174089826618244ff8089018a028c05d81c111f9028e05180a480fb034c00e800d058a1bb4409823f00f9034e00e800d058a1b4403a800322ba181411f802d0156183c0698be71816306c61a8b75185219041c380d918960a5423884e709de224c44b810d118220e40f486bb033a1d2a06cc00d058a1ba4373869481a70034016801d047e1814001915d00ea02ac30780b0818728446d18d710966363a058cb2b134e2d142598b38815708fc74b851f0a3a051484f879f0e320ca2016c00d005a182c863800a805b0074016800b10e60b42016c02d16a9028e02591d8811307dc966407d872a3e8c16c909e80eb40b416d402d805a002a019c233000500b6016800d003a27fc09d80330cd2000c0558275015e140c3e44033a6ee0b4406180330f1201d45a48aaf164a2b142d589b880eb00cc16880c326ee1d7c4cd869b0f122d3455985ab0c4100ce1688ad90d362b72016c00d01b20b1200ec00d005a4504019801d1c2e10dc2f18075001601f203ac02d003a385c2f1800d086e00cc8a0807500fb2bd406d839316ba2b2c56f8b1b16562d145ab86630ece0cc41c28535251901d60198981001a00b48a08033003a1bcc40984371c2e178c38686af134601f403a892b03cd01f658a8697162501d637086b1168e2b0c59e8b2325ce16ac24b849b201615e4619860f052636343cc401d801a00b48a08075001600740198077844e)))) (q (q (ReplayFast.packedGroup 6 0x90c1f887ed0c0e00d409a803b018e06d427b403b8506107c2eb803b076a0bf43db864c8077412c06a86b312ad00d600183f1067e1b0c2544015801a004c1bf816b002a00d413a82d5059e0ec41da933521e209140ba803a809f38646ff82010625010611e8068807705ac99a82450f2a0dfc14e82a3070200ec020860d1ff2173c0f64041a66a1e541c08003195e194401390f90f3e43cc232403ba46e4d0c7fc871b030900d600a8013067e00d48e8825902e100d6006833f00260dfc00a829f053a0a8c1c0924302d6000c00c8179276e016c32386b5009201440dc86330bae0c5c1da87bb0016093a00cc37f053a0a8c27b4015801a004c0b5838106fe005412f8019009e0cdc48a864707660edc374934304c5006600a8013001a0dfc0b580030032400ca188035074a4f7493a83d4806b0034009837f002a0064a18803521fa4bc4411403582f20dfc17e94310702000c0f993dd017633f43bd882903763e443c98669004e0f643aa4019801a0cec00a8013000605ac1da933521e200647fc80730495006699a8003048e006432984cc8033021c02f879e802b0034009816b06fe000c19f801500320e9401a882b082a057c1574035801a004c00c8035000605ac19f8015070200ec9db85fb00820ed47fc86b301aa202c039c0f307a901a64d38b390b422d3a020c7af061e20ea01dc00302d600541d283810506098c00e80c925e241f4014842f028a11aa01ac00302d60cfc00a837f2562308404f860d1dd601ca00cc00d0026000c0b5833f0702006432386b5008601448894019801a004c001816b067e00541bf805700321bec9a184d309ed0066006833f0026000c1c0810107ee1af200ac38102f20a0c13180c701764bc41da879f06521c3483984808027003400a91bb0032010470b800d002600549db837f00e60a74389828f06ed0066006801500d2004c01d818b003200d49db81f702c20dfc8e0891510a2013c03c40358c4a021a00cc015002600ec0c58339067e063406080690016058c15e810d006a006201dc013001a005401d89a080fb23e42364079808a065202ecb6116362d5c5958b390e92017201dc03b07fd01ce1c085cf0f3d01a603486e7008101a6006801523ba0e94020c69500270054006804104ea09e41c081b70f4601a42fe86f508f20fb40094069801a0054020827500d20e040db87a32486002c135807901021bbc03e80728103003400a804104ea01a41c080812562173c043c1d506fd0206020827500d2002c00a800d070206dc03c827904e22594059407d8bf630c419b812d01d101e6020800d002a088c31291dd0bf21bbc1ce407396c21e1407d4069802a05940068015008209e41388173074a0034020827904e200540b986e9268601a413a836f00e32c6c5b18a3515ea2d3c354844080d30104006827904e2005437480690d4e01c408d896480e31ba49a186b5100501a60068041002a1a9c19d827504f202a413886e9044619a43aa934302e601c40db8cb102fa0d3c034407184f209c4374896480830ce419f8371023604a4400932b067e0ce41b8812902362004610833f00fa0cfc19c83711c72002c0b18015031a030408689a114d6351400ccb610f0a023200ac00d002a272419a826b003201040398079001601c48a086f3086e02241678081175e0dc421e80fd1eca0cec76d8087021a46fc15282cb0969022600a807300e21bcc70b800d066a0e0c0ee81f905c1021e69f8da308e236f2040cf99059e0ddc37988f9012a1c4c39a4079801a05a43e040738082003400a8071050a0242020c019001a005419a8071102601040068015066a006419d837104724664267837e80e3006434a4041825e0ffa00cc00d002a0cd413a801925621bbc302828513f900660068015091a0104a2180190fe5010600680152886010408f848d066a04cc13a807101221ba403c807280e3003400a833500820cdc099812504ea123430282c50dd2002c185837f055e0c143cf860f00cb02c45654041801a0dfc00a833504ea1234a218065008201c4039c10b16362ad45958b63168a2bd45a7807306de0e2c3ad8787011d01c6149800d002a0cd413a8041012219a4374848d28860194135856b069e40ac470881b10f2263c1888683119a0f4c4c189cc8083005419a8275067601041b840658c12141c3ee401580e204340068015010206840958a77010e0dfc044800b27ae2d845ab8b2b146a2bd459c836f0daa0e34032408d96562ce41b780648113003438682ab2706212c1b8811b025200aa043c01502ba003404080150256068453b807106fe021c00593d701361adc0b18bb512e2097c35583d316c22ad45cc8b2a810f020400a81a10509020634a8015010201c403e8337082613cc86e80e881030054006815d00e20dfc03e825f010e1ada03ec33909e60dc2038c00d06fe020403e8071067e00541678f4306ed020600a800d00e201f40d0833f06fe097c142801c80fb003400a807103420cec1b8833f0a3209c4142852f06fe47040658715136101c600a816700e101ce5a28b390c222d3a026d195009901c634a8071001a005420986f500e6002c9eb93b100fa1a0c1bf874f083901f65da816314ee0f4c1f98971251e0c0c5d98d7b193a35ac66f94570b7901ce00a866923b600541f98087017101c619d8371002a) (ReplayFast.packedGroup 6 0xc35a80010ee644341408049128219a4034c11908da0dda003c0010006005c1778703000600043b989890d2a00040018017026e0144808832705de1ad400382b30076053c00d40658ee612741af405d8df21dcc19c910305c6161c073832d018e4b9202cc0c7003d00e6137869480670cdc1ac4017802e1a52007c00f2225005e0018123002e4c940e78492802f000c09a812300021dcc00b82f30959005e001812300021dcc00b87550a7a0f1400380690037056c18340179366000a003c7a3015d000e001837f0002006c3a9833f000e005c4f88773101900c637c82d7013210e2003c0590002006c3a9800713e20cfc93b8127002f1dcc00b821125ad001e34a803100361d4c020822300361d4c018804104f200cc02e80fd00021dcc03284c70212041c00380a1017a02fc01a871b0f31001e37a80010d064074126803907e6338c2268007132101a63b980c710b5019600d87530062010413c82710dea00043b980f912920d9202ec031248a01ec1fe8376806700043098031003600cc209806e80831bd43424033806201ec4fc83768063006c3a980010ee600c490d833f0082214c34a8e1700661832022c46506ed01060008031067e486c00d875300061dcc3098041008a1a549ec86f317ea013c1bb851d08c9010642a801a8063019402e804100361d4c00186950992002c01889a6808301740328001203a006c3a980030a7a14ec29f806909920cfc9b482c900822e6c59681bf049a0bd401c8379001603fc1a08a5880d31a5402ec01b00ba088c19f405d80ca01a430692b10006006c02e806900ca000480e80fd001601c2034c01b0a7e14f43d1833e80cb000400d877300ca27c43a9814f002e203419f40658002184c00d806500d201be19f892711e101a603280010ee6006c3a9814f002e000c80e86010b7e174c03486fb246d01a63b986cf067e1c64406406580021dcc00d8753029e005c309800300ba0c1a030c0010ee645a412a807f026101760c99130808b43e402a402182a20d7a00dc01b004200043b987550006407419f8fed008a09cc37c804f0d2a473c80a802d046212ec1bb851308c90116493827b0ce60114025805300ba016c34a405d82de004a01dc0fd049a262c01d8f071e1e0ae4788405b83fe0a12011c0d10775007601a83250871006e01080010ee61d54001801d067e3fb4011805d0d2a385c379860d009e0f8c5fa804d003611a41bb404d8e1a0ee48a7402380021dcc19f8fed003a00843aa8003203a487c2b485670976014c20487930ce609ec026804f0046038c235802f05c1013e886804e803712ec206801b0ce5007601080010ee61d540018deb067e3fb402e827300c240540168231097609ac000877300b6007442f406184e619bc37693d1009a00043b9801d00bf11a4009405d924e09ec9e880452226004a02dc00700b9013e80182e080772a9450c8aa7132609fc55a403581764faa017c97f22f5008e337870d06d6453a010c0010ee61d54008866b067e19fc13c801d222609540538014803b07c4007d069017e03bc007401595f2288457d899704fe2c22008c5690cfe0cfa007cbf508c500360058020800700044548001067e097c3b9855700060cfc167836d00b2000e00088a91dc600043b980030ea60cfc8fb80c71081000e3b9801c800300341bf8001001e000c0068c6d22ba05ac19a812513921dc412f8f99002a05a490d82a30fe2150c1e684bb002216240c486370f361c6c04a80ec802b003c0068001000645747cc816b066a097c0928771004602443a985430a8a00543fe8809008a16040ca87ef0846004a011c771003b10743aa4003801a0dfc00e800f001a00043b88003025e0a7c14b8023079a047c43f401d8006003c000800d22ba02440a5918880070004006800f1daa27243b8833b067e0dc4001915d06fe0e04a1684d3085a097c0d591890c6e111440488050fb24ef49e69275289a15fc232400f80021dc42cd800d06fe003c006800125e6281a00cc93b097d003e007800d24360a8c000838125e6101c0dd40158cd2028a009c3bb014e459c09e400f80021dc40068381285a3bbc8c44001801a004c001837f000227240078169053a0a7c40287f3017e108400a816b0fa2000a00ac4e509c61e7a007c00d002600048dd816b0006003c30590c522ae10b404b8075047e02ac307800b005d003e0068013000227241bf8003002a3e6404883a5001e0ed49ee92750a35003e8dd89c907020244001823b03a6003c0d3805f067e1e7c87884e30999005600680010026005403a91bb000602ac307823f0c0a05ac0058064802b003400980011392427c4118060800300340098381248605ac00a801d09a23e7421f80fd0002006413191d080033e741bf829d09a20a8c15b848f000610c40b58381073e0dcc19d833f05a60b3c1da933521e23fe40c28fdd101614140d780cf24de1c740e8804f00021404948820506263a0a000c04f0002024c858806e803b05ac1bf801d025606842b983a509a612048e0833e803b05ac1c08003006a007419f86470d6a0fd40219112803b05ac1c0837f0006097c00e803b00d2016c8e0943102bd016e0b282a910520fcc02d406981764cd40f983b480b706ec282802701c212fa01dc143210d007620992bd02f2007201ac16b07020dfc001932f042a)) (q (ReplayFast.packedGroup 6 0x1dcca21827504e21ba4334801301f225243aa40078002000c77d833f000e0e041bf88a903b6074c0ec915d0012024470b80010ee6000c19f80070702074c0ed81d906fe3bec454915d00123e6442d400985561c2446740078006000419f91d90ee6001c004800b13e2079470b86f303ea0c842ff81db03c2155c0d18197096e055a005c00b0d2900260018007007a000c000833f023e04bc00384fd00161bb4004870902920a841ef83bc8017001c21a8002800f000c000833f23b240443b98007002a00444f8914100160064090801b0ea601dc2ff83e307d627bc0668bf505da0dda00dc00300224504000833f23b2001c0058c27002a4efc8088227021a006c60880ea8037004400c80010ee61d540019141067e476409089f106ee002497988f90f3a15fc231401980060cfc097811f0299002e00a800a80231a540009011000e0054001833f025e047c08691d90ee6004405b88010a8201040058227184e0212008c003067e04bc08f8801002a0004003800323b23bec02080190016004200cc003000247640039377002a35143b987550a622cb4808833f021a002c11383bf165500560008773239e015a008cb4f134e16b459540098002000c8ec833f023e0ce43b9875500aa152c1bb83cd08d2118c077911c800f000c0008773000e27c40a7885d0fb5001e34a915d0002000c16286ef0dd2053c19f811f1df6006a001c0010ee6000c1b1800706fe4a241ac40078002001c4f8800306c61dcc008927706b1001e000800316e6000400187730012001c008825d030249dc85d80cb028e2024006cbf507ad001e00480010ee60044138800680131a54000877300060d8c0068129196e3f64861801104d609c4009800b0011004e3748364802300040b68002801b000496c8002800b2004362400380020014001837f0ee60034944835e801b0e0400991c6800b0014006927704ba000c00089f1168244443178773018e06f434a893f0fbe055486485c6801b0034002800110561c0a006c005000600043b992e104ca001e5a0879a800b00043b980050066001400882ef0d6a00340008003000e19cc01492de800f001400886b50002000c00384b7002a0be42148c212832330c2ba4015800a004435a800d0006001c9799231096e121c01192b125161832008c00d000e001400180010ee614e409a81a300221bcc21f819a802300043b9835f0006457410f800725ae0e6409c8005001a00440958b9b2666404417a8b2d13e24bcc086800b27320ccc11b81530eb20ddc47c846b00ce05dc46287e4802300140918059000d003600081c9000f003401f8695000a00441778007001a000400187730dee160c45c8015008200c400c802f05c500c6494802f813a256c40040158dee0bbc00a849500330bf498a401585de24a403c84ed04ad004601c800d800a000c0008773001a0cdc1ae81550bda14e418a400d8006160c34a8007000a00440008253001900460008005000626cc970400d91720bbc159800c800f001434a800300021dcc0a08070800b000c0008773000a001c19f827304da008c00a92f313e212dc70b802f002618348c98011097600c400c402f8e12004200bc1f101d90046008802a800f00040018773002a0cfc0038927002e00b4014c7730b020d7a011d15d0005005e0e48000802b001c34a40138ee6166a003c001067e000c008893e800b00140008007000500463b9895a800f0cfc01b921b0a72087c9708773242612ec016820f0b8e1862002c00300024b8419f8261000a09ec0299212800b000c29c800100224b82001c0011152000c0008773000a0cdc036833702460d6a002c001000e27c4001801705de0a2c00b80030002001c3b980050026134400a81c9078d005600280070006005c00980010de6385c177877300e20c6404c8112802700043b991cf0de60374476819a800b008c001801705de000480880070ee6004c01486f1002a144c17c805b088e0f1c028804900090056000901113e2000c3b992dd04aa00ec19280f519fe0052014c0010ee6000c00b82ef0026008c0038029239e000c35a8119000240444f88773088e0f1c02183e300762fd419280f5008900a6000877306b2001c3778017004600043b9800305de004c80886b513e24ac4306804d26b21a2c1f1805122d200a409b81b311f1008e0009011000e005c00187730342018c01191cf078d008e00380010ee64f644f8814f002e000c00f835d0342008c06685230dde1a2c014d169081e454c1ea40238dde01443454017800e04ac00180010ee6001c00b84ad024640444f8805d051600a4822855f0ac21aac01192d706b600d48b0911d00bd008e4f88773029e4f6401785bf17ea1f0c348802280bb0004001812300c90166377894e805f03543d692dc802f04d409186e709fa0d22009c0590559001e00b800300021dcc003833700d9001e001801705de00043b990110026001c37c82ff0d2a022c02080750ea6262402e40138006005c177800700260a2c2e480bd04ad004e000800706724044001801705de1ad43b9806900e601d403c9153005e01bc08c846d002501e616f82dd0dee01242234075856a016602c835e80e70bbc3b986130aae0f1c037c6f7092901a600083392022000c35a87730dda01bc1a282e305fa454c8bd806900e319a40f180ae80df) (q (ReplayFast.packedGroup 4 0xb409f854b25e612dc006807d089d0036886919b0e21002e0088001203a000c0038009000a003c77d87731c2e01ac005892703520f8c041802d027e011c2a0800c8023000c0008007000a27c493b8efb0022005400989f702aa12dc33f80cd003207c48018416803301f42e140158ee60082009c0010ee6000c00380050dde002400792b10bfe09d480e89f1003a4b5a008c001000e001400182710ee6510c4a6400f93e249dc3b98605029e204c958892703ee00b40078337072d003e302806b001617543ed40058d2a001c00080031df6001408f833704e209d43b9893f062a0e5ca3e8010800b000400480050f26004c0078155060d003e00080031df61dcc4ff80050f26004c00a80270012510c0078060802b000c000833b000e002477d867f13ee0d4c18340138002000c00382710ee6510c40088090d0500160018001000e09d4129801304e21dcca218efb00d600140d281050032005405240198ee607bc1288015817a2032009c00704e209d400180010ee6510c77d8605058a053c33e875504ee001419b915d0023007c9e44005800a002a004c00100063bec004837f11520a8c94487730f3600a49e64009800e000c000877300124504915870d0bfe1e641b6925f03f900260018001000e002434a400b80d60314025822e8013) (ReplayFast.packedGroup 3 0x4cb400080031df61dcc0038009000a0e044e4837f115206ac944825f22ba24fc1ac880901223e6419b81690e4e0b3c01583cd00161ce447c801680171dcc42d40058016001400191410d29002e00290c50005001600380010ee600144f89277006600040018007001200144f892771df61dcc008800b004a009c0bd81f7002a155c21b86f3009e43e41bb88f908ca45848b1842e801700040018007001200144f892771df61dcc0058793001a09b42ab806525e612dc3e2859701990036001800b0c1217fc0088001203a001c0048005001e27c477d8773124e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34867 : (runProg 6 (evenMask 217) (s34867,get4 s34867 0) p34867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h115 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34867 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R Z4871 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,Z5455,Z1757,Z1757⟩,⟨(R u126 Z2386 126),Z6772,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R Z192 u84 84),Z3715,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z938 u20 20),Z5029,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1909,Z5600,Z1909,Z1909⟩,⟨Z2605,Z6986,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3903 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R Z5698 u115 115),Z2055,Z2055⟩,⟨Z2828,Z7370,Z2828,Z2828⟩⟩,⟨⟨Z574,Z4590,Z574,Z574⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z5242 u115 115),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2228,(R Z5791 u115 115),Z2228,Z2228⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7837 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,(R (R Z4909 u20 20) u84 84),Z778,Z778⟩,⟨Z1792,Z5475,Z1792,Z1792⟩,⟨Z2428,(R Z6843 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R Z294 u69 69),Z3758,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1056,(R (R Z5061 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1949,Z5618,Z1949,Z1949⟩,⟨(R u52 Z2677 52),(R Z7049 u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z473,Z4082,Z473,Z473⟩,⟨Z1224,(R (R Z5150 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2075,Z5722,Z2075,Z2075⟩,⟨(R u52 Z2885 52),(R Z7508 u108 108),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z620,(R (R Z4762 u20 20) u84 84),Z620,Z620⟩,⟨Z1614,Z5265,Z1614,Z1614⟩,⟨Z2249,Z5824,Z2249,Z2249⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z801,Z4960,Z801,Z801⟩,⟨(R u52 Z1826 52),Z5497,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2461,Z6885,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z327 71),Z3806,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1084,(R (R Z5095 u20 20) u84 84),Z1084,Z1084⟩,⟨Z1973,Z5641,Z1973,Z1973⟩,⟨Z2758,(R Z7163 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z518,(R (R Z4177 u20 20) u84 84),Z518,Z518⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5168 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),(R Z5743 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R (R Z7648 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z651 u69 69),Z4811,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1689 65),Z5286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2304,(R Z5863 u115 115),Z2304,Z2304⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R Z4997 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z5549,Z1857,Z1857⟩,⟨Z2507,Z6903,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z344 7),Z3859,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),(R (R Z5115 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z5672,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2789 62),(R (R Z7261 u95 95) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z545,Z4434,Z545,Z545⟩,⟨(R u90 Z1421 90),(R (R Z5188 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨(R u57 Z3021 57),(R (R Z7750 u28 28) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z691,Z4845,Z691,Z691⟩,⟨Z1735,Z5308,Z1735,Z1735⟩,⟨(R Z2347 u125 125),(R Z6497 u95 95),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),Z4881,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,Z5461,Z1761,Z1761⟩,⟨(R u126 Z2393 126),(R Z6789 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),(R Z5037 u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1921 u69 69),Z5604,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2611 u122 122),(R Z6995 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3978 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5136 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2059,Z5703,Z2059,Z2059⟩,⟨(R Z2850 u63 63),(R Z7413 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z580,Z4666,Z580,Z580⟩,⟨(R u62 Z1510 62),Z5247,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2236 u108 108),Z5800,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z785,(R (R Z4913 u20 20) u84 84),Z785,Z785⟩,⟨(R Z1814 u115 115),Z5479,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u127 Z2433 127),Z6856,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R Z298 u69 69),Z3763,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1064,(R (R Z5065 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1954,Z5623,Z1954,Z1954⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7103 u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4130 u20 20) u84 84),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1231 u84 84),(R (R Z5154 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2079,(R Z5727 u115 115),Z2079,Z2079⟩,⟨(R Z2902 u64 64),(R Z7557 u108 108),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z629,Z4772,Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),Z5270,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2253,Z5832,Z2253,Z2253⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z805,Z4971,Z805,Z805⟩,⟨(R u52 Z1830 52),Z5503,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2475 u64 64),Z6889,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3823,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1100,(R (R Z5099 u20 20) u84 84),Z1100,Z1100⟩,⟨Z1977,Z5648,Z1977,Z1977⟩,⟨(R Z2767 u125 125),(R Z7198 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z523,Z4194,Z523,Z523⟩,⟨Z1359,(R (R (R Z5173 u20 20) u84 84) u115 115),Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z5750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z7708 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,Z4828,Z657,Z657⟩,⟨(R u65 Z1698 65),Z5290,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2318,Z6029,Z2318,Z2318⟩,Z3385⟩⟩,⟨⟨⟨Z156,Z3677,Z156,Z156⟩,⟨(R Z859 u89 89),Z5004,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5564,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2538 121),Z6910,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3864,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5678,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2803 126),(R Z7268 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z550,Z4478,Z550,Z550⟩,⟨(R u90 Z1432 90),Z5212,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5771,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7769 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4856,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1741,Z5431,Z1741,Z1741⟩,⟨(R u62 Z2356 62),Z6713,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z4892,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨Z2402,Z6811,Z2402,Z2402⟩⟩,⟨⟨Z269,Z3737,Z269,Z269⟩,⟨(R Z969 u115 115),Z5045,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1925,Z5609,Z1925,Z1925⟩,⟨(R u52 Z2623 52),Z7010,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z453,Z4014,Z453,Z453⟩,⟨(R Z1205 u20 20),(R (R Z5141 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨Z2855,(R Z7440 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z589,Z4749,Z589,Z589⟩,⟨Z1554,Z5255,Z1554,Z1554⟩,⟨(R Z2240 u108 108),(R Z5808 u115 115),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,(R (R Z4917 u20 20) u84 84),Z791,Z791⟩,⟨Z1818,Z5484,Z1818,Z1818⟩,⟨Z2440,(R Z6865 u108 108),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z314 7),Z3780,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1073 u69 69),(R (R Z5069 u20 20) u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1962,Z5628,Z1962,Z1962⟩,⟨Z2731,Z7145,Z2731,Z2731⟩⟩,⟨⟨Z484,(R (R Z4142 u20 20) u84 84),Z484,Z484⟩,⟨(R u57 Z1248 57),(R (R Z5159 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R (R Z2925 u116 116) u128 128),Z7605,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z637,Z4780,Z637,Z637⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5274,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2257,(R Z5845 u115 115),Z2257,Z2257⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z809,Z4980,Z809,Z809⟩,⟨(R u52 Z1834 52),(R Z5516 u115 115),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2484,Z6893,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z335 7),Z3830,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R (R Z5105 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5656,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,(R Z7223 u108 108),Z2772,Z2772⟩⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨Z1376,(R (R (R Z5178 u20 20) u84 84) u115 115),Z1376,Z1376⟩,⟨Z2151,(R Z5756 u115 115),Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R (R Z7734 u28 28) u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z678,Z4834,Z678,Z678⟩,⟨(R u65 Z1704 65),(R Z5298 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2330,Z6043,Z2330,Z2330⟩,Z3412⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3692,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z899 90),Z5009,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R Z5577 u115 115),Z1879,Z1879⟩,⟨(R u121 Z2551 121),(R Z6928 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3874,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R Z5123 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5684,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2812 126),Z7278,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z557,Z4498,Z557,Z557⟩,⟨(R Z1445 u84 84),Z5218,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2194,Z5777,Z2194,Z2194⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7783 u95 95) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z705,Z4861,Z705,Z705⟩,⟨Z1749,Z5437,Z1749,Z1749⟩,⟨(R u62 Z2364 62),(R Z6739 u95 95),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R (R Z4904 u20 20) u84 84),Z770,Z770⟩,⟨Z1788,Z5470,Z1788,Z1788⟩,⟨(R Z2422 u63 63),(R Z6835 u108 108),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨Z1046,Z5054,Z1046,Z1046⟩,⟨Z1931,Z5613,Z1931,Z1931⟩,⟨(R u52 Z2669 52),(R Z7031 u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z467,(R Z4030 u115 115),Z467,Z467⟩,⟨Z1212,(R (R Z5145 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2071,Z5714,Z2071,Z2071⟩,⟨(R u127 Z2866 127),(R Z7464 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4758 u20 20) u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1577 u63 63),Z5261,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2245,(R Z5818 u115 115),Z2245,Z2245⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z797,Z4924,Z797,Z797⟩,⟨Z1822,Z5492,Z1822,Z1822⟩,⟨(R u127 Z2446 127),Z6875,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3800,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R (R Z5090 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1968,Z5635,Z1968,Z1968⟩,⟨Z2743,Z7153,Z2743,Z2743⟩⟩,⟨⟨Z493,(R (R Z4162 u20 20) u84 84),Z493,Z493⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5163 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R Z5738 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7623 u108 108),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z646 u69 69),Z4804,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1659,Z5279,Z1659,Z1659⟩,⟨Z2261,(R Z5854 u115 115),Z2261,Z2261⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1838 52),(R Z5537 u115 115),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6897 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3840,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,(R (R (R Z5110 u20 20) u84 84) u115 115),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5663,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2781 62),(R Z7250 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z540,Z4362,Z540,Z540⟩,⟨(R (R Z1389 u89 89) u95 95),(R (R (R Z5183 u20 20) u84 84) u115 115),(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨Z2161,Z5761,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z683,Z4839,Z683,Z683⟩,⟨Z1724,(R Z5303 u115 115),Z1724,Z1724⟩,⟨(R Z2342 u125 125),(R Z6335 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3422⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3708,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z910 90),(R Z5016 u115 115),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1902,Z5589,Z1902,Z1902⟩,⟨Z2585,(R Z6955 u108 108),Z2585,Z2585⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R u7 Z1148 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5691,Z2044,Z2044⟩,⟨(R u126 Z2818 126),(R Z7297 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4554,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1469,Z5229,Z1469,Z1469⟩,⟨Z2210,Z5784,Z2210,Z2210⟩,⟨(R u52 Z3079 52),Z7800,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z714 7),Z4865,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z5445,Z1753,Z1753⟩,⟨(R u126 Z2377 126),(R Z6744 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4873,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z5456,Z1758,Z1758⟩,⟨(R u126 Z2388 126),(R Z6775 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z5033,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1914,Z5601,Z1914,Z1914⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6988 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3939,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5133 u20 20) u84 84) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,(R Z5699 u115 115),Z2056,Z2056⟩,⟨(R Z2847 u63 63),Z7378,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z575,Z4594,Z575,Z575⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5243,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2232,Z5794,Z2232,Z2232⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7843 u108 108),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,(R (R Z4910 u20 20) u84 84),Z779,Z779⟩,⟨Z1796,(R Z5476 u115 115),Z1796,Z1796⟩,⟨Z2429,(R (R Z6844 u28 28) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R Z295 u69 69),Z3759,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1058,(R (R Z5062 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1950,Z5619,Z1950,Z1950⟩,⟨(R u52 Z2678 52),Z7052,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u90 Z476 90),Z4086,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1228,(R (R Z5151 u20 20) u84 84),Z1228,Z1228⟩,⟨Z2076,Z5723,Z2076,Z2076⟩,⟨Z2888,(R Z7518 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z625,(R (R (R Z4763 u20 20) u84 84) u115 115),Z625,Z625⟩,⟨(R (R Z1628 u28 28) u64 64),Z5266,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2250,Z5826,Z2250,Z2250⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z802,Z4963,Z802,Z802⟩,⟨Z1827,(R Z5499 u115 115),Z1827,Z1827⟩,⟨Z2463,Z6886,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z328 71),Z3808,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R (R Z5096 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1974,(R Z5644 u115 115),Z1974,Z1974⟩,⟨Z2761,(R Z7169 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z519,(R (R Z4178 u20 20) u84 84),Z519,Z519⟩,⟨Z1341,(R (R Z5169 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5744 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z7668,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,Z4814,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5287 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2310,(R Z5864 u115 115),Z2310,Z2310⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5557,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),(R (R Z5116 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z5673,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2790 62),Z7265,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z546,Z4458,Z546,Z546⟩,⟨(R u90 Z1423 90),(R (R Z5190 u20 20) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z7754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,Z4847,Z693,Z693⟩,⟨Z1736,Z5310,Z1736,Z1736⟩,⟨Z2348,(R (R Z6587 u95 95) u108 108),Z2348,Z2348⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z4884 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,Z5462,Z1762,Z1762⟩,⟨(R u126 Z2394 126),Z6794,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z247,Z3732,Z247,Z247⟩,⟨(R (R Z966 u84 84) u115 115),Z5039,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1922 u69 69),Z5605,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6996 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R Z436 u89 89),Z3990,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1196,(R (R Z5138 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2061,Z5705,Z2061,Z2061⟩,⟨(R Z2851 u63 63),(R Z7419 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z583,(R (R Z4733 u20 20) u84 84),Z583,Z583⟩,⟨(R u62 Z1515 62),Z5248,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2237 u108 108),(R Z5802 u115 115),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z787,(R (R Z4914 u20 20) u84 84),Z787,Z787⟩,⟨(R Z1815 u115 115),Z5481,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u127 Z2435 127),Z6858,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3764,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R (R Z5066 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1955,Z5625,Z1955,Z1955⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z7114 u108 108),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z481,(R (R Z4131 u20 20) u84 84),Z481,Z481⟩,⟨Z1232,(R (R Z5155 u20 20) u84 84),Z1232,Z1232⟩,⟨Z2080,Z5728,Z2080,Z2080⟩,⟨Z2908,(R (R Z7588 u28 28) u95 95),Z2908,Z2908⟩⟩,⟨⟨Z631,Z4774,Z631,Z631⟩,⟨(R (R Z1632 u28 28) u64 64),Z5271,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2254,Z5833,Z2254,Z2254⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z806,Z4972,Z806,Z806⟩,⟨Z1831,Z5504,Z1831,Z1831⟩,⟨(R Z2477 u64 64),Z6890,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3824,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1101,(R (R Z5100 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u7 Z1981 7),Z5650,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z7203,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z525,Z4241,Z525,Z525⟩,⟨(R Z1363 u28 28),(R (R Z5174 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2131,Z5753,Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z7713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z663,Z4829,Z663,Z663⟩,⟨(R u65 Z1700 65),Z5294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2320,Z6031,Z2320,Z2320⟩,Z3386⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3689,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z864,Z5005,Z864,Z864⟩,⟨(R (R Z1869 u108 108) u116 116),Z5570,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2541 121),Z6911,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5680,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2806 126),Z7273,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z551,Z4482,Z551,Z551⟩,⟨(R u90 Z1433 90),Z5214,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2187 u122 122),Z5772,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7772 u95 95) u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z702 u94 94),Z4857,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z5433,Z1743,Z1743⟩,⟨(R u62 Z2358 62),Z6724,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z754 u95 95),(R Z4896 u115 115),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1771,Z5467,Z1771,Z1771⟩,⟨Z2403,(R Z6814 u108 108),Z2403,Z2403⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨Z1023,(R Z5049 u115 115),Z1023,Z1023⟩,⟨Z1927,Z5610,Z1927,Z1927⟩,⟨Z2632,Z7017,Z2632,Z2632⟩⟩,⟨⟨Z458,Z4018,Z458,Z458⟩,⟨Z1206,(R (R Z5142 u20 20) u84 84),Z1206,Z1206⟩,⟨Z2068,Z5711,Z2068,Z2068⟩,⟨(R u127 Z2859 127),(R Z7446 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z593,(R (R Z4751 u20 20) u84 84),Z593,Z593⟩,⟨Z1556,Z5258,Z1556,Z1556⟩,⟨Z2241,(R Z5809 u115 115),Z2241,Z2241⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,(R (R Z4918 u20 20) u84 84),Z794,Z794⟩,⟨Z1819,Z5485,Z1819,Z1819⟩,⟨(R u127 Z2441 127),Z6866,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3782,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1074 u69 69),(R (R Z5070 u20 20) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1963,Z5629,Z1963,Z1963⟩,⟨Z2735,Z7146,Z2735,Z2735⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4150 u20 20) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u57 Z1250 57),(R (R (R Z5160 u20 20) u84 84) u115 115),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R Z5733 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7608 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z638,Z4781,Z638,Z638⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5275,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2258,Z5848,Z2258,Z2258⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z810,Z4983,Z810,Z810⟩,⟨(R u52 Z1835 52),Z5519,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2489,Z6894,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z3833,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R (R Z5106 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5659,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2774 62),Z7227,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z532,Z4330,Z532,Z532⟩,⟨Z1377,(R (R Z5179 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2157,Z5757,Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z679,Z4835,Z679,Z679⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨Z2332,(R Z6217 u108 108),Z2332,Z2332⟩,Z3413⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3694,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z907 90),Z5010,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1894,(R Z5579 u115 115),Z1894,Z1894⟩,⟨(R Z2556 u115 115),Z6934,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u71 Z369 71),Z3875,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R (R Z5124 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R u126 Z2813 126),(R Z7279 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z561,Z4506,Z561,Z561⟩,⟨Z1447,Z5219,Z1447,Z1447⟩,⟨Z2196,(R Z5779 u115 115),Z2196,Z2196⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7787 u95 95) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4862,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,Z5439,Z1750,Z1750⟩,⟨(R u62 Z2365 62),Z6740,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,(R (R Z4906 u20 20) u84 84),Z771,Z771⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨Z2423,(R (R Z6839 u28 28) u95 95),Z2423,Z2423⟩⟩,⟨⟨Z291,Z3754,Z291,Z291⟩,⟨Z1049,(R (R Z5058 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1936,Z5614,Z1936,Z1936⟩,⟨(R u52 Z2671 52),Z7041,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u90 Z469 90),Z4042,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1217,(R (R Z5146 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2072,Z5715,Z2072,Z2072⟩,⟨(R Z2874 u115 115),(R Z7470 u108 108),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4759 u20 20) u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1578 u63 63),Z5262,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2246,Z5819,Z2246,Z2246⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3606,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z798,Z4931,Z798,Z798⟩,⟨Z1823,(R Z5494 u115 115),Z1823,Z1823⟩,⟨Z2449,(R Z6878 u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5091 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨Z2744,(R Z7154 u108 108),Z2744,Z2744⟩⟩,⟨⟨Z503,(R (R Z4166 u20 20) u84 84),Z503,Z503⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5165 u20 20) u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z5739,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2935 57),(R Z7627 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z647 u69 69),Z4807,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1663 1),Z5282,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2262,Z5857,Z2262,Z2262⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),Z4991,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z5540,Z1845,Z1845⟩,⟨(R Z2504 u128 128),Z6898,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3841,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,(R (R Z5111 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5665,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2783 62),(R (R Z7253 u28 28) u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z541,Z4382,Z541,Z541⟩,⟨(R (R Z1390 u89 89) u95 95),(R (R (R Z5184 u20 20) u84 84) u115 115),(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨Z2162,Z5762,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z685,Z4840,Z685,Z685⟩,⟨Z1726,(R Z5304 u115 115),Z1726,Z1726⟩,⟨(R Z2344 u125 125),Z6345,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3424⟩⟩,⟨⟨⟨Z189,Z3710,Z189,Z189⟩,⟨(R Z913 u84 84),Z5018,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z5596,Z1903,Z1903⟩,⟨Z2592,Z6964,Z2592,Z2592⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R (R Z5129 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z5693 u115 115),Z2047,Z2047⟩,⟨Z2821,(R Z7303 u108 108),Z2821,Z2821⟩⟩,⟨⟨(R Z571 u28 28),Z4562,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1470,(R Z5230 u115 115),Z1470,Z1470⟩,⟨Z2212,Z5786,Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7808 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4866,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R Z5449 u115 115),Z1754,Z1754⟩,⟨(R u126 Z2380 126),(R Z6754 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4874,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,Z5458,Z1759,Z1759⟩,⟨(R u126 Z2390 126),(R Z6783 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z5034,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u69 69),Z5602,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6992 u28 28) u95 95),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3947,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R (R Z5134 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,(R Z5700 u115 115),Z2057,Z2057⟩,⟨Z2848,(R Z7379 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z577,Z4614,Z577,Z577⟩,⟨(R u62 Z1504 62),Z5244,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2233,Z5798,Z2233,Z2233⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,(R (R Z4911 u20 20) u84 84),Z780,Z780⟩,⟨Z1802,Z5477,Z1802,Z1802⟩,⟨(R u127 Z2430 127),(R Z6849 u95 95),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R Z296 u69 69),Z3760,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,(R (R Z5063 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1951,Z5621,Z1951,Z1951⟩,⟨(R u52 Z2680 52),(R Z7064 u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u90 Z478 90),Z4114,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R Z1229 u84 84),(R (R (R Z5152 u20 20) u84 84) u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2077,Z5725,Z2077,Z2077⟩,⟨(R u52 Z2890 52),Z7547,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z626,(R (R Z4765 u20 20) u84 84),Z626,Z626⟩,⟨(R (R Z1629 u28 28) u64 64),Z5268,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2251,(R Z5828 u115 115),Z2251,Z2251⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z803,Z4964,Z803,Z803⟩,⟨(R u52 Z1828 52),(R Z5500 u115 115),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2469,Z6887,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z329 71),Z3818,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1093,(R (R (R Z5097 u20 20) u84 84) u115 115),Z1093,Z1093⟩,⟨Z1975,(R Z5645 u115 115),Z1975,Z1975⟩,⟨Z2764,Z7176,Z2764,Z2764⟩⟩,⟨⟨Z520,(R (R Z4179 u20 20) u84 84),Z520,Z520⟩,⟨Z1352,(R (R Z5170 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u121 Z2125 121),Z5747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),(R Z7698 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z653,Z4824,Z653,Z653⟩,⟨(R u65 Z1694 65),Z5288,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2313,(R Z5866 u115 115),Z2313,Z2313⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z5002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u108 108),Z5559,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),(R (R Z5117 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z5676,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2792 62),Z7266,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z547,Z4470,Z547,Z547⟩,⟨Z1426,Z5208,Z1426,Z1426⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5769 u115 115),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z3032 57),(R (R Z7755 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z696,Z4852,Z696,Z696⟩,⟨Z1739,Z5418,Z1739,Z1739⟩,⟨(R u62 Z2351 62),(R Z6639 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4886,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨Z2396,Z6799,Z2396,Z2396⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R (R Z967 u84 84) u115 115),Z5040,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1923 u69 69),Z5606,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u52 Z2619 52),(R (R Z7005 u95 95) u108 108),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,⟨Z1197,(R (R Z5139 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2062,Z5708,Z2062,Z2062⟩,⟨(R u127 Z2853 127),(R Z7424 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z584,Z4739,Z584,Z584⟩,⟨(R u62 Z1516 62),(R Z5253 u115 115),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2238 u108 108),Z5803,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z788,(R (R Z4915 u20 20) u84 84),Z788,Z788⟩,⟨(R Z1816 u115 115),Z5482,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u127 Z2437 127),(R Z6859 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3776,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u69 69),(R (R Z5067 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨(R u52 (R Z2691 u20 20) 52),(R (R Z7133 u28 28) u108 108),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4134 u20 20) u84 84),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1233 u84 84),(R (R Z5157 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2081,Z5729,Z2081,Z2081⟩,⟨Z2914,(R Z7590 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z632,Z4777,Z632,Z632⟩,⟨Z1649,(R Z5272 u115 115),Z1649,Z1649⟩,⟨Z2255,Z5835,Z2255,Z2255⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z807,Z4977,Z807,Z807⟩,⟨(R u52 Z1832 52),Z5506,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2480 u64 64),(R Z6891 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3825,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1102,(R (R Z5102 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u7 Z1984 7),Z5653,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),Z7204,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z526,Z4242,Z526,Z526⟩,⟨(R Z1364 u28 28),(R (R Z5175 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R u57 Z2948 57),(R Z7714 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z675,Z4830,Z675,Z675⟩,⟨(R u65 Z1701 65),Z5295,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2323,Z6033,Z2323,Z2323⟩,Z3388⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,⟨(R u90 Z895 90),Z5006,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5573,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2542 121),Z6912,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5682 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),(R Z7274 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z553,Z4486,Z553,Z553⟩,⟨(R u90 Z1436 90),Z5216,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5774 u115 115),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u121 Z3047 121),(R Z7777 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4859,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,Z5434,Z1744,Z1744⟩,⟨(R u62 Z2360 62),(R Z6727 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z4899,Z758,Z758⟩,⟨Z1773,(R Z5468 u115 115),Z1773,Z1773⟩,⟨Z2405,(R Z6825 u108 108),Z2405,Z2405⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z1032,Z5051,Z1032,Z1032⟩,⟨Z1928,Z5611,Z1928,Z1928⟩,⟨(R u52 Z2667 52),(R Z7018 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z461 u26 26),Z4022,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1207 u20 20),(R (R (R Z5143 u20 20) u84 84) u115 115),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2069,(R Z5712 u115 115),Z2069,Z2069⟩,⟨(R u127 Z2860 127),(R Z7447 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4755 u20 20) u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1559,Z5259,Z1559,Z1559⟩,⟨Z2243,Z5812,Z2243,Z2243⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,(R (R Z4919 u20 20) u84 84),Z795,Z795⟩,⟨Z1820,Z5486,Z1820,Z1820⟩,⟨(R u127 Z2443 127),(R Z6870 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3795,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u69 69),(R (R Z5071 u20 20) u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1965,Z5630,Z1965,Z1965⟩,⟨Z2740,Z7147,Z2740,Z2740⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4154 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u57 Z1251 57),(R (R Z5161 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z5734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2928 u128 128),Z7613,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z641,Z4782,Z641,Z641⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5277,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2259,Z5850,Z2259,Z2259⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z811,Z4987,Z811,Z811⟩,⟨Z1836,(R Z5527 u115 115),Z1836,Z1836⟩,⟨Z2495,Z6895,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1109,(R (R Z5107 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z5660,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),(R Z7234 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨Z1387,(R (R Z5180 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2159,Z5758,Z2159,Z2159⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7738 u28 28) u95 95),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z680,Z4836,Z680,Z680⟩,⟨Z1720,Z5300,Z1720,Z1720⟩,⟨Z2334,(R Z6219 u108 108),Z2334,Z2334⟩,Z3415⟩⟩,⟨⟨⟨Z182,Z3696,Z182,Z182⟩,⟨(R u90 Z908 90),Z5013,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,Z5582,Z1897,Z1897⟩,⟨Z2560,(R Z6936 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),Z3876,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5688 u115 115),Z2041,Z2041⟩,⟨(R u126 Z2815 126),(R Z7283 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z564,Z4518,Z564,Z564⟩,⟨Z1461,Z5220,Z1461,Z1461⟩,⟨Z2198,(R Z5781 u115 115),Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z7798,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4863 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,Z5440,Z1751,Z1751⟩,⟨(R u62 Z2367 62),Z6741,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R (R Z4907 u20 20) u84 84),Z774,Z774⟩,⟨Z1790,Z5473,Z1790,Z1790⟩,⟨(R Z2426 u63 63),(R Z6840 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨Z1051,(R (R Z5059 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨(R u52 Z2672 52),(R Z7043 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z470,(R (R Z4050 u20 20) u84 84),Z470,Z470⟩,⟨Z1222,(R (R Z5148 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2073,Z5718,Z2073,Z2073⟩,⟨Z2878,(R Z7475 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4760 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z5263 u115 115),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2247,Z5820,Z2247,Z2247⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z799,Z4933,Z799,Z799⟩,⟨(R u52 Z1824 52),Z5495,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2454,(R Z6880 u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z321 71),Z3803,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1081,(R (R Z5092 u20 20) u84 84),Z1081,Z1081⟩,⟨Z1971,(R Z5638 u115 115),Z1971,Z1971⟩,⟨Z2749,Z7158,Z2749,Z2749⟩⟩,⟨⟨Z514,(R (R (R Z4170 u20 20) u84 84) u115 115),Z514,Z514⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5166 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2117 121),Z5740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2936 57),(R Z7639 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4808 u115 115),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1666 1),Z5283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2267,Z5858,Z2267,Z2267⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),Z4992,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5545,Z1848,Z1848⟩,⟨(R (R Z2505 u108 108) u128 128),Z6900,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R (R Z5112 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5667 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2786 62),(R Z7254 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z543,Z4386,Z543,Z543⟩,⟨(R Z1391 u89 89),(R (R (R Z5185 u20 20) u84 84) u115 115),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2167,Z5764,Z2167,Z2167⟩,⟨Z3018,(R (R Z7744 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z687,Z4842,Z687,Z687⟩,⟨Z1729,(R Z5305 u115 115),Z1729,Z1729⟩,⟨(R Z2345 u125 125),(R Z6435 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3712,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z928,Z5019,Z928,Z928⟩,⟨Z1905,Z5598,Z1905,Z1905⟩,⟨Z2593,(R Z6972 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5130 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5695,Z2052,Z2052⟩,⟨Z2825,Z7332,Z2825,Z2825⟩⟩,⟨⟨(R Z572 u28 28),Z4578,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1472,Z5233,Z1472,Z1472⟩,⟨Z2213,Z5789,Z2213,Z2213⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7823 u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4869,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z5450,Z1755,Z1755⟩,⟨(R u126 Z2382 126),Z6757,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4876,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,(R Z5459 u115 115),Z1760,Z1760⟩,⟨(R u126 Z2391 126),Z6786,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨(R Z1920 u69 69),(R Z5603 u115 115),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6993 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3974,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R (R Z5135 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5702,Z2058,Z2058⟩,⟨(R Z2849 u63 63),(R Z7407 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z578,Z4642,Z578,Z578⟩,⟨(R u62 Z1509 62),Z5245,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2235,Z5799,Z2235,Z2235⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,(R (R Z4912 u20 20) u84 84),Z783,Z783⟩,⟨Z1813,Z5478,Z1813,Z1813⟩,⟨Z2431,(R (R Z6852 u95 95) u108 108),Z2431,Z2431⟩⟩,⟨⟨(R Z297 u69 69),Z3762,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1062,(R (R Z5064 u20 20) u84 84),Z1062,Z1062⟩,⟨Z1952,Z5622,Z1952,Z1952⟩,⟨(R u52 Z2683 52),(R Z7078 u108 108),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z479,(R (R Z4122 u20 20) u84 84),Z479,Z479⟩,⟨(R Z1230 u84 84),(R (R Z5153 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2078,Z5726,Z2078,Z2078⟩,⟨(R u52 Z2897 52),(R Z7548 u108 108),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z628,(R (R Z4766 u20 20) u84 84),Z628,Z628⟩,⟨(R Z1630 u64 64),Z5269,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2252,(R Z5830 u115 115),Z2252,Z2252⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z804,Z4966,Z804,Z804⟩,⟨Z1829,(R Z5501 u115 115),Z1829,Z1829⟩,⟨Z2472,Z6888,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z330 71),Z3821,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1098,(R (R Z5098 u20 20) u84 84),Z1098,Z1098⟩,⟨Z1976,Z5647,Z1976,Z1976⟩,⟨(R Z2766 u125 125),(R Z7192 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z522,(R (R Z4182 u20 20) u84 84),Z522,Z522⟩,⟨Z1358,(R (R Z5172 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2943 57),Z7705,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z654,Z4826,Z654,Z654⟩,⟨(R u65 Z1695 65),Z5289,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2316,Z5869,Z2316,Z2316⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨(R u65 Z856 65),Z5003,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u116 116),Z5562,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2518 57),Z6909,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5118 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5677,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2800 126),Z7267,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z548,Z4474,Z548,Z548⟩,⟨Z1430,Z5209,Z1430,Z1430⟩,⟨(R (R Z2185 u108 108) u122 122),Z5770,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u57 Z3033 57),(R (R Z7759 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4853,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1740,Z5429,Z1740,Z1740⟩,⟨(R u62 Z2354 62),(R Z6691 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,Z5465,Z1764,Z1764⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨(R (R Z968 u84 84) u115 115),Z5043,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨(R u52 Z2620 52),Z7009,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z447,Z4010,Z447,Z447⟩,⟨(R Z1203 u20 20),(R (R Z5140 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2064,Z5709,Z2064,Z2064⟩,⟨Z2854,(R Z7430 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z586,Z4747,Z586,Z586⟩,⟨(R u62 Z1520 62),Z5254,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2239 u108 108),Z5805,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,(R (R (R Z4916 u20 20) u84 84) u115 115),Z790,Z790⟩,⟨(R Z1817 u115 115),(R Z5483 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u127 Z2439 127),Z6864,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3778,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1072 u69 69),(R (R (R Z5068 u20 20) u84 84) u115 115),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1961,(R Z5627 u115 115),Z1961,Z1961⟩,⟨Z2719,(R (R Z7141 u95 95) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4138 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1234 u84 84),(R (R Z5158 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2082,Z5730,Z2082,Z2082⟩,⟨Z2920,(R (R Z7593 u28 28) u108 108),Z2920,Z2920⟩⟩,⟨⟨Z635,Z4778,Z635,Z635⟩,⟨(R (R Z1653 u94 94) u95 95),Z5273,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2256,Z5841,Z2256,Z2256⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z808,Z4979,Z808,Z808⟩,⟨Z1833,Z5515,Z1833,Z1833⟩,⟨Z2482,(R Z6892 u95 95),Z2482,Z2482⟩⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨Z1103,(R (R Z5103 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5655,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),Z7220,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z529,Z4243,Z529,Z529⟩,⟨Z1375,(R (R Z5176 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2145,Z5755,Z2145,Z2145⟩,⟨(R u121 Z2955 121),(R Z7723 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z676,Z4832,Z676,Z676⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2325,Z6041,Z2325,Z2325⟩,Z3390⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3691,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z897,(R Z5007 u115 115),Z897,Z897⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨(R u121 Z2550 121),(R Z6913 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3873,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5122 u20 20) u84 84) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5683,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),Z7275,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z555,(R Z4494 u115 115),Z555,Z555⟩,⟨Z1439,(R Z5217 u115 115),Z1439,Z1439⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R (R Z7778 u95 95) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4860,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,Z5435,Z1746,Z1746⟩,⟨(R u62 Z2362 62),(R Z6738 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z768,Z4901,Z768,Z768⟩,⟨Z1787,Z5469,Z1787,Z1787⟩,⟨Z2408,Z6832,Z2408,Z2408⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨Z1044,Z5052,Z1044,Z1044⟩,⟨Z1930,(R Z5612 u115 115),Z1930,Z1930⟩,⟨(R u52 Z2668 52),Z7019,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,⟨Z1210,(R (R Z5144 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2070,Z5713,Z2070,Z2070⟩,⟨(R u127 Z2865 127),(R (R Z7449 u28 28) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4756 u20 20) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1574,Z5260,Z1574,Z1574⟩,⟨Z2244,Z5814,Z2244,Z2244⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z796,Z4923,Z796,Z796⟩,⟨(R u52 Z1821 52),Z5491,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2444 127),(R Z6874 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3799,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R (R Z5088 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1966,Z5634,Z1966,Z1966⟩,⟨Z2741,(R Z7148 u108 108),Z2741,Z2741⟩⟩,⟨⟨Z488,(R (R Z4158 u20 20) u84 84),Z488,Z488⟩,⟨(R u90 Z1328 90),(R (R Z5162 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2095 57),Z5736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7614 u108 108),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z644,Z4803,Z644,Z644⟩,⟨(R (R Z1658 u94 94) u128 128),Z5278,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2260,(R Z5853 u115 115),Z2260,Z2260⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),Z4988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),Z5536,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6896,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z3837,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R (R Z5109 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5661,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2780 62),(R (R Z7248 u28 28) u95 95),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z538,Z4358,Z538,Z538⟩,⟨(R (R Z1388 u89 89) u95 95),(R (R Z5181 u20 20) u84 84),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2160,Z5759,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z682,Z4838,Z682,Z682⟩,⟨Z1723,Z5301,Z1723,Z1723⟩,⟨Z2336,(R Z6309 u28 28),Z2336,Z2336⟩,Z3417⟩⟩,⟨⟨⟨Z185,Z3707,Z185,Z185⟩,⟨Z909,Z5014,Z909,Z909⟩,⟨Z1898,Z5584,Z1898,Z1898⟩,⟨(R u52 Z2576 52),(R Z6942 u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z386,Z3877,Z386,Z386⟩,⟨(R u7 Z1146 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5689,Z2042,Z2042⟩,⟨(R u126 Z2816 126),(R Z7289 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z567 u28 28),Z4546,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1464,Z5222,Z1464,Z1464⟩,⟨Z2207,Z5783,Z2207,Z2207⟩,⟨Z3071,(R Z7799 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),Z4864,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5441,Z1752,Z1752⟩,⟨(R u62 Z2368 62),Z6743,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,(R (R Z4908 u20 20) u84 84),Z777,Z777⟩,⟨Z1791,Z5474,Z1791,Z1791⟩,⟨(R Z2427 u63 63),(R Z6841 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z293,Z3757,Z293,Z293⟩,⟨Z1054,(R (R Z5060 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1945,Z5617,Z1945,Z1945⟩,⟨(R u52 Z2674 52),Z7047,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u90 Z472 90),Z4062,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1223,(R (R Z5149 u20 20) u84 84),Z1223,Z1223⟩,⟨Z2074,(R Z5720 u115 115),Z2074,Z2074⟩,⟨(R u52 Z2884 52),(R Z7479 u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z609,(R (R Z4761 u20 20) u84 84),Z609,Z609⟩,⟨Z1606,Z5264,Z1606,Z1606⟩,⟨Z2248,Z5821,Z2248,Z2248⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z800,Z4935,Z800,Z800⟩,⟨Z1825,Z5496,Z1825,Z1825⟩,⟨Z2459,Z6884,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z322 71),Z3805,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5094 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1972,Z5639,Z1972,Z1972⟩,⟨Z2757,(R Z7159 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z515,(R (R (R Z4171 u20 20) u84 84) u115 115),Z515,Z515⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R Z5167 u20 20) u84 84) u115 115),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2938 57),(R Z7646 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4810,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1672 1),Z5285,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z4995,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R Z5546 u115 115),Z1851,Z1851⟩,⟨(R (R Z2506 u108 108) u128 128),Z6902,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3858,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),(R (R Z5113 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z5670,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2787 62),(R Z7258 u95 95),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z544,Z4414,Z544,Z544⟩,⟨(R (R Z1393 u89 89) u95 95),(R (R Z5187 u20 20) u84 84),(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨Z2169,Z5765,Z2169,Z2169⟩,⟨(R u57 Z3020 57),(R Z7749 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,(R Z4844 u115 115),Z689,Z689⟩,⟨Z1732,Z5307,Z1732,Z1732⟩,⟨(R Z2346 u125 125),(R Z6493 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3713,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z935,Z5027,Z935,Z935⟩,⟨Z1908,Z5599,Z1908,Z1908⟩,⟨Z2596,(R Z6978 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z415 65),Z3895,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z5696,Z2053,Z2053⟩,⟨Z2826,Z7337,Z2826,Z2826⟩⟩,⟨⟨Z573,Z4582,Z573,Z573⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z5241,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2226,Z5790,Z2226,Z2226⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7827 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4870,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z5452,Z1756,Z1756⟩,⟨(R u126 Z2384 126),(R Z6760 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34867 ok34867)
