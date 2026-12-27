import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008911878707740736) (lf 57349) (lf 57349)) (node (lf 8265006124671624773784) (lf 7379562420672666271798) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535388921925) (lf 114359947362336) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 7010483406417541988374) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1116998270905221144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1117004870659440704) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906933904) (lf 666609712007053320) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211529) (lf 7969930276531855818784) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 136354743943196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126002723126591642) (lf 139654621462654) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556769312) (lf 114354578292744) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473723) (lf 8781623064364780814404) (lf 3473723) (lf 3473723))) (node (node (lf 120409073868947) (lf 1053944579466543162) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182341) (lf 138003205521416) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962027) (lf 7674566187574735667212) (lf 131407411962027) (lf 131407411962027)) (lf 3539313))) (node (node (node (lf 1204359) (lf 131950455947350) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 1035953270835429430) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062963875027697860) (lf 138001863180326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249018073) (lf 7010528442413815775254) (lf 17249018073) (lf 17249018073))) (node (node (lf 7527046286980775231620) (lf 125354526818328) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 1144039662563606592) (lf 12148170899) (lf 12148170899)) (node (lf 118761551593620) (lf 81366276538376) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326223) (lf 108856349163558) (lf 3326223) (lf 3326223))) (node (node (lf 7822230220957885309074) (lf 8855256905078282829868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 140200686117023) (lf 1117024663613866074) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772459235) (lf 114354578391048) (lf 15772459235) (lf 15772459235)) (lf 3342663)) (node (node (lf 86322065875085) (lf 1080973873812209736) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 118756651761676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 7969876222341210996748) (lf 15906676909) (lf 15906676909)) (lf 123154362793995))) (node (node (node (lf 2483134469) (lf 139654620864638) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 8633941019886220738618) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 138001997414448) (lf 13893198023) (lf 13893198023)) (node (lf 141304358887615) (lf 7453376400973216923670) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1433759) (lf 9372026936926361485336) (lf 1433759) (lf 1433759)) (node (lf 1499317) (lf 136352864321608) (lf 1499317) (lf 1499317)) (node (lf 136903762026697) (lf 882787994900283400) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391773) (lf 8781505956480817807402) (lf 3391773) (lf 3391773))) (node (node (lf 819742003734659206) (lf 125358554054700) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575585) (lf 1117024664687607914) (lf 12953575585) (lf 12953575585)) (node (lf 196819964190758) (lf 972886377069330440) (lf 196819964190758) (lf 196819964190758)) (lf 3490135)) (node (node (lf 12819112095) (lf 126455917625430) (lf 12819112095) (lf 12819112095)) (node (lf 12101460473106039095304) (lf 1130496975025029142) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 110621361578709332299202606) (lf 7231817312605183361044) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 85771235803164))) (node (node (node (lf 40133852274697) (lf 98966247751704) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351106279510458380) (lf 8634112156672061128762) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298487312) (lf 1130534361507938372) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248821441) (lf 7674737332057157451802) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940557) (lf 1026926278626246684) (lf 14026940557) (lf 14026940557)) (node (lf 16711688345) (lf 136354744336460) (lf 16711688345) (lf 16711688345)) (node (lf 1126020317460381850) (lf 1071941381091704840) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 1071975465952673840) (lf 3326247) (lf 3326247))) (node (node (lf 10268893333) (lf 8855473077860397006892) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 10066509832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711983305) (lf 7231799293808627335180) (lf 16711983305) (lf 16711983305)) (lf 3424615)) (node (node (lf 87045020344130017658339344) (lf 136354878357606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291179273090748661770) (lf 1130507970409906202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372022478413690945710) (lf 7674701299961603538964) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 15302295563)))) (node (node (node (node (lf 548869) (lf 136352327852096) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1026926280371077174) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104516) (lf 16844636196) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 7969714098252183502870) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787525) (lf 900803494129762328) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583343) (lf 1053958873923010624) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 76968229961736) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 972870983906312228) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 1117024659453116444) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956091) (lf 16644866134) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272273) (lf 108856349081608) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 8781587036667273412678) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 105565196566592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412670170696942895236) (lf 1130491476795719692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234498218) (lf 972854491231846412) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3219847))) (node (node (node (lf 1335435) (lf 1080987064931844192) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1117019163639726134) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027648652) (lf 138003205521446) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056411) (lf 891795194289455126) (lf 2056411) (lf 2056411))) (node (node (lf 81605370723245044590002182) (lf 1026943870544117784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 9371981922920320254016) (lf 12550824099) (lf 12550824099)) (node (lf 1540279456911376406) (lf 882786895388639240) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3293461) (lf 891820483057057830) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 8486340038001930223660) (lf 1237015) (lf 1237015)) (node (lf 7084410014100092207262) (lf 1144050659827368032) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007363) (lf 891817184522125320) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 87971467575436) (lf 1035940076561678412) (lf 87971467575436) (lf 87971467575436)) (node (lf 1646665) (lf 137998641790996) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 7969930265536739541004) (lf 62129856929895) (lf 62129856929895)) (lf 774702707851493400))) (node (node (node (lf 4630814725) (lf 8043483061248158040088) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 1117004870256787514) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 14496235568) (lf 16040714439) (lf 16040714439)) (node (lf 17114783935) (lf 7969930271034297679894) (lf 17114783935) (lf 17114783935))) (node (node (lf 1187857) (lf 1116987276057215004) (lf 1187857) (lf 1187857)) (node (lf 12953510041) (lf 1117019164847685704) (lf 12953510041) (lf 12953510041)) (node (lf 1117015867454554312) (lf 972859988789870600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244321) (lf 7674737340853250474026) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346069) (lf 125355868995628) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 2056200) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 972891874627551240) (lf 16040911047) (lf 16040911047)) (lf 3440987)) (node (node (lf 1302683) (lf 125358956773466) (lf 1302683) (lf 1302683)) (node (lf 13490512069) (lf 1130512368188047382) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090799) (lf 6272613642368306118676) (lf 132507192090799) (lf 132507192090799)) (lf 136349911965724))) (node (node (node (lf 9740205143287027277830) (lf 1080962876816883736) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129753983303820) (lf 1117021362931449914) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085573321) (lf 118760544075846) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 936836688792305696) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 8043681221830785957916) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 123159530176598) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603727) (lf 87964151709704) (lf 17114603727) (lf 17114603727)) (node (lf 3391789) (lf 7453376422963449479230) (lf 3391789) (lf 3391789))) (node (node (lf 972865490711134356) (lf 1117021361991925804) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 117111478853827) (lf 16844619784) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974473) (lf 7969669056758351577100) (lf 1974473) (lf 1974473)) (lf 3457387)) (node (node (lf 87046201075363972785569808) (lf 1144042960293183594) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 120410282221763) (lf 114359544709146) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713584) (lf 7969876226739257507860) (lf 202317723713584) (lf 202317723713584)) (lf 864791193073483830)))) (node (node (node (node (lf 548899) (lf 125357748445256) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1117002670965063734) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323595) (lf 138001863180324) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130791) (lf 891795194289356822) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 8265060162915189489688) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 1144019866924793920) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 882782497342062600) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260685) (lf 972881979022753828) (lf 3260685) (lf 3260685))) (node (node (lf 117108257235077) (lf 116560313548844) (lf 117108257235077) (lf 117108257235077)) (node (lf 96111964126363120197550110) (lf 1035953273251348570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101206689) (lf 882798990016725000) (lf 15101206689) (lf 15101206689)) (lf 3473729)) (node (node (lf 18143888236557) (lf 136352328220736) (lf 18143888236557) (lf 18143888236557)) (node (lf 56629748359235) (lf 9395634188) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177963) (lf 972854491231862796) (lf 16175177963) (lf 16175177963)) (lf 3408255))) (node (node (node (lf 1597603) (lf 136354877988966) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 1117024661197946934) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1130511270018580522) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 7231979443291280621590) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 1035953268822163480) (lf 1433745) (lf 1433745)) (node (lf 12148162708) (lf 1117024661869035584) (lf 12148162708) (lf 12148162708)) (node (lf 48934106505241) (lf 972858889278226440) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277079) (lf 936857579513495590) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 1116998272247398444) (lf 47832447000599) (lf 47832447000599)) (node (lf 9371810785588483047582) (lf 136355549839472) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8634112179769926238370) (lf 1071961172301299720) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391821)) (node (node (lf 2214846491) (lf 123159530864736) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 1130514567077117972) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574823) (lf 5903633724897170210836) (lf 69826572574823) (lf 69826572574823)) (lf 116558434197528))) (node (node (node (lf 107762072780933) (lf 9371648634557661675544) (lf 107762072780933) (lf 107762072780933)) (node (lf 8633913991695816810634) (lf 136351924797498) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434569) (lf 114361960628286) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249067249) (lf 7010483408616565243930) (lf 17249067249) (lf 17249067249))) (node (node (lf 5435957261) (lf 1008905283047260188) (lf 5435957261) (lf 5435957261)) (node (lf 16711606425) (lf 125358554316876) (lf 16711606425) (lf 16711606425)) (node (lf 9150593986187708924056) (lf 765696601867108360) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3195173) (lf 891820483057057840) (lf 3195173) (lf 3195173))) (node (node (lf 18143619751945) (lf 1117012565898772524) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 2056240) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 6272559594774731063308) (lf 16711999717) (lf 16711999717)) (lf 3375457)) (node (node (lf 1318945) (lf 125359359426656) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 118757322850326) (lf 14564335817) (lf 14564335817)) (node (lf 140203773485263) (lf 7305631310497920057364) (lf 140203773485263) (lf 140203773485263)) (lf 1008900883591462956))) (node (node (node (lf 614411) (lf 7084369463003828371480) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1144050657277231162) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 114362765934666) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293443) (lf 7969849211738563002400) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 136353670201372) (lf 10403094675) (lf 10403094675)) (node (lf 172627285327898) (lf 136354475966560) (lf 172627285327898) (lf 172627285327898)) (node (lf 139653010899150) (lf 909815090625380360) (lf 139653010899150) (lf 139653010899150)) (node (lf 3260721) (lf 7969930293024530235454) (lf 3260721) (lf 3260721))) (node (node (lf 85231410240267290920763402) (lf 1144050656337707052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747322053) (lf 138001460477960) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 7010456379322219577356) (lf 61030076604459) (lf 61030076604459)) (lf 3285391)) (node (node (lf 88521223381137) (lf 7379535399074901999670) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314800843) (lf 137999447015456) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 7969930269934786052116) (lf 16175194321) (lf 16175194321)) (lf 136351656796214)))) (node (node (node (node (lf 1204357) (lf 131955623518320) (lf 1204357) (lf 1204357)) (node (lf 160531650748450) (lf 136351656362038) (lf 160531650748450) (lf 160531650748450)) (node (lf 130306155323589) (lf 138004682096676) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 891795194289373206) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 116558433796120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 1026943873228472384) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 118761551708356) (lf 972854491231649800) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211535) (lf 936857579513495588) (lf 3211535) (lf 3211535))) (node (node (lf 117110136348821) (lf 6863008545114027376684) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405471) (lf 8855473103149164445786) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441441) (lf 104457765781512) (lf 141302345441441) (lf 141302345441441)) (lf 3227973)) (node (node (lf 1279039888305635340) (lf 109963243077704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687883331) (lf 108861046964236) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 936825693676109836) (lf 16175177957) (lf 16175177957)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 1144042957541720170) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 864793388808405050) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 1130517867088445482) (lf 14027448523) (lf 14027448523)) (node (lf 210015244632126) (lf 7305793441184017317910) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1695883) (lf 8634112137980363456536) (lf 1695883) (lf 1695883)) (node (lf 12819292339) (lf 1117004871196311624) (lf 12819292339) (lf 12819292339)) (node (lf 1549291054346862616) (lf 82465922400264) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3195163) (lf 1071975465952673830) (lf 3195163) (lf 3195163))) (node (node (lf 6715326495144419672198) (lf 8265060173910305767468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 9371999958209550696550) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757741859012) (lf 972885277557686280) (lf 129757741859012) (lf 129757741859012)) (lf 3359063)) (node (node (lf 4228112411) (lf 131955623886960) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 87970996813846) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 7674521155976508391444) (lf 61030076833871) (lf 61030076833871)) (lf 1080947482513244184))) (node (node (node (lf 319495) (lf 864790094702706712) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 9371927876426256826426) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 1130534361105285182) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018081) (lf 891797393312628762) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 1026920781068025884) (lf 3288604689) (lf 3288604689)) (node (lf 2039989) (lf 1026940575498846284) (lf 2039989) (lf 2039989)) (node (lf 190221619118106) (lf 891797393312530440) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211559) (lf 972886377069330480) (lf 3211559) (lf 3211559))) (node (node (lf 10330573015638421454868) (lf 1117015864433705004) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13624729795) (lf 16846274670) (lf 13624729795) (lf 13624729795)) (node (lf 16711999689) (lf 5682272791614206427148) (lf 16711999689) (lf 16711999689)) (lf 3490145)) (node (node (lf 53328528777241) (lf 131956697628784) (lf 53328528777241) (lf 53328528777241)) (node (lf 50032947060803) (lf 137999044345882) (lf 50032947060803) (lf 50032947060803)) (node (lf 9372026984762366017710) (lf 936830091722539028) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 136350985674796))) (node (node (node (lf 1663115) (lf 8633913979596758794264) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 8486403099391829803072) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966728) (lf 118761215164496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3482023) (lf 7969876233336327274528) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 1117012564825030684) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 136354878619750) (lf 102816351084699) (lf 102816351084699)) (node (lf 139653010800798) (lf 93461307228168) (lf 139653010800798) (lf 139653010800798)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487))) (node (node (lf 102815008792731) (lf 1080963978207559734) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853765) (lf 138002265882632) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407546245347) (lf 6272613637970259607564) (lf 131407546245347) (lf 131407546245347)) (lf 3441009)) (node (node (lf 123708011454617) (lf 1026922981836144694) (lf 123708011454617) (lf 123708011454617)) (node (lf 8634058124478226456714) (lf 1130507970812559392) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056439) (lf 7969687076654419230742) (lf 2056439) (lf 2056439)) (lf 1053944576715079738))))) (node (node (node (node (node (lf 90117) (lf 1053947873035026443) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 954868686333149238) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921869) (lf 1130517866417356832) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 7231844335302459260950) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 9371810764144247308312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 116561118150720) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609772716176) (lf 675616911396012040) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227913) (lf 8781623044573571514400) (lf 3227913) (lf 3227913))) (node (node (lf 10182728842672787832836) (lf 8634112140179386712092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 136354072313942) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 118753161674760) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506491) (lf 7969903275824812474438) (lf 3506491) (lf 3506491))) (node (node (lf 6862900449933387776138) (lf 136351925567546) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670172896167502018) (lf 81373255860236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411765419) (lf 7969714092754625363980) (lf 131407411765419) (lf 131407411765419)) (lf 3252619))) (node (node (node (lf 1335431) (lf 16644104278) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 136354744156214) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936861435992506508) (lf 138001997414438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040025) (lf 7305676347593705472022) (lf 2040025) (lf 2040025))) (node (node (lf 385055) (lf 136349643096088) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 8634112159970596012096) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 765693303332175880) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 114354578391078) (lf 3178773) (lf 3178773))) (node (node (lf 7822230218758660702340) (lf 1116992774689177644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 140200551866551) (lf 9372026973210245202010) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 118753161773064) (lf 15369789635) (lf 15369789635)) (lf 3424585)) (node (node (lf 88521223348365) (lf 136352865091656) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035937878814244998) (lf 1130534357749841932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 7453376395475658784780) (lf 15906480301) (lf 15906480301)) (lf 126452897726475))) (node (node (node (lf 4630618117) (lf 810733705034432536) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1116998273186922554) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695947) (lf 138002265882672) (lf 1695947) (lf 1695947)) (node (lf 17249067199) (lf 7674737329858134196246) (lf 17249067199) (lf 17249067199))) (node (node (lf 1695903) (lf 1144050654995529752) (lf 1695903) (lf 1695903)) (node (lf 12282405017) (lf 1117015866312753224) (lf 12282405017) (lf 12282405017)) (node (lf 119311307448473) (lf 891795194289242120) (lf 119311307448473) (lf 119311307448473)) (node (lf 3473693) (lf 7305793452179133595690) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 1035944474071318572) (lf 1253401) (lf 1253401)) (node (lf 17248559295) (lf 9372026982006338224234) (lf 17248559295) (lf 17248559295)) (node (lf 16040911075) (lf 1071965570347876360) (lf 16040911075) (lf 16040911075)) (lf 3227993)) (node (node (lf 1319071) (lf 131953475846230) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039078920) (lf 137998776008726) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507192090855) (lf 7305604288900155785236) (lf 132507192090855) (lf 132507192090855)) (lf 1080949681536499740))) (node (node (node (lf 9739988966106397196292) (lf 1008905282778824728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 8855473085556978401338) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298454544) (lf 1130514570432561222) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9482770504547611443392) (lf 7969930273233320935450) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 14027071633) (lf 1116998271173656604) (lf 14027071633) (lf 14027071633)) (node (lf 2039961) (lf 1117019165116121164) (lf 2039961) (lf 2039961)) (node (lf 15101288655) (lf 87963346403336) (lf 15101288655) (lf 15101288655)) (node (lf 3162411) (lf 7305793463174249873470) (lf 3162411) (lf 3162411))) (node (node (lf 10805780629) (lf 1117019162968637484) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 137998775795720) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 7305586270103599759372) (lf 2040037) (lf 2040037)) (lf 3457383)) (node (node (lf 87046200935750735069642768) (lf 1144040761269928038) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1130511268944838682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7969849205141493235732) (lf 1974385) (lf 1974385)) (lf 16644472967)))) (node (node (node (node (lf 286731) (lf 136352327884864) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 8486367065097252634678) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104460) (lf 138000118136868) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 8781370837496880168982) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 8265042148516679974936) (lf 95118293082253) (lf 95118293082253)) (node (lf 130854635823274) (lf 1080980471687282752) (lf 130854635823274) (lf 130854635823274)) (node (lf 14698569923) (lf 76968364179464) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 108856349163556) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283283) (lf 1144050655263965212) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956087) (lf 136355146186838) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821465) (lf 114354578309128) (lf 17248821465) (lf 17248821465)) (node (lf 3375425) (lf 8781623065464292442182) (lf 3375425) (lf 3375425))) (node (node (lf 8043618172539877081226) (lf 125357211942976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172896167501956) (lf 137998104821772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023324234301610) (lf 1071933684510392332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479))) (node (node (node (lf 1597579) (lf 136354475335776) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371981917422762115126) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 138004682096678) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 936831191234248726) (lf 2056379) (lf 2056379))) (node (node (lf 1187979) (lf 8855446045267516456984) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 8855491103254022799424) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 891794094777597960) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 936856480001851430) (lf 3162391) (lf 3162391))) (node (node (lf 47830433718291) (lf 8633913990591875072044) (lf 47830433718291) (lf 47830433718291)) (node (lf 9371810785588751548590) (lf 1053968771943579750) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15504007331) (lf 909831583300042760) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 86321998758028) (lf 1080976072835465292) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120453701) (lf 1130507970007253012) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 8781587004781436207116) (lf 69826572574827) (lf 69826572574827)) (lf 819738704125280280))) (node (node (node (lf 10000375941) (lf 1026906487148216344) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 125358554169402) (lf 129205167022243) (lf 129205167022243)) (node (lf 1958095) (lf 1130511271360757822) (lf 1958095) (lf 1958095)) (node (lf 17114718399) (lf 8781587010278994346006) (lf 17114718399) (lf 17114718399))) (node (node (lf 1140957193) (lf 819754098697355292) (lf 1140957193) (lf 1140957193)) (node (lf 16711688375) (lf 1117021363870974024) (lf 16711688375) (lf 16711688375)) (node (lf 1117015867454554264) (lf 1071939182068416520) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3277089) (lf 7969885246033140170794) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 1080958476085805100) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 16845586458) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 1071971067906097160) (lf 16577781959) (lf 16577781959)) (lf 3473755)) (node (node (lf 12819095703) (lf 1035947773143072858) (lf 12819095703) (lf 12819095703)) (node (lf 14027399367) (lf 1130514567211335702) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485287) (lf 720657307461222420) (lf 140203773485287) (lf 140203773485287)) (lf 98967590330412))) (node (node (node (lf 106507) (lf 136351522684952) (lf 106507) (lf 106507)) (node (lf 129753983303820) (lf 9371999934020294885434) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353743) (lf 1130522267014070342) (lf 132506252353743) (lf 132506252353743)) (node (lf 3219847) (lf 972865486348140576) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 1117002669220233244) (lf 1812111379) (lf 1812111379)) (node (lf 172627486793770) (lf 16644735062) (lf 172627486793770) (lf 172627486793770)) (node (lf 17114603679) (lf 855771894291628040) (lf 17114603679) (lf 17114603679)) (node (lf 3178801) (lf 7674737351848366751806) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 9371999926323713490988) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 16844636168) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040009) (lf 8781325796003048243212) (lf 2040009) (lf 2040009)) (lf 3539307)) (node (node (lf 88521357631641) (lf 136355549446256) (lf 88521357631641) (lf 88521357631641)) (node (lf 129206375243971) (lf 1130517866014703642) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723467824) (lf 7453376399873705295892) (lf 202317723467824) (lf 202317723467824)) (lf 900819990092513334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352864723016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 9371846809433940754486) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 138001997414436) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 936831191234150422) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 1026932875427676184) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446929) (lf 8486484164185122619456) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530389) (lf 891789696731021320) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293453) (lf 891820483057057828) (lf 3293453) (lf 3293453))) (node (node (lf 117110136316053) (lf 125356406571052) (lf 117110136316053) (lf 117110136316053)) (node (lf 96114251522628260181950494) (lf 1053967671760863322) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821409) (lf 891806189405683720) (lf 17248821409) (lf 17248821409)) (lf 3506497)) (node (node (lf 15944730714125) (lf 1144019870549000256) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 137998104920076) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726117) (lf 7305676342096147333132) (lf 15906726117) (lf 15906726117)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 136355146457194) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 1144050657008795702) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 1130512369530224682) (lf 5302214727) (lf 5302214727)) (node (lf 17181917420) (lf 7305766419586253045782) (lf 17181917420) (lf 17181917420))) (node (node (lf 1695889) (lf 1053967667331678232) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 9372026958916594040896) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 693636807732150280) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 972886377069330470) (lf 3293463) (lf 3293463))) (node (node (lf 47832447049751) (lf 9371810775139363586092) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371806279240076607646) (lf 139654621593726) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789637) (lf 891820483057057800) (lf 15369789637) (lf 15369789637)) (lf 3457357)) (node (node (lf 2214846487) (lf 15302557876) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 114359142055956) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 675621311187435540) (lf 69826572574799) (lf 69826572574799)) (lf 83571944112152))) (node (node (node (lf 1105927) (lf 1026915283241369624) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 1144016568389910586) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 1130517868430622782) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249067233) (lf 7231844337501482516506) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214731785) (lf 1035926880811532316) (lf 2214731785) (lf 2214731785)) (node (lf 1581237) (lf 136353670594636) (lf 1581237) (lf 1581237)) (node (lf 1794139) (lf 84665616777224) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 936856480001851440) (lf 3227941) (lf 3227941))) (node (node (lf 48930482233365) (lf 9371927868729675431980) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624713411) (lf 16845881406) (lf 13624713411) (lf 13624713411)) (node (lf 15504023753) (lf 7010429357724455305228) (lf 15504023753) (lf 15504023753)) (lf 3408225)) (node (node (lf 35736342749213) (lf 136354475704416) (lf 35736342749213) (lf 35736342749213)) (node (lf 972891882211819716) (lf 1130522263792844822) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773485231) (lf 7674566191972782178324) (lf 140203773485231) (lf 140203773485231)) (lf 125355869397036))) (node (node (node (lf 1155211) (lf 1116992773347000344) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 7527172407557188288576) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 1130517869235929162) (lf 132505178579089) (lf 132505178579089)) (node (lf 3318163) (lf 8781505950983259668512) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 125354795253788) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 126459139752038) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159933730974) (lf 936836688792256520) (lf 123159933730974) (lf 123159933730974)) (node (lf 3309873) (lf 8781623061066245931070) (lf 3309873) (lf 3309873))) (node (node (lf 85232590831888008332066826) (lf 864791196093382710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 138001863180296) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018987479114) (lf 7231817308207136849932) (lf 199018987479114) (lf 199018987479114)) (lf 3342703)) (node (node (lf 123705863938201) (lf 954865387798216758) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314768067) (lf 1130496975696117792) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177937) (lf 8781587009179482718228) (lf 16175177937) (lf 16175177937)) (lf 981886982408585274)))) (node (node (node (node (lf 1335429) (lf 16644735111) (lf 1335429) (lf 1335429)) (node (lf 1315075282931302404) (lf 1144014369366655030) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912724033677) (lf 138000118136870) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144050661371723958) (lf 936831191234166806) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7526974222789667537028) (lf 1008922874964869144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 9371954901322555981888) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551708308) (lf 675621309442588680) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244303) (lf 972886377069330468) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 7084369473998944649260) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200686117051) (lf 9371981937213971415130) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345375905) (lf 107756703318024) (lf 141302345375905) (lf 141302345375905)) (lf 3162439)) (node (node (lf 1279038238836817932) (lf 981894682009878600) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 1130512367516958732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 972854491231944716) (lf 16175177933) (lf 16175177933)) (lf 83571943604235))) (node (node (node (lf 2483101701) (lf 136355549077616) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8043645209526441345082) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 1130534359763107882) (lf 14027448519) (lf 14027448519)) (node (lf 25636626494) (lf 7453367393773962166294) (lf 25636626494) (lf 25636626494))) (node (node (lf 1302663) (lf 1117019161626460184) (lf 1302663) (lf 1302663)) (node (lf 12819292311) (lf 116561655021640) (lf 12819292311) (lf 12819292311)) (node (lf 123709622493385) (lf 765694402843820040) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277083) (lf 891806189405732906) (lf 3277083) (lf 3277083))) (node (node (lf 711652314142883974) (lf 8855355984270085161004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028256) (lf 1117024664419172454) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1071964470836232200) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 4228112407) (lf 16644735156) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 1130491477466808342) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324303) (lf 7969669061156398088212) (lf 69826438324303) (lf 69826438324303)) (lf 136349643497496))) (node (node (node (lf 581639) (lf 900818891721736216) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 9371954898024021098554) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 1130512371275055172) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 891797393312710682) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436088337) (lf 1116992773615435804) (lf 5436088337) (lf 5436088337)) (node (lf 16711590041) (lf 1117012568046256204) (lf 16711590041) (lf 16711590041)) (node (lf 14698569931) (lf 909811792090447880) (lf 14698569931) (lf 14698569931)) (node (lf 3227943) (lf 936859778536783920) (lf 3227943) (lf 3227943))) (node (node (lf 10330573011789929414664) (lf 1035953270164340780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14161600707) (lf 137998104625160) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 675616912335618060) (lf 2040039) (lf 2040039)) (lf 3514795)) (node (node (lf 53328528777233) (lf 16644866228) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979623499) (lf 137999044362266) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855513644349823500462) (lf 972858889278373908) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 136350985707564))) (node (node (node (lf 1155085) (lf 1116994972370288664) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1117002671636152384) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 130855843250256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 1026943870812553244) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 1080992567657365610) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139652608147614) (lf 3221520392) (lf 139652608147614) (lf 139652608147614)) (node (lf 3359035) (lf 8781541999571487998020) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 136351657132086) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 13959299080) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407546245323) (lf 7010483400919983849484) (lf 131407546245323) (lf 131407546245323)) (lf 3457393)) (node (node (lf 123708011454609) (lf 8486340043499488362550) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634058123378647646346) (lf 108862389141536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 720658406167543830) (lf 2023651) (lf 2023651)) (lf 136351925231674))))) (node (node (node (node (node (lf 155653) (lf 1053947875249963072) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 864791189785149494) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 42336231399437) (lf 118757993938976) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 7305631311597431685142) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 7527172385566955733016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 125358554218560) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 693631310173929480) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 108856349081636) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235091) (lf 1117019161894895644) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 125359358738518) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 93461307244552) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244351) (lf 8781560015069509140550) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 900825490670551104) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 1130488178260787212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129207851638955) (lf 891789696731217932) (lf 129207851638955) (lf 129207851638955)) (lf 3449251))) (node (node (node (lf 1597575) (lf 136354072715354) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1144039661892517942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027697804) (lf 138002265882662) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2089211) (lf 7674611229068567592982) (lf 2089211) (lf 2089211))) (node (node (lf 647199) (lf 1026940572009185304) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 8855473088855513284672) (lf 12282388643) (lf 12282388643)) (node (lf 188022394642502) (lf 81367081844744) (lf 188022394642502) (lf 188022394642502)) (node (lf 3195157) (lf 118753161773094) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957683957892) (lf 9371765739143089799212) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 140200551866543) (lf 136354744500320) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 130849266073608) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 720662262378037388) (lf 116561924227148) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177416278150) (lf 137998641709076) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8855504637150434525356) (lf 7674737324360576057356) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 16644104203))) (node (node (node (lf 2483200005) (lf 7379400274593406222360) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 1117002671233499194) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 13959299120) (lf 16040714443) (lf 16040714443)) (node (lf 17114783983) (lf 7969885235038023893014) (lf 17114783983) (lf 17114783983))) (node (node (lf 1695919) (lf 8264916049926136627228) (lf 1695919) (lf 1695919)) (node (lf 16711606453) (lf 136354744303688) (lf 16711606453) (lf 16711606453)) (node (lf 136903762026649) (lf 909809593067159560) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178785) (lf 7969876238833885413418) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 1053958872580833324) (lf 18143619768341) (lf 18143619768341)) (node (lf 17248559265) (lf 1144050660498456682) (lf 17248559265) (lf 17248559265)) (node (lf 15504007367) (lf 936859778536783880) (lf 15504007367) (lf 15504007367)) (lf 3277145)) (node (node (lf 10671579287) (lf 16644472918) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614661) (lf 1130507970141470742) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735787) (lf 7674539170375017906196) (lf 140203907735787) (lf 140203907735787)) (lf 136349911056391))) (node (node (node (lf 79791760533807327459983364) (lf 125356406407192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611226252) (lf 9371981919621785370682) (lf 11611226252) (lf 11611226252)) (node (lf 114912858317001) (lf 114362497499206) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 936836688792289312) (lf 3162371) (lf 3162371))) (node (node (lf 114359947894924) (lf 9371810766343270563868) (lf 114359947894924) (lf 114359947894924)) (node (lf 1116998272919437464) (lf 1117024662674341964) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 17114603739) (lf 87963480621064) (lf 17114603739) (lf 17114603739)) (node (lf 3195179) (lf 7674728344649111994430) (lf 3195179) (lf 3195179))) (node (node (lf 14563877013) (lf 9371981911925203976236) (lf 14563877013) (lf 14563877013)) (node (lf 1459208065542299714) (lf 137999044263944) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1876169) (lf 7453160222693544607756) (lf 1876169) (lf 1876169)) (lf 3391851)) (node (node (lf 87046201075363972919820304) (lf 1080992565509881962) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410416455883) (lf 1130512368456482842) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 7305793440084505690132) (lf 62129856716849) (lf 62129856716849)) (lf 16644472843)))) (node (node (node (node (lf 286739) (lf 109960223178824) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 8633941017687197483062) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 16844718116) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1126035161941164210) (lf 765694402843934742) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112710479126669) (lf 8855337958876459368472) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 136353670496320) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 765688905285599240) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 114354578391076) (lf 3195149) (lf 3195149))) (node (node (lf 99516339658901) (lf 819754099771097132) (lf 99516339658901) (lf 99516339658901)) (node (lf 69823216705591) (lf 136355548889174) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272225) (lf 118753161691144) (lf 15101272225) (lf 15101272225)) (node (lf 3408193) (lf 7969930299621600002122) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 1035933479491911744) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 137998104838156) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 891789696731234316) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3359103))) (node (node (node (lf 1335443) (lf 16644866183) (lf 1335443) (lf 1335443)) (node (lf 25841543503907) (lf 1117021362663014454) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465227) (lf 138000118186026) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 972859988790083606) (lf 2105595) (lf 2105595))) (node (node (lf 1187975) (lf 1117015863091527704) (lf 1187975) (lf 1187975)) (node (lf 6863008549520194945170) (lf 1117021363334103104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348809) (lf 909808493555515400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211543) (lf 972885277557686310) (lf 3211543) (lf 3211543))) (node (node (lf 30238650343447) (lf 1116994973712465964) (lf 30238650343447) (lf 30238650343447)) (node (lf 9371810785588751548574) (lf 136354878750822) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772442819) (lf 936853181466918920) (lf 15772442819) (lf 15772442819)) (lf 3293515)) (node (node (lf 87971467526284) (lf 136353133527116) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933166964805) (lf 108861583835156) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 8781623033578455236620) (lf 62129856929871) (lf 62129856929871)) (lf 900803497418096664))) (node (node (node (lf 13221601413) (lf 8855139800492854706200) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 136353670447162) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1130512370872401982) (lf 1712209) (lf 1712209)) (node (lf 9445881521099734106302) (lf 8781623039076013375510) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214731789) (lf 864790094971142172) (lf 2214731789) (lf 2214731789)) (node (lf 1499289) (lf 1117024662405906504) (lf 1499289) (lf 1499289)) (node (lf 1117012018828214424) (lf 720660604922314760) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3293473) (lf 891817184522125360) (lf 3293473) (lf 3293473))) (node (node (lf 48930482233367) (lf 136350985273388) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 2056228) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 1071975465952673800) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139)) (node (node (lf 1302679) (lf 1080983769416859738) (lf 1302679) (lf 1302679)) (node (lf 14027399365) (lf 114359276273686) (lf 14027399365) (lf 14027399365)) (node (lf 131407411994831) (lf 7010483405318030360596) (lf 131407411994831) (lf 131407411994831)) (lf 918828891043889196))) (node (node (node (lf 221195) (lf 1144013271600185368) (lf 221195) (lf 221195)) (node (lf 15839109260) (lf 1117024661466382394) (lf 15839109260) (lf 15839109260)) (node (lf 123709085556937) (lf 130855172161606) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 936836688792387616) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 1026932875696111644) (lf 1812127763) (lf 1812127763)) (node (lf 172627486793754) (lf 125358957035610) (lf 172627486793754) (lf 172627486793754)) (node (lf 17114554575) (lf 882793492458504200) (lf 17114554575) (lf 17114554575)) (node (lf 3211569) (lf 7969885257028256448574) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 1117024660526858284) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 138000118136840) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117024664420122824) (lf 693631310979350540) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3211631)) (node (node (lf 123705863954589) (lf 1144046258828066928) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314784459) (lf 1130534358689366042) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194349) (lf 7674737328758622568468) (lf 16175194349) (lf 16175194349)) (lf 1008906381149601846)))) (node (node (node (node (lf 1106053) (lf 1008918475777507404) (lf 1106053) (lf 1106053)) (node (lf 124256760709283) (lf 1117004869988352054) (lf 124256760709283) (lf 124256760709283)) (node (lf 130305886871749) (lf 138002265882660) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783975) (lf 972859988789985302) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552835717) (lf 8855355973274968883224) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1117012567240949824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 909804095508938760) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 936856480001851428) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 136351522848812) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691405495) (lf 136354744451162) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345441489) (lf 936842186350477320) (lf 141302345441489) (lf 141302345441489)) (lf 3522881)) (node (node (lf 18143888187405) (lf 918844287226576968) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 1130507969470382092) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726093) (lf 7969759128750899150860) (lf 15906726093) (lf 15906726093)) (lf 3473791))) (node (node (node (lf 1089541) (lf 1144042957273284714) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 7379562422871689527354) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 111062083518506) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 7674701301061115166742) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 1080989265095950360) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 1144050657679884352) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 720658405899026440) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424537) (lf 936859778536783910) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 954873083708637228) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 8855491124144743727206) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 909834881834975240) (lf 130307497681093) (lf 130307497681093)) (lf 3178833)) (node (node (lf 4228128799) (lf 126458065748070) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 1130534358286712852) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 7010438369321756573716) (lf 69826572574767) (lf 69826572574767)) (lf 1008889888475185176))) (node (node (node (lf 73735) (lf 8855211858086892765208) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 8486484160886587736122) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 1130522266477199422) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249067201) (lf 7305631313796454940698) (lf 17249067201) (lf 17249067201))) (node (node (lf 3288473609) (lf 136351522717724) (lf 3288473609) (lf 3288473609)) (node (lf 16711688373) (lf 125358016479308) (lf 16711688373) (lf 16711688373)) (node (lf 23220412490) (lf 855768595756695560) (lf 23220412490) (lf 23220412490)) (node (lf 3309861) (lf 972885277557686320) (lf 3309861) (lf 3309861))) (node (node (lf 48929945329673) (lf 8486511174787770613804) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 16845946950) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 7305577262904345001996) (lf 1892581) (lf 1892581)) (lf 3440993)) (node (node (lf 53328528793629) (lf 126459139489894) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 7969714097152671875092) (lf 140203773452463) (lf 140203773452463)) (lf 1035922481624170540))) (node (node (node (lf 1269899) (lf 9371765728147973521432) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 954873085050814528) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 1130522267282505802) (lf 123709085524113) (lf 123709085524113)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 136349911531548) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 128658163007594) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010899102) (lf 972865486348091400) (lf 139653010899102) (lf 139653010899102)) (node (lf 3359031) (lf 7453376426261984362564) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897477251082) (lf 125356540854326) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 112713432342661) (lf 13288128520) (lf 112713432342661) (lf 112713432342661)) (node (lf 199018987479082) (lf 7305604284502109274124) (lf 199018987479082) (lf 199018987479082)) (lf 3375473)) (node (node (lf 123705863938193) (lf 837769592020877366) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 137999447097376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952529) (lf 6272586621870053474326) (lf 17248952529) (lf 17248952529)) (lf 981886982677020730)))) (node (node (node (node (lf 1597573) (lf 123154362794070) (lf 1597573) (lf 1597573)) (node (lf 160531180961796) (lf 9371927874227233570870) (lf 160531180961796) (lf 160531180961796)) (node (lf 130306155323533) (lf 16844718118) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040055) (lf 972859988790001686) (lf 2040055) (lf 2040055))) (node (node (lf 7527046280383705464964) (lf 125358553890840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 1035953271506518080) (lf 12550840499) (lf 12550840499)) (node (lf 972894631594852500) (lf 693635708220506120) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260687) (lf 972891874627551268) (lf 3260687) (lf 3260687))) (node (node (lf 6641530511650192507012) (lf 1026920782141767724) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 140200686117047) (lf 8855491117547673960538) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214162190496) (lf 108856349163528) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227975)) (node (node (lf 88521223397525) (lf 125357748813896) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 114358605185036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 7674701295563557027852) (lf 16175177901) (lf 16175177901)) (lf 105562176487435))) (node (node (node (lf 4630585349) (lf 136355549110384) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1026926280639512634) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712335) (lf 138001460478000) (lf 1712335) (lf 1712335)) (node (lf 17249067255) (lf 7674728322658879438870) (lf 17249067255) (lf 17249067255))) (node (node (lf 1433735) (lf 1117021360649748504) (lf 1433735) (lf 1433735)) (node (lf 16577454263) (lf 1008922878186094664) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930389) (lf 82466593488904) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 972870983906361386) (lf 3293467) (lf 3293467))) (node (node (lf 819738705199775878) (lf 1117004869317263404) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1441187619047604256) (lf 9372026979807314968678) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 909835981346619400) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 10805829787) (lf 139652205281406) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852041) (lf 137998775910422) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 6272586620770541846548) (lf 69826438291535) (lf 69826438291535)) (lf 136349643530264))) (node (node (node (lf 1237127) (lf 918833290231250968) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 136354744188986) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 1130517868833275972) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952545) (lf 7305793443383040573466) (lf 17248952545) (lf 17248952545))) (node (node (lf 5436219409) (lf 1026922980091314204) (lf 5436219409) (lf 5436219409)) (node (lf 1581209) (lf 1117015866581188684) (lf 1581209) (lf 1581209)) (node (lf 14698569883) (lf 936833390257324040) (lf 14698569883) (lf 14698569883)) (node (lf 3260711) (lf 972888576092618800) (lf 3260711) (lf 3260711))) (node (node (lf 10330573015638421438472) (lf 136354744074284) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 9932275720) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 6272568601973985820684) (lf 1892553) (lf 1892553)) (lf 3539297)) (node (node (lf 53330676293661) (lf 139653279023230) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 1130496975293464602) (lf 58829979639883) (lf 58829979639883)) (node (lf 9372026984762365821102) (lf 7305676346494193844244) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1144008872681259052))) (node (node (node (lf 42333143965709) (lf 9371783742546483036184) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 9371846814931498893376) (lf 7449468971) (lf 7449468971)) (node (lf 8855378520966094717072) (lf 1130534362313244752) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3383707) (lf 7969885240535582031904) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 1117015863359963164) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 136355147055210) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 107756703219720) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7969903274725300846660) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 900822192135667770) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289221) (lf 138002668584968) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407546245291) (lf 7231844329804901122060) (lf 131407546245291) (lf 131407546245291)) (lf 3482023)) (node (node (lf 7084274890716363292816) (lf 8633913996089433210934) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8634058124478159274122) (lf 1130512368859136032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 720658406301761558) (lf 2023635) (lf 2023635)) (lf 900825487650652224))))) (node (node (node (node (node (lf 286725) (lf 1080969472745799744) (lf 286725) (lf 286725)) (node (lf 8265006124671490523280) (lf 8043645207327418089526) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 44535388872717) (lf 1130522264463933472) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7674566193072293806102) (lf 1859795) (lf 1859795))) (node (node (lf 86321394720901) (lf 954873082366459928) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 1035944475413495872) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 720652908340805640) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 891806189405683748) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626131) (lf 1117021360918183964) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356244511) (lf 136354475016278) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401054597152) (lf 107756703236104) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309887) (lf 7969930297422576746566) (lf 3309887) (lf 3309887))) (node (node (lf 8043618172539944263818) (lf 116561118920768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412634141899923931268) (lf 87970325725196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234498250) (lf 936825693676011532) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3187075))) (node (node (node (lf 1204363) (lf 1035951068658057312) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 8634112154473037873206) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062962225558880396) (lf 138002668584998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056427) (lf 7969759134248457289750) (lf 2056427) (lf 2056427))) (node (node (lf 647215) (lf 1117012564556595224) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 1117019164310814784) (lf 12282388627) (lf 12282388627)) (node (lf 188022394642454) (lf 855765297221763080) (lf 188022394642454) (lf 188022394642454)) (node (lf 3227925) (lf 891817184522125350) (lf 3227925) (lf 3227925))) (node (node (lf 7822230220957885309060) (lf 7084387488397454164012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 140200551866527) (lf 1117024664016519264) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772475619) (lf 882809985133166600) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 87971467575444) (lf 125358017249356) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035941177349128326) (lf 1130496974890811412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 7969885229540465754124) (lf 1957999) (lf 1957999)) (lf 702645113813434392))) (node (node (node (lf 4630683653) (lf 702645110525100056) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 9371846811632964010042) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695943) (lf 138002668585008) (lf 1695943) (lf 1695943)) (node (lf 140204310388927) (lf 7674755344256643710998) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7600842271574581133446) (lf 8486276978811053899804) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581239) (lf 8855473093253559795784) (lf 1581239) (lf 1581239)) (node (lf 123709622395033) (lf 936831191234035720) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211553) (lf 7453376411968333201450) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 136353670332460) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441922720) (lf 1144050660901109872) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577847527) (lf 972888576092618760) (lf 16577847527) (lf 16577847527)) (lf 3391835)) (node (node (lf 12819095707) (lf 139650057355350) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125765) (lf 1130511268676403222) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090831) (lf 7969687075554907602964) (lf 132507192090831) (lf 132507192090831)) (lf 136349911932956))) (node (node (node (lf 9740205138888510980100) (lf 1035926880543096856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15839109290) (lf 8855491099955487916090) (lf 15839109290) (lf 15839109290)) (node (lf 123709085573325) (lf 1130517868967493702) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 972865486348124192) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 7527172387765978988572) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1144050658485190732) (lf 1531963) (lf 1531963)) (node (lf 15101288607) (lf 765699900402040840) (lf 15101288607) (lf 15101288607)) (node (lf 3309867) (lf 7969876249829001691198) (lf 3309867) (lf 3309867))) (node (node (lf 14563942553) (lf 8855491092258906521644) (lf 14563942553) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 137999446966280) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2040049) (lf 7674521151578461880332) (lf 2040049) (lf 2040049)) (lf 3441003)) (node (node (lf 87046201075363972919787536) (lf 136355146793066) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129206509478091) (lf 1130514567479771162) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723713616) (lf 7674728321559367811092) (lf 202317723713616) (lf 202317723713616)) (lf 16644472971)))) (node (node (node (node (lf 548883) (lf 1008916276754251848) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1116998272918487094) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 138001460477988) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114800375) (lf 82466593603606) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552868493) (lf 1117002668951797784) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 136352327450688) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 76969035268104) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 118753161773092) (lf 3244301) (lf 3244301))) (node (node (lf 117108525703317) (lf 900818893063913516) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823216705567) (lf 139654620758102) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248821457) (lf 93461709930504) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 8781623070961850581072) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236565) (lf 1080969475765698624) (lf 18143888236565) (lf 18143888236565)) (node (lf 47833655337027) (lf 1130496974353940492) (lf 47833655337027) (lf 47833655337027)) (node (lf 9224444022773874507946) (lf 936825693676027916) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3383707))) (node (node (node (lf 1597587) (lf 1053968763756265483) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 9371999931821271629878) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 1130507971483648042) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 1071939182068629526) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 9371954879332323426328) (lf 1302673) (lf 1302673)) (node (lf 12148170901) (lf 9371999937318829768768) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348761) (lf 936830091722391560) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 909835981346619430) (lf 3227927) (lf 3227927))) (node (node (lf 47830836387863) (lf 9371783753541599313964) (lf 47830836387863) (lf 47830836387863)) (node (lf 9371810785588751483038) (lf 136355147186282) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442787) (lf 972881979022753800) (lf 15772442787) (lf 15772442787)) (lf 3342667)) (node (node (lf 1302559) (lf 14228553814) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1130512368053829652) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 5682272796012252938260) (lf 62129856929839) (lf 62129856929839)) (lf 918817895927611416))) (node (node (node (lf 13221666949) (lf 1116978479695626264) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1144030866067931194) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 1130514569895690302) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249067257) (lf 6272613645666841002010) (lf 17249067257) (lf 17249067257))) (node (node (lf 3288473613) (lf 98966516187164) (lf 3288473613) (lf 3288473613)) (node (lf 2039991) (lf 1144050658216755272) (lf 2039991) (lf 2039991)) (node (lf 1117015867454455960) (lf 84664945688584) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3178789) (lf 972881979022753840) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346057) (lf 8486484153190006341676) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033746499) (lf 2056230) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 5534689831825006821388) (lf 16175128805) (lf 16175128805)) (lf 3318163)) (node (node (lf 1564831) (lf 136354073051226) (lf 1564831) (lf 1564831)) (node (lf 14564270277) (lf 1130517865746268182) (lf 14564270277) (lf 14564270277)) (node (lf 131407411994799) (lf 7231844334202947633172) (lf 131407411994799) (lf 131407411994799)) (lf 94567060389932))) (node (node (node (lf 352267) (lf 6863008534118911098904) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 9372026955618059157562) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1130534361642156102) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 972865486348222496) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 8486421093999130017820) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814563866) (lf 136354073313370) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114554527) (lf 891800691847462920) (lf 17114554527) (lf 17114554527)) (node (lf 3244337) (lf 7969903271426765963326) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 9372026947921477763116) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 16844718088) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227)) (lf 3244399)) (node (node (lf 123708011454623) (lf 139654621200510) (lf 123708011454623) (lf 123708011454623)) (node (lf 129206509461699) (lf 137999446999072) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248952559) (lf 7969885233938512265236) (lf 17248952559) (lf 17248952559)) (lf 1053942375476805643)))) (node (node (node (node (lf 1138821) (lf 1080976069815566412) (lf 1138821) (lf 1138821)) (node (lf 1315075282931302404) (lf 136353670414390) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713566560397) (lf 138002668584996) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783927) (lf 855766396733538326) (lf 17114783927) (lf 17114783927))) (node (node (lf 112711552966797) (lf 1117004867975086104) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 9371927879724791709760) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 936825693675814920) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 972885277557686308) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 1144013272942362668) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691405487) (lf 8634112174264247173210) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622460577) (lf 972870983906312200) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 1279039888305635348) (lf 116561655791688) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687899719) (lf 1130511268005314572) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 891789696731316236) (lf 15906726061) (lf 15906726061)) (lf 3506559))) (node (node (node (lf 872488965) (lf 1144042956669141003) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 954868686601584698) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1130514568553513002) (lf 7449731143) (lf 7449731143)) (node (lf 25636626542) (lf 7969849206241004863510) (lf 25636626542) (lf 25636626542))) (node (node (lf 1433739) (lf 136354743910424) (lf 1433739) (lf 1433739)) (node (lf 170428463505430) (lf 8486421118188385828936) (lf 170428463505430) (lf 170428463505430)) (node (lf 1549291054346977304) (lf 82465788182536) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3162395) (lf 972891874627551270) (lf 3162395) (lf 3162395))) (node (node (lf 84023517438318590189256710) (lf 1117002670293975084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 1117021365884239974) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 936856480001851400) (lf 15906676933) (lf 15906676933)) (lf 3342673)) (node (node (lf 2080595991) (lf 128657089003626) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 1130488178931875862) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 7305586274501646270484) (lf 69826438324327) (lf 69826438324327)) (lf 1035911486239457304))) (node (node (node (lf 188423) (lf 1116987275788779544) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8634058113476532584506) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 130854635290686) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018097) (lf 7969714100451206758426) (lf 17249018097) (lf 17249018097))) (node (node (lf 5435957257) (lf 1144013271868620828) (lf 5435957257) (lf 5435957257)) (node (lf 1482905) (lf 136353132757068) (lf 1482905) (lf 1482905)) (node (lf 23220412442) (lf 882790193923571720) (lf 23220412442) (lf 23220412442)) (node (lf 3162407) (lf 936857579513495600) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233353) (lf 8855446056262632734764) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 16845979722) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 7969660049559096819724) (lf 1974503) (lf 1974503)) (lf 3473761)) (node (node (lf 35736342732825) (lf 128658162745450) (lf 35736342732825) (lf 35736342732825)) (node (lf 50033081294923) (lf 1130491477735243802) (lf 50033081294923) (lf 50033081294923)) (node (lf 9372026984762366017742) (lf 936830091722522644) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1053936880133685292))) (node (node (node (lf 1400971) (lf 7084387477402337886232) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 8043681241621995257920) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 1130534361910591562) (lf 132506252353681) (lf 132506252353681)) (node (lf 3449251) (lf 7674728328156437577760) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 8486484144393913319452) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 16644866260) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465285836958) (lf 1071944679626637320) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3424567) (lf 7674737355146901635140) (lf 3424567) (lf 3424567))) (node (node (lf 85232590957989897410068490) (lf 1053942380443287606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 138001997414408) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630363545428901930) (lf 7969687071156861091852) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408241)) (node (node (lf 123708011454621) (lf 8043618185729653817398) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634004080183119200394) (lf 104464342564896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1153054011731837136) (lf 7305604289999667413014) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1053944576446644282)))) (node (node (node (node (lf 1138823) (lf 126452897726550) (lf 1138823) (lf 1138823)) (node (lf 160531650748420) (lf 1117015865104793654) (lf 160531650748420) (lf 160531650748420)) (node (lf 130305886822541) (lf 138001460477990) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105593) (lf 765694403246637078) (lf 2105593) (lf 2105593))) (node (node (lf 7527046286980976582794) (lf 136353670168600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 136354744238144) (lf 12148170915) (lf 12148170915)) (node (lf 117112082825364) (lf 720657306387382280) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293455) (lf 104457765781542) (lf 3293455) (lf 3293455))) (node (node (lf 7822122132367603810436) (lf 8633895976193365557292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 140200686117039) (lf 9371999951612480929882) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 111055640854536) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 88521223397517) (lf 1035937877538422856) (lf 88521223397517) (lf 88521223397517)) (node (lf 927851487757353094) (lf 1130517865075179532) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676941) (lf 7305793435686459179020) (lf 15906676941) (lf 15906676941)) (lf 9060401163))) (node (node (node (lf 1409392645) (lf 1144046255204073483) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 8486367067296275890234) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 13153894448) (lf 16040730831) (lf 16040730831)) (node (lf 141304358953151) (lf 7969876227838769135638) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1695879) (lf 1117024659184680984) (lf 1695879) (lf 1695879)) (node (lf 1107989974220161174) (lf 136353670561864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622493337) (lf 855766396733407240) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375389) (lf 7969849217236121141290) (lf 3375389) (lf 3375389))) (node (node (lf 819742003801809030) (lf 116559775973420) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 175926222913568) (lf 1144050660230021222) (lf 175926222913568) (lf 175926222913568)) (node (lf 196819964190790) (lf 936857579513495560) (lf 196819964190790) (lf 196819964190790)) (lf 3473751)) (node (node (lf 10805829783) (lf 15302295638) (lf 10805829783) (lf 10805829783)) (node (lf 12101460473106039095364) (lf 137998775926806) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110620845065368920025317422) (lf 7010456383720266088468) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85770967367708))) (node (node (node (lf 1630343) (lf 116560313384984) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1144039662160953402) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 130855037943876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952513) (lf 7453376403172240179226) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805715085) (lf 9371783744745506291740) (lf 10805715085) (lf 10805715085)) (node (lf 2040001) (lf 1035953272311824460) (lf 2040001) (lf 2040001)) (node (lf 14698504347) (lf 972862187813158920) (lf 14698504347) (lf 14698504347)) (node (lf 3309863) (lf 972891874627551280) (lf 3309863) (lf 3309863))) (node (node (lf 88520954929301) (lf 8634112148975479734316) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161633475) (lf 137998641561608) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 675616913140924428) (lf 1974501) (lf 1974501)) (lf 3359079)) (node (node (lf 53330676293657) (lf 1080990366486626406) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 137999044444186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762097385646) (lf 936830091722620948) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 14228553863))) (node (node (node (lf 42334217805837) (lf 1026926278357811224) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 8486421113790339317824) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 1130534362850115672) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178761) (lf 7674755349754201849888) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 9371954881531346681884) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 136355549708400) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556769360) (lf 108856349065224) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440955) (lf 7969930296323065118788) (lf 3440955) (lf 3440955))) (node (node (lf 120407194820755) (lf 125356809289786) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311429) (lf 14496235528) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307900137643) (lf 7305631306099873546252) (lf 130307900137643) (lf 130307900137643)) (lf 3506545)) (node (node (lf 8264866511433774596240) (lf 1116994974383554614) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1679437) (lf 1130514567882424352) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 720658406972850198) (lf 2023603) (lf 2023603)) (lf 116561118552128))))))
set_option maxRecDepth 524288 in
private def p28425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ddc5ac8b6f04ee18bc316862b0c52189c7d2820703522e7c5c4825b019e253c494895f12063f0c4638233018a17dc0b687d517b62f5c4aa81d51f612e260378b8d170a2e247f680d903623df23eac62b0c52189c3ea894f1252257c7e188c70ae211bc0b683f917cd2e7e31486270c4a10ac21884370e422e6c633807907f2096c27b846f1f85081e5b78b9f040d3fd678f8c66973f03540678b5a840f3e9447b85f90c0215340e58f7716de2d64317862d040e17dc7fd8fc304b62e6c5cf83b316b53f0e313862512be25942d587dc920709dc31586290c4e18944a7892912be25942d58ff491ef3fdc2fc86010a9a072c7bb8b5916de09dc3148625200e306c6198b6d086e03547e18b8f006e1c6c1d983af187230c478e8c371e3e2e3c5ee8fc10c52189c0d48bf30322404448183db11ed40460d881910152020c804c6970f0e1a2a7e1cfc3200e2db4619807320120ecc1d78c391862038420d804d01393f0e803862f04cd298631586270c4a29942d58a608e3700dc3398067044a19fc00886670e360e6a7c3c4391f0d1c8621a843718c51c7e3908675815219d435046738dae1b7c33386730cfe1c7c7e15009a00e01cc7fb85f90c0215340e58f7716b22dbc13b8c1b18662db421b80d52012038480880c51f0e30dc1a7839b0e361c7c33386730cfe1b7c0338007044940460e5805d201f10f4063500d8cde402e34d80a8a01318bc31685f72005401e0e5862b0c4a0a14802c2bb0665400e7df82770c5618a47e08bdd186630e45b684370bca2c64531816f01521a5c34d86670cde19fc38e8fc39f86019a800c7830e393fd60e58f770c5618941978333066a0acc14d86eb0cce1a5c36b80a9044e3fd27ffc1cb00ba0aec09f4ffd8ad62cea7fdcff70bf218042a6862f0c5a17dc7f94ff98c56189c59a8a6304620a5a7fbc05900b6308a7f9c06f04ee18ac31486271fe610c42f28b351632298c11882970dd6199c34b86d701523fb47fac16f17b53fce3148625184e319c7f684370dbe19cc38f839b069e3e8c6394ff1844a3fbe10482549fdb083c1124bf597ea3c7c6234f8780e618a43138f869fb708c45314b6f96b23f6c60e82811fd606bc0e581c703822f7c0368b6e9fd73f7c7f4c62b0c4a3f9e19782c706653f9601682549fc70164315862704463de41048c2d050a09527f0cfab17e93f7e062896e9fbb09746064fdb8c52189c21a843718863d1462042078c52081a7bbc0751eed25be31489678c4a13ea3eec6270c4a25844b789668fab189c31287dd0fae16dc3ea496f8b6e25ba7ecc1cf065d3f5e0e7833296df2fd46068b6f1f6a2f0a7eac0ed1f8d3f4e031800502693f1606e84311f893f4604082951f9f1a347e6c7890dd93f2e03c8439018d3f1e7e380a895671e0c3574aa58c4e18945598aab0b6e2a927e4c7830d353f1e34e8f3b9e7604d27e2c0a90bca1a7c14c86f38ce61bca7e1c00907353f06036806f17b93efe06e80d516f93eee7dd8fbd04b22f7c0db8bc29f7b2f740db8bc09f772ef40db8bd89f7301cc0d18f6e9f6f1e1c3554fb580ae00ec069814b1f67018c7b8c0a91ee219fa35dc7710d7530466088b69075e304a7d8c27300b218ac31280a91eea1a6c19a866f06561b6c15982229f5f3de419a82b306553e3e7c786d69f5b06dc09a4fab833e3e627d4c7870dad3e9e3c486b89f4b18bc1364fa3888613ea7d0c7870e353e7e35c8f9d8f121a627cdc0a91ee21b127ccc62b0c523e5e03a81869f2b18ac31281c106820cba7c9c1c71ed93e4609a80630d563e3e3c3867e9f1b040436386a58f121a927c5c3ff07bd3e2631586271ef701dc7bd4f8788260fe27c2c0c509f53e0e03c8f349f031acc10782230ce61b7a7bfc7910ecb1e2c3b24f7d8dbe02a4339869e9eef18ac3148f769ef70a141284f79841e088a7bbc0f703153dd614a8f7381521bac7b8c7870d2d3dbe02580988ef731bc7a28c768cf319e43bd4f6d8c5618a47b5c07503150cb622384fa86570cb4060832a9ed30dc424c4f6783b214020cbc16d032d3d961cb84a48e17073c19780c509f119f633e870a8cf71d6433d871306753d8e33e870b06753d8619d8f5f856e1bd6385878f0de93d7625683971e153d6e09882b68e9b1894307864c8e071d343ad87028cef19dc37b82b68e731e3c39c4f598c560bf417f82a9049d3d5e016802f0a61023604681f503513d562578f538262129a7a8c28504993d3e2cf837b08413d362ca83ed08411e3631b85e709071e343c7877488f311e405984829e97006401783849e93368412f8ed49e8f0c6c17e4f2586b23c927a2c07908820d641fe4f438dae1e1c37543018c560c027a0c6250caa18ca79fc0b3018607fa79ec05f073d3cee3b886b09e7302e405f80329e6f017c220839e9e6b110c1fe4f338896031a247c0f5091d3cc621e8f2f838613ca796c4d3040f189478f4201840e02bc1004f2b8a223ca621e84809e4f1894313862b14d53c9603c844107e9146e28d86329e47143c3194f218cc218ca78ec07906a63c7227ac43b00be0f141a883a089e313d406184f09e3f070c288843d09ed3c76207843907e93c6e14382509e33180c23ac5a30c6511a62348475018d3c5e3c7878c81fb03f40c24f15890e122401945af8b5a16bc0544f13851e17aa788c30505d52b7622a845915b9) (q (ReplayFast.packedGroup 6 0x1a0c11180630566052c195834117fd1c6e06a805904ee18bc31686250bee31cc21885e5052e1bac37786670cde1a5c36b8683044a088c03185b7025a20fc054466b84ae09647c48c3680870a345ac8b6f04ee18bc31686010bf215340218c1518262da43b784370a7a19ac2fb8c170bca0ecc7fe8ac68cd72da460980590c523e1c78e8b8b18221c6a021cb5916de081c146866b1fbe016413b820b00862de45cf872118c6035401d82250dae19cc33383b3076a19fc6398c7500c6052c5ff81c106821f7607185170409010e1058b5916de081c146866b0bf218042a68fdf052618bc31686290c4e01e4021853d0b5216dc5bb87dd0bee113421c8b9b07fa01ac12f802f12a63e4c4b247dd8c5e1894460814b17fa3e541428267186609643ee404396de1dbc03c820b0bf218042a68fdf00b22d6413b862f0c52189c11286d70cce19fc0218b770076018c0a58147029e2ff45d78c6b03823e541a080b1018a07f410283fd07f2068c28b835308511dbe06a80cf1f7e3e1c5ad404396b210dc36b86670dd61a2c03c8b6f0c52189c41788b91f0e10e478e8b5b07f22dcc035825f00861dba45ccb5916de09dc317862d0bee2df42f282971ff2095c7c48b6c905f1b5c333868b0cfe01e43148627007619cc03183b3075e052c4178c0318ba3e541a980c507f920be03c86290c4e3e1c21c8f1d172e0fe4035825f0edf0ffc042466b80b209dc3148bcb177a2d8c5e4820b01aa10dc29e82250ce60ecc1d78bcf1e3a2f1a149c28d040e2d645b782770c52189c45c82930cd62efc5e58f4517922ef429e8259120519ae5b78207051a22e4149822b00de17e4315862506560acc5ac862f0c52189c30080570ede3d142a6866b04ce302412c894f12bd19ae313862916b22dbc146862b0c4a22e419582b3040e0a4c02b876f1e8a08ac0378277041e3de436c866b0dca08dc12c825b17ca07045c58c1316d23eac21b80d51f763ec23b7c06f04ee30941078f790db219ac3728b35046d0a4e3158625144e0a4c61b82851fb10a4e02b862b0c4a0cac1598b5904ee18a431386010bf201e47a2854d17de031414283fd183630cc01784370a7a3e4c551882f044e3ef436d866f0d361dbc05482930b7d2fbe31586251fb1289e31586290c4e18945e58bc100f20a1412a832f0062030c1fe48b9851a081c31586290c4e18945f788b917962f0403c8a2691732fbc1468b6f16b218ac31486270c4a18042fc8fa500f23d142a688b91836289e142825500620ff416380c3066522e631386291e8a01e402b82771fbe0b1c1a08faf018a0a141fe8c3317e600bc1a484370a7a03640d98f93144e22e4098839d0e3a3f048064faf8c5618947eb4fa58c56189461b8285058e3f5a5f7c34117c92e6e314862700f23d141fc8b9b0826319a5f2c06f051a081c5ac8b6f04ee18a43138bef184a2efc5f88f4517ca10dc6114bef96de3fec037828d040e2d6413b86290c4e3ebc12c8bbd182a2fbc7a281b3182610dc7d8428d96de3f6c06c80d5051a0d045b3428d9fb62d3c7d2820f16b215c402c807116de09dc31586270c4a0cac15982cf1ef21b6433586e5046e0a345564fdb96b23e942b88fdb169e10d40388b6f04ee3ec40d781b3036e3ebc12c825b17de2f647d58b8a954b189c3128aa3154a16c45574faf841e01643158625046e1b8c37286670cd61bac36c8faf05293f7e315862505ba0b341954fb180b209dc31586270c4a02a434b869b0cce19bc37586db1fda3de4159832b066a0b4c14d85b113d13e967ed8b59086a01c45b782771f4a3e247d88bf316da06cc7da8c0a9f6307047ef8f949f4b18bc1338fa500e6095c7ed8b4f16b210d40388b6f0c56189c14282551f2a00b41048f931fee3ec47fdc0d901aa2d9a7fbc1b3036e2f5a7edcb4f16b210d4038820716de18ac3138fdb178201dc142825104aa3e5412b802d04122eec7c980d9176e06c47d84fdb80e209dc31786270c4a08ac2b8820f16c62ef413380d504b2240c11b896b0b621b947e4cfcd052d3f0e12c8b8a9ee700e40314f2d84ee2f960d98b6b1f6a30225cfcc250a7a318a5c4c7890d192ce67b98296929f2dbc5c48b591672253a5c4c0dd019e309c7c38b8c929f2d645b7827716aa0a5c3758667129d2d5612c8c089673189c31285e50b62309c7c38fa5171a096c4b54b3584b230524a9cb590a7a2dbc31586290c4a16e42d485b716723e1c7d28b9b12a624bc0678b3496732dbc317862d0c5618a431285f718ce2c8c53780dd166b05bc7d849658c52189c5ed8be70a7a3d145f2495584662f92103c207169d253e3718237041a3022103cb590396081c29e892984662d52103c1cb0466081a481c06f00b2083c7f688f7846e1b64463c7890dc91f567e486da8467111c4b7420783963ddc5ac8b6f0c5e18b430085f90a9a23dc103823304b2231c3ea85f70abe3e1c48185711829240e3138b2a918f09640378ff704ee18a4313862514c20a441188b39162e16cc46380a902de2f62463cff70d3619bc36d8fed18111f5631586271fb62cd2119c62f11ee08ac13382328b7716ac58d4233840e23dc03785f90c0215340e58f7716de2d64317862d0c5618a43138625129e24a44af89651f8608cc2b885bb0bee3e1c6128be702de3ec406c8f2d17fd081e47b806f1fee17e4300854d0396) (ReplayFast.packedGroup 6 0x2f1211bc7410eb61e5a0c3c46f158e0c1c0e48b970cde2f143718bf90366015c61e87d70c52189c315818b030e00b401780f1035a1bb4617823712ca31643fb842b086a0ff462747f784e201bc06c80a90d321e2437287f6846f30f4617827100de03643128627018a0a2c60f8903041e14ec11b85d70dca178c7e446ed972e2f140d986290c4e18ac5a18255012e03141378287181e0fe462c8c4f00e210d47da8b708dc71f5c3378c3d0c521894313862b037a062c0c38fab005a03c40c68b95175601ac067803f01021a3434587890f0e1bb437187f904aa09bc143829718b2179478f8c528ff32e540358c3d185e09c43fbc237041e307a3f7c255185d19be5cb862d0c5e19bc5e3880510060d1c0de8fab04d919be30285f9057e16f619a86270c5619ba183cac70c4e18ac5f085bd060e0cd4337c7f90cde3c9a183c46f158e2f842de88050c5e099c3168ac717c216f4401834705a60c1c5ef846f0c4a189c1438bdb17da016441c89e904ea18a43128627061a0c3c3f78fc50fed200e313862b106916f618380c117be2b1c5f0827508de189c1598bdb00b20b1c16085bd050e2fb441b8bd7036a0cdc06c88031eea10dc4aa483797da2f7c13a86290c4a189c41c8837155e0c3c78f8beb10063f1241ccbed17be18a4312862d0c5e189c3158f1f17d617dc2f28a66906f1894313830913d116f602c8bdd1f82083c47b8f78860f2b1c3168bdb060e16f40e18346906b1fe452048058c4a189c3158879125516f623787d7158e18b41838335068e0b1c16e85bc8faf18bc313807700e609a43eb45bd97be2b1c5f0827508de18a431285bd129e1b5c3c386eb052a03743fbcf1f17d516f63fb8ac717c211bc312862f0c4e18ac18682b512d620d42de47f7958e2f84237862f0c4e18ac49587f713fa0ad42decbb7027200b412a8266860f2b1c5f086270c560c1c7938a41061627f41608980860f16f45eb891f158e257c02e8bdb17be2f84237830701aa2d92183c7f90566016413a86250c4e201418483071072253c36f86d70e9e1e1c34f86eb052e178c5178837015128be31286270856031c2ee80e317da10c45f5494f80b2189c315894e900b0164313862b100a0a5437787830db6253e7bc82231fde2f722decac717b601645ef8be104ea11bc31286270c5606d419b80d91482200c55782951eea0c34377842b0f061b6c113894f0b7a2fb248fcac712be247c0df8bd692bf2f6c5f086050bf2189c3158bb7057e0ad43fc89fc923f2f7c5638be10c0a17e4313862b066e29043fc81cd057d21e64b5830d123d1fe631286270ff20c141868aae8ff318943138a2f06122832396c3390cfb19f437d466f861627f2237c72d1e4e18142fc86270c5621e42378b970ff230f4337895f148119be12b8b43185a18b433747f98c4e18ac3fc8a4105be29a23fccb971e4e18142fc86270c561fe44afc30b057e27f23fcc257168630bc12c8c0e88df2f7c39688790c4e18ac3fc82570c521894316895f016203040628bd904b2097c5ee8b8504a60a1c00d809d013213dc2378a67051e29045a9c1f7068d11be316862f08de17da5a5c29b0bc6175a4afc62b0c4e1cb43fc825704a22f7412c8bd890f3189c3158b6f16da3f7c7ca895f10f22f5c5db814b16c91cb63968b6f1fd2071c5a5472d8e5a2d4a5a1c0750c4e18ac5b94977838e0cca396c2570c4a189c31589770e5a0acc1868305107220d45578b4317ba094c128802d01822f6c15a82dd02722eda5a1c6250c4e20e412b862b172e2d0c5b9c25304a200b40608f6c96872f0415a8c1a8e5b1cb41848b428e5b25dc18182570c4a189c3158839175e2e5c5ee872d0412094a5a1c62716860b1c1678aac9687189c5b9472d84ae18a4312862d0c5e189c3158bdd00ee094c128801b006202c4062826f050e0ff45ec8bdb17be2fb45f3825f00b2088c0388435170a1b7c04e874f07fe1a7c39683e1069a2f8c20d8beb0bee03742f280a9061e2d0a4bbc97717b209645ef497786061894316862712ee0c341828aaf0cdf19bc0de83468cdf18b41a3822b1f5619bc7ee8b9292ef2e5c1818baf061225da5b9cb73141925de313897705820b4c5064977972e189c4bb8bc78c0a17e415f4baf8c0a17e43128627057e28ba5cbc1c51eed2de603a86290c562de25c5c0750c5218ac01b8039172a2eac5bcc0f1034206225b9c2c705a625da5b7c28900852db60e38fea96d3037c7dc4b5b8be21772563c04305122592513c5490bc12596225894f8c4a189c4a7495f8c4a18ac0e5900492a702bc05a8f6e929f17842ab85dc918301740e582bb027108a679d80590d3a1b7405485bd045122e63c386e28cdf19bc7e18b8e907f18a43138c371e8a30ca417c03701051f7602c8f79044e14f4619476f8f061b6a38dc147026919be12f825b181519ae36482938f061a0a146c0591ee5081e2b88c2480872d6431486270c4a2dbc103828d008630945df8f4518460a4c60d866b17e207047c28f948cd701bc21b8f2c8ccf1e3c37d429380f218ac31486270c4a0a1412a803107fa030c7f340439fbe0164149828d040e2d645b782770c52189c0218f45179630545bc820b01aa00ec335871b0cde0a5c14a85a9066a089436b86670cfe018c0a5814f17fe31d40e087dc8cdf016431586250dd61bbc333866f0dae))) (q (q (ReplayFast.packedGroup 6 0x142427b4a6f80aa019c01d8c1894b70ad44fb4a278c4a189c1438a2694770154313862b184630cc03b82871fe128be314862500d228ba3f7cc37105e1fba517c44b09f52876312862d0c5e189c315844d0bca17dc53785b714cd1b5e02a8c6f0dae3182506c42d00aa0d3c1d9839a940f14ec4fec5f10bad27a606a80cb1725237e313862b00ee0954011862f0c4e18ac03b825111be031a4c0c5e30535237e070826c907314ec1cf47ef80aa31cc06b87ee905f10fc3128627050e2d6a3f7c3b3184a09fc60a80a900761fba401cbd518b203b417481768fef31bc5fe869f086206445cd46a18d4202a23bdc6290c4e1dea3f7c6970f0e19fc033472180aa052c09b46fb8ae20f8a36ec27b145d1b5e01e83af00cd1aae1b685388d3f1c84637843318ed16f634b80a88b7316e41408283183d16e6615827f18b116be01d821a87bb14f47f6439f9efa0892034c069039a073c5e281c317760e7c19b8bc2873f01a40e68bbf07ba073c5e2827f038618142fc82bf00aa0e7c1128bc307ba07245db806d1776034c5e281af00aa18b41a388030df62f542dc87f687bb030405a86270c560824107825517810e7e02a8069039a073c5e281c9176e2efc0e18bbb01a60e7c036827f0c0a17e415f81af01860304312862d0c4e1b7c36b874f0f0e1a7c3758981068e0a6c40185e30b5e17745ea439f84fe06bc06080b50c4e18ac50e86d70db61e1c3c186eb0e0a0c441748bc104a2095c14a8bc280d318142fc812900d21aac2de86dd06060afc15a87ef060618b431381c3068e0e7c1ee8a0c8fdf07243f747f78502015406a80a90d2e1a6c3c387830dd61b6c14d82250bc616a429d8aa48df709cc06180c10c4a189c2f085dd0a76178c1128f4305351b7603486dc8b7b01a42de86dd8386073c5fc45bd8d5601a409481c90c0a17e418182b5057e27a42de83dd0fdd1a4e34986de87bb0ad413f8129035e01540e183dd0df61b7441c43dd838601b4314862507ba2ff43fb882f18051b7635887710dba27f23fbc1c3035e015406b842f0fed0f760e1806d035e015431486250c4e3d145ff84f107ba142460180d70fef02a434d87830db627f23f7c1c317ad1aae03481c317e11a0e31486250c5627a4182830b14b10e7e31486250c56281c54b830d147501a60e78068869301545b24069835e01a41a48ac7187a06bc03483490296034c13f89f6869301a40e4839f0296034c5ed8c1f01da0d243fb8b8d031a063c5d2868312a501a60348b4e8d07095c02a8c1d181209d401d829500c60a4c377434983922f6c036839f0296034c0d780c1016a189c315819103c20d2436582e90ee2306c348825104ae00dc040434981da01b452d817080d307443168349068e01a21a4c2b506910e7e312862b066a2abc159832b11be0ad403483498d561fbc34183490076303a1a4c1c917c203b403681d10296034c06180bb016a015431486250c5a189c032867f0f0e1994009834907fa13c4627851d069a0d3c6258c4d078e0e7a341c6ab03922f84076806d0296034c06180b500aa18a4312862716da019433f87870cca004c1a483fd09e2313c27e868296db02bc05a8035006e00f45ca8b6f18951a0e0e48be100da034c0d7805500ca19fc34187870f061994364801303c60d345b98c4a8fdf030405a86270c56082410787ee8d5718a431283a916f2314c3558c4b07763154417c50909e11aae0e48be101da01b40a580d3035e030c057805516da04dc35587870d161b145b981e309fa11ec1ff841b105e2e525b9c0af016a063c0c88bab172a012c5b7c41b01352db606180bb0c521894278850918aa128c5b78c4c80d30724315862505660cac15a8be101da052c06981af018602ec02a8629031a2db40f186c90f061a0c3578069026e0ea42788b7918a6142462a84a307762dca5bcc3a9018602ec1d983b916e731346258b6f86a20e7a5b6c6250c52293a034c14b01a601540344a5b8c52189435c87890d8e078c527c4fd09e1237e19a862b0c4a2abc159832b029607440e48c1f060a0c2c43e88df034e043c52748df83922f6c0e880af016a1894316862b11be063c0c881dd174a2e3452d804b02ca026c614851d083611b461083bb148d2abe0a580d3039206bc02a8aaf17b620e435587870cfe30245b2c03b00c52b1e0a580d304e627da557c055029606bc55788390d561e1c33f814b01a606bc02a89f700c609cc01d8c0c955f052c06981c9035e27dc1398bde94d309ec1388c3c948300dc01c8b8d16f22e92517c2831875287606080b50c4e18ac7bc82231fde2f024fec0c1016a189c3158f7904463fbc5f949f780aa27dc3a786df044600340038f9093ef015434386b31fa51f563ea822693d318a4312862b143a0c244fb4981987a0ad45e1496b802602a47ce86688dcf1d3c3734965818a12024afc05d039a04ea38cc7830e31253e07788c092574024054491f8d3202a247bc0a91f3e05c23a3c66b03c11bee3a386fa90f30a4c347483981da04d241bc06f046920d67b680f10359201618483388ff31e4437ec78b0df91fde02a80d30366078409a8ab30d911a4e3a786928ceb19d439b46718e9e19c23ebcf9b03c91d1e3a38bbb02ae2d8a3a3c14f029a2d9a37dcbd3180e052c5c046ed8f221b8e3c587468cdf3d8c37d446f8d3e02a2183cbe1172e) (ReplayFast.packedGroup 6 0x18041c6854d02de18a43128627107214f42dd8a6e907305bc1fc8463071a01b402a80a90d321e2439486970f0e19fc31486d71e3a31dc1a783cd16ad1f761c686290c4a18ac61d87dd0a7a29541868b1a905f05bc1fc800f087a118a3f7c255143a0942231c5f90c020e342a686290c4a18b43178627184e17dc63e853d0b762c62007c3f90e3a01b43128627001e23a42318a690fde20bc60f820f107227f2417c06d00aa02a434c87890dca1ae41fc88e916a205bc31486250c560ba452c8177001a08d412c8c0900aa02a434d87830db61a5c3c386eb0c4a189c7bc883906162d2a3f7c3f90e3a01b402a846314d202a434d87830db61a5c3c386eb001e23a45a8816f0c4a189c6138c53041e3de441c82b30bae1a0c4c0446387f21c7400788e908c631345138c2e88c72c741fc871d001e23a45a8806d00aa09d4054869b0f061b6c51d883f1836118c1d485f100da015405486990f121ca41fc88e902de189431385dd0bae02c441c847d00223e2a38ec1b903620ff2007c00f0e3a29a45a8816f00da015405486990f121ae437287ef183e0ba40bb800d16aa08d23f7c69b0f061b6c21f80550c4a189c5038fec8e3b29a45a883f9184e314c10781b9169e096460b400f96a20fe40b7806d00aa18a43128627163a10fc417871d185e06e405484630d320ea41d7878918621ae439485f11e3a003c2ee87ef01622d5e1ef83ff08f92c765a883f90c4e18ac6138c3918a609fc03b828704aa09440dc8a1d8412095c5a743f987f210bc218842d145e1dea4b3c30905350026036805501521a643c487290d7205bc01a8009000a001c01b83df02e62d3c5d183ff031a095c05043f98c520fe4034896687f32c74226862d0c5e28bc2fb83f902de111c50e4b4f80da0154054869b0f061b6c0b78f7504460acc3414a1d8c0217e4637854d14392c761fc8c41088e2a5a51dc6250c4e0a1c51385e10a7628ea2ddc5bb162d0fe61fc8a96943b1794537446380da0154054869b0f061b6c34c87890d721a5c3c386eb0cfe05bc3128627183630bc50e80670a76001400385d702ee088c2f1830505350fe61d9838d089a05bc30085f90c5a18bc22585f70a9a2d3c23181b916b229bc2f283f9187929be31486250c4e2c8c58e85b716310fe602a8c1d07f214f433944638896010c2258b4f14de01b402a80a9071a17e4300854d089a18b431785f707662d5c60f8c2b08860ba42318b9f14c12d5e0368a1d0a7a2d625a7cb5b16b129be0b5844d0766112c5ab806d00aa02a434b87870cfe2d3c5374b57871a17e4300854d0c5a18bc2fb8b5718750fe60348625018a18ac19982b301723f8c60e423384660fe2535cc5308763132474c43f0892319a3fbc34f0df51f563ea80a887f318a4215862500d213dc0b7816b0c4e1a7c633807907f23e1c78e8f1f0a1211b40d48c5b0fee31ac1dd88e894cf1e243944a6380f20fe250ec05501521a5c3c3867f00ce001c1cf400f837205bc036800f069e05dc17487ee82df2cd40b74735851201a47f4416f8c521894034816f09f50ff6314862507f91c76312862704de17742f88c2704e6311a1fecc531e3e2fe213ec6290c4e08ee03c83fc82df08ec223844b02de010c626416f8476112c21e816f0086314a0b7c44b087a18b431785f716b2287413e83b30886111c215806d02d6015430085f90c4a189c315854d0e3a15c423180a902de298453585b114cd1c76034805518862e7c7f944638d361e0c38e86970f0e1cd41d986290c4a283429e8c1d09e217942314a1d889610f4316862f0bee0ecc5ac8447085605ac30085f90a9a2d5c5a7816f14c214f450e8c1c94c318ac5308a62969f2d3c5adc277050230725abc055185a306c29e9002969b10f42238c66847708ec59ac0d301ae0354314862517e908ee314862500d23e8c03486290c4a08ec494c42b09f508ee494827b037201b403480550c52189405486990f121b9459a8b4d04762dba5a6cb3500d218a43128b4d09f520e602a8838969b111c2258c6e966b24a413d806d0372015405486990f121b9459a823b16ad118e27e846284770ba413d806d0ae208ec1068b4c966b24a413d806d0372015405486990f121b941748b5b184a310c1078b3504692d6e494827b00da06e402a80a90d321e2437286970f0e1cd41748b7900d218a43128b5b07b608ec27d820f089630aa5bcc0690c52189427d8b73887a112c63e4b5b8c5218941d98a4f08bd24a64948629154b18940348fa2925301a45178aa512512a5e034896e92532a5c5578b5b12512dbe1968c6296db01a43148625065a308a5b2c0770d361e0c36d86970f0e1bac33f828300d20154313862b18822d9412b8253005a08241118c1305660ad41a48bc9028604e25b2c2830c52189414a8297066e17947fa8bfc925301a44944b5b850606e45a7c06d00aa02a403486290c4a2d3c7c285af80ee1a5c3c386cf0c4e18ac128825504ae08242d78c08969f01dc02a80690c521894313862b0a7a13ec062825504120e7a557c28300da06e402a80a90d361e0c38e80690c52189461b8c1b155e0cb46194aaf80d218a4312853d141a30e421e84fa952f28bc0348a97154b08cc34f4a97860616e40dc806d00d20154314862501521a5c3c3867f14de0cb46374a6f80d218a43128a6f076a0ecc63f8c7d087a)) (q (ReplayFast.packedGroup 6 0x18ac17e458d8c4e1632270c62909c10e8602f83a08273017409c414180ba050204dc073013502660398098813f01cc04f413b80ba04ea2c5c6270b15163e313858e8b0f189c2c342ff8c560bfa17dc62b05f503f603a80fc830b01d40c2418380ea060a0c4c07503110e8e02f83a2874b017c1d2471b82c2253a383c3591e6d1c160048b7c8df700245bb46eb80122daa372c00916cd1b7e0048b628dbb00245af46db8ca618ca36bc59f0c651ae60b086ae8d6f1d1c03146b18a5a00ca357c0ef027b017409e469f883611f234ec5d305150a3606a828c8d37107428d4699837e04fe02e813e8ce3037c039809b013207fc33881fc8d2f168c133468d84ea036419b82948d073f3437246718cc211d2300c5111e6116ee28c86328b73070c28681fe874f017c1d345af841613d612f8216898f0ea4231c623099d0ff60e184f887f33cfc27c43dd8b2e09a21c6c0e308f90cb63a7870686270c4c183c6db0f061c1214dc7090e5d08d63c386b6846701ac067825f00820202114c0130ce21b7a112c0e9028a04d2103c0771e35062e0048b70830f0a1c2f0417580b20892054c69d015105be263851c80d324ac0424043969200260048a2f0085002600480690c52189c315816f17c201d40c5802f07ba05bc60f8071001205bc1838be10c5218ac03a8069031603c45d581471f3206341fc8b8b051a1a043c4868d02ea06cc5fc83fd1f562e54201808282eb05bc61e8009060e2f84314862b00ea01a40c580f11756051c1fc828d0cfe1e1c34b827300e20154312817482df18a4552816e82eb24a4054416f82de01a4314862504522e5c0ba81bb065a2f220baca2f02de16e411486290c5601d4034818b01e20fe45cb8463145e16e40b78229046a05d421a8b5882eb2d0c03886290c5601d4034818b01e2039c1fc8b9700aa02a434b869b0f0e1e0c33f86af040e05d40c38a41177e08cc5d2418780e20154054869b0f061b6c34b87870dd6095c0048187052e16a41cf822704160ad45de417580aa2f0c5d48175183908d6314862b00ea01a40c580f101ce2e5c11a829a84530024034895482df28bc2dc838d152e05bc114438d871a17e4300854d0d3e002431486250c5a18bc5f68bdf17ce2f6c29e84f5036a2f5c78f85f717d629842f2830f167913d629e807100122f7c06a8055073e082c5ec4463984a2f2c5d882b5028e27da1fcc06901a603547f089e887bb3cd4627429b80aa2f5461d8c2b03760ad47c08206846b18a4315807500d2062c07880e7172e00240c3805500e210d42b88c1b174e2f040a382b5026a1ac43b8869d0152034c0658bf31f562e3a114c0c5017200240c380690c52189c315843d16e6110c5f58c73031615c401682551871081e02a8bd5176a05d4615416f8c56031431380b90c5201a40c5802d04aa03c40738b970012061c30285f9057e110c0b781bb17aa2f2c2b88bc082df1b7406b842b0012061c02a816f046a01bc054869b0f061abc10380550a7a2f545da8175856a1c6a0b7c38d0bf218042a680d70856031405c80550c4a05bc63b8c2502ea2f2c5d8820f00de0ad40a38229145508d661d853d183508ce0a3806282ef3e8433f4175801201a431486270c562f9c61b8fe5031505be02a80710e3e2832004cb350011003e38a87170f023c4a006c7810e2e1c5419f400980120fe40348a2f16b210dc11940098012010c39a800987f21c745a8816f00da01543148627001e16e405486970d321a6c3c387890f0619fc37586b90dca1ca436d8175001200346298c4d183e2d647a28c4f1fda1bec29d834d09ea312a006c16f07f22d342dc871d00da18a4313862b05d2295c0bb800d046a096c5cd829b040f081c615429b87f21c74036816f05d205dc00280e70c5618a43f9862514b201a402a8f791fda018c15985bb028604e4401400982ea0fe438e806d00aa003c2dc80a90d2e1e1c33f8b5102de01a431486270012314c6268a6b183e30bc02f8f4511be313c058829b09ea312c01e85ae853701dc05486990f121ca4313862b0a760e7c1e582090022094c1ef825707fe2ce42f1847c801305d45b6817507f21c740368055001e16e405486970f0e1bac5a8816f0c521894313862b08c601dc14d83dd017a031429d800916ca16ec58f85a916462ce42b48257074200c412945bb8c52189c31585b70b62259c52b400996a201b402a80a90d2e1e1c33f877b18de00242d7c06707520e92231c175001e30ec41f83d5155d0f7603b80a90d2e1e1c37586270c561f541cf82b304121a0c129825705290a6e03b8b510c4e18ac3f7417587f21c740368055001e16e4054869b0f061b6c34c87890dca1ae434b87870cfe2d440b7838d08c60a6c0ba82e9183e0f745ac41758bf218042a6816f00da18a431286270c56295c52c87f502ee05d452a800d01d606342db8235176a1b5c12b825b009e2e8c0708098853717e40078601071a15342dc83f90e3a2d440b7806d00aa18a431286270c560a6c60f8c2f16b201dc29e8b17073e2c6c10485ab04a6095c59c429b87f2003c38e806d00aa16e4054829b18362a5c06285ae853705bc1fc800f08c617e4300838d0a9a1c7403680550b7202a434d87830db61a5c3c386eb16a201a4313862b105e1f7403b88df016216ec2f18b390536095c34182530566082411145bb8bf2) (ReplayFast.packedGroup 6 0x310e3158632988318c45a94c3d83822f6a5e4cbc909a930ee0d481a70096027261cc2a102160ac261bc5a3012e09a2619c30b067530c602680a094af01e403b8a56985f01cc03b85a104d530b6039807704c930ae22a85e6880b10146b384011ac1101620184051c7930a605c80b509f117c62f88480984f17cc2404c259e2e18e2611c58d0b1e16442ef4c1185be3042610c4bb0931303603980771819307e03980750355306e0398075183530766ac8d6d056a35c2605c23100ee302c60e81910326372260ecc0b00e601dc6a8818f1af1306e0fb81a898330f6c26a4c1380f201d46094c179b5e353c0c88db0982b01cc03a81a8982712142704c1185a61f9a2a1c5430c19303e0ee8e72981b1674134470184620bc42ba87470e01302e039807700ea35bc72781951b79301e03b807304d1300e6038c031b9a064c6bd46778cee1e4a603cc071ca130262e285f6980f36fc0ca8d709807063c0c88d5297ff064c6c14bfd809a0272108c21104261832316c62d05522fe63068213060111be037827108dd2fd627c80af08fd016602c820b0cc92fce06780d9190d2fc6105821697df071c17b818297db15bc1274beb882a18ca5f3c44907492f965ed80c700ea0c02376c6ed09ad2f8e0a381551c592f861de83b91c7d2f7e0db80ed02e11106020844097bb21e40404bdb80ee0a140634bd98b2a16225ebc6690d012f56107883697a718643064bcf8b46023c134468384e20a5434188368883100c12f80851f9e0a5a1acc44106b12f2e0e382f7050a0ca2361c2f70e3d066e03f840d0d86066a5e4c74b0e8e16ac2b94bc7865e0bd45354bc5846216ac7604bc38e9e1e5a5e0c65b0c65049e07881828243049c00c8120977f0dc42504bbd890a3da25ddc28506612ede2428498976b12f45d443a18b2218ca1acc3590741195e31486328717195c3194383870600741c54bb181c202725d7c04d082e0d4c1c24bab861618ea5d4c48509352e9e14e8300974b121424f4ba3853a0ac25cfc37709412e6e32e8632972f0dec29c4b9584860c022bbc5ab0aed2e4e2908586971f1d4c27f4b8d8a4a00ca5c5c65f0c652e160ef85069703045c24f4b7d8a4a148c0194b7983ea07b40634b7782320ac25b9c10f093515ee2bd863296e3090c2c44b6f8c4a18ca5b6c24305f51cce399874a881701c4035845708152dae32482fc96cf10f423b80c692ef0a1417b89768d871ccc361400ba016002c0ba4b6580e210d42de4b6380e6037c06343c786a20f1c79e4b55809a026a552c0e3154905de06b80cb01aa3662033c39b02ee019a141cb551a320a0c6924b5f8386038c8074b5b84ea0cdc1884b578a4e161a5aac27704ea34c25a8cb4f1db20eec7684b4f875e0ed476a4b4d8b46109a5a5c4dd01f92d2607d829d03052d0e0dd82b5026928362c98a0c967b031423e4229845205d2358c52f0d612cd626984f2964710f427c4b1f838207f21aec35d06b6183258ec78707092c6e10583491f1e088a58cc51104092c5e2ca858c958f16442e2858a955f00dc0314aa58a22080a54bc59b0c6529be0e7832885d30ba40dc817094d70cbc1988a6985460c02530c319018d289e0e78a2694b3177c2ee8a578a4e163252ac0ef028129060f1808317121b1a51dc787071126062258980945f111c1d34a2785123cca50ec44707492836290858c82030404353868e940f16442c649fd8cd6078a4fbc35113d3111c79e49818c96237a4a7c43b129d259e21d8f3c8d37255406f869a92ab17d42f98632929f0d4479e492b80620e1a494c18d0201240e31184cc91d303a43c1828c91bf0a242ef483f8c8618ca41cc351074d20be12b809c900711241a883a08fef031419447f583961fce07781388fdf192c27c47dd8b2a18ca3eac64b05120cc23c7c29300c51e2e070841b01391e2638a833a8f0f0d5c1aa860c8f0b095c04c47838d021a9408047818da6085a3bec74f09fd1dee1398771819e010412f87708d37120434d847c8ce3012c0d186708ee71dbc111477180d63f42034c06b00d10e7e02c839e8ce7016c339476983663ed23b1c0710fed08960d982248e4306cc390476183662b1a3afc27912051d6e3158f4680cf0154033406380aa018a032c05500c905c6036817084470164111408580d602120b9c06d02e50e6e02d839a810301ac04043e180e20f821cec05b0739089e02c8226826f015c09b413580ae04d21efc07107bd020e03580828eb3115c20443e380e20f8a11cc06f04711d0e3c287608e7b1e1439e47238f0a1c8a37bc7850ded1ad63c286b48e631e2c39846e98f161ba2360c78b0d81004e3c180128e4f1e0c3a146d38f061b4a353c7830d4d16f63c385bc8ccb1e1c33247178f0e1c9a38ac7170e291d3e3ad87588e831d6c3a047478efa1da23a2c77d0ec51cce3be87328e4b1df439247378f1e1d7a384c7090ee51cd638487368dab1d3c36a46d18ee21d12365c7710d9519a63c486688cdb1e2436840138cda004a334c6690025199633280128d6f034c02a86b684f70ba40dc827b06211cbe14285c506360952394c0ed00ae3eb238fc0771ea11c760718f2a87eb01e41fa40a180e6028204ec07301390fde03c83f687f701e41fd45898c4e162212ac07704a9093603b824c849f01dc127425180ee0942129c07704a51936312864c85fb)))) (q (q (ReplayFast.packedGroup 6 0x5408f818d0c6620346bd83b31c7235e47494d7b81a6017471e8e951af306cc62d4d7580120ea402f8025002a35546b6ce75076639da6aac4971aa9358625e87ba9aab0e2436b838498b727f41a44bb380120ea401280151766125c1c483850b3e2ed628586329767017c02e8bb3076638e42868f2a9767142471e850d029639da40fc05f1d66358475847ab9d360ef474c469f8fc61eac02f8cab0d3e37b41de8def0c4620ac3d5805f19561a7c6f683bd1bde207c36e83a90a16316c02f8cab00ba36dc6f7850d1ba2052c3fec6230f751a7e02f87ab195601746db86dd075202fc05687ed0a1214446f78169029e0eec6f287bb0f622ed46bc869f00be370c6e881a51ada35523f6c7e30f6b1eb441547ab96ba1f8c1d487ab0f6a1b7463947b5876a0ecc05d80ad00ba36e46ec8df10ffa1ed40a58dd3040a0d041638de1056a1fb23fecdd705ba1ff46ef47ab87522d741d783b507661eac5d94c5b897e20c23d5c0bf0176017c02e85090a2237a46ed8dbb1baa05a40a58c5b1aea2ea424d84fb0bfa181c305854d0c96378c15f87aa9af302fc05d80ad004206140d6869f92aa1a7a6bac025002a15541c44d6f883218ca6b6c1910f4d20c640686328fc713f405f80ad07521f8c41884810bea309c6b6483180ce2dea3f1c3a90fc620c43d68d7a9aa7299c36c4d51841600ec069814b00c61a04336821c975b09fc52d483b82ea0acc6a8483190760ed43f1806707521eb405f80ad1062120475b8e9d0076082c76f80d504e62eb43dd806316360b74166867f1aa23ea40ba4bad9d6e09cc02e8e49017602b40a1814b1d0207fc102818d03460cd43b88da8906320ec3d6855710620e5c411483b8f5a3b0403383a91aa602fc056805f18de3c1a40bcb8b0f851f8e3f1805f17591f8e03383a91aa60ed46398dd71bbe37c43d687fd05a61f8a3fecdd904e60354105805d1b7202ec3e18dd318c206cc3b0834914b60acc33f8de11f521f540ba853d1be51f0e05d80ad1af1116e2fa86328203065408040679ce60ea43d6845908b6114c6b780670f861ff42648d53017e02ec27984f9090a127c40b8f1b0c66194441d4817804a005440b83870ca23c9a41fc83f1caa064c6bf483f832a063c6ba47fd82860ee41de83a91aa602fc05d805f00ba3be47228eb31bde13cc27c80e91752203474d83490cfe3edc5a1883f1dd91f0e0338e73077a35bc1d487ad00be01742678e451bde1ee60a387ba80cf39cc1dc83bd1ade114c22c83a91aa61eb405d80ad00be019c0b18205099e0d1477c86331e361ff2033c0bf017639cc1de87b902ca0ea422c84531ade017c1dc8ef90ffa13e473e8d530f5a009400a8f2d07123c6c08786330ca219543e181dd00cd3cb605f80bb09f2354c793837b0ca220623fec025002a205c3f5c55f070d1ee673983bd08b20ea46a987ad017e02ec26787fd09f21ee43f58e509e57052c73a4f278c66167c2cc88169e3f14dc3194f1b8b3620ea768c3ed0b0d3b0625688229ce735bc5bac05f16e9394632886329c9f0ea46e64d6f88b21eb46b7883a9b9b1eb42674dc98ada14ec68d8cfd073f082c1cf4dbf8f5a13226dec165092e13426bcc167040935be6b786511a9d35be1d583b307620ea43d680bf017635bc69c8d7909e61eb4242849f1af705942674801817e00944004d7987560ecc1d88d39075213226b8c34f07bd170629e85c09adf0ea46548d6d8c66354e05f80bb0c4a18a427b4c81990a327c6408191193932166428c8703263332642c195031e3212654c025002a166c63fc537070d040608080829003166c2c883f68f5b188c3d640679002116440340118022001c0334821877238e23f5c7b50fd6114c2cd87ae903f017c40f83b30772379240fc05f19560eac654480f8ace2082406c025002a14dc1c447e98b423d023dbc5a10c651eb6171880f0f6e1eb416f82cf017602b4102805d0ab6159c3f58c7f0ffa332467a87e902620ad469787d51aa6207a3fec05f00ba0ecc722814b1cf91fae3da84590f711eb62b582e3101e02ec056805d0f5a0b7c16782050ffa1fac70481311019203e171856b101d358602f83b1077a34223dbc2e30f6d354e02f8d4d0a7a35026a8c0bb00be01747248f07056a14f477887d51e1d1ede31182df017e02ec056805f00ba08142b5855b0ace12044078d491c923adc7838e9d1d023b7c0a587fd04e61e6c3db83950ed1353e05f80bb09f134c670a8d030296399a63fc05d1a1a38740a58e6a901f31fc407881d09662032407c4af0962203a63fc7b50f5a12b43d94c7d8b621e3263bccc7028a32ba63ac59307ed309e05f80ad184d31ce05680bf18df25542404c6b8c761df63be879698cf0ce4631c7150f311fa63f681df0fd11ce639c8f548ffb203c3d681df0ff931860a581511b71317618d83468f570ad43d54c5b8f6e1eb41cb87b28e731ce43a845f1817e02b42f84b5b836a2d6a1cfc273073d19ce339817498b3181c30582148803082c140817486cf10b420083df06ce1c643954c55882e314e1a983f4989f03ac0c98172989b185c326470984ae096c1278d148b7f01bc0368d1505ee33720afc15f0275050607c8140852314f40388571041e0e7c0ba875f0dc20a4438485be98970e0429c4c47835206b40788f6a8e971d1c3a5416182c204ea380c16d0e01) (q (ReplayFast.packedGroup 6 0x29060ca8a40820303340804efd80be1bec4aa4ef58f5a019c4154ec1895a1ed273ac05f1ce733b467983ab19dd39561d58d0a9be7325c1d58c909bd3346c1d58d209bcb14543198d358c6202fc056841d1a6a11f26edc05d1982375e1d58cc68ec30ad43b04dd1829627f64fe80629b43097c0424d518a2e309a33ac67508c10876105821c98d308c47884bb38b6214fa411c5b1101f0c2c31c47ed8a2a18ca3f1c7b305c6208a3e7c0bd0176198432983308d3f0ea421ac0bf015a1f8c2404395808232820b2c3a9017e02b424085e3101e208a024c3b31be1000e02484350d3e1fb400183950f9e0ed41d78009075202fc05e80ad00ba014c0118633103238fc7568b4f0a22255462d80d504e639e423e8efd03660ffc2d18595083a10cc1278da102ca3b123e7c3b5075e0ecc00483a900ba014c01280151d6e3bfc7248edf0a3a18cc06a81630a6e3a741c3803b07fe168c20f8da90f53097c3e78d7e886b1a7c3f6800300920e5400483a900be01740128015086a2ecc1dd83bd1dee390c0a7851d1d32058c31985371dae0e1c2d1841f0f52097c6d24bb3903e017c00483a900ba014c01280151c8a3c1c1dc80d71df2147474d8163007618cc29b83871db20ffc5f585a3083e09cc7818da7085a375a21ac00300ba017c21a8e450fda01242888e7d1d66354474d47eb8fd611f240cc0bf015a1064654847c886b012421a87e38012255221ac04907761fb40018511072a1f8c1d4805f103239d45a8805f00ba38e40d9814b01a63aa405680bf08fa00243b082b3056a3b8c21a833503ce18cc364841d05262abc6cf443580be3aa413980ad017e11f41ff8009017a02ec02980230faa3bec3198c5b0b46165420e8ef5049e367c21a8ec302cb00dc0b24819815a0ea405f8bb308f91ffe3ff828f1031143e1158f10872b0e54403850f00be3b5c1de8ed8900f0ecc1da850f1dbd0e561ca83b3076a201c4b7c6530cc202f405d805d0a26143c7408e490ec20acc15a83311de1201e2878eb6872b0e54287881e872b0e54139896f01aa017c74d814f077a201c0dd8a5a900f19643298661017a02ec02f880706620b343dd439584e625bc06a86590ca6198405e80bb00be0e546348dd1029e0ef458d82b3056a0cc44034c6984e61e943b4496f80be017472283bd0a1e390a1cac27301aa196433080a5072a31a44b7880898d3194c33080bd0176017c6348dd1029e296c58d880705660cc26e8c5131cf931a602f805d0a2638124b7c27301aa194c33080bd0176017c02e8337100e0cc415987611636055c72248078a1e3baa1cac05f077a31a2024c0030fda1a7c1d4805f00ba25bc02483951a82207c69f8cc3076e34cc67f820b1bb6198432e86530cb2144c6778d1d029a036c3dd8de5066e374422888069bcb017c05e80bb1a520b341984ddb80be33fc02e8cc31a7e014c01280150a3a058c3198537070e34741ff8beb083e168c06e82731a7a324c21680411baf097c384c7cf00d10e564b783a900ba014c01280150e1233246868d49075610bc69c8d030416375c28e81630c6614dc1c38d2307fe107c2d180dd04e63264020825f072a1f3e3d4812f0f9d375e686820b00ba332405e80bb00a6198432986590a2633d469181b301b609cc6e88d2f06620acc111876f0f4a402a6e8c2730366014c15a833704461e747be470992de0ea405e80bb00ba0ec41d68cc71a6e128c38486610ca619642898cf31a4205343dd8809066e0b341988d2c8e1302f40128015004618cc29b83871a42107c2d185950f9e1c2464b4049809202b41d480bf08fa25bc4aa4dc9875a347269ac01517621f2e2ce863280931fb4001851112de0ea402e8bb30f96332467a8d031a7206cc0248d2301b234d47914d7f84e6082c12f839580d202141ca868f0ede05d269acd0d04e6017c6a083ff017a014c0118c5b0b46165420e8d47049e32642198d7e8f971fb45d985110a1e25bc05e805f00ba008c69a8cc319de053468e86330b46165420e824f19261bac3d482d70f9534d628883a900ba0eb46608ced0366346c06c8f231a0e09cc67e83ff017a014c0118c5b0b46165420e8d35049e324421986eb008201a26bfc6eb00d125be05f80bb12dd35ee16e811c9af31bcc14a4d61829a06cc0f34d5584e609c46824bb388321fb40218f228dd7096c12f8cf88523097468740038fda1424001416584b601a2001c69f0fda05945d983a90a1a142c6b083ab0006009400a86eb1aaa341a001cd7f1aea000c21780ad00ba00546bc8cc119da188c0d980db1af634441488dc90b3e168404e8cfd00823242148c279052135fe02e8d751af2330467681b301b6188c21780531af6344403782790b7a1a2c6bf8dd11b920a462f688011a7634d41488d1a9ba302fc0568025002a167c2d0809d07ee33f46488d3504ba100c0424d7f8b22164c6e44d7b817a008c6bd824f0b22164c2bf8dc900e234d26bdc5a10b3a098c6e4806b192135e624b880c9aeb010c3194d6182ca2dea5d9cb7502cb1fb434f87e300be01745d983b9075e059425f84bd0a12390c2868e7b02961eea62dc0bf015a17cc208847c82cb0ebc1dc850900be017401080151c860594286811f1cf60634069814b0366316c74c4bb38d3e059434f87ed0fc61424286850b1aea2ecc6b080d300120ea402f805d0042) (ReplayFast.packedGroup 6 0xe46074839101a60ecc05f80bb1b1e361c1a4867f1f6e3ea43908b43072e367427c84010c9636aa1c8c0d30072018c0ca844e810b0ebc1d9803901d2017c0298d6d1cd202146c0806b01963994105839106920e3c5eb40859cca39a401c80530416021420b8e7f1cda01c41a78bd705190e46105806b01960d2433f8fb71f52016409b8391014605d2004c4fd0766059c0a18009007202b400a8e6d1d46034c0d98e8d0692082c6e88681031a06543368d990f0a086a004c143097e059c06a803900c619fc7d48fb701d200241d983af1d5639dc74a82730a09002600483a9101a2ed2282c72104160e5c0ba445b8a0a018422d83b3076a16bc75b80030d16147476f8eb7028e03a406a828d04e619fc7db8fa916863a747788b1b04160d0441d468b80c20ecc1da896f100d16be001845b028e03fc02e85af02d21ecc001845b028e018407f805d0b5e05a43cd83af076a014c1c9868b1d5a39e45a780d3036634d2345c50508b60ea400488191e4516ee0ca818f1aed16be288850580c21ed422d83b50006051c1d980e901fe01743d687bb02d20744282875d0e2a1a7c75b82dd10123b7c146867f1f6e2d0c19d445b80c22dfc001814909461f8a13cc33f0a0e1d3c389421d802a3c7c1c34135897e07f2054c03f00d603a40d98f27019a1a3c3458ab3002616f41108134814b206405f80ad083611ec5cd847c810b02b400a809d0d12095c35486d5043501860528b7500060ea405f80ad00be0174012801508b6018410e8be31db20ef476b87eb00be1bec0548d97019600e41ff80850d02018a042c0cb00be01747148ea1007200845c48083010a06340c98e8b1cb6097413c8ebb16362fbc15a8ecc843b01841d480a500062dd401c805f0df616ec0a385af0152207c14686810cda08743d54689815a0054494809a8b5f16ec0a380390752017c344881f051a1a0433687ab0b5e36941de8da68d13017c37d89550e3916ee06a803900be1bec1d4805d1c8a0ef40aa8e4300c61a043438b890de602a46b1868907fe16ec042468980ba017c70c8273017e02b423e85e3052e16ee12f8e10815302fc34d40618752116c0018b75014a00e402f86fb01fe01740b38689028e01847148e110fa638cc35e8d630b7602a40cf80eb1bed1af602e805f028e38640b38039015a0ba40c685b885d3097c40b868f0da62fc2054c05d00be386413983a90df61e947218167015a014c00a85bb033e0ba46fb86bd0d7601b40dc86f30152114421682971c82095c20b809c8b7702ec056801503fa07fc04d841f1e410ba602e805f1c3209cc37d80bf017a014c011818d033e37dc03681b905d205cc0b88e2309a60b9c62a824d1c82095c131842d1eea0cd42dd47d380ba017c70c86fb1c22082c139862302ce02ec0568025002a0d043e981fd0566063411186d91712205c6b185bb0a6e208620f8386902f097c04047d3817a02ec1a0832917460b92344c0a50c46059c3dd445b96ea017c00180a508b61a2431181670f721f4a3ffc28f067d1f4e02f805d1042390a22dc05f0df603fc1d480bf015a1e945a884a108b617cc23e859f0b46205c3ff87d2902f0b4c3ef47a5817e02b46a88517102e120222dc05f0df60ea405f80ad0f4a116c24047a580be1bec28d46898d120ef41dd8ef68d133be41dc8f068b7716ec3e141d383762eb2052c0a500be2fea052c00316ea00e41d4805f00ba034c0a887a503a620fc05281b31c32390c71483b9077a1e0c1468e391c8a1a0434286890c4619b4365873503d222e441584bf0f7522e602e805f1c32009400a83851c220ffc1058461051e086a41fcb750006054401c805f00ba20fc7588e4311d23b5a41fcb7500060544069803913fa1e0e27e8066889f03a40a880390f05074e3d28b750006054406980ad00be017400a818d032a063c0e98e431b4a39840d9809904ae008405d818305ce017402f8e431d623b5c13c828d14b619fc77588b917de2f5476441d3800606540c68b7502a2034c02f80ad00ba014c00a83b9107e113c70c8d631c72026c04c841704ae3904714827900e210b4146867f0d0e16f437981d30529113e010818d0176000c5ba83b9107e060c0ca805f015a00542278d8d1d52026c04c8417083e3a847578071085a099c17b8e851d4e09d43b4444f800606345ba83b9107e065402f8b9916ea000c22780bb004217be26f8184889f09e40568015013602642d180bb004206cc0c183bd02a2034c02f86fb0c6639646d1844f086210b42288f051e06142c2f788289cb301bc0388ec705ee296c774427980be0084139827f04f23b345f78eba9b4706cc0a880d30072014c7d9483f831e06340a880d300be02b402e8053002a20fc72c8df71cba026c0d984171cbe01c42168e5b1a6b0a341398f7096cb034c6e847a580ba017c5ba800302a21bec07f83a916ca3c8c28487a502d234d43d3c1ad0f4d21e643c828c96cb02fc05683a91df91ec613b8b648f1f1e3c36447a580be000c5ba87b1032a01746b180e91b1a0544069803907523cc440c8d9f0776369c3118c5b1b46018c6c287a5069a016433f4f3180be1bec79147b1831a054402f86fb015a005404d841b01fe0ea402e8de502d212843d84efd9dfa1202793c1951e4d3cb6037820f0cd13cae01f8f27819a020a78dc03f0326040a481c3a91205))) (q (q (ReplayFast.packedGroup 6 0x184004803f075202fc012827d008e016403383ff01a20ecc319806f19d2339403d805319c609b43d440858042338a033c3a900b2011c01280bf04fa116c03083b30c66019c037c3450f85019e03d8ce304da33a412f87d108a61f3202cc0bf004a005420a8c75070d011e22d8025017e09f41d480470a322fac01280bf04fa0872023c45b0012240c25e8025017e011c1fa80610766000c03d80ff09be32140d287c6808f009405f827d082a2ed2010c20b04e636846bf868f025a1dca004c45b001212fc16b87de80130184001845b0012011c0338ef500860ea40b38143004a005402c8389070e12fc1ff802100de029c6a28cf3010a036469040a9841608a2042c0e91a4206cc1a7843300e202fc05d80530109029e1d480430286059c02c8025002a0e2425f802100de0e1c1ff80e9017e02ec02980a5192a321c0388433069e06cc64780d9010b09cc1c88a67166a0f7a037cd0b014a322a010c015075200941c383ff01d200fc06d803f00f600541d48025070e0ffc07480bf017602b4029808519e633c42408433069e178c0378ce917e6029c0db81bb199a33ac27c80210c6a192c3b685c119ed01be1398ce880b3059c0a180e900a601bc035803f00b235146858cf308660d3c0d98195019a040c22786a31f6e1994110822480b30ea402c837b0151036e0808ce481530ea42848dbe8043014c0108b891e5a020c673818d17dd029e0298085007e01ec03580e900423f1c1c882b517123cb4675808319ce06345f78c84810b00fc03580e9036603340538f2680df010c0b3814301d20ea405f80bb00a601bc0528059192a321c64583ff00e210cc1a781b3191e0364139839114ce0f7c2848b3480df010c0b38cf3192e34841d481b31a8a10cc0388d0b028603a402980d904e63f1c15982b51a5a01bc25f87cf106101be05f80bb015a00543d684f90992190c1bd87b70139019e023800908b6059c0a1800301fe0ea405f80ad004a00540378085070a0e1c1fa84bf00ce02a464b809b09be069a033c06101b6019c40a40db88a6115440e8829072e153c41340a9807e134c0748cf30366065408186a3046a05cc26f8cdc814f1a3c5c48ab3072204dc053838f0151021602384170752116c037800900c2009400a808500d6325c3c187a1097e0e243cf83970aaa1e8a042c047082e0ffc1d4845b00de00240b38061000603fc05d8021010a33cc6748c87085e037406d81b7199a137c0d6818481b700fc672827300a601a412f8ce2810b011c20b83ff0752116c037800902ce050c00180e900c202ec02980210366021464b8c8b191e036c3c182730726078c0c685ef190902160d980090286000c074806100a600fc0ca80cd1e5629045c487830722342c1398d2080df103c02c404788b6011c03783a918b6009405f827d015a1fb4637406f8086116c02383a9017e02b4037850908f6309c213406f875202fc056806f083a18cc6f285f5090101be1d480bf015a379423d404780c200240428de904e6116c0b38e7501b206cc0a1800301d2014c10785e3059a34dc1a5804708de10d4011806f00e201b43ce8d151a8a337432f82c9100217dc1a3872f12ed11be042827301b202ec01083371a5a11bc038806d0b7e351466e84df1ed511be69b8047069606cc04280e900a610d61c88669041634021c8c6ad0722247a166c061001202146f4827308b6059c73a80d90366050c00180e9015a014c0108015075610bc3c182cd066a0cdc693868903c606340c78cd717de344403781950cea37cc1ff809a859b09cc06c81b300a6008c0f386c90d9a0e4c55986f300de01b45a182991a22335c69382570d85083e0308009010a37a4139845b02ce39d406c81b30286000c0748053041e0b343c181e707260b743ce42cd810a09cc0b38e7501b206cc0a180e9017600841668b43056a1acc559832d0d922d6c0f082e7031a063c0c18cdc859b34dc023834b02ce39d404281431a5a0b740d980e900a61e741c981e703c213f42d784351a2a3cb448f420f801201846f4845b02ce39d405f80bd066e083c21b842f0866352c3828d2d1a8a192c21a850b0af61772107c00900c237a422d81671cea0cdc19a85051be6021413980d90366050c00180bb015a014c0108015059a0eac3c18d270d12078c0c6818f0132335c12b818317de0b9c688820f106e1b9c2374689836603a402986c907262acc037806d044a344466b82b317950b360b38e75066e021413980d90366050c07480531a6e34b41a58047059a247c7968d15089e16be010818d031e2fbc66e42cd866a02f405d85bf059a0ca2227c0e9089d14160308009010a37a4139845b02ce39d406c81b30286000c074805300d600fc0ca839303c6078427e8783066e34b421a844f8b7a1a8c0814435817e02ec21b87ef1a950e4e36486c5156616f41c8c393026d021672a8d0680b302fc0568025002a11ec25f83848013002422d83a90a1210d2004c061000600e422d81670286002404280d30722016403183b3075e3aac01c80e9017e02ec33f86811f6e1c5c35287210d120e3c1c983ff082e13cc75a84d307bd016606983af076600e4029800b00c63b4c029800b076600e4074867f0d023edc35287210d120e3c20b8edb1d1a01c402c400b8366034c074828d04e619fc1498fb71f521c841cb83930015) (ReplayFast.packedGroup 6 0x2f222f8c5f109a91e2602b8fd48f0b043c26184a08f0716641c5478198ce18e2354cf170d511dee06081cf1eb11dce2cf8c428e3b159426746138c260a8c17e817902f61c72397c4c50e5d1db6151832305f91d8e151832305f51d7614785e88e9b18ac01982a901491d263a4873d1ea91d2e39e87488a030774280472f821e1282390c5670da91c7615f82d102751c5e08784ce8e2714ac306470981260df4214470586020bf4142824e8a0b166c28247038c120bea37dc48509322ea4375c3530dcf013c1c346d58abe276a35ec0d9073d1a7e30c80a488c716dc231869e8d670cc417d46ad8d3e3dfc354c5b70c6d1a9606081fc8d4707740eb88628d3f16dc2b9469b85460c5417e469380fe2b82347c0e101351a2e21c84450bed1a263c487988d030d4c29c467f83ba075c4544675847610e421446738ad2133a1f0c3e111c119c606183308cd303c408e46658006204a178c70305e10cbe14281c7065d17c63718b8e8b7f16fc4f541eb83d6031a2f7c0e30351170622282870b8117663a584d88baf18542a645c184aa00c411d45bf939e2f244f745bb88b2179a2d7c5b10c6d15ee55585b1154515de2d585b713bd14163158b9a89ef030410244c7872e14fa05ec0bd006511be2bb85ab08c71d1c22dc7950c71113e1bf8538886b26ec2b189b2882b16c431c43e183b221fa1efc1df10850e4e2d48f5c872306f4101438f8ff218e21b3c2870bb90d36317867086970d341b34349887a2fd21a2c597008d0b360758f1a851b01046d0427d80762fc211ac4330ec508a60e485ee837f00fc793415f837e057a112c0d517e508860e787d4843b070c552421b853a0bea107c5931725078e0e48b4a82cf193c3a6416582ca059c04e41a594c60fdc2428353093d059e00d801d049e03141fb40118a7a00420b2c0b10166093c01883f6826f112c14380c6825b111c1e3410188ae13fa06dc31b0c9902fe06a801081770a7417e40ad81c2027a008c0110ce502a62dd8bff1cad01be01b806e814f072409340a58c1a1e1c042c52b006501be0658bdd00c5019e07b88c080c3165429683eb0b0d017632e87ca80b3175c06285d8808f090c13340398cda1b62010c04d0131002e03680ed036e25aa004c4af15e1000e05f80ad00ba0ea4001806100121b7c0058021076a00e41d783b31c3a38fc72480a51ad238b4065804708f617c41ff8e4d0a7a38546d086930801011e005800900c2000c1d4805d00420ed41d78e3f0dbe0ecc72480a51ad203fc02381691c1206540a887a6808f0ea401083b500ba0ecc72483af1c7e206436f851a804301741d48cc907620eb46638cc11032011c01040538cb218ca023c05d0dbe3c8a010cec102c9002e02e80090dbe01841d480bb015a009400a8021008e014c65c8cb502ce1e9403787c303fe002c19a818d197a32dc319877b0a6e2084641405380ba1b7c1d480bf015a009400a83b300a611ec0058e07070e01bc78f40538752017436f80bf015a31bc1d9805300ba1b7c0058e07083e01bc31940538752017436f80bf015a31bc1d9805d017602b470d8e071ace059c3e181ff1c260cd40c6877b1c55011e010805d0012018400183a900b200e41d98151008e0ffc02980671c36359c79388791c55019e02e86df18e5014e02383a900ba1b7c05f80ad18de0ffc0a880d30766017436f80bf0176014c0058e1b083e105c3198e471c5601c4219834f04e60a3433f87170b7a0f7c0da84d31c6a190c27b40478752054406983b30072017405f80ad002a11ec70d8e131c56082c1a48681171219b4023821b105e359a02cc00900ba2d82023c195102d0086284805d001201841d48025002a002c0108623197a011c29b8387083e168c6418cb704be1f62023c05d00121b7c5da40458f021a3a010c3a900c20024005805d000603fc05e8025002a008c01c83b31c36188c0108e0718c2034c3dd84bf070a0ffc709820b069219fc3408717171219b4793821b1ace095c5d78e2b1c8e0964219834f07c22fb471240218c46017470d8025002a1464709820b1c5603541398021195214dc1c3856d07fe107c29d8d6702ea1a4c6d0402180ba1b7c319400b80ba376c1d783b31c790026030805f08b6008402283af008e0024005850d1ad9002e0308045075e0ecc01080471d56000c0a3805300163b4a004c45b0012393a023c00908b60ea46e6850908b50116010800908b6000c0228145098e14242868e748043002422d80030c4600840a287ba8043000c030845b0012008402c80470ff9016622d86230012000c3dc83a90086116c01080090a1a1e946808d0b017602b4012801500de1f0c0ff8633066a063429b8d210ef60e1c20f8c96808f010c1d480bf015a014c0a38ce519e620640528c8719d200fc5f9804708f60ffc042404780861fb2010c00300420514022c0090ffa116a010c3a90012116c231802100c2002422d80030a1a0ea401280150dca01141c38537176901161d98047008a338a023c3b3190e105c678834f083e0ea4311844d01d2011c7a784cc808f01c467286e519d209cc5cd8ce500a615b429d80a919c50086030842f07661134004845b000602f4011807b007e034402384c70a1a33c42018021084a168c2ca824f00b233a2010cce500a61ebc671802119d101660298d550dd61c22023c45b0006)) (q (ReplayFast.packedGroup 6 0x9a4340c681048630da340c2430a42165c2c68589088a1a041fa47eb862e2982134c26902fa0bfc7a08d4f144d1f8e2cb87df8c4e3c82134c08b04d1104620886328f6b2bac44f84b1157d1e9609889228f4738f466083b31c711e0e1ed88311ea51dee7c184228e9705f4270474983da067440f4733816202bc198472f86a20e8a263c5a9098d1c767a48e968ddb05e43bd46a998c618e233ac30b0d12203a316c6ed0c6d184e05984fa898b0c9c0bc82fc82df11b40b74467864a18b417d402388e2119c063400f801e008c4ed829d16ee13122ecc5d90ae5021629480848b7705f417e459b86d6127a262c023001e2bda204c0dd0bca09dc59c438b8ca2166c62143418ca22a5a16dc73308110b5661287748047008c00782d913a109e6376863a821b0a3c63340bd826216ac7174093812606b2011c10d059602f4007862b05aa008c4ee89c905c226fc4eb897510ca3d5439d87410dc61e5c26a880907b6276416d89a68047043416a80bd04f2182c24282e102fa008a16ac2d50219008e17e8705068200b4011410d817a043427842db8b360e2a086c0bd02fa09e4305848505b604321a1c62b17f21c1216dc77b05a2207a13cc17d09c21dec3ef410d82fa0d0c3bd82c5103d02f605e810d0c9e310c007856b04f20b6c2cd89d9133a11644d9872f098a26fc20c84ad18f109e62b5810d0c9e310c2cd8613001e0b644ec85bb133a244c4328459051e12cc0ef82788bd70a3c006c00d0bd516ee4c28973131e216422c84b30e7226221c9c28f1e2621e419c43738896059a1a5c1311ec10d0e3f58704867f04c418cc4d70e96129a188c44309e50436007864f0c56159c2d28632817b1ecc0be871c807b1d2426b4023834e06a40258122801f003c05e88611361003e00780bd0c56008c3f189b70f0626e401e89bd0b5615442b085bb136a1aa43ba403d8c561e0c4dc817d0f66193c4c389af0ee600f42568561132d00f64d28457122213fc3ab86791e25008e011829d0562043405e8565005320bc55d84af110d008e007817d0176008c18887730686187c3d24023801e05f405d80230c861dca011c00f02fa0a74158810d0f660b6405e84cb0c561e8c05d8301050a1c140188023105600a426984ed0c960c642b2855507ee0e141d2803d067e2a244a2828f15f50cfe19f8aff051e24fc4a18393126900f66918ed51dba3b7c01e8b5106950cfe5458a83150e0e4c53a431997622d7c0d44311853a05f4158810d01760c443bd8815101a0812188c17d06320d04409400f801e1ed440b87730c9e02f4578400f8f6a205c3b9864f0fc602f414e80290ee61954327862b0f46167c1888aff128e206c546828f0cea0ac429c810d06e6227c55f81df08b2003c19f48798cf21c4241bc0c308f5205e31587b50f46205c41b80bd10c30b645784843889613ca41fc0f902791ce639c84fe907718543264837853a02f441b82d9113e04341584837906e02f416c8ad308ae15940a18479157e13442598c78906f02f416c8afe90631d2c26a47b58ac61f8c16985630f6a02f42b18b0115de2bf441883db15a520c65e486ad15f2153c57f482f895a12cc44c482b822a0ac23bfc74f0efd20a63fe8827809a06aa410c5ab101d207e1808bbb05f920762d4875c8fd7006c01687ea8c270c8c30947378e6e1dd240bc5630fc520563bd88139876203605984f8901316ac31b47b386361eca403c44307ed200611585748ffb069c0d580df01391fbe00d803107091ee628f8bd28ceb149429187b88b7726e44d885bb132d0c462cf801d01260dfc33a4307860e0c423f5c1230fb11dee05a877a87cb10f41f284208fc702f44dd401f80ea007c3e7479f8f3e2bc23e1c2ab05f5002644f800915d51ed63b987a58abe198a014c07500521c123cfcaeb095a2afa2dfc5250a7102f631585bf017a1f0c05e879f09e116fe1e880bd06f60ddc315879f09e21e8c4e987a5135a16fc3d389e70f56273a3cfc48502fa1384221879e8f4f115c22c89948f4b268c25689c48e3b0c6c0b3844b09e602d43d345bf935627344f289a107b6114c2f840bd8ac602f41e8c29d16ed02f631585bf0f461c742428c1302fa13b42778499093e13843b68a550212043c08b84cf017a0fdc01887050bfe1e943da864b13a60f442a989e712f627ac4d689c510d627842d484570f5b04c4725471d8e3a16fc31587a30fc61eb44e947e38956128408789d3138a12bc43547ad93ce273c4f587ad13591e862d485748b7f1e842df47df888613e23eac7d510b612bc4cc47d5896612b443045bf8ac6157c3ea81190e3a16fa3ecc7af05fa07040d347d58abe1c7424f860b056216fe4f389cf135a0f6c2df471d8faa1c743e8c59f0fa11f4e2cf87d28fab167c08787d3893e1f463038b968f9f0bf417f807705551f3603a807705fd1f1e2258f2e8f87193c78f47bb815602d41028c148f730aac019817b0e090aae15482ab00651ed67ac82ff0162059410281a88f670bfc17e80770bfe1e9238bc499093e159438b47af834e06ac06f82048f5b115c3d5c3db0be119d633a84268f53109c07084808f4f07243bd47a58caa0c6c7ac82ff0c5b0a1c32640bd82fa1dcc1f4863d0c8618b405e8f588e3b1c7424c47a38b3239423d0c485182605f427084430ef613e23cfc37b0f3b0d4c1fb479b87b6) (ReplayFast.packedGroup 6 0x15c0d9843304b609c47ba40638e360a4c01b80cd052a055c1da8d6100c6079c7148e230d0e028c12d8d78852b00dc066866b00c6079c34380a303661bcc7168e2704b60a52335c14b1c5a389c3418e14852700dc38d80cd0d921b3414986f300c6055c0a58e271c5a16b612d8271052915fe2c9858f06ae0e1a14cc71b0752206420c81cf009e033427e866b0972015c0d981e70d921b1c36686c50526231c3798aaf083210f4669829919a201dc5b387a50afe15f42d647a5975a17742d6ccdb0f62338214cc06b04b609c411c85bd053215bc2d685e30bba3382106c271052a1bbc3698041041a085a368c2110e3d1a163308497031a029c00a8065075203340c8804302d2013c19a84fd0c66106438d84b90cd606cc0f386c905261c9c4a78aaf19b2337c25184b68cd70ea4094835118fd12e63d28cdf029637e225ac1e3093505a633081d1068d04a66598df9076a37da032c2d30cc207440b48497009e0644066833509fa04a433583470e3612d46598df900ca1a1436884b8896b05a4027818d096919ae0c681430cd22222094c01502d2125c027818d066a13f409484b581e235ea094c1b30252013c0c880cd111219ac0f386c905261c9c03284b5094633641e2894e911306440c68143023a03bc3d2866a80cb00dc03247a582ae0534659466b819a337c6fc80370366052c33581e682d3065436e8f2102d2126c25d81d102821e92235c66108d611dc54541af815e030c23e416983a203340a081950322063403d833509fa124424481e3193a371c01b815700ca1a143658d6103ce305c0d7813a828312fc0b4849b059207340a047a5802a06540c8818d0f4a12f4165849b171e0d540f189671b8623fc6d78dc7094622223d2c01508322ae403f87a5126d2eb621c879c802b0744330851d097612f424b8bbb002a1e9449b807f15720dec56247a58b422b1200ac1d10cc2147425d8497177604b40ca8191031a01ec01281c90f4a16842d180148f4b0744330851d025a125c25e84bf0f4a2eb41bd88b68f4b06440ca802501ee2e6464d82c719421e9412f8ca49777065436e8f20975b225c03f88569733052c6308183876636da00ac01503062a6e00c8a9a804b370c6e283b3193900560e480750cc216842d18015070e00940178b98802b072403a8661002a00645ccc18509c603943f58346972f09346514b938392060a5c7c1cd027d2dd65ba8a03194923fe6d7814b19391a0e10682590d051e9642b87a5129903a607488fe953700bc1c348af806200bc45748ff836605140ca803f11cb3e340f348af855a1e1a0e2c6590a3903de07b81c490a3214454d888303b22392428c85111fe075c457485183be07744284b7186a6201a47bc59316e11afe1f684e08d17110c1fa46679e2a12622e3c68b0b8e161a002c6bf0cce0bb2000c06d0002001447b40bf84e602fa11ec249047a003a5bfc0eb036205ca2c1c251049a084c2c343678b060d9a209c0e10872104c04d801d07e92dd60a8814b1b652dc6290858896c317142c44b5b829638525a7c527154919de33b863a9697318c4b74b438bfe05f45b54b398996266257dc16d09ad2bbe2618ba883c3169c29f40d381a60784335c66b00c92a8e2618aa295770f3c24f4aab8c1a124c1584aa58b2e2dc2551c377176d26e62c889b8889f168c22745c18b061702174c59f172d0a36067828c82bf03bc0af40cb81960ba254bc04f1e96047a545c321068d175630a85d50c990e16027838488cf1934143846705fe03ec0c24a89897e126a541c28f06790c86190831f018d29ae0fd834694c302c405985dc94b7030406185dc8f030c243c04a5580e601e42134a4180ea01e42704a37857a183200fc07500ee02d405b8a6b003d25f6184897c940705440a28cbc93ff1494152c2a5042927f60fb81ac90df0c2443748b9870222e23ddcc1f021e1eea4fac0b109ed27c60de8f6a8247013c091497392e62ad24f2c03302f61f3a231c3db08c5273607284e7018d26f61b78487093d26e62e18588936f01d403b8300934301e44d049b5839e0bf24d8c9b11d7a366c12e8e8e936326c412c825f1b2926c66c4825b1d1124661858309123126be18482ec906b18cc41a81a8935708c41754837815e20da0e2c1c5027526960e280f7027126861a98032933326646ea8cb1029636ea4ccc987199205447044987828a051c67a4911922224521afc35f07e9184e05786128bc30a242f0497394e20c14519496f86120cea4b5c3e9084125161f9820e9287348476983af1dad20c640384e0903720c46f146198c320a9c30647f990361fe249fc30913e124d61a888e892533b3c74882591d7d24464c1823113cd240e083803291d30a7c150803291730dbc45c42a7854a0a9a3c5c04d0f15230605880b30bc10a9e153803288f710f423d48b9823222623fcca43061a283a177c3090c761fe4177489998720ac414f8032910f3c540198109093521f6184830b13e920c64188e3690c30c241754859860a21f2418c1471a5d20be30d860c905728dc1868a0290370c2c18489fe81e703cc07a860c83e302cc061820483d707c40f548178392070c0d348158b2e099a340c309082909a6290859704861624134868102fa0bfc144864b039e29aa409c9ab08a626823f1c6470c1909a62908597048616242c680790fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x16c661418f809e12620c1c30d05d505ce2d5857482e3165c12182ff05f6182407d82290b1900fe225803e82c3149c4dc4141955228fc1868a0a802310dc008412d8896176a095c28704a903be22d87470ae503b621d83a481d73c44182872c81d3318c61940e781ce064c0c78d7c81cf35cc0ca8e528147355c6e381911ba901ae6e081911b9d0116020825f008a0a3201fc2890bb900560f286cb0de1004e01f806b0026125c00a833509fa028c066c0cd02ae052c71640cd81ce32f2051c0a30107020c0ab8b5a8147033411987710d22028c36581e481cf053469140839a06053465b403f808600fc7904063805a047201fc0ed01d603a40738083066a13f400a80cd03d21b1c5c48fa700d607443308013092e14741a380ef05ce0c6c18a8317025608cc0968bdf05320bdc031803e825b38b465e83b51c5104ae20c843d009e073c09582e71f4e125424b812d12ee0a645ef8e15196e0ed4708412d98fe01ec13281cf0c5e0dbc2d2857f11be151c3c384fb05ea1382095c819083216645b3810380560e1a077c661092e147421e8347039e206420c8495009e029c27080ef0b320e1c015846b09f503be40c84190c5e10f4027847d0156184c18e864901de00bc0798535070d03be317804f01de1e1c3068b8d070d03be317804f055e22bc63f40ed81ce020c0e886610026125c28e843d092a013c03d8109183606a40e48f6d106a106440c8c4101da03bc2cb85930b220e1c23e803101621b0c2bf88df02060ccc15c869e81df19840e88013092e042403d81a90a3a039c21e81c9106a3104076841901061254077859d08fa02c40e482c70666040e3a5861281df19840e88013092e042403d81a90a3a039c21e81c91eda20d462080ed1032306c24a808301de1d2c30987ea81df206420c843d01de02c42f9847c81df10645b383330b4a0af415c85350c1903b60e484e506363daa075c66103a2004c24b851d01ce253a074c01501ce004c07482df111d03a608782e111d5039e0e886610026125c069c3cd0a39020e33081d10026125c28e804f081e3c741a98bad0c52020c1e683868107164c790408181e60472035c013039a03bc0b0403f808208cc1488080804b0844126401383a219840a0801301ce054c012851d02762662012c01301ce033400a807b13fa00fc27e833501d2009406981d1028201ac284812d01d603dc5c7895f0d3600b407681b103ca1b1c36686c51f4e2e241968b7f0106020426983ff04ae0194159806b057604ac6a28d2d07ae040a095c06b080634f4695842f020709ec08187c50b79040e137827f049a3412076ccd919ba016c21782bb19aa333c0da827f0fad03ae066807b03a2198419a84fd198e1b7c661842f01d606d40d88cbf196601d40728a0301da331420181bf0d2a1cd422f8461000617945138cca81db2fac22184df18a503ae01f80cd03ca1b1c7d38b8901060ffc2018cc50886314c26984df189e32ca073c0cd002a01ec4fe8013007e13f419a80e9004a07440a0866103d21b2436386a71712040c166808301ce03ac284895f198e32cc2018229198903ae28e84b5027632ca069c1d102820cd427e84bd059612d45c78cb3199206c4075815311c9009627e8335019a004c01f801502a21e3c0f4401383a2050400a86610026147425d84bd01a603b433081d10a3a04b401b802502562e640b4c2c7171d00960d881b3004a03dc0c18db882570cd435b40ed819a00540e881410026198428e84bb097a034c096807b13fa01ac19a84fd195e32ac02d842f0256326c0d980ed03ca1efc3e086c50b7a09bc0b483ff080632b422189cd18a504ae657812d195610bc02d80cd00d60cd407b8b8f12be009434d802d01ce06c40f286c70d8a3e9c5c485bd02e204ac1ca8080825709bc12b822f172d03b6066801503a2050400986610a3a12ec25e80d3066a13f40d981e50d8e2e2409580ed00f627f465786610dba0ffc2018455195a21341a983a1100d04ae19a80cd036607943638fa7195e04b4095816907fe100c656844318a6134c26f8173004905a63638b8901db0e5404140d380f627f447540658886314a009c1d1028201ec4fe80150026019401b833501da142409d84b51b7636bc0ab81b101a503b60d9814b01a50196284813b196205a464d814d19560f14422401380f627f410683a9129e0744066814100f627f400a806b066a13f403281b103ca1b2436386c51f4e2e2411a8cab006e020c040825707fe01540d88509087a04ec24d8ba91bde36dc1af815717be03b46f5884905ce0f641eb80130b7a0824116826f049a377211acb5d00ca06c400a84fd006e0ed40e881410a1204ec5b28dba82d332c464d814d0946211a09dc509039a126c244813a80cb0ea44a78c9d1b860ed42848dc6802b06340c88195002a01941d48169129e08d413884b51b8e0ed46e142718a12005211ac01502d206340c88195193a083628484b483cf134c0c2416982d203340c6819100ca0ea400a8661066a13f424b81cf0d0a0b9c62183170636206438d829900ea03c45f7818516ce08a4269894f00c6079c11a8cbd1976096c1068cb6846b033419a8d61029a1b2436386cd20021c9c53386f3046a12dc25185ad1a2508d668f8d0f1a3a10cc1a7823509460e74692853b1301079e066806b199235046a38d231a2e) (q (ReplayFast.packedGroup 6 0x10c45aec24b0601209e027882696b7121407e4a078c16126a3c4c5870b1a0a1c01244db850a281a036c06d0f110d7e26d844306bd09e60b6827881df16ac0774b4d9e0e179476c4b378976128243ccf15093d10be21784f2886312342458032880f28c4558830514d9101620288791aca101c723442f89f6194c326442d885e10c42168f049633070c28e4ae9892a123a55ec6cb088a2a9223bc4770bed2abe2cb852f04821622554c14f1d052a860a78e6a826f01dc09b40bf876602fa548c0af01861202545c31b05f52a0e19582ab103d28de1538a3692572b0c257888e8b6f16dc4954a7d8caa3172534c1d70531299612188f68d131a2420a4a5f91462b042598b06804310940108420834b1cb40d24a5987da1b0a52ac8770a991f463e881e894a7116436e4a4b82da19be182866f1415291e2b98a46947f172c5ab4103802e040a034c0d100d128f622283f4947707440744a2b994e053c6da4a25829a326a013c0270239100e2e78b5680d3100c21680689437037c0fe4a0b860a0bb2504c1dd12dd1a560ee829887930f2429c46878d0e1a52503c5ff0c0a182c22449f9861a18ea4c3c55513b520d608281110065206649289f8844709fc111431d87d20c723c7c1c31631171e2c885c68c9710cc6b844678ca21e3a0b0cc1b02c100fe325803e86cf11141b3402b8b222d8200fc02b003d068e0d188188883067441a427b81c209ea204c32508cd015e21884088017015c00540cf819e11021e5c149130d007e00b801e86a30d441e544df81be2d52188c4df0621281628e863108411c4e0268353082e0e1a353c4df1f050ede1db86a7076a0ec41d68d36876f1c4c50283bb076e34fa502cef7077a34ca389c7131df1280e2618b9e93f70c147ad49f99266003a4f3c1311799137630584dd0eb5275e0988e48939b13045de49b99e5210f405784f887f3070c1fc49b583ba03a24b9c9e70ac6275a402c309100a318c31d495f86d212624a7c4bf16e524fe28f82e8926b16c416a49338b46310a389c7131e0d24be2d082668b6f24bc59d85b7168124be2d585b1166d24ae59f8b470b522d1244dc5b70a8116f62c68587050e177a16ac2d50bcd00a60148abd113612c4574407b80f616f46ae419784960852002c16d03ae0c140028196924f04c45dc49258b2a310a35bc5930d6d246e184863a92331ac450348ff89f605f419948e58296053464c48df8e5a14c47ab801b02392226330865905c9220e37e82ec80bf017c49a4879880a38ea03dc07b0b7a383412f8e1e90ef0d7479e4875803600b408f46a581621a92438c0df013d21be0268a3a90b3198462144399e4a10e41e9484d860a0c3453e443988720fd2424c1a90096069a02ac05504e63eca2f0c2310f41061e0c385e105f5211e5be86da908b03c40c2468f80961a3a41ac0f1037a061240cc0df0ff3012c04d47d786ba0e8a3e9c65d074119f643e8a04867b0c14788867d0679003622a800c8f8b165476847c180620934129828700c11efe29786c684d7165c121826a8f63115c2f347a5822a2e8a3c7c5c50c990e8631383a08ee323a4158474b86fa127a3a3c5a304d917a61478a8310f217a2396c02f003a0472393c96d12b2115c49e431183920c42389c6a707723502379c5270a4215b2378c59d0b4611f216dc3db05b6306236ec5a90bcd1b6e2d08538830708c40c146cd839e13e2365c59704861632364c11b17451b1e1f68b168d8b046c158466b8c62108421380e1013116662cc866b06160c3443b43e787ce1b0e2ca8b568d6f148429c46a98b2e09b2111c2b504451126108825487970d6c24f43a788920e9a0dac3cb12cd037606e82810766004200ac68d066e06d400a45438a8e150a093c10f024d1a9e3538d3907663bfa353c3ab075e352234fc59d04cd1a6e5428309149505060a08a65060a28aa34aca2515420c1452f46878d0e28241868a3c8d0f0c2c18489f88d0b0504185830913f51a0e341891b124e0c34499468392322494182892e8cd7166442c88828b33166443a462f8ff225ca2ecc14f02aa055c6d845bd8b7a097412c8d5e8b7b356c12d8e0e824b012c09245ad8602071c17d459990de21c2028c609055e0a7c150836100a200ca2bfcc29018d15ce185893e8a6b294c50d8305152112de08c8c1e896b1c54402446b88ae141a22fc23101d70a3c07540a98b3e117a051c0a90145117e1bd8a5488b712ec5cf43cd8b4209b20b0cc0d00ee26dc3e6800f063618240b083cc887712ec24d40e981d22eaa1eec07300ee0f72206c07f081910de52c858a87b301dc03a8a68873b0e741ec8c8904b2323a1ecc25b04ba33ea1ebc0b7016a304419443cd817202dc03c807718450f1603b8075174d0e766468cf904be343a1cac4c1177d0d1e018802f05590cd61bd87d2865b189430a8712863b00bc245831597261382183c6250db50b361b583e916990afe03b807914190aee2d08c4a85731494174429986121aa44b7429582620c2c7af83388527111446f4291915a115c44b428d841609cc0ba427b88362d52113c27f056a0c1c113427187b61762137cf110456099a11ac32305461db407b82be814f029c270422f9a020ed474c422d803624aa106c04b014107a61bd849883cb112c2218b56837f07244da419180aa06420d9c0d501b20374679419180ae) (ReplayFast.packedGroup 6 0xcce0e786cd018a0cca61ec62319e930a63118e8094370e0408b8ba48ef72c6450d416f8ca60dc47b4877b177e3c640b74b7996f22122418c48510620d4c270411196d20264238851c820b02a419a82e9020a04445be4b57897e2d5a355c5a3056230a430486aa985330bc15887710c12113a204c29f025505be236865302de2da42728c2908450dfe30482a1053e14e41b6837f006504ae2ff812b081219324dec9bd0cca0e0444c4b578b3e02a41bd81e90b7e2d5a614cf4507a52e7e617867f056226f41c088e8972f0c042d6884490631214418477b8ca618945df8bbd1ed20dc42368633090e2c6428e834d0ef52a661bd8bb6940b0dbc47448f3866a0ba4470c11702122df2351c20314090f7e35183de91bb0ba40548c290669234642588f311c227ec46e467f9872211c36d86090d890f86468867f07c22a621adc3a306b612623a5c60b0e951f2e31587ca95d318a43ee44778cba11da45cc8b90e8d23ee24a8c3c8f1f189c5cb41c7838e2e7a2cdc35515d1136e071878e88130bcc26d40cb890e166a028c60b00a100de01b80ca80ab035402a40d98182102200ac0d900291b467c486d080230a0400842278376089a423cc2f108d1f0e3e687c291a3238442581df11f50f7e1ef88d0917312dc45c4c8b8bfa2952619c1d718651ace2d686b2990b182c1578c84984f38dc70a8e2d1c3a332413a820b191609f21fbc0a7184e0fda645c03902e9309630a8625184932263068787092a0e121b4c369184130960428c24990f182c642c59b0e952f9620f81ac8e970a7c509874b11d10c9e193832517c931fe115821486d30de41b48a1317da10ea63acb7718b61d1a639c08517c531be09e86af0912126a633c1e30c19317611f821492bf2fb411f8c5890f32fb44af811d00660da443c495f8986126c261895f10691a9e3538684843705ec01940bb8176086c0bc823d018d1a160df881e82831a140a04c5b86f20da44744aef82262bba43ac29f10e931561b7803298a7029c5d44c4f8b3e0c1a0bfc43102fe1382443c36f110d07ae0f581ac97130dbc5c44c418b423c82544cbed151130f607a81229853148c2928a129713147c1c08b88951320d4544478586ee1e121f2c3e509f100864068020984f110c05348df91be0202053c485014d30965f6860c901b02bc4064be38c5212143064b8997da1862509c11b14252e065ab849b09320dac41a4b57890e2fb441a837d09412d4e27c81c909c114a63038529031e0e1c24c486f884221bc212418f831e126a523c0f1031128d61bc8b809427042c0194a0181e2047a2ddc17d053a16ec0e7881e8cef04c433b484d8cc22d4a25ac28f096915ce2b98a010ae6213451a4573948e0c142b98a12900f38dc697814b1ce1160e5f18b56834b069440342f184620bc2108c21104a5136607b80ba88cf17142c8858308cd0bc61ed816d05e213623e5c7cb1711246632886250f95160e2c18918984701ec0a7839c983305b419f412d825a193260bc1d7067b08c4147833c967b02c459e4c158ff20992101c0b3018607f209ac135040530365d4849b091206aa5ffc08317fe399c0a78dfa97ff020c6714bfb8d62163a4f8c4e509d63daa0d5c9f103552fce5d4849b09421224243838717e601344f847c78f8e19320f9c10f0ca607cc25f81ad0a3a1e2c2504bf9915e0e1a5fac0cd1cdd0d2e18281df06952fce4138386868f0d1c43b4b6194f60e4c5664a558c0e182c52a487590ea0ac2421c31b0caa210c326400380062d8243cc00310f104de00181368863000c2184835800620d251bc003146d2a0e0018a828ee3000c3b848478006211a042c00301092fc60018fca8c33000c30c4b7d80062df22bfc0030afd014600180508ccf000c33347c380061f0a190c0030641279600189e483d7000c0f549a1800626823f5c0030fd5221e001888691d3000c47448b9800622e2011c003004522660018898854f000c15342ab80060aaa3e7c0030f9d1d36001874c814b000c0524bef800630f25edc00317b52f960018be496c7000c5b14b7980062de25afc00316bd031e00180c688d3000c2344033800600ca5f6c0031e292f8e383854c97bb19441d04bc18b462f02015c5ff0c120a7c233871f00552f5e3128340958f149c2a64a278c4a193c23a492b8caa189423a4583850a18942c1835f0da12466563892b005511ce29385cb0b1d022600186bf03020fb42c882f71232162c513847301121092381c2430e061b2a5eac58506012f4e0508c310096127a5e5cc310d6d2f265e482f70d7d2f262ca83ed0d8e162c29389809777112c27c4bb982ce15f417f4bad8c1a1ac600186b094bf2eb43ff492b8a5a1a2a3d8c92b14bd1dfe3bf87b0975b1c4433c875c9757165c319467b85360f8a283c67b0a0d27c64f881ac837b167c2144125837a06740fe4073800601cc09280331e2a2e9e1b58498973f0bdc7cb4903800604544814b99875e3aaa5cbc5951e41199633282b08e8f04643a34b8d8232281c5bb4b898742003a5bfca0705612dce1d78e7a96cf33a46ff814f1cdd20ee1ce89b1029e01ea416c4d307e91d1e5bb86658c16127a001c665000620b2332c5650ac61992137c5a104dd025e04b87469023194c41d45bb853a16ea001c5630ad6000c4084b659a36372469145d78a4e172c2eb4b618c16))) (q (q (ReplayFast.packedGroup 6 0x28411681970185028608d8c39078a021431587f501fe14ec5f38a130cce32a42a1835306c602845628175089a1b1479185a504ae22dc2168c2709622c340cd8b0e885b1a140cd8b0f04fb04c4519419b8f1a16ac556890708c228b20baca550336329c65d89d71862137c5aa820b02ea095c39986d90ede33ec33686ef04fa1a3467a419b94aa0102050c3450b0e0284318842d089a06bc40f816b043a342c3708735033634245b0473591ca34c412f8bf48dc32324491893112e211860eb80e8885b147458c81d1103e05ac45b842d14f62b3c0748a10885b066c02040bf85a60b6416b80a5055e2bdc08d8c39078a0214315853b12be00c41048c5d032e030c24a874d0a86152c56283ff0fea18ac27e80bf0f16106428d88b7008a12c4584404591ca34c40228bf4817f295465380411976275c5b489530e2605d40d98cf90db21b842698a670e6a02fc783864b1e1902fe21684610bca353405f8f0a94ab34ac52a84b1161a2c3c2d58b0a94ab22f445f85ab1185257e5f38ba714251b1639980e508f9029616c80a50ad9198e2cb80248b33177402681aa84c70f145098ba281870a7461c82d30185029616c82d305ae098c57b8663014a20643a38b8d012e1b12052c53b0cc6166431583c5053a2e8c3198c390fba046c26787b10186125420f8419014a150c2a580411589030e3158499176e17f467c80c314b629522ccc6630656166423a862f03151666267832b0402198c3ee8599043e18bc64282b10f621abc40346c58cc61f7410f8ccc84c70b6457b82d905ae34d469b8c3908f214ec16c82d30cc60b5c69c862b078a0a745d187f50d8a257c0428543099e1ec4306888d0a9601043fc86330162098c3594d398402095c61c84790a760cac562862f099e1ec409e8c271a5e3bc4738814b112134de16982d905ae13d469ac4cf17191d7e70b807b0ebe388227acafd1589010665d89d7194e082c0ba86d90cda225402084f4912b225464c4d3399660e22693cb1903fa1472678c11b06d11606297858098d325c45a28a71156a31a451946678236199a5e2cd27178a33c2693cee31a4e0ed47734a05870228121b3c3670429334e24a882e843f02dc05c821e97cb13343da8cfa978b0eec1d68d2895fb2b844808b3112ba2a7c45b81d7051e003251cc9fb15ad23a659180208b031ac42c080770b1520f62868be48ce3283c440893108022a3a2eec2a1035623a43fe809d015e3daa10fc5dd043d0396062867081770a741e282fd017606840ce80e484630edc55f421f80ee0cac41987db0ff6210441e862f1789086657e82311499001e10c8007043d21f605880b30bbd160602c86b10b0215e405b8cd28cfb2e3457b45358a6a19f4186887d147134ae69583b1077a350a695cd4b076a3c22692c30b142d347e4f9820e9a37198c31949f3889616f2340ca5d16622a7c5998681165920ae4158309061627ca58bc5b7167e2a9c4078a28850f165458b82870b0d222e56e888a885311b42ca842886d32fb41b44d07816a341a2e1c6b10b8620ba687c0b50172304c27d4d0d80b216dc62b4bf784020f845fb419b896225345868ad7033623d2342ca3102622c3214acae515ae285449e8ae715020a3c14a411f823e03c4342419b88aa066a685c857112e066c4274d0994f628441858ace9a0f02e427d45719dde3afc2b88ef28fbb189c3ee4d0588aa0b5267dcef11a5e0ecc776443f8a3a184c21f46fb8c5e22aa21fc1af08fa0314126843e814f1bec05345e99492285456d8005150116662cc88bd10ae213c45f88c3115a22042d581dd0bd13386058844891d30a7447487c119c133560178cd499f3061440f47f5934a1fd417e4cf19a5e0ebc7764ce780fe05b46ac4c1998322c9c58684af117d33863048cd111d1336e59985ab165d335e2b28af699ab0fcc18a4cd38a5a162c79c85de99a30fac58b4ccf8a5a163a60cc909161a22fc5188a6d18322c82224c26504da165c2244a0d87d6283244ac8951b5133366de84d1190a0ac2651c497152d22ae65188ab075e0ee47754ca39dca349c1d98ee299030eec6404be19c922f84664488d88f222325f8c35706aa00bc018806117e2150c14e87c093af348c76f83b31db123966b488e51b0522364478ac11422275c445cacd1572115c5614441888221140d7851c880304c403d4175880205d41398ee0910b2234442845711152f9e305848714260ac2455cd29075634b2213c595084d22561de83b31b4d19ee33d86a09123225445584551121228e3838be7041d1e8e3d18ca31bae330a3d8c8a30f6122562298459112932f668483ad1a0d2fee35b89a114192fc61c189a1162d197e32f83a0887f11f421f8bf101722fea355c6ab09be0f3226ccfff09b10a1e143824c8b1716242c580790d6132ee6818e9d07663a6a1c4c04f071132b66568d0c994f343475983b31d6d2e665cc8ca6996700bc00e811e995b3ab41d78eb2995702c406081fe9953152c1ae8f3910ed329e6858d07075634225cccb9907720ecc7544b9997323ac2652cd1b07563472651c3b9075e390a650cd4b1a8a15c468a4c9d90ae12c44a64c9b8b560b52451cc9b096612b44514c9b915a12c45834c05913e2bac0988a1691e323c444f8af103b2301264ac1c303fd323e2aa8af6846308c44a34bbb94b62eea646c45315c9) (ReplayFast.packedGroup 6 0xafc16c8175045200cc1b78b008453042c580417585a60b6416b80410aaa1adc5d18521053a065c0da81750452094c147875d14be1dd478b880f10e6033424b8a1684a70b6402085550d6e0d145d18521053a065c2b28175045224dc4b1892310461e5433c8c2b127a23744a34229809e169c2d8820f1342042c57c417585a60b6416b80410aaa1adc2b28521053a065c15f8a7b154e16c40ba88b9151905d65d1804f053a018418182fd01e23154500406185aa115454088dd1519010616982d902ea010402c85b700c20cac3178c5680c30b6459882d916660b4c16c804100c2087c1158a9f165e288c4108f7f02e5087e5d1829d05a61acc18080b10d2e09940d087f88397072c439819b1245072e18588230d121e540eb86790eba215a0cdc1d714bd01060ba804105a60b6416b819b0656032c317821f0b2e301c63a8bf70b2e301c61c81ca844f120c3ae421f96622ccc3408a5d12ba2a7c25a8798839712ec5bf82af023633c43588aaf04820d9c2c641b5934a207c0e582fc83370a741e2862702ea0b645d18af71872046c358819717da20ba0bac55d008104d645b8a231eb62c22042c52b18b901860428061166225745118b33153e02fe086880e817b02f40ab814d197d02f6675814f1c010296150859880830b64020856c8127186c3c3405f86b2200c2c34041817e024c02080bd056217fc5d18097070602945f982d305b218bc3048ac5183e04d4048805f0a9a169c28681a702d62ccc31c87910f2a1bf433c817518560bb45364175949226bc54041358a1a06b205ec093017e010408c80970705024e05f80a500820b5c16c82d3026a307c5d182b10c0a17fc3048093171a321c05e85a50c6614640d6804d17fa017c530854c817b20a40b585ff0c162b1405e85a70c5e05d44b88b47156a2b9c22a839282eb18e43c886fd05da29b46828a48812717fc302860b158a0cac1c18175042218bc049878b0132146c0d640938542307c049805f17c9024e60f804d012606ac0f681f509c6031c145854917c905d6150829f0c12307c14383ed0b3104d61578119022a0e241c1835506a6010c5f88543099a1ed4357813506561f043178571125225a209ac749116e2fd45988a9f051e2572065c2d915ed02fe02082d90e8e2bda04cc4190b49018654f8a2306162cca022c07b028e0e72020c2d705b20b4c020806117460cac04c862f03160114332849102ea150c52d8a61169204d405f8b551806240205fcba3019602fc3a541758cca2e8c195862f031605d42488ba31536040c5b88315172622dc5978ba30c5e0cac25582b10bfe18242a683c700be0314101804d0892300c14a88f511f21e0c46d41759746032c05f837d11310116169806117460cac16c862f0316029404c8ac5008214ec16b856f0cca12440ba8a9b027a066c2d385470b9e01142cb8bb4808b18bc1958c31004a19c43af8045018618e416a879308aa1bdc5248a151472225a0cdc491174602f42ff82b0817b149c05e854c82eb032c2ca837d14ae226205ec5270c4e152438383c70b06163c0628662814f234446c409985b20b5c2668040810b336c59840618082029416982d905ae0abc26684970d5e01841958ac5010a18bc0c58099115611340ba80a7008902662a2854b15550216562832b092e189c2938aab0a96021431788ab0fda165c57e40858c4e0cac24b85950fda1bea030c2d700820b4c16c84cd0926125c085811b055e18ac1e28543010a2aac2a5806101322b1457e8c5d04c60d841ea80bd060608a417e40c38d0a22fa05ec6af01861b1417d822b017a05d67188cbf075e38ca061c6af0f4622ac05e87330456305204cc2d30a76010416c82d7014a133424b8493055e18ac2a1811b02160f140428aab0a960184357809912661a5c2d18515045610841ea80c31a122b34567846f1595030e5cc87a3017a0ad451140bd808a22dc342846f145a04c458540998d5e125c08580c30a1202644478acd14f62b3c5088ac1159624dc14780bc81330b9c3578b990f46026415a8227008a28b446d8a31124621cc0eb85ab14bd026608d88ab0e66026421183e90d4d030e0df8cf8814f2cc464d8b2e814338ec72083af1989018616b82af05b20b4c1a2819704c6018427a4045961e09f4461404185b201045bf8af68083029416b82d905a60abc57b80a106562b14020862f008a00c411689e91789011616980a106560b6416b80a5055e2bdc02080450c5e062c5978c39027a2b1408d853b19522f1424a89a1116e150c0ba868f014e099459e8254814f094c2b88c231939011629480a7158a0cac6838045006208b424c85fd0c5e2f142a481b51e7a160c05986311a4d0116313811b18722f9c50986670a860d4c66785870c62165c21f86a504990106562832b023630e41ff80410c5e062c05f808512be04f40188209018611344b38bc50832106c45b851b04da01142588c9d161a0e4c54740c38316030c24a85430c1a152c52a8cfa81872edc5e28f450d463cf205fc0770d2e087a020c11b01fe14ec31385270fba165452b895f042a08ac12080bf092a150c30687c50d86152c20b840f0082030c2588a19151e294447a80051605030e461884f10f62204453816d05dd02fe5db84990cd617f438385c10a99028616982d905ae029457b811b18720abc1e28085017e)) (q (ReplayFast.packedGroup 6 0x242459080c319ce29b2127c8e3141e290c54a807f049d09be2e585270c2a165c2ae858284db0fbc2e8858684c729bc326425596ea372c67481471bfd094e62d856c82ef224444240119dc2348c76c89d71d4a05dc00840dd9b5a366c64c8da91b4e03746c8424f82da307205dc647017508c61b78a1284533a0c75c8d4d1c9a3b843b08ef2832b3a0473e8e6b1cde037467a403785ae00841698f4b027a00dc15886250c1617fc3c484e500c900de3da84cd08f208044cc888f112232ec44a8ca713ae37c47408d49032a00da113c24d0ba6083a112c10b023600cc3c38666843f16c4113404183be0102086cc130219084e2728020839718542e58527102213ac2a683290aba1c1c1428472836b1b44326418b8b2219442e284670bf615a42fb85c7106e13ca0c3c4b718e905d62ca8306800718945a1817d00061832020c1d711890086020855f004104d60ef81d711f90086169813500420b64317413582ea0b4c010832b008204d42ce818a826b01040ba865d05a6008416b82d9026a230c51983a118d21bfc37b8f5b161d04d616c8a23008205d416c87d305ae061c597895d03061bfc37b81348317062c5cd418785b2008452e417585b20b4c01082d702e72c940748a9e823f24b442b834b129903a645b8a2314ba0d2c584409b86e21d1a010c0410abe0b6408f8021068a0b4c04d85bb0082025c14e859d04da2e8c0d082fd06062cbc5708b2d1666118c58a409b80422e8c020859d04da012c1a2811f01d2141404d88c108ed03a616982d9164a288c5998a9f136a2402010c0410abe0084065c3d10195008608f8041004205cc2af80e882e70a74225818681d3032c01082d3053a01042e486b304960f1431582d9174630e45f3811b0b85008608f82d305ae0a740da862b00820b642b4855f17460084074865d0a0a05cc5cd85f302ea287424b81bd916e288c5848ac502621e8a0cdcb97042605620bac51d16321a9440f8b5b0d661264116824e82e72e8c14e862b196621d438285310c36319a074c2d905a60b5c020855f01d105663828159108900863e98ba3053a0f1430d8175004230e408d810d8d622f8a010c021041a18ac30d87d7099e1ec410081b51a6605cc4288231089a0432010c59107da2ba42fa802082eb18ac14e861b0fae133c5d183c5172e092c0ba8c3902362f9c5d641759a662554118417399ea39bc7418e6b1cfa39e411283af0021056e7398d6d07722dca074c3e114462ccc0748a9e82b3030412785ac823f155c020410d89a200241008061023e248c185810c823f1cd445b410d90ae2564049c1df0a0d018644087351261010616c82d3008205d40308b41156228c45a3809314da15542db880f0f221bf40c1826f12d9024e1148ba3053a0b64169817500c22ac45a38a3105ae22fc5a080590b6e203c3c887650126200410f4093901e1e6438a87910eca0c2c5a0896d0aea19d4115833903ae0c0412c825b121206846c5406185a60b640ba80610c5e0cac1148d0c80c301042b28041023e22e416c8b0102ea0b6408f822900821e941e28ba3020e2df445c8061053a18ac0ac810d0396024c481410d85a60b640208175078a018408f88b90f4a2e8c0838b7d045205642db810d1a4a1e941e28ba3020e2df414e86390f2a19e43c8876505b21d740b9896906da1e8463f8902821b28a458b8963061604320acc5b70db614e42cf8af91a4a05ca08fc0410aca018416b82d902ea047c461890b03ae2d145198ba301fe08a456785b7167e297c4b8821f045615d43b3876b0eca1ad43a187150eee150429f833b0dba0ad41d88158823f01042b2806100822e8c14e82d302ea0b5c16c82290b6e047c027815b06de0dec13181cb03362c5c63181bc839708fc10f41bd917628a4619890482b7280417e8301060608ac57c84150f221e643b287150f4228b445e8c33120d047e0ba82d9045216dc030804105ae047c33f88dd02b6066e0b9830b0396236a0b9c41505aa1e5433c875d126e115449e415b9176258c0cd8904823f0b640308d2500822e8c16b887502ea0b4c16c822900c20a740ad83cd0096047a0adc5b70e0a28040258af9082a0b543ca86790eba24dc2268455037a24f2030c2d305b20104030856514f50186169817505b22ab41148aa7156a283c2d582d7110201045d180ff053a018418182fb045605cc3b387650d6a1d0c3bb8bb311361b741d983b1056a056a114c555008105d602082d305b20b5c0ba8229117e2ac45188b4714da09540eb825284fb148410a8bfa84ab25bc14c870d0b4e1bf428788f684530b4c0ba832b008215942aa86b70a42164c02f836305b20b5c3178229159e29c44618ab51466035c4b8881504560bac37f86fd0dee1c8c38682b70676052c0eb814d0786242c22a809715cd08a616982d902ea18bc19580410aca155435b85210b26017c15f82d704aa0a1c45c8a0504522e7c06b827c850f0954317832b0a42164c02f8287079a2ebc68f4287928e035e147839306723a7c68c8ecd0e22035c1d9867900221d7213ec963119216c40e542558c5e22045538a0f082a1e4c37b8f5b151d08a63138cd282eb010435b852105a60b6416b829d1746065c0ba88bf156228c45a3822904a7242445c8afe8453013c0eb86750b4e083c4d0810b15fd05d602086b71746013c290829d032e) (ReplayFast.packedGroup 6 0xb5c169801d0195017e158860b05b22e7c02f856c803b0044158829f0c162e8c00182c100420b64329812b04ce16842b6843b15ed00465d180030582008431282d705b20b4c00882b10c1617fc1508211030e0074086803682730ca4096410d827a002426580bb005613bc3d7819f136219c44968923129a0d2c4ac402b83e23cba00ec30713e213943fe85a50a6e069c00e856503a20e8c2668601076e2b3453d8acb148a24dc19e8a1080232e8c00182c105ae0b6416982b105420044100802b006e02ee09e8009167100de43d88bf10ae21cc440845f117900ae00882d305b20b5c10082b105420b0409e80d70aca26f426787b113321ef2008c2b10bfe2e8c00182c100420b5c16c82d30ca62e3c0088af70aca00ac352812d03820ca2008c3070b4a14dc33240038582008431282d705b2000c1ee8597102a1aa41208037060e022c0488011055e04640838903123218cc358826d08fe132c31e835d056e1e1c1e9856c8023000c160802112320b6401b818700222bda052c0a514d9004616080210006165c15886090d5200dc04883dd0ee209b4183808b08fe0b641508187102a0d1412b82d705a615942688009074a04f44468cbb194e001c10586cf1f52019467d8bef00210196203822315ba392201bc2d305820b6416b8003006e0f7440a824100ca1aa43fc80af0fe6165c0108051860e035a01bc0030582008448c800305620b04010803709ca0a841ee82d705b20b4c0658b9f04a62e9201bc00305620a8430486a90b2e0b0401082d705b20b4c02880370176032e09e82ea81770b040108003014f165c18340518b8a19442fb84130b0d00de00182d9006e0ac41ee856d18b6199201bc00305620a8435482c105ae0b642b286b70d562e7c5aa80af027200ae26687b50023266444f400385820084028802b055e00dc1e280110f4a041c358800280cb1adc2b28231152d00de01582af0582008416c801116ee0454053401180a200ac1578011006e083416082d705b20b4c10982010d72019201bcc3902360432008c011005600dc02840658012132c44f8735128d00de16c82c100421ae416982d709ca035a008c2c10056008435c820d05a60b6431282d70d6e164c2b2855f1146328c183863308f21ec432282010c7e22340088061045233ec19b819480570144160802105ae0b641698ba305620a7c150802b006e13bc0c3813909ca1ebc0b580090996227c4cc81d1033e0814058824d13620a2c338403797460b0401082b100560a842ff860b00a20b5c16c82d3062a139401b80790ada04f41758c5b1749014616080210c4a014414e80650f4a2ddc05d82b70195062e5bb8af681770b640288ba3053a01945bb82c100420f143d281070d62065c4818af7078a1e945d181070d621adc2c985650abe0d4c183826d041e11e405d406580a22e8c16b82d900ca32cc57b86b70aca0e12032c2c10042014414e8ba3172e092c16b87f5078a284c0328bdd05b20b4c16b82c10ada33c406bc20116120f8445b8927144501961b786b680a30b04010862505b2019406b8051055e046408a82b715ed0146160802100ca035c15880510315085653688bf156202965188b0d06962c9a028c29f042a182400e80510d16163a028c01d002e174c2e883a707ea02940288087102e031a10ac24d0e3e030406285d3085d062e60f85dc830f22e40c3856c81af0b4c16082d905ae00840328467031603fc074803701ae2bda074c90914da22fc1308ab081af062c08d8c3905821ae416982d905ae03fc1ac820d055e01940108467006e189406b8671073a01ec0748631042a19341eb86b10c1a0d7c2c742158b4e15e452f8aab042a052c3de822481d30c1c07440d78316046c61c82c10d720b4c16c82d701fe0d64523820d055e00840328467006e15b431280770d6218345558bed0b36121c21c824701ae18c42be826281af189418386330b0e169c32083a7050e093c06b81350529062e16c82c10042019423380370ada062c57b41b58afa06d20c5c2b10c16017e55d8b7e806f0b0401086250d6e164c2b2852100be00dc1578c88806f2f2c29085650b261adc15f82c105b226f401b406585b217fc15880650236013c35b8af680cb17fc15882c100420b640328119014f041c57b86b70aca09f41c287ef06a6089a032c5ff056203fc16b82d905820b4c03287c90f7a1fec3f8880b000a2092032c18b05da0b4c16082d905ae17fc15880ff06b2291c10680210d7217ec03286310ca618fc2c485871832093c115828f014e3c9416b82d90d6e15946518f1d0f620042032c2ed05a60b0416c82d70bfe0ac410686b90bf617f417785930ada0ce42c786710d1601946598c2101d10ce616080210c920bbc2c982d906722bda1acc931125a215c49188c9000a254219cc2c1004208ac16c82ef0b2615b42ff82b1148e083407f86b905ae0b4c0538369048e0ce2074c0e91649029e4ae83e1014d0ce625d84eb08d214740e8895d014f093c053890914da22fc130ca31000a2c82053c28f0ffe1c3438786e90dee098434980a685df0b045b7802085db0b04322802085d708040048b39113d0ade35b85651639062e16080210fa6062a14ac87b060a21ca145c92d0cde248a127c24f15010a1e1438931125a248c4648a4b12a10a1e1438ae514be2a02143c24f14be)))) (q (q (q (ReplayFast.packedGroup 6 0x1e5d180058006156c169800505820072002c0050582001c001855515ee008418381190e8e20f45c6400980120182003c00700560b4c16080388057001c169800505820b5c45c8172800f001416080210c4a194c00387b7006e0a84157802b0cf900de1608021000a189432980070f6e062a003c2d300060b040108557060e072c2aa85a4800b019416982c105ae0014150813d01ae001400180070aaa2bdc16080210c4a194c23a8175055e32145bf87c90fb61fec419850d1815001e0328af70582008400282d300060b5c2ab8065000e139413782af0c1610ec24f8ac506c62b845988b2f162a115416d400585a60b04002801d85ae01940b940058582008416982d700ca0ac407f84e50009001e0e584e5006e007400340658aaa000e16c8002805714344f881a6801b008c21240038582000c0068021071600ac0328af707a20032015c2d3001a00ac16b80210006168c18384d900ca035a015c06515ee0b4c032802b001a0b5c14e8ba30fea035a015c021001a000c032802b1745019600682d7053a000c1e2807b0042313c46e8565001213443fa8061980a2f42006c061001a000c04b82c100d6000c5eb806505a6293450b8a8d128e2bfc10c80ea80f7167c1bf82b080d70b04169800302ea019401cc2d7151a00e444f406580060034160802117ae22e404d856c801b0034030c2c1004100ae08d856d0ca60dc425d816f022210a2006c2d3001a000c2d1830705ae0b040b9800d0006168c18382d705a6159446e87b5099a00aa006c00d15ee000c3128341001a0b4c16b82c1000601840328bbf0d72035c0ba816e80cb12ec0b940618ada00362af800c80570804478400d8582000c2b288dd05ae018416982150f6a1334546802b00190186627800280bf28741db40518d5e035a002c005116d0106073806b170500e650b8aeb149a0d2c578401198c231da006c923023e2562003c93111c62a045218a9505e22ab2002c901153e288c58a800514b9000e00882d9055e00e45bb8af70582004435c8039020e045416c82d700060abc1698b7704ae008431285a10aca157c1e68847060e13343da81a10e5e2c7423c888d0f6e329c65d863f0416001c17e800d19f500e616c803915ee0b6401c800300220b5c2b283cd099a1a3c0288abe8073000c160802112320b0400886b905ae0b6416980390aca035c01c85650022000c160802105ae0b6432984bb00be099402088b680bf068c347851c80830b4c1608021007213942b282d90022046c001807706d208fc00e8a9e8073004408d810b05821ae40018257055e008431282d705b20b4c2b685a1185e0f3433f8267060e2df43478ca304621cbc3d88c890c66082411f888d0c7e32ec6538cfb000e003601c8064800700342af82d915ee0b04010800d0abe15a400886b900060b6415782d705a6046406b862512aa22dc54f804109ca0564018822d074606f2020c4e50039003600182d900220b5c16082d30d7200340208cd70996002423c888d00a2003c01b805f014a2ac202fcadd18f101466598a9707460eda020c00d0582000c16c802105ae0b4c18385a50aca13343da8aff151a251c015c28f1891003616080110d72000c01082d705b20b4c08c800d00561594028402b841a03fc50e84e508f2133c3d88201176e01844468363106200ac4eb816b15ba0a3c74080411a1500ae5728b3b01862c344b6890900fe0e5c6b1400d8022046416982d905821ae4001802105ae0144001801102320abc16982c105b20b5c01080ff0d72042c106800d02b200c41fd856500f602ec02f8479099e1ec4100802b026a1c9c740405f85a60b6416b8011023208342b2807b05820084183853700bd01ee45f88571102225c427828f00fe2e4202fc2c10042194c001801102320abc16982d905ae03fc35c810b041a00340ac803107460fec05d80e900f6028422083b705fa11341818393193a017a050c2d90006004408c82d305821ae410682af05ae008407f810b001a066c31280a1155503a656688eb15962b2449b81d7019716a452f40bb9262238c5078aad15022a3c54a807f02620f6c6b240a196d607240c2407b96822b9459080c307b6028202fc3931192075c19d870f0d6a1bdc0ae805f12463d6c4a6405f851e0e4c1dc8c3e801b062400680518b4a0142006c03706b21594006802b899e1ec41008734801b00dc1838537143a0d64074800d11d629ec5658a45182e2842006c35901d200ac338807b073a017c147814b001a17a2015c2511ef602c406286a5049e11f414787a302b6250c0a58ca48023000c160802117460044328802b0d3e1024158402b8022157c16c8af7002215a45d182c100420b5c16c802b0e8e2e3461c882913e2133a015c0110ad2157c16b82d905820b4c0158201099e1ec445b8999027a03e454d849c80570b0401084e505820084008855f0ca22e8c00182d705b20b4c45b82b10c160a7c095849f171e30c4015867080bf236c464840111e901161038f7b0c9900ae58a890114ba288c4ae80450009007648081d7162a240452e8a4b1445004616982c105b20b5c010800317460044158860b0bfe0a8402f801d0196189401584ef0f5e227c05d8205033e3382015c009005602ec45f88ad112e229c14887ab1179032e31286530f6e2bda00ec01100be0ac415082d90582) (ReplayFast.packedGroup 6 0xa2c08f855915bd0a2e0c6828b0ab60ab2172c2ad031a0b942a8828a85cb1584156cae105ca047c15642e58bc613f455c8213095a31ac1848a8105a626b2156c553055d047e2d787910f2e1b8c3a78afb010a047c56d889715c22a8c569411f8b5e1e443cb874f0dc62bec156818d0ac22b6408f8aef134d0ab62b08ad085170a2c1568ab70b621a5453982d313290ab622c8215095a31ac1848a7f05a626a2145c8ef042a239a0ccc4af0e7105fe5a88b6482e3000c172407d80fa076c0cc411d81ea1282044c08902e205fa079c04f0e5a047407986e6846f08dc15640fb81f60a2a12ec37704b90c563308a6a82bb038c18a402d805a05721bec5cd07cd0db6293858086d325bc37a89fa843726dc10d8704832b1bf40ca421195862b3c52288eb14f607741084367800626720b8c31b02e105fe04b817e81b727442b189d280a3172c30a80db00a10d863118df0805f0e5c258802e86bf000c4dd435d8aca16921acc5ab05250d4e26184c10aca22da1a8c00306810d1e45786e6868321942b1886a865321ac194886d06a2216c1a388690682218c22c87d504690d06432885f10d612f41a8885b068e21a443683410fa2115442e43518ad621aa1a5c56310c90d1e2b3886a868331f42a88866822b054408a433d8006268a19dc5230a710ce641f849e866f000c4bc42ef8352212407082ee83cb073c47f40518b96007430a851f0c4a164c0288ac703ca00941e48c8a8653156c43343259542339206dc65501b50c56288847a85df10743788bb085db2d4c27842eb89a63c7216dc44b018d0b662ad8a1c81e714cc07940f58242047407a849885af000c4d942638c9e183c13142c19aa6192a15fc6231db10ade0e18204826f2f6c09b842e8093012465842698b4235d2044c26901110ace1ed80ee856305b444142af80062782156c4b11ec90a4e3be86368247000c4b940ed892e048a017c2b3028604c4311802f05261a6435c8d411cfa05446f7402f87521cbc1d180ed005e04f45f042938c463912031c82b18ad006e00d80628487134c27841ab95c62b942d78ae68343045c5f640fd839e2f6a044c521089e02241218aa50d9628343e182ab05262e540d585ad034203f40cb42119696246a0b8c26902e105fe108817e8307060c186838e845f32ec11783bd076233fa024c0491bdd0a964be89848543159c14fc0030da90a7600189da8177165405d41b786ee1ada0bfc62b011214845328243089e05fc3e182ab05122e542d681b701fa1f8a14ac3471e790a4605880af06510a2e17a82ac850f07c443e84f70bbd054e4cc85d9050e0f2c0a98cb4850f17645128c9e817b02f4403427d888e21da137c4a3198d055668b8ecb075e3b120a4c81b145605540a48cbe8107055c0a68083019a097c64141398c9e183c275813884db374c67981471c0d099e11883a284c3107c319425d84ba094c6104185847e061212ec5a10b7d094e30382bb17d9093e3148bc0849b08ac3d04249897e2a245f6836f093108de11b85ae82830f5426a4037806e175c31884470281091e12e8eba847714843e2423589fe2f0c2d741df9316077c43242318e5a0d42114c16d139d089e08b8827093d050630b8625006e175c2e5855d0b2e1c1c6458140844b1164635421994a61cdc263421588b231f2109c88b164e3234566421185460c8c5b6420d8f8a1b1c35f880d039204da104c59507da3d3423285bd0c0e1afc0e48b22840f15dc4b941978c4e065a073c6271755024604880e683d7290427180c6836b165438481b50b2a0dac1f5842080f72fb403d41c18bf218ca0dac1b513c9019e38d8067034d06f61f68c52834b2ef425d81a4836f090c35941b584961f0a044c3ed0d961c0c30380888357090c5b68abd179e1faa0d2c595090a0dc435f81c907c906861218b4f0b9e1aca0cdc6510335062615481888337164460440378c2e172c2ae803681f312fc07c41978a4e18620cac22b10c1062e24d818f09322a6c08e41898a5e065a0c3c48519a9057600c815c830b14ac152417f8a5a33420b9c487174d05be22181a480e7307c0f5404b809601ca0aec0b502fd056630b8234811302245e4406d836e01b20a0ca3f036a11ca09ac7650ae904ae3658abd07e9027e618820d013e2e94309411f912623b40428ad4823718a460984850c31046605781ed02f22ff40d44115828e3812088c43d0a39043641a84ce82170d7c2c340098cc207dc60d84bb0011041e30388e1093d03e66298ba9176e0d4c1fb40e98936063c33440e78032045c0d540d78b261f7a069c3cf01a5030e15d888681770fb44f987c4814b13ac06340a18a6a15cc1cb81408137097c6d3408b87aa169c1074085895e3d9a03dc627175901ae04585ee80cb18942a140618b520012028c5cb11ed00e643880ad0a3900de293858280570c94124869c8043174c2e880c6803b195418f85d4801311a428e40078c0e161a002c77f08d5000e16080030ab60b5c0018007000a046464740058006008430a8007003a001427284cb0d5e0022002c005053a0f1400186c9021631ca00ec005053a001c00e80030c56008430a8cb3091e183428f8af6803b000c00283c5053a0084003811b021630940188085172e092c122832d092612542aa801d05a6014200ec55709d2194c183823b037e169401181110845)) (q (ReplayFast.packedGroup 6 0x18940b38263035206b417a82f98f0e1b9a172ca9b027a03cc170c15306950b6e00b80f300461472165c00313110b16272816e854f000c15342a980062452153c59f13b509fe2b5824f800615944ed40ed9e4207dc076424d85a61c8211dc7cb08f1086e1b78381054d07fe2d58972839712cc06f4037806e072a0f1c565098e037a0e0c45501bd05be11d800302dd066e2b580de8303159406f416f8ac62722083c521020e148c29283810435014e315805281ef0a3c3c040df86ce158c19e40d984fe036a039c10f00e501962aa892f049a0aba030c2a916b9001653e82dd06361f3432a800509ca07dc0fd80610c9a03640f14061800a07dc16f81fb0386000c2fe85ff0eb626ec27288450b72126a002c2df007219540018625000a003c3db89da800b066c18d81c305be195400280610c9a210c2f6865680c3000c2fe855f0ce615a40c54005838607fc07180df063619546558f3f0072066c16f83510f9a074400181c109ba195c0b784e101ee03a40c084ab099e01942ff8a8b06ba08fc43c8379135a18541578617080a1a140308131160e2c2c2d4800480c3287c0308a2c80cb193409680650aa61692032c26505f201920e0c31b0caa093c3e3400595ae0014586419b85be0d7a01cc2df058e0b741a8803903ee2f740cd407180e2392a0cdc003138a25ec4d6800301b627ac22b81988073066c16e82c70d320b7c1a88c110caa000c16281ef004213a428685110cbe070401c89c513d625ec03f81311ad6359c2f28d5e858b066c16e8c9483370b74163869905be0d4400181fb01c6066c4e289eb01b625ec4d6845713cd0b0e225864c814b13a400e831b0f9a0c5405241c18caa165c60381c100420c8432642b58992041426742b186de0cea0c2c18504a50ab60218c408123024435e40558122015202bc09100ad0a96048839e8537024448f428b81221da2066c0cd16cd09fe3d3881284db13a409b42698ca609a2127c5ff037e13ca11dc003139d08c612d825f1d0d08a62b58170844b1554157407f935a235403f8914829b018c0a68157199504ae444863281db107c0d481ad01e203b2048c0910006158c3f0409180061f92013c607091212142438031025602440194017802e009a03bc07700f202dc05c84368023004413642238452260a018c0310b2e14bc1208589147a163210ac4a1093231640d041e383860b6a074c1e301d1028e05889648083010464080a28423158c4df420d9e0e3c3c29e8eb68413158c58241db995a32f41dd83b51d5107560ea8f0b1e020ebc6a641d583aa3bec1da8d3a83ab0eb41dd8d42839b12b411241c9800627020dec4af18d5050e13f81bb056a0c4c111411f84623cf2089c00313d5021600180da80fb0c9c17d40719c3614f4721406d864a37f2031ccf71552382a02dce0319da051c6e7402d805a0ffc22b878d0b6a16cc27e80630bc618d4278834909a601f40ec81db03aa016c36684f918a207240e6830d17d201b45e6405b8886111c6388c6500e2016c1a7867a80fb18d427e84f109a600b41ff85e30692115c3c685b50b6616c4031818d0a0630043a987550ea20ff41fc86c10e621cf478b8443088e050c205863b13f231c4632830f00b60d3c1f1872b0536400455986a1073601f42568729094d018e2f186350ade16ac1a48bbb18f500b6108829d0ab6044c03182af005a084408f8085139a0d9c59581a588b212b41ac411380c60844579408580c600b410881bd0f222024595402d80c6084408f818d010a044c10a823b005a06f43c889f9041900b62ca85e30c6a13f41f681a5041202ec1ba836d005a23a41278a868477085408980630422047c31a891b0f2206f40d28af2842b02142ac8113810a044c2ad8063042206f43c889f91236083654e82cb144106f603182110dc62bec5884113810a047c2ca86270422178c0c682e70c6a13f41f68113017618242fd880d1e5221bc0de86210cad044e1f685950c4e149c1be8611041a182c242886f101a1202042c11f0b2a189c03182110c6a13f41578527010a044c1f68a59041a169c2fe860b090a21bc3cf844d0525044e31a8a4e810b018c2ae82ae80c7084408f85e3031a0b9c29d85b10b5e08543c8879706ce1b8c3a78afb010a018c0898af7162a0d4c0de411385ce08ec57688a5072a044c4e4423b831a18d427e83ed034a02ec44e86070d7e0bb4170880d0722112c385869b181e2a12031c2150b5e1e442d887970e9e02143718afb0eca08441b3853b023e178c0c682e70c6a13f402c823b0bc21ab45ac84f1063a28bc63683990c961cac38c836518be0dc457b89b3113a25041618bc10666018a11dcaf51626273459742118aca047c14583090bc6084422c8215095a0d6414984ff0b4e1d4c3718afb054a0b4c1568973047615444e542ad92e608ec4e742a58b4e0a9454a823b15590a962d382a50aa215ea152c23b0aa22a4a108c11f05160c240c682e70c6a13f415287910b5e0ab4108855114f10ab616989a30aa2267a152c6e315f61d9408f828b031a0b9c31a84fd055a08442b982c505490a2e31d87910f2e1d94158874f051614046358459055a000c4c242ad85a6268c4cd865b049e1f742a8890f12e617844cf428b8c761e6438a8791056212ac2568a0905160b4c4cb837b176e266a145ca77153229d208fc2e5055a) (ReplayFast.packedGroup 6 0x26b44f7804101b6022412689eb08ae00b450d89c5011e0c344bd82c906a212bc11a8293055e169c048851f128a046a047c1cd037a037c3c28350805b010406d8089049a27ac4c189ef005a2352044c0270c5216842af8d1a8083009c3148983001a26b42d089ef0fce157c12e8f2113d6037c4c88455061201040448c9b0245022631487b7090a148440a82410a16030a020c9ef0b42009c3148f21138a260c4c88309001a26b42af89eb0fce097406f8455090a23540208521030e0aec0448249155e169c16a408993220c243f3835103ae0da4344897b032e0aba020c8d51322260c4f7809101f229a41a84027930627bc0b7855f13d6009c06d82ad13de00344d6899106120acc091863b0f22065440a400d93de025c46a800d0abe27ac0488089011e05bc02082230c59010615689910246010c2d087e7008225ec18580ef13760f5415c825303d21fb47a7404180820abc4dd827f16ae037c4e2823706a1010602089ba811f26ec1568991012e235402185a10fce09fc1bd82b9090a07a406480df09c60d4408f81d70532260c49987ed0a32056a044c55f13d627bc3f380db004e05bc4dd827f05720cd4242808f021a07a2006c55f012e23544f787e713d602244c1800d005a036a006c0970fce02244c18521089e23544f782ad001a26440b7830904f100362ca83ed01760c74201800c8117022c4ed89bb01ef148417440f586f60a72045c08b13d6048c2d48987055d022e12b8911024627ac06d827f01be11642f381350eed00c64f781231306060c4bd81230062260a032c457135900c62b7809113de27ac07b82c71321009e01388d500ca260c016c02d1389009e07a81230a42134c3f38097135a00c422b89bb004e030c2558293011617c2061c0c3093101961a2812310121e443b2806481eb09fc06f81a51389038e03f8b9c819312fc5c04019819200646c982591b2d00661188246801b00640068032811f168c13f82cd06d6023c794896a8197188c73e40c99d0e361412d8e8a818f114c06f409b8aaa0a7204ac773053902464f781ff13d5020617b832e80fb12140b7406d974a05ba00cc2410f7d003600c85a307da10c4273800d011e07aa035c6531899017e156805d85be0a72029c27f0ad901061ec82a30c5606143dc4035892a0e22017cda51dae097c74c4015806a01b4171801500ba15ac06f85670ab60b3c035802b005e014c0708040805f2584490894b005e215202ec07d00d6005402f847108da037c17182cf0ac6156c020812906a101060bf860f0082017202fc5630bc60b8c00a800309d215ac2ad82cf00d6017c06f802b01c2014c094834080fb00ac035c56b05b1017602e806b00fa096474983b51d2d01f676183b502a901ae02e83bb075e055412c8e9a80bb01ac02e82591a2e0eb4689406b99fa0964688405382fe014c0358cfd04be3242035c05d04be32641d68c9280bb33fc1d68d0280a7014c1dd83af01363a6a029c71d076a3a4c12f8d9e80570edc1e980de802b183c0158265002a010627284eb04d9005600a80358ac612f416b40158ad6037c17180af016200ac13284e50c1e19642b382cf0ab6287400a83b701c600d40738c4700d60bdc096403585c60b3c00a856b01be156c0158a1d076e038c0ed8b8f0ac6183c2b380c9016602c4132825709ca000c32c80e7025a176c0e381d50082047401a835117fe03344b9820b042e0a0436786d31f521bbc14685a9052d0106090804102a6212a015c623185a1394307862509d613a402980b1026e00ac61b805d00da017e2b5855b01be11f402f406d859e0b8c00a402b85c600aa029cb63018e03840e2404983620242015c4e909d60b7c00186590056136c13d80e103360ea42b3847d012a03d402482cf027d012600182e080571dec28e401585be19642b3855b002a00ac02986a50272039c00a82df0c1e070c01584e900a61a945b180030ace156c09c82290e5e144406f822f0ac618940ba80f3069613940b780030091014e16f82290006183c01586250ac6014c1c18bf9068e01346064053860e0b7c04b80150452156c30784e5038613a40fa8137171e037c2b1841f027a01b2015c60f0cb202045c78053002a07d40e181d105be08a42ad85670ac61394274813700fa050c015892510fe22c445a8853019622ca03ec1c3144e099403e8383069a281a0a1c0df028600ae08185a50056031a0a1c41f027b20ec094c95b129200bc48e4081802a070c16f82290cb2000c2ad860f0ac61894352820303fa2d8c0718b8f025203cc027893311be02042ca84250b0a01b441d89128253196400a82df0452000c2ad872f038607f407180df045e080c3528b630ac613940b7812912660d2c024c13d137e12c44eb88950092097c0c9833f121904a600a82df0452000c2ad872f038607f40718b8f01be080c3528b630ac60e0c074806d025204f646788cb005e234a094c9bf0962225402481930252051c66f406d80060d2a00ac1c5002a1064183401585be08a40018563038a19642ad860f0ace189427e811108fa02c407082e502ce176c11081ad00060b7c2b1860f031a08a454d813d0ab61cbc312834705ce310c2be806d069602f4066883b002a39f4702814f19dd01b616f822901be000c31a834b017a2ffc066883b002a01b410581431c120ed465a41678c1e))) (q (q (ReplayFast.packedGroup 6 0xa742af82b111e6019429c8381008201740b5817b00a600cc018822b13fd00c62aa803080bb0a740138021002223cc032853900820ac41c082ab06ee18ac3fe82fd057a3222020c29d0562009c010801100ca14e41c082ab11e6001c31580410ffa0bf40848053001e3c8408c8a8280830a7401380210022019429c838111e60ac4001855f000e0104315817b00a6003c79089ef13d625ec048899100ba02fa032c609020d018603289ea80bf01e4090405d92f60c2c4c8405b815e07b40bc8c3a80a700cc125858b0b1a11144164051822204d2020c027055100fe03e81210932042c3ce401f8c620252003c0c9000d0046315801f1e42058403b800e800f00843158007015602d405b80b9003e3c842bf40078c5618cc01080071e42042c0088061005a00fc30580bb05fa0c04019828516f100fe01f802d00c2009c31581210a26047c0d48849013a279451b8732807f181c3048bd50241004601380110c0e18242fd83428023001c0858027007e048430582fd06021c1407e808d053a01f40088538807f001c085862b1e4218cc01080270dda144c0d48849007a0c0400982ab0162043404e403d82ca02340868bdb0f9d001e0108027001e00f408e81210896001a01ec027001e00b403083fd109227941558301101a03f2016c0c302360482010c35f0006261c6218643004e0c1c00780030542036c010897b138a00b40298f41060e1eec013800f00c20bf4305822713ca0dbc38b402d82d6032426b803d0dc60d443a9810f13b6148450182e9007204dc27f4021804e0a841838763047a0f641af800f04961db40bd8617054601ec06484c5064605640108197062206d42c3802d146a1bca010c5d10042021c03940278006009a018c1230b6e09c42ba8f7f0355004e18082ff039e2f1a008c5650fdd002606b829c800b0b7c001818705be0a7c02882c705be0d44001805d135a24544bd8009058a13ac0028b8f138a260c009813111aa01fc09482f102da048c5e58d5880130b7c00182c712f6064c48a805100ba0d444f7801103ee213403380d71e420c0c0e78123012200c401f831703ee27ac4d682b31376042c0648009138a00e417787ac80230b7c00189150fce017402882c706a2004403f89bb013e15945c1803901c62cf40d78b5f0a121fcc5c380411741004e098884d06060c7c4dd80091eb604f400986f880a30b7c3308051109a073c7f586d70539014615082df058e000c4bd82df00060144495800c80a3016c16f83510006014446a89c5026209fc09e831902d605b44c1878f0f65014600182df00a1016e16f82a7058e000c04b812a80a303dc4dd404980622452008c003002210d201cc9eb038226b200ec4430259004616f829f0021004e3a084a6802303fc00881fb03ee07bc0fc80390b72112c24d807d003a04d2008c2dd02d2198407f82dd06a2029428480510026127c2fe86030c1609f4008804900b6056c0c18cee809305440a28cc10306330a009c0ff00a227dc33082dd06a2029428480030022004c4fe81a700921b940a286de8093013402f89f705be198431980ed0a6e02742b685a5109a02c405982c70bae0792009c2df01fe0b741a88051000627ac4e2818102fa004c0248147025e33bc09c8ce319ca0a9412a4049996a05bc702401385be0b741a88003138a01440a88145198604e4157855505be03fc16e8351000627140288139028a05440098c8313d607040c08713196e007465c8cc513de0954024828d0bca18b416040a58a3a04ec0a9405185be03fc028403985a60b7c0fc835101fe271401c8051027900e616f80ff0072014622d829c80730b7c4f5866100a200340c980390c6602442c9829c80a307e40fb801c807307dc16f800d01ee26b403f809f038236b428b8daa803b0b7c07f800305420b144f588d5058e00e40918051122a007415784eb0b5202943808982814b0b7c09185a900a20b143d9816b16b609c424f80f51359007616f805100720d444e2897b02622e3c00e405185be061a00ec2c505be2354052898302da007412889111bea13ac094403985be1984073803900a2276a01cc78f05be0abc33080e7122a03fc1a889c512f604c446a82a113d626b401c811501a62cda08ac0ff027a099c09c81c109521cec39f87310e4a10340c2836306720452041c64f06e6020c0608b34833704dc149414d80fa126a031c14d00c639340a58d4c832f10f459a4195826e140207bc00d122a065401880f713b5065615388588327245431586270c4a00c60488030830f00343128c410539037e1df80de830b0f0406f41838756037a0c0c45101bd05fe1d880de82fb117406f4175875e037a0b7c3b301bd059e1da80de82b70ee406f41558776037a0a1c45901bd04fe1de80de827b12c406f4139872e037a09bc4ad01bd04d626984fa825b134c531412989a63e5a090c4e102dd047e1f6816e823b0fc40b7411b87e605ba086c3e902dd042e271816e81f313bc0b740ef89da05ba064c17d02dd030e245816e817712340b740978c5205ba044c209160d020e150812c808f005415b403586aa00d2020c4ab010500b6303810a804f276c112800d054227ac1a281230b420c1c4e280db04320602006c9db0abe27ac2aa800d0b4227bc02382af0246271401387950b5d009e3a281e2801b26ec0138983001a) (ReplayFast.packedGroup 6 0x1401c89c713c604e44f68341027a080410186a50cb212f41d285df1e1616a45a689730fba0e3201ec039000a012402282a1002a08042ad827f000a005406d834103ae1f5450e8059138600f44ef4059800a005406d864f0c1e050c5c280930eae0c0c33c864d0b4e001400a805d01b50116002803900920d0400382cb1326005406d820103b212bc004898d04fe001450e803d8272032a008c2670195001e0028567000a00e40088007097a1f444c58005000e004425e87d113b200f40028007002212f43e88659008a012404b807d01d21264029cbeb024101261718004808b001432c86370c5a1e540b6867912fe1d744998912807b16ac4b98005002219643ee80068023001c13f80db009204dc1508053032a1d4c3a886e31e2e18dc2d38011040e011410789d9007a2752029c039026e263c0a1803d033613fc1ac898d0b4e1d4c4b986c30dc60112024c211000901161ea84d5023d004600285a70c6a00444b985ab0aa22762008c6c302820042020c0390406070c09a400780720014004827f0c6a010425e804500920a8410e8006809300e400284bd143a19640e28b1901d2080c09a802b029a01f409085630dd50116002827f05a2159c2b18045134e07044ec4045801225d44ea8039131601144ec4041800a09fc1718040808b0c2c49a40418542001401c80db068207643ea820108f20364614403f859e0012016c11f01de00b201ec143046900e616f8004806f031c0e089568063158c002402d8f5211e200fc81904750076064812080270674100400f810a000c1ef800f000607641a0400f800a0b7c00188cc801b01ec3fb8b348013156c0024007800e01f42b1818a800f001432c8015038a06bc0284005800a001c31a8072800f0a74002835f000e003c0068b29001209fc009400f853a0d7c05480091081003614e8005000609a40068004800f09fc27e829d000a0d7c003800f0152004e15c8253056a07a2007c00915cd001e00283ff001201ca002c003000e00144c84007800e003c03f8915053a157c009828f0225004e003835f003e01f40078bd31721003e00f835f000e0a742af800f002606dc00e821300120a741af802d138a27ac06d808f13dd007614e80130d6e0d8c1af801f00fa14842c98c4b056206dc003800f0072157c04b894f06a200c400e8309006e245200ec009000a24b45248a6d003a2942018c009000a2b9c4b88b0f168e007609e81c11e260e4c3bc862f0e46186400e82ae8027007c003800f00120a742af8048801f00241af807d000a00c400780c900b6089c01f810b0a1a048461d81a9007a02c4009403980ea017a00fc0070012245400f82af053e27bc4f5821f0b5d007e00389150012007c14e89ad13de00e44f5828f0f36048c018807f17962e4201cc54f0539001e14f8915003e001c4f58679053a0d7c1bd893f0d6e0abc40e8122800f27ac3888007053a0d7c46a87ff03ba075c06d8b5706a1007e01c801f13dd00e648a8983053a157c402828f13d500de01c839313d500ce0e78134805b001400189ef13220c244c1401f80120a84001801f130500461be8032800b026c00189db0abe019c16e8005005a0022002c2dd00ce00141578003005a00dc25589eb13de036c0088234806f01642db8351006e271425780da806f0d240088f0e805b09fc267835f04fe0102002c24f000a164c0164005800a189c5c5403380fa047c176400586be00cc0028037099e01063e8856c806f00cc1af81050ad900161af800516ae0a72019c29f05ba001426787b108f2084c63c402d8b2215b200fc00300820a72003c01f000d009e0168121017600ca004c003138a002416e80448013000c4d6802706a2002425782a1000604044f54027808a3d043a980030542009c4f587650dfa011432a82e7053a1fa42c98915024624444d580370ae901161278009011a021c27e8003054211e44e28137008a0f5438380530ea60402029c4570e621d64632817516f501161af80090006009c17384fd011a021c4e2804500fa04dc4c887e7054211e422b8625024203e40b581010ea61d544ed8c790dfa1cf42678a0b094a049c4bd813900da086c157832d1711011609b845700061eac2f889db024604041ea85930eaa28fc39e82af0272129200ec13901bd00260468009010a09a414e40098012000c02980db000626441628123135a0f6c01382e71222245432980eb12f6185c022801d186900de181803680a7019c04240378b4e16a4029864c8013000c06d80a7006e000c00480da806f000c06d802705ce000c1508991053a245401b8565055e00e478983930ef20c0c182874312f62714035813903c1021e00189ac804f022c043800311aa003c0338087001e000c01389bb03e605640b8408d8542044a045c08b0006009c0c682a1122a27ac4c8807f051e276c2b28039172202b4622408b8006019c06d82dd06a2019c163800305422714008819912f5009e01380878006260a007c031004e003a03dcb350586090a03cc1671cf501de61e8cf302fe33ba039c0030019019e16e800480cb1b9c24c406180c2324c09f8da480c305fc0b38c9680430084730813f19b100860bf802080bb050c2f340538c2a0aba020c91505ce022c32981930dad00c614e8593000d00860b38cdc8023018406d400786be009c0108011000e)) (q (ReplayFast.packedGroup 6 0x34315807d00b2063c46f8669023e009a002c001004a019c004803d006202340068093003e206401586eb006a001c00e800d0126310c121807b000a05e405a4007801a18ac0338009007a0004049801f00560234012803110320be408b838706ae00bc00880350dd608b462180ff009200fc63781910542000c17382f301f626040e781210b1e2cd42d2842b04ae0d445ff80cd0972018c0d982770362015c14d800b118e34546508238800300940338009007a0a84018800d0126000424c802b0c16001c62182150342062411f82450b4a06fc011400780ce000424c807d002a0124020800300ce126403e8009002a012401f8c6f0542024c08880510182177c1a08063000e004a000c067001200f4012802905420034049800100420444044847c8027234c009804480530054001804900ce0234006862b012602c405780b3026a01f424c800100420b6c07080c903510096033814d004a02bc0598029002a04d2014c067029a02cc01d402580ce126c243860b094200c4024800d01260094014881901360e1c0bc804d00fe06b2014c02d000600a2016c0250092019c04980a50936182c006803f002a07b404a819f18de00c4001802d04ca02040a4805d13b900b6033849b0c16003401f80150092024c05281ed012a074462184870c0e12840a68c6f054200c4001802d002a027c001897500b601b2016c067089a0264042814900ba27b403585eb122d0096033849b0c160124001800d0032009401680d905f900b600180670092024c0528340804b019c02480e88033000c0248067007e31bc03a815306810036018827f004a000c02480df002a036c00680470032019c05f801080330a8400a8f28801b0094001803f0c4a022c0598295001a00ac004802c801b009404580030c4a00fc05980b101960a84049800d068e00243ee85da801b0094045803f002a024c057800d003100b6012803f054200540458093087a2a44051802d0bb6032a012c03f004a00c4056402f801200f4000802a804b09fc01280770a2200bc0328003012601240528328805f000c03280870d7202f4014c049068100960438067001209fc01e80548043024c032851c8033019c0a64013807e004c2d880828027000c00985b1054201ca009c0030c6a0124194830b0b620a8433b89c28003010c0278003002600040498f1e8027058c0ce86688003024c00084950026025c0294013812602340008163007e004c00a80470386023c03a8819018d004e0098093007e010c0008173092a013c23a8261001202340e18033026a01543e780c5014202a401280188027058c053400182ba0a84049849502c6000c0c586eb0346010c319808d033a04840c686e702be00fc45782e7005200dc00a8b19006604d402a842b002600e4000816f027e035c7858e9b1e0609d45a680ce8003034402a8191050600bc02f802102fe06e400080691a79017e6648d231a9a06ec02b403980c20372017c02f02fe33fc12f8d1c805f348c12f8d02802700e45bd802f0026017c0b3825f1b5100e6004818d007207240388c7900c204f403740719a9209bc69f4039841a01c4030802117be1aec34880391a4208cc6804039829e01ba01bc121013a070c59a40298dd6068c0b180ff001200a401c80d3013a176c135857d02ee20ec01b4039802a01e2008c0110071023e00a809100f5021605d808512ee0a245ec882d0b1d00ae033802a806f00dc047402d801a00b204fc00313b900b615084790b2a00b2047c939028624ea044c62b1add020e150833680ef0a844dc4033817600ca02ac07700aa04fc0bf8d2880ef34b477581671de10156697816f1dd900ee0578b34802301dc09f816f002100a601882a1005200ac024803b00aa01e600188fb011e002404f8b1910fa112c09a80b70241015602480790092352475b8f0d1c923a74783843300123b7c0618273051600e201dc049002a01e46a48eb71e1a3b7c7248e9d1e0e09cc21980d50076002c02a88a102662c6a03cc079114204dc4544079839604f4044405f9d3a059c74c40139dbe059c76b400b807600a402f820b04e6002c0b3814f1c85002e02480291e1a3924783814b069e10cc740800b0026398a01cccf300f23a02006c03900190016041800480ef01dc0024015802a001206fc2d90009028601c80a081b300e458f40818072020206bc2bf0009034e01c89f4808f001401c8046819700e41318004818f00e414840c380720a1a05fc03903bd02ee01c80e4816f00e409240b597720012056c0390d0d02a601c8682814f00e426d409f838a001204ec03903e1026e01c87d8812b00e440f40938c3e0012048c64f0009023e32c8004811b1874002408b8c1e0012043c0390655021601c833080ff00e4102407580720802039c039131d01b601c898a80d700e44c940678c460012032c4bd0009017e75b8157029e39a40af8e1a80530014171805f0c460d842b5855b005232bc01e81671bd9017e0028623000a00e46ef8caf01aa005416782e31be22e3c6dc814f0ad6156c6ec805f03a603946f0405f800a0d840aa81671bce20e46f6405d807225d4185898a802700e4009405b800a196451d851c80b301f4032814c808b001c46b403d8e5e0d6a008c0cb0009001e0028007054201241a0804503ae00f44e3800913c609fc09e81390022) (ReplayFast.packedGroup 3 0x1843504fe019c01882a1001200f400080ab0172343c00a8481000a040c01540058002000c024800d0126206400b80188003019c004803d0542000c024800d0c5600940008005000e003c00580f10cd2079c0278a910055003e04680f308f200aa005c00700920004002807500ce002401e800b00260bac00780108027024c033800d001200f431584110055002e0498067001a24cc01280490006001400d80310016182c24480350096109c382400b8126019c0068003004a0124002800900620234315818f0fba237a003c003004a0124002872d003600240188067011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28425 : (runProg 6 (evenMask 217) (s28425,get4 s28425 0) p28425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s28425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4442,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z807,Z5431,Z807,Z807⟩,⟨Z1925,(R u58 Z6329 58),Z1925,Z1925⟩,⟨(R u121 Z2958 121),Z7193,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4836 u60 60),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5606 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2081,(R Z6713 u68 68),Z2081,Z2081⟩,⟨Z3352,Z7479,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z5045 u50 50) u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1498 u94 94),(R (R Z5788 u42 42) u60 60),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6801 u68 68) u82 82),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3594,Z7814,Z3594,Z3594⟩⟩,⟨⟨Z644,(R Z5336 u26 26),Z644,Z644⟩,⟨Z1758,(R Z6016 u68 68),Z1758,Z1758⟩,⟨Z2758,Z6941,Z2758,Z2758⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4610 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5494 u50 50),Z928,Z928⟩,⟨(R Z1971 u110 110),(R Z6420 u83 83),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u92 Z3116 92),Z7229,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z298,(R (R Z4870 u50 50) u107 107),Z298,Z298⟩,⟨(R u121 Z1271 121),(R Z5642 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z6734 u68 68) u82 82),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3390,(R (R Z7581 u83 83) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z489,Z5219,Z489,Z489⟩,⟨Z1589,(R Z5835 u60 60),Z1589,Z1589⟩,⟨(R u121 Z2538 121),(R (R Z6834 u68 68) u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩,⟨⟨Z683,(R Z5360 u26 26),Z683,Z683⟩,⟨Z1814,(R u58 Z6085 58),Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z7012,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4732 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,Z5517,Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z6508 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3246,Z7272,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z330 71),Z4902,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5678 u60 60) u107 107),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2282,(R Z6756 u68 68),Z2282,Z2282⟩,⟨Z3452,Z7659,Z3452,Z3452⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5271 u42 42) u50 50),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u92 Z1638 92),(R Z5869 u60 60),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z6865 u68 68),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,Z3722⟩,⟨⟨(R u71 Z739 71),(R (R Z5385 u26 26) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1843 u52 52),Z6188,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2850,Z7060,Z2850,Z2850⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z159,(R (R Z4790 u26 26) u107 107),Z159,Z159⟩,⟨(R (R Z1100 u30 30) u54 54),Z5577,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2054,Z6628,Z2054,Z2054⟩,⟨(R u126 Z3306 126),Z7378,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4985 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1439 92),(R (R Z5741 u50 50) u60 60),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2346 u110 110),(R Z6778 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3506,(R Z7729 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u92 Z575 92),Z5304,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1706,(R (R u58 Z5961 58) u68 68),Z1706,Z1706⟩,⟨(R u116 Z2706 116),Z6909,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3787⟩,⟨⟨Z779,(R (R Z5410 u26 26) u60 60),Z779,Z779⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨Z2877,Z7140,Z2877,Z2877⟩,(R (R Z4291 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4462 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z5437 u50 50),Z811,Z811⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6352 u82 82) u83 83),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7198,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z286,(R Z4840 u107 107),Z286,Z286⟩,⟨(R u71 Z1175 71),(R Z5613 u42 42),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R (R Z6717 u68 68) u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,(R Z7508 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z5054 u60 60),Z473,Z473⟩,⟨Z1557,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1557,Z1557⟩,⟨(R u111 Z2485 111),(R (R Z6811 u68 68) u83 83),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3613,Z7826,Z3613,Z3613⟩⟩,⟨⟨Z650,(R (R Z5343 u26 26) u107 107),Z650,Z650⟩,⟨Z1762,Z6044,Z1762,Z1762⟩,⟨Z2767,(R Z6955 u82 82),Z2767,Z2767⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4662,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5501 u60 60),Z943,Z943⟩,⟨(R Z1976 u110 110),(R Z6436 u83 83),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7241 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4883 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6740 u68 68),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3418,(R Z7605 u83 83),Z3418,Z3418⟩⟩,⟨⟨Z493,Z5230,Z493,Z493⟩,⟨Z1600,(R Z5852 u60 60),Z1600,Z1600⟩,⟨(R u121 Z2547 121),(R Z6849 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5368 u26 26),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1818,(R Z6128 u88 88),Z1818,Z1818⟩,⟨Z2826,Z7027,Z2826,Z2826⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4743,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R Z5540 u60 60),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R (R u58 Z6517 58) u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u111 Z3256 111),Z7283,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z334,(R Z4935 u60 60),Z334,Z334⟩,⟨(R u92 Z1426 92),(R Z5700 u60 60),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2289 u107 107),(R Z6760 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3471,Z7668,Z3471,Z3471⟩⟩,⟨⟨Z550,(R (R Z5279 u50 50) u107 107),Z550,Z550⟩,⟨Z1659,(R (R u58 Z5874 58) u68 68),Z1659,Z1659⟩,⟨(R u116 Z2645 116),(R Z6874 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3737⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5391 u26 26) u50 50),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u116 Z1847 116),Z6208,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2855,Z7070,Z2855,Z2855⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4796 u26 26),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5582 u60 60),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2061,(R u58 Z6637 58),Z2061,Z2061⟩,⟨Z3319,(R Z7418 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),Z4994,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R (R Z5754 u42 42) u107 107),Z1461,Z1461⟩,⟨(R u111 Z2435 111),(R (R Z6782 u68 68) u88 88),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3528,Z7776,Z3528,Z3528⟩⟩,⟨⟨(R Z594 u68 68),(R Z5308 u60 60),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1740,(R (R Z5976 u68 68) u82 82),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6913,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3806⟩,⟨⟨Z784,(R Z5414 u26 26),Z784,Z784⟩,⟨Z1902,(R u58 Z6273 58),Z1902,Z1902⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7148,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4490 u50 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5452 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1953,(R Z6372 u82 82),Z1953,Z1953⟩,⟨(R u121 Z3046 121),(R Z7208 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,Z4852,Z290,Z290⟩,⟨Z1198,(R Z5624 u107 107),Z1198,Z1198⟩,⟨Z2164,(R Z6723 u68 68),Z2164,Z2164⟩,⟨Z3376,(R Z7535 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z481,(R (R Z5198 u26 26) u42 42),Z481,Z481⟩,⟨Z1574,(R Z5823 u50 50),Z1574,Z1574⟩,⟨(R u111 Z2489 111),(R Z6821 u68 68),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3617⟩,⟨⟨Z654,(R (R Z5350 u26 26) u60 60),Z654,Z654⟩,⟨Z1768,(R (R u58 Z6057 58) u88 88),Z1768,Z1768⟩,⟨(R u126 Z2800 126),(R Z6967 u83 83),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4702 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z5506 u60 60),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6464,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z7257,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4889 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5650 u60 60),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2251,(R Z6744 u68 68),Z2251,Z2251⟩,⟨Z3427,(R Z7613 u83 83),Z3427,Z3427⟩⟩,⟨⟨Z503,(R Z5245 u60 60),Z503,Z503⟩,⟨Z1604,(R (R Z5860 u50 50) u60 60),Z1604,Z1604⟩,⟨Z2556,(R Z6855 u68 68),Z2556,Z2556⟩,Z3672⟩,⟨⟨(R u7 Z707 7),(R (R Z5375 u26 26) u42 42),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z6148,Z1823,Z1823⟩,⟨Z2830,Z7038,Z2830,Z2830⟩,(R Z4010 u42 42)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4750,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1073,(R (R Z5557 u60 60) u107 107),Z1073,Z1073⟩,⟨Z2036,(R u58 Z6581 58),Z2036,Z2036⟩,⟨(R u126 Z3292 126),Z7298,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4945 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 Z1430 92),(R (R Z5711 u42 42) u50 50),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2294,(R Z6767 u68 68),Z2294,Z2294⟩,⟨Z3489,(R Z7705 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z557,(R Z5290 u60 60),Z557,Z557⟩,⟨(R u65 Z1689 65),(R (R u58 Z5910 58) u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z6889,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3758⟩,⟨⟨Z758,(R (R Z5397 u26 26) u50 50),Z758,Z758⟩,⟨(R u116 Z1861 116),(R u58 Z6217 58),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2865,Z7075,Z2865,Z2865⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4800,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5586 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R u58 Z6653 58),Z2071,Z2071⟩,⟨Z3325,Z7457,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5019 u42 42) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5772 u42 42) u60 60),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u111 (R Z2448 u107 107) 111),(R Z6787 u68 68),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3548,Z7787,Z3548,Z3548⟩⟩,⟨⟨Z620,(R Z5312 u60 60),Z620,Z620⟩,⟨Z1749,(R Z5996 u68 68),Z1749,Z1749⟩,⟨Z2735,Z6923,Z2735,Z2735⟩,Z3823⟩,⟨⟨Z795,Z5419,Z795,Z795⟩,⟨Z1911,(R Z6300 u83 83),Z1911,Z1911⟩,⟨(R u116 Z2910 116),Z7163,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4364 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4578 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z886 u20 20) u26 26) u50 50),(R (R Z5479 u60 60) u107 107),(R (R (R Z886 u20 20) u26 26) u50 50),(R (R (R Z886 u20 20) u26 26) u50 50)⟩,⟨Z1962,(R Z6400 u82 82),Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z7220 u83 83),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z294,(R (R Z4859 u42 42) u107 107),Z294,Z294⟩,⟨Z1206,(R Z5632 u50 50),Z1206,Z1206⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6727 u68 68),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3384,(R Z7547 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z485,Z5208,Z485,Z485⟩,⟨Z1582,Z5829,Z1582,Z1582⟩,⟨Z2499,(R (R Z6830 u68 68) u88 88),Z2499,Z2499⟩,Z3635⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5354 u26 26) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1779,(R u58 Z6073 58),Z1779,Z1779⟩,⟨(R u126 Z2809 126),(R Z6987 u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4720,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R Z5512 u107 107),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z6476,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7265,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4894,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1368 92),(R Z5661 u60 60),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z6751 u68 68) u83 83),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3443,(R Z7629 u83 83),Z3443,Z3443⟩⟩,⟨⟨Z540,Z5261,Z540,Z540⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5865,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6859 u68 68),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R (R Z5379 u26 26) u42 42),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R u58 Z6173 58),Z1831,Z1831⟩,⟨Z2837,Z7048,Z2837,Z2837⟩,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4786 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5565,Z1077,Z1077⟩,⟨Z2047,Z6600,Z2047,Z2047⟩,⟨(R u126 Z3302 126),(R Z7325 u83 83),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4960 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5726 u50 50),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z6772 u68 68),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3500,(R Z7714 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z569 u28 28),(R Z5296 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1698 65),(R u58 Z5950 58),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2700 116),Z6901,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3762⟩,⟨⟨Z771,(R (R Z5405 u26 26) u50 50),Z771,Z771⟩,⟨Z1876,(R Z6240 u82 82),Z1876,Z1876⟩,⟨Z2873,(R Z7102 u83 83),Z2873,Z2873⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4822,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5593,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2077,(R u58 Z6673 58),Z2077,Z2077⟩,⟨Z3335,Z7464,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),(R Z5034 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,(R (R Z5781 u42 42) u60 60),Z1490,Z1490⟩,⟨(R u111 (R Z2452 u107 107) 111),(R (R Z6794 u68 68) u82 82),(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3578,Z7799,Z3578,Z3578⟩⟩,⟨⟨Z628,(R Z5324 u26 26),Z628,Z628⟩,⟨Z1753,(R Z6008 u68 68),Z1753,Z1753⟩,⟨Z2746,Z6934,Z2746,Z2746⟩,Z3828⟩,⟨⟨Z803,(R Z5425 u50 50),Z803,Z803⟩,⟨Z1921,Z6316,Z1921,Z1921⟩,⟨(R u121 Z2954 121),Z7184,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z5433 u42 42),Z808,Z808⟩,⟨Z1928,Z6332,Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z7194,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,Z4837,Z269,Z269⟩,⟨(R u7 Z1149 7),(R (R Z5608 u42 42) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2082,(R Z6714 u68 68),Z2082,Z2082⟩,⟨Z3353,Z7485,Z3353,Z3353⟩⟩,⟨⟨(R Z462 u42 42),Z5047,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1553,(R (R Z5794 u60 60) u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6802 u68 68) u82 82),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3595,Z7819,Z3595,Z3595⟩⟩,⟨⟨Z646,(R (R Z5338 u26 26) u60 60),Z646,Z646⟩,⟨Z1759,(R u58 Z6029 58),Z1759,Z1759⟩,⟨Z2761,Z6942,Z2761,Z2761⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4614 u60 60) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R Z5497 u50 50) u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1972 u110 110),(R Z6424 u83 83),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z7231,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4874 u60 60) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5643,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z6736 u68 68),Z2198,Z2198⟩,⟨Z3412,(R (R Z7583 u83 83) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z490,(R Z5220 u60 60),Z490,Z490⟩,⟨Z1592,Z5836,Z1592,Z1592⟩,⟨(R u121 Z2541 121),(R (R Z6835 u68 68) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3654⟩,⟨⟨Z689,(R (R Z5361 u26 26) u60 60),Z689,Z689⟩,⟨(R Z1815 u107 107),Z6100,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2818 126),Z7016,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4735 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5519 u60 60),Z1058,Z1058⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6512 u88 88),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u111 Z3247 111),Z7273,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4903 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1423 92),(R Z5691 u60 60),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2283,(R Z6757 u68 68),Z2283,Z2283⟩,⟨Z3455,Z7660,Z3455,Z3455⟩⟩,⟨⟨Z546,(R Z5272 u42 42),Z546,Z546⟩,⟨(R u92 Z1639 92),Z5870,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u116 Z2640 116),(R Z6868 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3727⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5387 u26 26) u107 107),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1844 u52 52),(R Z6192 u88 88),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2852,Z7061,Z2852,Z2852⟩,Z4110⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4792 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1112,Z5578,Z1112,Z1112⟩,⟨Z2055,Z6632,Z2055,Z2055⟩,⟨Z3315,Z7388,Z3315,Z3315⟩⟩,⟨⟨(R u71 Z369 71),(R Z4989 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5745 u60 60),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u111 Z2429 111),(R (R Z6779 u68 68) u82 82),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3517,Z7769,Z3517,Z3517⟩⟩,⟨⟨(R u92 Z584 92),(R Z5305 u60 60),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1712,(R Z5964 u68 68),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6910,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3789⟩,⟨⟨Z780,(R Z5411 u26 26),Z780,Z780⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨Z2878,Z7141,Z2878,Z2878⟩,(R (R Z4306 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4464 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z5438,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6356 u82 82),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z7201,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4842,Z287,Z287⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5614 u42 42),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u121 Z2126 121),(R (R Z6718 u68 68) u83 83),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R (R Z7515 u82 82) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z476,(R Z5056 u60 60),Z476,Z476⟩,⟨Z1560,(R (R Z5812 u60 60) u107 107),Z1560,Z1560⟩,⟨(R u111 Z2486 111),(R (R Z6813 u68 68) u83 83),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3614,Z7829,Z3614,Z3614⟩⟩,⟨⟨Z651,(R (R Z5346 u26 26) u50 50),Z651,Z651⟩,⟨Z1764,(R Z6048 u82 82),Z1764,Z1764⟩,⟨Z2769,(R Z6958 u82 82),Z2769,Z2769⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4666 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5502,Z1023,Z1023⟩,⟨Z1977,(R Z6448 u83 83),Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7243 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4886,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5647,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6741 u68 68),Z2242,Z2242⟩,⟨Z3422,(R Z7607 u83 83),Z3422,Z3422⟩⟩,⟨⟨Z497,Z5231,Z497,Z497⟩,⟨Z1601,(R Z5853 u50 50),Z1601,Z1601⟩,⟨(R u121 Z2548 121),(R Z6850 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5370 u26 26),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1819,Z6136,Z1819,Z1819⟩,⟨Z2827,Z7030,Z2827,Z2827⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4745 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R (R Z5545 u42 42) u50 50),Z1067,Z1067⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6572,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u111 Z3257 111),Z7286,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4937 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1427 92),(R Z5703 u60 60),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2291 u107 107),(R Z6763 u68 68),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3472,Z7669,Z3472,Z3472⟩⟩,⟨⟨Z551,(R Z5282 u107 107),Z551,Z551⟩,⟨(R u1 Z1663 1),(R u58 Z5890 58),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R Z6877 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3738⟩,⟨⟨(R u71 Z748 71),(R Z5392 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1850 116),Z6212,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2862,(R Z7071 u88 88),Z2862,Z2862⟩,(R Z4190 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4797 u26 26) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5583,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2064,Z6640,Z2064,Z2064⟩,⟨Z3320,(R Z7419 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R Z5000 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z5759 u42 42) u60 60) u107 107),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u111 Z2437 111),(R Z6784 u68 68),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3545,Z7777,Z3545,Z3545⟩⟩,⟨⟨Z599,Z5309,Z599,Z599⟩,⟨Z1743,(R (R Z5980 u68 68) u83 83),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6916,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3809⟩,⟨⟨Z785,(R (R Z5415 u26 26) u60 60),Z785,Z785⟩,⟨Z1903,Z6276,Z1903,Z1903⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7152,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4506 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5453,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z6376 u82 82),Z1954,Z1954⟩,⟨(R u121 Z3048 121),(R Z7210 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z291,(R Z4853 u50 50),Z291,Z291⟩,⟨Z1202,Z5627,Z1202,Z1202⟩,⟨Z2166,(R Z6724 u68 68),Z2166,Z2166⟩,⟨Z3378,(R Z7539 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z482,(R (R Z5202 u26 26) u50 50),Z482,Z482⟩,⟨Z1579,(R Z5824 u50 50),Z1579,Z1579⟩,⟨(R u111 Z2490 111),(R Z6822 u68 68),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3618⟩,⟨⟨Z657,(R Z5351 u26 26),Z657,Z657⟩,⟨Z1770,(R Z6060 u88 88),Z1770,Z1770⟩,⟨(R u126 Z2803 126),Z6975,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4716 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R Z5508 u60 60),Z1041,Z1041⟩,⟨(R u7 Z1990 7),Z6468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),Z7258,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4890 u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5651,Z1341,Z1341⟩,⟨Z2260,(R Z6748 u68 68),Z2260,Z2260⟩,⟨Z3428,(R Z7614 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z512,Z5246,Z512,Z512⟩,⟨Z1605,(R (R Z5862 u50 50) u60 60),Z1605,Z1605⟩,⟨(R u116 Z2589 116),(R Z6856 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3675⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R u58 Z6149 58),Z1825,Z1825⟩,⟨Z2833,(R Z7042 u88 88),Z2833,Z2833⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4778 u50 50),Z88,Z88⟩,⟨Z1074,(R Z5558 u107 107),Z1074,Z1074⟩,⟨Z2041,Z6584,Z2041,Z2041⟩,⟨(R u126 Z3293 126),Z7299,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4947 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5715 u42 42) u60 60),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2295,(R (R Z6768 u68 68) u88 88),Z2295,Z2295⟩,⟨Z3491,(R Z7707 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z559,Z5291,Z559,Z559⟩,⟨(R u65 Z1692 65),(R u58 Z5918 58),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2695 116),Z6892,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3759⟩,⟨⟨Z761,(R (R Z5401 u26 26) u60 60),Z761,Z761⟩,⟨(R Z1866 u68 68),Z6220,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2866,Z7077,Z2866,Z2866⟩,(R Z4230 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4811 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5587,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z6656,Z2072,Z2072⟩,⟨Z3326,Z7460,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5023 u50 50) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,(R (R Z5774 u42 42) u50 50),Z1484,Z1484⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z6788 u68 68),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3550,Z7793,Z3550,Z3550⟩⟩,⟨⟨Z621,(R Z5314 u26 26),Z621,Z621⟩,⟨Z1750,(R Z6000 u68 68),Z1750,Z1750⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z6924,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,Z3825⟩,⟨⟨Z797,(R Z5421 u42 42),Z797,Z797⟩,⟨Z1914,Z6304,Z1914,Z1914⟩,⟨(R u116 Z2916 116),Z7166,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4582 u42 42) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5480 u107 107),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1963,(R Z6404 u83 83),Z1963,Z1963⟩,⟨(R Z3069 u107 107),(R Z7222 u83 83),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z295,(R Z4861 u42 42),Z295,Z295⟩,⟨(R Z1207 u20 20),Z5637,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6731 u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3385,(R Z7548 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z486,Z5209,Z486,Z486⟩,⟨Z1583,Z5831,Z1583,Z1583⟩,⟨Z2500,(R (R Z6831 u68 68) u88 88),Z2500,Z2500⟩,Z3642⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5355 u26 26),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,Z6076,Z1788,Z1788⟩,⟨(R u126 Z2812 126),(R Z6988 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4722 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5513,Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6492,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z7266,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4896 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 Z1373 92),(R (R Z5663 u42 42) u107 107),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2279,(R Z6752 u68 68),Z2279,Z2279⟩,⟨Z3446,(R Z7636 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R Z541 u107 107),Z5265,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5866 u60 60),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6862 u68 68),Z2613,Z2613⟩,Z3718⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,Z6176,Z1833,Z1833⟩,⟨Z2839,Z7049,Z2839,Z2839⟩,(R Z4042 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4787 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5571,Z1079,Z1079⟩,⟨Z2048,Z6604,Z2048,Z2048⟩,⟨(R u126 Z3303 126),(R Z7346 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4964 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1436 92),(R Z5730 u60 60),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u111 Z2332 111),(R Z6773 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3501,(R Z7718 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z570 u28 28),(R Z5298 u50 50),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1700 65),(R Z5956 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6903 u82 82),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3763⟩,⟨⟨Z773,(R (R (R Z5406 u26 26) u50 50) u60 60),Z773,Z773⟩,⟨Z1879,(R Z6244 u83 83),Z1879,Z1879⟩,⟨Z2874,(R Z7103 u83 83),Z2874,Z2874⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨Z247,(R Z4824 u60 60),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5596 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,(R u58 Z6685 58),Z2078,Z2078⟩,⟨Z3337,Z7469,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R Z5036 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u94 94),(R Z5783 u42 42),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3589,Z7802,Z3589,Z3589⟩⟩,⟨⟨Z631,(R (R Z5325 u26 26) u60 60),Z631,Z631⟩,⟨Z1755,(R (R u58 Z6009 58) u68 68),Z1755,Z1755⟩,⟨Z2748,Z6937,Z2748,Z2748⟩,Z3829⟩,⟨⟨Z804,Z5426,Z804,Z804⟩,⟨Z1922,(R u58 Z6321 58),Z1922,Z1922⟩,⟨(R u121 Z2955 121),(R Z7188 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4416 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,(R Z5434 u107 107),Z809,Z809⟩,⟨Z1931,(R u58 Z6333 58),Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z7195,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4838,Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5611 u42 42) u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z6715 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R (R Z7494 u82 82) u83 83),Z3355,Z3355⟩⟩,⟨⟨Z470,(R Z5049 u60 60),Z470,Z470⟩,⟨Z1554,(R (R Z5796 u50 50) u107 107),Z1554,Z1554⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6806 u68 68) u83 83),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3609,Z7822,Z3609,Z3609⟩⟩,⟨⟨Z647,(R Z5340 u26 26),Z647,Z647⟩,⟨Z1760,Z6040,Z1760,Z1760⟩,⟨Z2764,(R Z6952 u82 82),Z2764,Z2764⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4644 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z5498 u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u110 110),(R Z6428 u83 83),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7233,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4877 u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5644,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R Z6737 u68 68) u88 88),(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R (R Z2210 u41 41) u47 47) u59 59)⟩,⟨Z3413,(R (R Z7584 u83 83) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z491,Z5221,Z491,Z491⟩,⟨Z1594,(R (R Z5841 u50 50) u60 60),Z1594,Z1594⟩,⟨(R u121 Z2542 121),(R (R Z6838 u68 68) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R Z699 u94 94),(R (R Z5363 u26 26) u42 42),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1816 u107 107),(R Z6120 u83 83),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2821,Z7017,Z2821,Z2821⟩,(R Z3967 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R Z5530 u60 60),Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R u58 Z6513 58) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u111 Z3254 111),Z7274,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u71 Z332 71),Z4930,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1424 92),(R (R Z5696 u50 50) u60 60),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2284,(R Z6758 u68 68),Z2284,Z2284⟩,⟨Z3469,Z7663,Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z5273 u42 42),Z547,Z547⟩,⟨(R u92 Z1651 92),(R Z5871 u60 60),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u116 Z2642 116),(R Z6869 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3729⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5388 u26 26) u60 60) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1845,Z6200,Z1845,Z1845⟩,⟨Z2853,Z7063,Z2853,Z2853⟩,(R Z4113 u60 60)⟩⟩,⟨⟨⟨Z163,(R (R Z4793 u26 26) u50 50),Z163,Z163⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5580,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2057,(R u58 Z6633 58),Z2057,Z2057⟩,⟨Z3317,(R Z7406 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4990,(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R u92 Z1443 92),(R Z5750 u60 60),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u111 Z2430 111),(R (R Z6780 u68 68) u83 83),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3519,Z7771,Z3519,Z3519⟩⟩,⟨⟨(R u92 Z588 92),Z5306,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z5968 u68 68),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6911,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3803⟩,⟨⟨Z782,(R Z5412 u26 26),Z782,Z782⟩,⟨Z1899,Z6268,Z1899,Z1899⟩,⟨Z2888,Z7145,Z2888,Z2888⟩,(R (R Z4307 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4478 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5439,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6360 u82 82) u88 88),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7203 u82 82),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z288,Z4846,Z288,Z288⟩,⟨Z1196,(R (R Z5615 u42 42) u60 60),Z1196,Z1196⟩,⟨(R u121 Z2128 121),(R Z6719 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R (R Z7517 u82 82) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z478,(R Z5193 u26 26),Z478,Z478⟩,⟨Z1566,(R (R Z5814 u60 60) u107 107),Z1566,Z1566⟩,⟨(R u111 Z2487 111),(R (R Z6814 u68 68) u83 83),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3615,Z7833,Z3615,Z3615⟩⟩,⟨⟨Z652,(R Z5347 u26 26),Z652,Z652⟩,⟨Z1765,(R Z6052 u83 83),Z1765,Z1765⟩,⟨Z2770,(R Z6964 u83 83),Z2770,Z2770⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4686 u50 50) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R Z5504 u60 60),Z1024,Z1024⟩,⟨(R u7 Z1981 7),(R Z6452 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),(R Z7244 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4887 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1282,(R Z5648 u60 60),Z1282,Z1282⟩,⟨Z2247,(R Z6742 u68 68),Z2247,Z2247⟩,⟨Z3424,(R Z7608 u83 83),Z3424,Z3424⟩⟩,⟨⟨Z499,(R Z5233 u60 60),Z499,Z499⟩,⟨Z1602,(R (R Z5855 u50 50) u60 60),Z1602,Z1602⟩,⟨(R u121 Z2550 121),(R Z6851 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3668⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5371 u26 26) u60 60),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1820,(R u58 Z6141 58),Z1820,Z1820⟩,⟨Z2828,Z7033,Z2828,Z2828⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4748,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R (R Z5549 u42 42) u60 60),Z1070,Z1070⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,⟨Z3259,Z7289,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z336 7),(R Z4939 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5705 u60 60),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2292 u107 107),(R Z6764 u68 68),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3473,(R Z7698 u88 88),Z3473,Z3473⟩⟩,⟨⟨Z553,(R (R Z5283 u60 60) u107 107),Z553,Z553⟩,⟨(R u1 Z1666 1),(R (R u58 Z5898 58) u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u83 83),(R Z6880 u68 68),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3739⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5394 u26 26),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u116 Z1856 116),(R u58 Z6213 58),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2863,Z7073,Z2863,Z2863⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4798 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5584 u60 60),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2067,(R u58 Z6649 58),Z2067,Z2067⟩,⟨Z3321,(R Z7439 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z5006 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z5762 u42 42) u50 50),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u111 Z2441 111),(R Z6785 u68 68),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3546,Z7778,Z3546,Z3546⟩⟩,⟨⟨Z609,(R Z5310 u60 60),Z609,Z609⟩,⟨Z1744,(R Z5984 u68 68),Z1744,Z1744⟩,⟨(R u116 Z2713 116),(R Z6919 u83 83),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3820⟩,⟨⟨Z788,(R Z5416 u26 26),Z788,Z788⟩,⟨Z1905,Z6292,Z1905,Z1905⟩,⟨(R u116 Z2905 116),Z7153,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4526,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z859 u82 82) u83 83),(R Z5462 u60 60),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z1956,(R Z6380 u82 82),Z1956,Z1956⟩,⟨(R u121 Z3055 121),(R Z7211 u82 82),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z292,Z4856,Z292,Z292⟩,⟨(R Z1203 u20 20),(R Z5630 u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R Z6725 u68 68),Z2171,Z2171⟩,⟨Z3380,(R Z7541 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z483,(R (R Z5206 u26 26) u60 60),Z483,Z483⟩,⟨Z1580,(R (R Z5826 u50 50) u60 60),Z1580,Z1580⟩,⟨Z2497,(R Z6824 u68 68),Z2497,Z2497⟩,Z3619⟩,⟨⟨Z663,(R Z5352 u26 26),Z663,Z663⟩,⟨Z1771,Z6068,Z1771,Z1771⟩,⟨(R u126 Z2806 126),Z6978,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3884⟩⟩,⟨⟨⟨Z35,Z4718,Z35,Z35⟩,⟨Z1044,Z5509,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R u58 Z6469 58),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z7260,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R Z4891 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z5652 u60 60),Z1358,Z1358⟩,⟨(R Z2264 u42 42),(R Z6749 u68 68),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3434,(R Z7618 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z514,(R Z5248 u42 42),Z514,Z514⟩,⟨Z1606,Z5863,Z1606,Z1606⟩,⟨Z2592,(R Z6857 u68 68),Z2592,Z2592⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R (R Z5377 u26 26) u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z6168,Z1827,Z1827⟩,⟨Z2834,Z7044,Z2834,Z2834⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4781,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,Z5561,Z1075,Z1075⟩,⟨Z2042,Z6588,Z2042,Z2042⟩,⟨(R u126 Z3294 126),Z7300,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4950 u26 26) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1433 92),(R (R Z5719 u50 50) u107 107),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61),(R Z6770 u68 68),(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61),(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61)⟩,⟨Z3495,(R Z7708 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z561,Z5293,Z561,Z561⟩,⟨(R u65 Z1694 65),(R u58 Z5926 58),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6894,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3760⟩,⟨⟨Z762,(R (R Z5403 u26 26) u50 50),Z762,Z762⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,⟨Z2869,Z7078,Z2869,Z2869⟩,Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4812,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5588 u42 42),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z6660,Z2074,Z2074⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5027 u60 60) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R (R Z5775 u42 42) u50 50),Z1485,Z1485⟩,⟨(R u111 (R Z2450 u107 107) 111),(R Z6789 u68 68),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3572,Z7797,Z3572,Z3572⟩⟩,⟨⟨Z623,(R (R Z5321 u26 26) u50 50),Z623,Z623⟩,⟨Z1751,(R (R u58 Z6001 58) u68 68),Z1751,Z1751⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6925,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,Z3826⟩,⟨⟨Z799,(R Z5422 u107 107),Z799,Z799⟩,⟨Z1919,(R Z6308 u88 88),Z1919,Z1919⟩,⟨(R u116 Z2921 116),Z7176,(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4594 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z5487,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1966,(R (R Z6408 u83 83) u88 88),Z1966,Z1966⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z7223 u83 83),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨Z296,(R (R Z4862 u42 42) u50 50),Z296,Z296⟩,⟨(R u121 Z1268 121),(R Z5638 u50 50),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u122 122),(R Z6732 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3386,(R Z7557 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z487,(R Z5216 u50 50),Z487,Z487⟩,⟨Z1586,Z5832,Z1586,Z1586⟩,⟨(R Z2506 u110 110),(R (R Z6832 u68 68) u88 88),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3645⟩,⟨⟨Z679,(R (R Z5357 u26 26) u50 50),Z679,Z679⟩,⟨Z1791,(R u58 Z6081 58),Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z7004,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4724 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5515 u50 50),Z1051,Z1051⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6500 u88 88),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u111 Z3243 111),Z7267,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4899 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1374 92),(R Z5665 u42 42),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2280,(R (R Z6753 u68 68) u88 88),Z2280,Z2280⟩,⟨Z3447,(R Z7639 u88 88),Z3447,Z3447⟩⟩,⟨⟨(R Z543 u107 107),(R Z5266 u60 60),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5867,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,(R Z6863 u68 68),Z2632,Z2632⟩,Z3719⟩,⟨⟨(R u71 Z733 71),(R (R Z5381 u26 26) u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1836,(R Z6180 u82 82),Z1836,Z1836⟩,⟨Z2842,Z7056,Z2842,Z2842⟩,(R Z4044 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4788 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5575 u50 50) u60 60),Z1082,Z1082⟩,⟨Z2049,Z6612,Z2049,Z2049⟩,⟨(R u126 Z3304 126),Z7370,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4973 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5736 u60 60),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u111 Z2334 111),(R Z6774 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3503,(R Z7719 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5301 u50 50) u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),(R (R u58 Z5957 58) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6905,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3764⟩,⟨⟨Z774,(R (R Z5407 u26 26) u50 50),Z774,Z774⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,⟨Z2875,Z7111,Z2875,Z2875⟩,Z4252⟩⟩,⟨⟨⟨Z262,Z4825,Z262,Z262⟩,⟨(R u7 Z1145 7),Z5597,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2079,Z6688,Z2079,Z2079⟩,⟨Z3341,Z7470,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R Z5040 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u94 94),(R (R Z5784 u42 42) u60 60),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,(R (R Z6798 u68 68) u82 82),Z2454,Z2454⟩,⟨Z3591,Z7804,Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z5328 u26 26),Z635,Z635⟩,⟨Z1756,(R Z6012 u68 68),Z1756,Z1756⟩,⟨Z2749,Z6938,Z2749,Z2749⟩,Z3830⟩,⟨⟨Z805,Z5427,Z805,Z805⟩,⟨Z1923,Z6324,Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R Z7189 u83 83),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z810,Z5435,Z810,Z810⟩,⟨Z1937,Z6336,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z7197,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z284,(R Z4839 u42 42),Z284,Z284⟩,⟨(R u71 Z1171 71),(R Z5612 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z6716 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z7505 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z472,(R Z5052 u60 60),Z472,Z472⟩,⟨Z1556,(R (R Z5800 u60 60) u107 107),Z1556,Z1556⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6810 u68 68) u83 83),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3611,Z7823,Z3611,Z3611⟩⟩,⟨⟨Z649,(R (R Z5342 u26 26) u42 42),Z649,Z649⟩,⟨Z1761,(R u58 Z6041 58),Z1761,Z1761⟩,⟨Z2766,(R Z6954 u82 82),Z2766,Z2766⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),Z5499,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u110 110),(R Z6432 u83 83),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7234,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4881 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5645 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2212 u41 41) u47 47) u59 59),(R Z6739 u68 68),(R (R (R Z2212 u41 41) u47 47) u59 59),(R (R (R Z2212 u41 41) u47 47) u59 59)⟩,⟨Z3415,(R Z7598 u83 83),Z3415,Z3415⟩⟩,⟨⟨Z492,Z5222,Z492,Z492⟩,⟨Z1595,(R Z5850 u60 60),Z1595,Z1595⟩,⟨(R u121 Z2544 121),(R Z6848 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5367 u26 26) u50 50),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1817 u107 107),Z6124,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z7018,Z2825,Z2825⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4742 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,Z5531,Z1062,Z1062⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6516 u88 88),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3255,Z7278,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z333 71),Z4932,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5699,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2286,(R Z6759 u68 68),Z2286,Z2286⟩,⟨Z3470,Z7667,Z3470,Z3470⟩⟩,⟨⟨Z548,(R (R Z5275 u42 42) u60 60),Z548,Z548⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5872 u60 60),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u116 Z2644 116),(R Z6870 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3735⟩,⟨⟨(R u71 Z745 71),(R (R Z5389 u26 26) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1846,Z6204,Z1846,Z1846⟩,⟨Z2854,Z7064,Z2854,Z2854⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4794 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5581,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2058,Z6636,Z2058,Z2058⟩,⟨Z3318,(R Z7407 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z387,Z4991,Z387,Z387⟩,⟨Z1447,(R Z5752 u60 60),Z1447,Z1447⟩,⟨(R u111 Z2431 111),(R Z6781 u68 68),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3524,Z7772,Z3524,Z3524⟩⟩,⟨⟨(R u92 Z591 92),Z5307,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R Z1734 u42 42),(R Z5972 u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6912,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3805⟩,⟨⟨Z783,(R (R Z5413 u26 26) u60 60),Z783,Z783⟩,⟨Z1900,Z6272,Z1900,Z1900⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7147,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4308 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4486,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5441 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z6368 u82 82),Z1951,Z1951⟩,⟨(R u121 Z3045 121),(R (R Z7204 u82 82) u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z289,(R Z4847 u60 60),Z289,Z289⟩,⟨Z1197,(R (R Z5623 u60 60) u107 107),Z1197,Z1197⟩,⟨(R Z2131 u107 107),(R (R Z6720 u68 68) u88 88),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,(R (R Z7518 u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z479,(R Z5196 u26 26),Z479,Z479⟩,⟨Z1569,(R (R Z5816 u60 60) u107 107),Z1569,Z1569⟩,⟨(R u111 Z2488 111),(R (R Z6818 u68 68) u88 88),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3616,Z7845,Z3616,Z3616⟩⟩,⟨⟨Z653,(R Z5349 u26 26),Z653,Z653⟩,⟨Z1767,Z6056,Z1767,Z1767⟩,⟨Z2771,(R Z6966 u83 83),Z2771,Z2771⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4695,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5505,Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z6460,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R Z7247 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4888,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1317 92),Z5649,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2249,(R Z6743 u68 68),Z2249,Z2249⟩,⟨Z3425,(R Z7612 u83 83),Z3425,Z3425⟩⟩,⟨⟨Z500,Z5234,Z500,Z500⟩,⟨Z1603,(R (R Z5858 u50 50) u60 60),Z1603,Z1603⟩,⟨(R u121 Z2551 121),(R Z6852 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3670⟩,⟨⟨Z705,(R (R (R Z5373 u26 26) u42 42) u107 107),Z705,Z705⟩,⟨Z1822,Z6144,Z1822,Z1822⟩,⟨Z2829,Z7037,Z2829,Z2829⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4749 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z5550 u42 42),Z1072,Z1072⟩,⟨Z2035,Z6580,Z2035,Z2035⟩,⟨(R u126 Z3291 126),Z7295,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4943 u26 26) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5707 u60 60),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2293 u107 107),(R (R Z6766 u68 68) u83 83),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3488,(R Z7701 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z555,Z5287,Z555,Z555⟩,⟨(R u1 Z1672 1),(R (R u58 Z5902 58) u83 83),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),Z6884,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3756⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5395 u26 26) u60 60),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u116 Z1858 116),Z6216,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2864,Z7074,Z2864,Z2864⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4799,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5585,Z1129,Z1129⟩,⟨Z2070,Z6652,Z2070,Z2070⟩,⟨Z3322,(R Z7440 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),Z5007,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5766 u42 42) u60 60),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2443 111),(R Z6786 u68 68),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3547,Z7783,Z3547,Z3547⟩⟩,⟨⟨Z615,Z5311,Z615,Z615⟩,⟨Z1746,(R (R Z5988 u68 68) u88 88),Z1746,Z1746⟩,⟨Z2719,Z6920,Z2719,Z2719⟩,Z3821⟩,⟨⟨Z794,(R (R Z5417 u26 26) u60 60),Z794,Z794⟩,⟨Z1909,(R Z6296 u82 82),Z1909,Z1909⟩,⟨(R u116 Z2909 116),Z7154,(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4542,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5471 u42 42) u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1957,(R Z6384 u82 82),Z1957,Z1957⟩,⟨(R u121 Z3057 121),(R Z7218 u83 83),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z293,(R Z4857 u60 60),Z293,Z293⟩,⟨(R Z1205 u20 20),Z5631,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,(R Z6726 u68 68),Z2177,Z2177⟩,⟨Z3382,(R Z7542 u82 82),Z3382,Z3382⟩⟩,⟨⟨Z484,(R Z5207 u26 26),Z484,Z484⟩,⟨Z1581,Z5828,Z1581,Z1581⟩,⟨Z2498,(R Z6825 u68 68),Z2498,Z2498⟩,Z3620⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5353 u26 26) u42 42),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1773,Z6072,Z1773,Z1773⟩,⟨(R u126 Z2807 126),(R Z6985 u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5511 u42 42),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z7261,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4892 u50 50) u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5658,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R Z6750 u68 68) u82 82),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3441,(R Z7623 u83 83),Z3441,Z3441⟩⟩,⟨⟨Z515,(R Z5256 u60 60),Z515,Z515⟩,⟨Z1614,(R Z5864 u60 60),Z1614,Z1614⟩,⟨(R u116 Z2598 116),(R Z6858 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R (R Z5378 u26 26) u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,Z6172,Z1829,Z1829⟩,⟨Z2836,Z7046,Z2836,Z2836⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4782 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5562,Z1076,Z1076⟩,⟨Z2044,(R u58 Z6597 58),Z2044,Z2044⟩,⟨(R u126 Z3301 126),Z7303,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4951 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5723 u60 60) u107 107),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61),(R Z6771 u68 68),(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61)⟩,⟨Z3498,(R Z7713 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z564,Z5295,Z564,Z564⟩,⟨(R u65 Z1695 65),(R u58 Z5930 58),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6897,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3761⟩,⟨⟨Z770,(R (R Z5404 u26 26) u50 50),Z770,Z770⟩,⟨Z1873,Z6236,Z1873,Z1873⟩,⟨Z2872,(R Z7090 u82 82),Z2872,Z2872⟩,Z4240⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4813,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5590,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z6672,Z2076,Z2076⟩,⟨Z3333,Z7463,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),Z5031,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1487,Z1487⟩,⟨(R u111 Z2451 111),(R Z6792 u68 68),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3575,Z7798,Z3575,Z3575⟩⟩,⟨⟨Z625,(R Z5323 u26 26),Z625,Z625⟩,⟨Z1752,(R Z6004 u68 68),Z1752,Z1752⟩,⟨(R (R Z2743 u54 54) u61 61),Z6928,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3827⟩,⟨⟨Z800,Z5423,Z800,Z800⟩,⟨Z1920,(R u58 Z6313 58),Z1920,Z1920⟩,⟨(R Z2928 u88 88),Z7181,(R Z2928 u88 88),(R Z2928 u88 88)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4602 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z890 u20 20) u26 26) u50 50),(R Z5492 u60 60),(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z1969,(R Z6416 u83 83),Z1969,Z1969⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z7227 u88 88),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨Z297,(R (R Z4866 u42 42) u60 60),Z297,Z297⟩,⟨(R u121 Z1270 121),(R (R Z5641 u50 50) u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6733 u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3388,(R (R Z7579 u83 83) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z488,Z5218,Z488,Z488⟩,⟨Z1588,Z5834,Z1588,Z1588⟩,⟨(R u121 Z2535 121),(R (R Z6833 u68 68) u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨Z680,(R Z5358 u26 26),Z680,Z680⟩,⟨(R Z1813 u107 107),Z6084,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2815 126),Z7009,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4727,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z5516,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R (R u58 Z6501 58) u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3244,Z7268,Z3244,Z3244⟩⟩,⟨⟨(R u71 Z329 71),(R Z4901 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1393 u83 83),(R (R Z5670 u42 42) u60 60),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2281,(R Z6755 u68 68),Z2281,Z2281⟩,⟨Z3451,Z7656,Z3451,Z3451⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z5268 u42 42) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5868 u60 60),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z6864 u68 68),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,Z3721⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5384 u26 26) u50 50) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1839 u52 52),(R Z6184 u83 83),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2848,Z7059,Z2848,Z2848⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4789 u26 26) u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5576 u50 50),Z1088,Z1088⟩,⟨Z2052,(R u58 Z6625 58),Z2052,Z2052⟩,⟨(R u126 Z3305 126),Z7377,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4978,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5738 u50 50),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u111 Z2336 111),(R Z6775 u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3505,(R Z7723 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z573,Z5303,Z573,Z573⟩,⟨(R u65 Z1703 65),(R Z5960 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6906 u88 88),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3784⟩,⟨⟨Z777,(R Z5409 u26 26),Z777,Z777⟩,⟨Z1893,(R Z6252 u88 88),Z1893,Z1893⟩,⟨Z2876,(R Z7123 u88 88),Z2876,Z2876⟩,(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨⟨Z267,(R Z4832 u50 50),Z267,Z267⟩,⟨(R u7 Z1146 7),Z5603,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z6700,Z2080,Z2080⟩,⟨Z3351,Z7474,Z3351,Z3351⟩⟩,⟨⟨Z440,Z5041,Z440,Z440⟩,⟨(R Z1497 u94 94),(R (R Z5786 u42 42) u60 60),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6799 u68 68) u82 82),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3593,Z7808,Z3593,Z3593⟩⟩,⟨⟨Z638,(R (R Z5334 u26 26) u50 50),Z638,Z638⟩,⟨Z1757,(R (R u58 Z6013 58) u68 68),Z1757,Z1757⟩,⟨Z2755,Z6939,Z2755,Z2755⟩,Z3831⟩,⟨⟨Z806,(R Z5429 u60 60),Z806,Z806⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7191 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4430 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28425 ok28425)
