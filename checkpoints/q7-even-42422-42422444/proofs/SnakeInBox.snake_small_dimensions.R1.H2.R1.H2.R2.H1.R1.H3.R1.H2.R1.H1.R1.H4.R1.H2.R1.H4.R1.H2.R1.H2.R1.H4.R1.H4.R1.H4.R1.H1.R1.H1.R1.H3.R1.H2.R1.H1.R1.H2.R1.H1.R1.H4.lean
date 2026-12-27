import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568201642008) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 1026930679088742464) (lf 15100813465) (lf 15100813465)) (node (lf 125908377247941) (lf 87970862596116) (lf 125908377247941) (lf 125908377247941)) (lf 108203214782563847118798886)) (node (node (lf 7379382255801213173892) (lf 981894678989979720) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733513) (lf 117661971955796) (lf 15637733513) (lf 15637733513)) (node (lf 113813212455107) (lf 108862657576996) (lf 113813212455107) (lf 113813212455107)) (lf 2007219)) (node (node (lf 10134659219) (lf 8486322012608304431128) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 16442785800) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 108864805060676) (lf 14430150867) (lf 14430150867)) (lf 3482023)) (node (node (lf 88520954912905) (lf 1026920782678638644) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956079) (lf 828750301493461000) (lf 69823350956079) (lf 69823350956079)) (lf 69825498701911) (lf 3522881))) (node (node (node (lf 1335431) (lf 100067101958198) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1035953271506518080) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 96767089967126) (lf 56630687883331) (lf 56630687883331)) (lf 9076870067985174806694)) (node (node (lf 11610988677) (lf 981901276059746388) (lf 11610988677) (lf 11610988677)) (node (lf 1044936280432214152) (lf 136353669906516) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 990904631520952460) (lf 108862791794726) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147447)) (node (node (lf 117108257235091) (lf 8265105198911463276568) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296204436) (lf 1103486373048336416) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 8781650087062056714310) (lf 121510330671253) (lf 121510330671253)) (lf 3326223)) (node (node (lf 1269907) (lf 117659824472116) (lf 1269907) (lf 1269907)) (node (lf 1441187619047604256) (lf 104462731952136) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8265145767599913156766) (lf 3539285))) (node (node (node (lf 2483200005) (lf 1035926879402246196) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 1026940575230410824) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 122055857782806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999)) (node (node (lf 1433735) (lf 119855828156506) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1117010363788755030) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 12752191550) (lf 16040730831) (lf 16040730831)) (lf 25233924214)) (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 1103509463866605616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122609976533143) (lf 3277089)) (node (node (lf 2214846487) (lf 12080627764) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 8560226073697495678984) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 123709890896033) (lf 3309923))) (node (node (node (lf 319495) (lf 12214951990) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 14362968150) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 855785095008075808) (lf 128107132035271) (lf 128107132035271)) (lf 7449944113)) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 4362477615) (lf 136354475212896) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 1044949475108126800) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884563640414)) (node (node (lf 7896026202252887867526) (lf 14228488276) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614280857) (lf 16443490398) (lf 136901614280857) (lf 136901614280857)) (lf 999920078253867210) (lf 3309873)) (node (node (lf 14966579351) (lf 8265105215404137693238) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 7453250294686092181516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108474425541) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 900803497418096664) (lf 548875) (lf 548875)) (node (lf 123708011454617) (lf 125358017347648) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 107762072190996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407277777063)) (node (node (lf 352267) (lf 1117002667811340360) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 119860995244116) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 891813892429758502) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859795)) (node (node (lf 10403111059) (lf 1026926278357811224) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1103464382010146836) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 114362363281476) (lf 14698602707) (lf 14698602707)) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 1026926280236859444) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575607) (lf 828753600028393480) (lf 12953575607) (lf 12953575607)) (lf 69825364451407) (lf 3162439))) (node (node (node (lf 1597579) (lf 117659288002646) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1035933475868033088) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 12349259798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121032777)) (node (node (lf 7527046280383705464964) (lf 1117009264881107028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 9150566962934502342742) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 12349423658) (lf 5436465223) (lf 5436465223)) (lf 7986798679)) (node (node (lf 10268876933) (lf 963853891597418520) (lf 10268876933) (lf 10268876933)) (node (lf 65424633159703) (lf 1103489671851704356) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 127557308317776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927)) (node (node (lf 10805797013) (lf 119858847760436) (lf 10805797013) (lf 10805797013)) (node (lf 141300197744825) (lf 7674728314962298044424) (lf 141300197744825) (lf 141300197744825)) (lf 1004422578034032798) (lf 3359067))) (node (node (node (lf 10000343173) (lf 12080734260) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 1035953272043389000) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 882806692369694746) (lf 40136939708425) (lf 40136939708425)) (lf 8523735119)) (node (node (lf 1695919) (lf 1117015861950873696) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1035953273251348570) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 13154844740) (lf 14966972615) (lf 14966972615)) (lf 136905775456441)) (node (node (lf 84022336846697872777953286) (lf 900818893063913524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 1103509464806129726) (lf 101717107974297) (lf 101717107974297)) (lf 1108003719927611542) (lf 3309861)) (node (node (lf 4228112411) (lf 918844287360761910) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8560289124092278980616) (lf 5033746499) (lf 5033746499)) (lf 1153045214564941984) (lf 3457393))) (node (node (node (lf 1368199) (lf 112163072041024) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 15034056800) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 999900283084193824) (lf 114912455598217) (lf 114912455598217)) (lf 663601)) (node (node (lf 11879456905) (lf 1032203) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 126459139047526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 1071984267011932264) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249018081)) (node (node (lf 18143619768341) (lf 117659287928918) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622809) (lf 1103512765488545886) (lf 16711622809) (lf 16711622809)) (lf 14832853205) (lf 3506485)) (node (node (lf 35736342700049) (lf 8486484158687564480566) (lf 35736342700049) (lf 35736342700049)) (node (lf 112713432342723) (lf 1071957875780075532) (lf 112713432342723) (lf 112713432342723)) (lf 1099005867797004452) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868290710913048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 116561118134336) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 127553281785876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 127008828350631)) (node (node (lf 1400971) (lf 15302492295) (lf 1400971) (lf 1400971)) (node (lf 15637881009) (lf 1008922873220038740) (lf 15637881009) (lf 15637881009)) (node (lf 981897982089117834) (lf 1044936279760633894) (lf 981897982089117834) (lf 981897982089117834)) (lf 2040053)) (node (node (lf 7748434236364146507923) (lf 1026930676404387864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1103473178237517846) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 127556503011396) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 828750302635278472) (lf 9150485879449511854132) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115691372703) (lf 882806691161735176) (lf 106115691372703) (lf 106115691372703)) (lf 105784551419033653416149022) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 1409163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 160531180961796) (lf 9150539933640156676168) (lf 160531180961796) (lf 160531180961796)) (node (lf 127008023060679) (lf 7305766419586253045782) (lf 127008023060679) (lf 127008023060679)) (lf 136904835915977)) (node (node (lf 1187975) (lf 125358687969366) (lf 1187975) (lf 1187975)) (node (lf 96768634470564) (lf 1035953272982913110) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 1044936280431722544) (lf 6375989323) (lf 6375989323)) (lf 16712130743)) (node (node (lf 117108257235077) (lf 981868290106933272) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 1103490771497566246) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 127558247841886) (lf 52232641372183) (lf 52232641372183)) (lf 3408153)) (node (node (lf 14832378005) (lf 1008905281033994292) (lf 14832378005) (lf 14832378005)) (node (lf 106115288670369) (lf 7674737322161552801800) (lf 106115288670369) (lf 106115288670369)) (lf 193520556818464) (lf 3318163))) (node (node (node (lf 13221601413) (lf 112162400952374) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 7674728324857902694426) (lf 57729796874309) (lf 57729796874309)) (lf 131407076245678)) (node (node (lf 3288473613) (lf 1867783) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 13289062470) (lf 1712209) (lf 1712209)) (lf 1153058410315284664)) (node (node (lf 100615582834835) (lf 1035927981396901942) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 1103496271203270726) (lf 136902151184567) (lf 136902151184567)) (lf 52232909840411) (lf 3260711)) (node (node (lf 10805829787) (lf 954875283403079734) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 6272586616372495335436) (lf 13624713411) (lf 13624713411)) (lf 6913024067) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 1035933476472012864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 136354744336504) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 108862389141536) (lf 936859236700815496) (lf 936859236700815496)) (lf 974899)) (node (node (lf 14027202705) (lf 11543969816) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 136354877866086) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 8560181067388035842110) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162371)) (node (node (lf 1261025489527685140) (lf 126459139424358) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12013887643) (lf 81372987424776) (lf 12013887643) (lf 12013887643)) (lf 15101305037) (lf 3244351)) (node (node (lf 10625612834976808763408) (lf 123157516910646) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840311491) (lf 8191264172823892541452) (lf 125907840311491) (lf 125907840311491)) (lf 1892455) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1026940574693539904) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 90170020102166) (lf 56629748359235) (lf 56629748359235)) (lf 9076870068535266394278)) (node (node (lf 1206973497100812292) (lf 136353133158520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044936280432230564) (lf 125358553677908) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 121510062301381) (lf 8191210143922015158310) (lf 121510062301381) (lf 121510062301381)) (lf 2023543)) (node (node (lf 46732801122309) (lf 1035940074682630168) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 16442900502) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681647124) (lf 8781587036667273412678) (lf 186922681647124) (lf 186922681647124)) (lf 3211535)) (node (node (lf 10404368998033136959498) (lf 116560312827956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 12349145096) (lf 1581121) (lf 1581121)) (lf 123710025195727) (lf 3375445))) (node (node (node (lf 4630585349) (lf 900818890580885556) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 1026938376207122504) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 107762206408726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16712016101)) (node (node (lf 1302667) (lf 117656804900950) (lf 1302667) (lf 1302667)) (node (lf 96768634421388) (lf 126458199326806) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 122057602613296) (lf 7449862223) (lf 7449862223)) (lf 1117028512710705334)) (node (node (lf 14295670933) (lf 1008889887871205400) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 1103489672657010736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12618104419007622332438) (lf 3244315)) (node (node (lf 120956615032972) (lf 126455917625396) (lf 120956615032972) (lf 120956615032972)) (node (lf 869299194036617376) (lf 111059801817096) (lf 869299194036617376) (lf 869299194036617376)) (lf 123710025212113) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 981884783385329718) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 1035944476218802260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532530700077023300) (lf 828753601639006240) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 909417)) (node (node (lf 5435957257) (lf 136354743771256) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 15302656096) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 936859785516154954) (lf 53331750363153) (lf 53331750363153)) (lf 2105565)) (node (node (lf 118209782145171) (lf 13423181896) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 1103512763877933126) (lf 12953526453) (lf 12953526453)) (lf 12765570287405265141786) (lf 3178801)) (node (node (lf 10671579287) (lf 1026937275487518774) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 7453178237092054122508) (lf 14161600707) (lf 14161600707)) (lf 15369789603) (lf 3449251))) (node (node (node (lf 10268778629) (lf 105562176995392) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 1671294) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249731208) (lf 127554087092256) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1666396739890462770)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 1103472077786349576) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 127556100358206) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 101715094462613) (lf 15436447846) (lf 101715094462613) (lf 101715094462613)) (node (lf 11946770586) (lf 7231817306008113594376) (lf 11946770586) (lf 11946770586)) (lf 1810637) (lf 3375425)) (node (node (lf 12953329823) (lf 126456051843126) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342661) (lf 127552744914956) (lf 112713432342661) (lf 112713432342661)) (lf 56631493189671) (lf 117656804573195))))) (node (node (node (node (node (lf 155653) (lf 810731504870522904) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 109964048269376) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289221) (lf 91269397528596) (lf 117111747289221) (lf 117111747289221)) (lf 108203214782563847118569510)) (node (node (lf 1138699) (lf 125357748445256) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 9150548947436481200212) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 114360215797796) (lf 120410416455883) (lf 120410416455883)) (lf 2023651)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 1103509461182251016) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 8560181070686570725444) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 101715631349909) (lf 8486322028001467220020) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956063) (lf 87970057289736) (lf 69823350956063) (lf 69823350956063)) (lf 69825498701903) (lf 3547567))) (node (node (node (lf 1597575) (lf 109962706608200) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 15302393920) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 855785094336987158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1908841)) (node (node (lf 13758472325) (lf 1008922873824018516) (lf 13758472325) (lf 13758472325)) (node (lf 1342097980609806346) (lf 14228111444) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989720716) (lf 114360350015526) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523800679)) (node (node (lf 12147925139) (lf 1026938372985896984) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 16442982432) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 8560226109981379395658) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227925)) (node (node (lf 14698111123) (lf 9150548929844295155764) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 8191210127429340741640) (lf 175926222913568) (lf 175926222913568)) (lf 1008928926708973726) (lf 3359063))) (node (node (node (lf 4630683653) (lf 12080021511) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 981894678385999944) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 127553416003606) (lf 1646665) (lf 1646665)) (lf 8523735143)) (node (node (lf 1695879) (lf 125359359058016) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1026943874973302874) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1044939579503476798) (lf 13893198023) (lf 13893198023)) (lf 25233924200)) (node (node (lf 30238650343447) (lf 9150620972045170425880) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 1103512762401538096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108007568553951430) (lf 3178789)) (node (node (lf 4228128799) (lf 1026926280371077174) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 122054918258696) (lf 4765294659) (lf 4765294659)) (lf 141302345375905) (lf 3424615))) (node (node (node (lf 581639) (lf 1116992772206690358) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 117661435412566) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 891813892027105312) (lf 114912455614601) (lf 114912455614601)) (lf 7449747505)) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 10805715085) (lf 10805715085)) (node (lf 4362477585) (lf 1117015861346893920) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 14899675230) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884563640382)) (node (node (lf 7896026205551489900678) (lf 125358688272470) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 16443572328) (lf 12953526425) (lf 12953526425)) (lf 999920078253867162) (lf 3375413)) (node (node (lf 14966841503) (lf 1026938374999162934) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 93467883945996) (lf 1613893) (lf 1613893)) (lf 125909316706469) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 112160387686424) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 13691781184) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7822338331541218279556) (lf 108861583835156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135805324288199)) (node (node (lf 614411) (lf 109960223506504) (lf 614411) (lf 614411)) (node (lf 15637880997) (lf 981901275455766612) (lf 15637880997) (lf 15637880997)) (node (lf 927853687049044106) (lf 936849888703545382) (lf 927853687049044106) (lf 927853687049044106)) (lf 1859763)) (node (node (lf 12013723795) (lf 8486367048604578218008) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 1103486372243030036) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 8191291225207982391364) (lf 14430134467) (lf 14430134467)) (lf 3227913)) (node (node (lf 720660063086346376) (lf 105565196386356) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953575599) (lf 91268592222216) (lf 12953575599) (lf 12953575599)) (lf 69825364451359) (lf 3227975))) (node (node (node (lf 1335443) (lf 119858311258202) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 954875284611039304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 999900282413105174) (lf 118210990497987) (lf 118210990497987)) (lf 136904835916005)) (node (node (lf 647215) (lf 116557293273172) (lf 647215) (lf 647215)) (node (lf 783720904639398026) (lf 1026943874704867414) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 936849889374634032) (lf 6376005711) (lf 6376005711)) (lf 7986667575)) (node (node (lf 12147957909) (lf 8265123213309972791320) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503578662) (lf 16443015204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653250196) (lf 130855843250256) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277079)) (node (node (lf 10805797005) (lf 981883683269722164) (lf 10805797005) (lf 10805797005)) (node (lf 106115691323553) (lf 107761266884616) (lf 106115691323553) (lf 106115691323553)) (lf 1843297) (lf 3391835))) (node (node (node (lf 13221568645) (lf 1116991672695062580) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 15302459464) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 891813891624452122) (lf 57729796874311) (lf 57729796874311)) (lf 8523735087)) (node (node (lf 7600842271574581133446) (lf 123154363039840) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 15302606938) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 999906881764573252) (lf 16040714439) (lf 16040714439)) (lf 141303956185273)) (node (node (lf 84023517438318590189256710) (lf 12081004596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614297269) (lf 1103490773510832196) (lf 136901614297269) (lf 136901614297269)) (lf 1108007568553853078) (lf 3162407)) (node (node (lf 4228112407) (lf 7822320307239519846454) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 8781695088973470040072) (lf 5570617411) (lf 5570617411)) (lf 1153045214564843680) (lf 3482023))) (node (node (node (lf 1630343) (lf 954868683179196480) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 123158993551456) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 1044936279357980704) (lf 128106595131529) (lf 128106595131529)) (lf 7047094321)) (node (node (lf 14026940553) (lf 136348502573176) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 16644866168) (lf 12953460909) (lf 12953460909)) (node (lf 8265082710607389065360) (lf 7674737351848366751806) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249018049)) (node (node (lf 13745439023113) (lf 14631141466) (lf 13745439023113) (lf 13745439023113)) (node (lf 9150449853405433594008) (lf 1103512766159634536) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14832853197) (lf 3522869)) (node (node (lf 53328528744465) (lf 981884782781349942) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111478853827) (lf 7453340366678639755276) (lf 117111478853827) (lf 117111478853827)) (lf 9003056068993060733092) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1008889888475185176) (lf 1106053) (lf 1106053)) (node (lf 6644080675) (lf 1026938375670251584) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172896167501956) (lf 8781695095570539806740) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143297191)) (node (node (lf 1663115) (lf 126457528508518) (lf 1663115) (lf 1663115)) (node (lf 15637815433) (lf 1035953272848695380) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082885) (lf 1071957877524906022) (lf 114912724082885) (lf 114912724082885)) (lf 2007269)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 1103486372377247766) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 8560289157077627813956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195149)) (node (node (lf 828750302635262088) (lf 900818889976905780) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292335) (lf 891813890416492552) (lf 12819292335) (lf 12819292335)) (lf 105785658228184424395685918) (lf 3457353))) (node (node (node (lf 872488965) (lf 136350985674872) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 954873080621727816) (lf 11611185315) (lf 11611185315)) (node (lf 118211393151171) (lf 104463671476246) (lf 118211393151171) (lf 118211393151171)) (lf 16712016103)) (node (node (lf 1302673) (lf 1035945571099918422) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 15302574166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 107763951239216) (lf 7449731147) (lf 7449731147)) (lf 16577781975)) (node (node (lf 117110136316053) (lf 1026943870544117784) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091735) (lf 16443031590) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 130856782774366) (lf 65426780905495) (lf 65426780905495)) (lf 3424537)) (node (node (lf 87971266199692) (lf 1035953270701211700) (lf 87971266199692) (lf 87971266199692)) (node (lf 141300197695665) (lf 108860778528776) (lf 141300197695665) (lf 141300197695665)) (lf 1585320401457250336) (lf 3342687))) (node (node (node (lf 11074183301) (lf 954863185621057590) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 136352864600136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 8560172040397571784730) (lf 44535120437257) (lf 44535120437257)) (lf 16040706222)) (node (node (lf 5435957261) (lf 1867911) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 14630764634) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 999907981276201030) (lf 5436465225) (lf 5436465225)) (lf 1121531563521933496)) (node (node (lf 118207768879251) (lf 12215222326) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 16443293766) (lf 12416639129) (lf 12416639129)) (lf 1558297154224275530) (lf 3309863)) (node (node (lf 10805829783) (lf 125358017265718) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 828747003226963980) (lf 14161584323) (lf 14161584323)) (lf 1594330349826490402) (lf 3375481))) (node (node (node (lf 79791760533807327459983364) (lf 12886007872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 15302492286) (lf 11208532105) (lf 11208532105)) (node (lf 8560226109437932765320) (lf 8191246169420499304480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 1116987275789402136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1117019159881777254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 8781541996272953114686) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 1867948) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12752142506) (lf 828744803935240200) (lf 12752142506) (lf 12752142506)) (lf 1843421) (lf 3277119)) (node (node (lf 10625756950164884619280) (lf 1035953270835429430) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182403) (lf 8781559983183671934988) (lf 125908377182403) (lf 125908377182403)) (lf 61029942616135) (lf 83571943604235)))) (node (node (node (node (lf 1597573) (lf 1116976279532273688) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 828753600967917590) (lf 47834058006599) (lf 47834058006599)) (lf 8781695141208057757862)) (node (node (lf 147335430619140) (lf 136353133035531) (lf 147335430619140) (lf 147335430619140)) (node (lf 1044931881714614408) (lf 126458065109076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724033677) (lf 8560145025396877279270) (lf 114912724033677) (lf 114912724033677)) (lf 8523817079)) (node (node (lf 10182836929063844724740) (lf 13691453464) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 1103503964563554326) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531270608053633044) (lf 122059079008326) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 10671579283) (lf 8043744285419708792884) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 999900281473581064) (lf 35738356162593) (lf 35738356162593)) (lf 122610245099727) (lf 3391829))) (node (node (node (lf 1409392645) (lf 954862086109429812) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 117661166649416) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 108861718052886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481)) (node (node (lf 1433739) (lf 117656200593419) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1035945570495938646) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 127555160834096) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 7822230218758660702340) (lf 1035953268822163480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 1103490772168654896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12618104422856248573974) (lf 3293467)) (node (node (lf 120957017686156) (lf 9150620987438333214772) (lf 120957017686156) (lf 120957017686156)) (node (lf 1153027620231119024) (lf 8560199052099731406856) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 141302345490641) (lf 3490145))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 14228750420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532530700077006856) (lf 91270202834976) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 909393)) (node (node (lf 3288604689) (lf 136354743648267) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1117018066946818144) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 13557497930) (lf 5436416017) (lf 5436416017)) (lf 2007261)) (node (node (lf 118209782210711) (lf 1671340) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184565) (lf 16443326538) (lf 136902151184565) (lf 136902151184565)) (lf 122610245066955) (lf 3211569)) (node (node (lf 12819095707) (lf 8486457137089800208438) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8191048000041778364428) (lf 15235342531) (lf 15235342531)) (lf 15504007363) (lf 3473785))) (node (node (node (lf 13490004101) (lf 112163608911944) (lf 13490004101) (lf 13490004101)) (node (lf 15637815463) (lf 8043744303011894837332) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 130852622024736) (lf 1663051) (lf 1663051)) (lf 2023669)) (node (node (lf 1812127763) (lf 7896026202248525037592) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 1103473177297993736) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 130854635290686) (lf 5704933443) (lf 5704933443)) (lf 3293443)) (node (node (lf 88520954929289) (lf 16644407416) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 7674539163777948139528) (lf 1564735) (lf 1564735)) (lf 1826911) (lf 3408193)) (node (node (lf 15100813471) (lf 1035927978309894198) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 828744804740546580) (lf 125908377215173) (lf 125908377215173)) (lf 61029808136231) (lf 123154362793995))))) (node (node (node (node (node (lf 286725) (lf 819738704125280280) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 9150485886046581620800) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 12349243412) (lf 125907840311429) (lf 125907840311429)) (lf 135805726957799)) (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 963886876946251860) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 122056797306916) (lf 120410282221763) (lf 120410282221763)) (lf 2023635)) (node (node (lf 12013707411) (lf 819738703521300504) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 16442818572) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 7674755369545411149892) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 101715094446217) (lf 100067638165556) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732417495893667069982) (lf 8191075019440519381000) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 52232909938767) (lf 3195205))) (node (node (node (lf 1204363) (lf 13691617415) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 125357211500608) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 891813891356016662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121032807)) (node (node (lf 112711552835717) (lf 125358553751636) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 1026940576169934934) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 122056931524646) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 14295408787) (lf 117657945423896) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 1103473179177041956) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 122059347443786) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162391)) (node (node (lf 1794203) (lf 963869284760207412) (lf 1794203) (lf 1794203)) (node (lf 106115691389105) (lf 7305793433487435923464) (lf 106115691389105) (lf 106115691389105)) (lf 1008928926708908190) (lf 3424599))) (node (node (node (lf 4630814725) (lf 12080701492) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 1026943873765343304) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 130851950936086) (lf 44535120453701) (lf 44535120453701)) (lf 7449927759)) (node (node (lf 1433759) (lf 1035951068658057312) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 909834889216999492) (lf 14966972619) (lf 14966972619)) (lf 141303956300009)) (node (node (lf 47832447000599) (lf 1035911485635477528) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 2007224) (lf 106115288719541) (lf 106115288719541)) (lf 999917328870719638) (lf 3195173)) (node (node (lf 6375612447) (lf 8486367065097252634678) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 127552476479496) (lf 5033730115) (lf 5033730115)) (lf 1153045214564942032) (lf 3457383))) (node (node (node (lf 1122439) (lf 100064618856502) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 14631403610) (lf 12282290339) (lf 12282290339)) (node (lf 128106595147913) (lf 936849888300892192) (lf 128106595147913) (lf 128106595147913)) (lf 860241)) (node (node (lf 14026940557) (lf 126452897923174) (lf 14026940557) (lf 14026940557)) (node (lf 1369129474381430800) (lf 15436906598) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556881) (lf 15570763880) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884563509310)) (node (node (lf 7896026205551422750854) (lf 1035945573582946390) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 16443621486) (lf 16711688377) (lf 16711688377)) (lf 999920078253801626) (lf 3391797)) (node (node (lf 1318945) (lf 8486466144289054965814) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 12349177868) (lf 46734143692867) (lf 46734143692867)) (lf 128108474179749) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 954846692946640920) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 112163071967296) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 114359142055956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135805324288167)) (node (node (lf 1155211) (lf 117661435486294) (lf 1155211) (lf 1155211)) (node (lf 15637717129) (lf 1026943874570649684) (lf 15637717129) (lf 15637717129)) (node (lf 981897982156300426) (lf 12349390886) (lf 981897982156300426) (lf 981897982156300426)) (lf 1728691)) (node (node (lf 14161207443) (lf 105563317338136) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1103489670777962516) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 8560226106682844512324) (lf 14430134419) (lf 14430134419)) (lf 3260681)) (node (node (lf 828750302635278484) (lf 1026930678283436084) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575583) (lf 96766150443016) (lf 12953575583) (lf 12953575583)) (lf 69825364418639) (lf 3260743))) (node (node (node (lf 1597587) (lf 15302230151) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 13691846728) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1044936278686892054) (lf 127007083520195) (lf 127007083520195)) (lf 128108608659657)) (node (node (lf 81605370723245044590002182) (lf 981902375571374166) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 9150593984532266614870) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 12349472816) (lf 7449747535) (lf 7449747535)) (lf 16712130791)) (node (node (lf 14295441557) (lf 1026940572009185304) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503578646) (lf 1103509463061299236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 8560289163674697580624) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 10403094669) (lf 1026943872423166004) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744817) (lf 8191237149027105013768) (lf 141300197744817) (lf 141300197744817)) (lf 53332689952801) (lf 3440987))) (node (node (node (lf 10000375941) (lf 98965107228724) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 1117018065336205384) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 936849887898239002) (lf 44535120453641) (lf 44535120453641)) (lf 16040902862)) (node (node (lf 1140957193) (lf 126459138850823) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 125358956331098) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1044942878038360132) (lf 16040845519) (lf 16040845519)) (lf 1153058410315284712)) (node (node (lf 84023517546408279848181766) (lf 900819992575541302) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 16443277380) (lf 12953526455) (lf 12953526455)) (lf 9076798001593970114710) (lf 3211559)) (node (node (lf 6375596055) (lf 8265042165009354391606) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 5682272791614206427148) (lf 6644359235) (lf 6644359235)) (lf 1153045214430625952) (lf 3359091))) (node (node (node (lf 1122313) (lf 963875882433953856) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 126459139686502) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035209) (lf 1071957877122252832) (lf 128107132035209) (lf 128107132035209)) (lf 1657385142991847472)) (node (node (lf 11879587985) (lf 810742501127651352) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1867902) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 108864402407486) (lf 941365585509941392) (lf 941365585509941392)) (lf 17248821441)) (node (node (lf 18143619768329) (lf 15033794656) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819259547) (lf 76974940848136) (lf 12819259547) (lf 12819259547)) (lf 1810651) (lf 3359031)) (node (node (lf 53330676293657) (lf 1026943872557383734) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 107761535320076) (lf 125907571876035) (lf 125907571876035)) (lf 1099004218327990436) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 125354527219736) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 117660629778496) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 828750302432985110) (lf 1630279) (lf 1630279)) (lf 135805189808295)) (node (node (lf 1206973497100812292) (lf 1671175) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637880969) (lf 15302557780) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082829) (lf 7305766428382346068006) (lf 114912724082829) (lf 114912724082829)) (lf 2007253)) (node (node (lf 46732801122323) (lf 9150485864056349065240) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347742228) (lf 1103490770423824406) (lf 169328347742228) (lf 169328347742228)) (node (lf 1744981) (lf 114362497499206) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 1269787) (lf 125358017249332) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 909828288926007304) (lf 12819292319) (lf 12819292319)) (lf 105785658223678075989245982) (lf 3162443))) (node (node (node (lf 1409359877) (lf 136350985551883) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 8043744296414825070664) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 8191210135125922136086) (lf 127008023044291) (lf 127008023044291)) (lf 15638257865)) (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 1117018066275729494) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 108863462883376) (lf 6375989319) (lf 6375989319)) (lf 16577781943)) (node (node (lf 12147925125) (lf 8486511163792654336024) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 1103509463195516966) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672326) (lf 130857453863016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490073)) (node (node (lf 120957017735316) (lf 15302295604) (lf 120957017735316) (lf 120957017735316)) (node (lf 141300197695649) (lf 8560181037701221892104) (lf 141300197695649) (lf 141300197695649)) (lf 1585320401457250336) (lf 3375457))) (node (node (node (lf 13221666949) (lf 954863185889493046) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 13422805064) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 114359544709146) (lf 57729259970569) (lf 57729259970569)) (lf 131407076245678)) (node (node (lf 2214731785) (lf 1867787) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1117012562812010586) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 1044943977549987910) (lf 6510223439) (lf 6510223439)) (lf 1153058410180968632)) (node (node (lf 100615985504407) (lf 900825490133680192) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 1103503967784779846) (lf 16711622839) (lf 16711622839)) (lf 1558297154224275482) (lf 3326247)) (node (node (lf 12819112095) (lf 13691699254) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 7010456379322219577356) (lf 15235326147) (lf 15235326147)) (lf 15504023779) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 12886040640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 15436709990) (lf 15637733541) (lf 15637733541)) (node (lf 1044945627757707400) (lf 114359947362336) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 811059)) (node (node (lf 1204243) (lf 918833290231054360) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 16644030584) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 114361960628286) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 136354744074360) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12752142490) (lf 82472499068936) (lf 12752142490) (lf 12752142490)) (lf 14832804045) (lf 3309887)) (node (node (lf 87046201075363972919787536) (lf 15302311990) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747322053) (lf 114358605185036) (lf 117111747322053) (lf 117111747322053)) (lf 61029942616103) (lf 100064618266635)))) (node (node (node (node (lf 1138823) (lf 83571944439832) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 1026943873228472384) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 7010510428015306260502) (lf 56630151028807) (lf 56630151028807)) (lf 9076843046387410583718)) (node (node (lf 11611021453) (lf 13691314302) (lf 11611021453) (lf 11611021453)) (node (lf 1044936279761125512) (lf 9150621005030519259220) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 990906280989769924) (lf 8781505954281794551846) (lf 990906280989769924) (lf 990906280989769924)) (lf 8121147495)) (node (node (lf 10268876947) (lf 116558433779736) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476296319124) (lf 1103503964831989786) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 186922681532436) (lf 127556637229126) (lf 186922681532436) (lf 186922681532436)) (lf 3260687)) (node (node (lf 1302683) (lf 8265105214304626065460) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 1044936277747367944) (lf 175926223028272) (lf 175926223028272)) (lf 122610245099679) (lf 3424597))) (node (node (node (lf 2483134469) (lf 963869285364187188) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 963880279876485192) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 8191246163922941165590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712016073)) (node (node (lf 1695883) (lf 1035947770123173978) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 130853695766576) (lf 14027448519) (lf 14027448519)) (lf 206716307161192)) (node (node (lf 1237015) (lf 15302066200) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 16443113520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 103367511432038389123694614) (lf 3178785)) (node (node (lf 1302559) (lf 1035926878798266420) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 114358336749576) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 123710025113761) (lf 3514795))) (node (node (node (lf 73735) (lf 125356540485686) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 125358688534614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 8191102054232423186464) (lf 114912455614661) (lf 114912455614661)) (lf 909361)) (node (node (lf 5436088337) (lf 15301853191) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 125359358984288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 13960151120) (lf 114912858317001) (lf 114912858317001)) (lf 17181868252)) (node (node (lf 6715326495144419672198) (lf 963886880033259604) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 1103509465611436106) (lf 12416622745) (lf 12416622745)) (lf 122610245001371) (lf 3244337)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8781343810401557757964) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 3506553))) (node (node (node (lf 13490069641) (lf 954873081225707592) (lf 13490069641) (lf 13490069641)) (node (lf 12416508041) (lf 8265105231896812109908) (lf 12416508041) (lf 12416508041)) (node (lf 12175256455500754599946) (lf 12349374500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007267)) (node (node (lf 3422740499) (lf 8264961083723387158552) (lf 3422740499) (lf 3422740499)) (node (lf 1482931) (lf 1103486371437723656) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 8781695118660283990078) (lf 5704933395) (lf 5704933395)) (lf 3318163)) (node (node (lf 101715631349911) (lf 1409150) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211759) (lf 84671522357256) (lf 35738356211759) (lf 35738356211759)) (lf 53332690034775) (lf 3440961)) (node (node (lf 10805780625) (lf 12214845494) (lf 10805780625) (lf 10805780625)) (node (lf 117111478853765) (lf 82473304375316) (lf 117111478853765) (lf 117111478853765)) (lf 65427854647335) (lf 136348502523915))))) (node (node (node (node (node (lf 548869) (lf 864774700399067160) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 900825487046672448) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182341) (lf 104463537258516) (lf 125908377182341) (lf 125908377182341)) (lf 131407277777095)) (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 15637815461) (lf 8265123246295321624660) (lf 15637815461) (lf 15637815461)) (node (lf 120410416439491) (lf 127554355527716) (lf 120410416439491) (lf 120410416439491)) (lf 2023603)) (node (node (lf 14161191059) (lf 8265006119719660945432) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1103509461450686476) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8560199085085080240196) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 101715631349897) (lf 819754096684089396) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732696719070564040734) (lf 90169080578056) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69825364451415) (lf 3227973))) (node (node (node (lf 1335435) (lf 116559776374868) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 126456722931776) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 936849887629803542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7047274569)) (node (node (lf 13758734477) (lf 1035944471588290644) (lf 13758734477) (lf 13758734477)) (node (lf 11611234467) (lf 119861129461846) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 127554489745446) (lf 5436465227) (lf 5436465227)) (lf 8523800631)) (node (node (lf 117110136283283) (lf 9150548914451132366872) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1103478676735262756) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 122059750096976) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211543)) (node (node (lf 14698111123) (lf 8265123228703135580212) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389089) (lf 7453367386077380771848) (lf 106115691389089) (lf 106115691389089)) (lf 1008928926440472734) (lf 3490135))) (node (node (node (lf 9463472261) (lf 12080021515) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 1008916276150272072) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 8781695096670051434518) (lf 57729259987013) (lf 57729259987013)) (lf 7449927727)) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 9150593986731289870426) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 936856486981271620) (lf 16040714443) (lf 16040714443)) (lf 141303956299961)) (node (node (lf 47832447049751) (lf 10201579544) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 16443228222) (lf 12416639157) (lf 12416639157)) (lf 1108007568553951382) (lf 3227941)) (node (node (lf 2080595991) (lf 105565330604086) (lf 2080595991) (lf 2080595991)) (node (lf 6644342851) (lf 130851011411976) (lf 6644342851) (lf 6644342851)) (lf 1013431976714698912) (lf 3285391))) (node (node (node (lf 1237127) (lf 900825487650652224) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 125359359623264) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035269) (lf 12349341728) (lf 128107132035269) (lf 128107132035269)) (lf 860209)) (node (node (lf 10805715081) (lf 16644104312) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1117019166726881382) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 15973417070) (lf 123709085524113) (lf 123709085524113)) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 14362706006) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 1103509466953613406) (lf 136902151184537) (lf 136902151184537)) (lf 990912328639266970) (lf 3424565)) (node (node (lf 53330676293663) (lf 117659958689846) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459205866317692932) (lf 1044936278015803404) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1099005867797004484) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 963853892201398296) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1026937276158607424) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 122055723565076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608413863)) (node (node (lf 1269899) (lf 123158993625184) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 123159530176596) (lf 12416589961) (lf 12416589961)) (node (lf 981896882577490058) (lf 999900283486847014) (lf 981896882577490058) (lf 981896882577490058)) (lf 1108019663920054450)) (node (node (lf 14161240211) (lf 918844285347495960) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 1103469879702585366) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 122058944790596) (lf 14698569923) (lf 14698569923)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 109963242962996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372719) (lf 855785093397463048) (lf 106115691372719) (lf 106115691372719)) (lf 69825364418591) (lf 3293511))) (node (node (node (lf 1597603) (lf 1409035) (lf 1597603) (lf 1597603)) (node (lf 1315079680977813508) (lf 1026937276695478344) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 127007486189767) (lf 1071957876451164182) (lf 127007486189767) (lf 127007486189767)) (lf 15638257893)) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 1008923972731666518) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 999900284157935664) (lf 5302214727) (lf 5302214727)) (lf 16712130775)) (node (node (lf 99516071190661) (lf 9150566928849641881624) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 1103478676869480486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 8781695128555888640080) (lf 47834326425623) (lf 47834326425623)) (lf 3326231)) (node (node (lf 10805747853) (lf 123157382692916) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744801) (lf 8560172030501967134728) (lf 141300197744801) (lf 141300197744801)) (lf 193520556818512) (lf 3277151))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 125357748371528) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 12349292570) (lf 57729259986953) (lf 57729259986953)) (lf 16040902830)) (node (node (lf 2214731789) (lf 126459139121254) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 909835988728627270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445854497302812360888)) (node (node (lf 84023517546408279781031942) (lf 954863188104085558) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719513) (lf 1103509465208782916) (lf 106115288719513) (lf 106115288719513)) (lf 1794139) (lf 3227943)) (node (node (lf 6375858207) (lf 109963377180726) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 82472767504396) (lf 13356277955) (lf 13356277955)) (lf 1859683) (lf 3391859))) (node (node (node (lf 40133852209157) (lf 125357211574336) (lf 40133852209157) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 1867980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 107762877497376) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 974931)) (node (node (lf 14027071633) (lf 900814493675225112) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 136354743697528) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 8191246185913173721150) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 141303889002688)) (node (node (lf 18143619751945) (lf 123156846067808) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819194011) (lf 828743704423596040) (lf 12819194011) (lf 12819194011)) (lf 15101305045) (lf 3424567)) (node (node (lf 53330676293649) (lf 8486511180285328752694) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289283) (lf 108861046964236) (lf 117111747289283) (lf 117111747289283)) (lf 1099005867796758692) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 1035911486239457304) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 963875881829974080) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 87970996813846) (lf 47833655337027) (lf 47833655337027)) (lf 9076870068535266394310)) (node (node (lf 1206973497100812292) (lf 1671179) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 828759099600830600) (lf 1117018066141511764) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 104464745218086) (lf 112713566560397) (lf 112713566560397)) (lf 2007221)) (node (node (lf 46732801155093) (lf 1008918476918358040) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 1103492969447112726) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681647172) (lf 8560226107782356140102) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 1270031589404983306) (lf 13691682868) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 864796144030826654) (lf 936849886690279432) (lf 864796144030826654) (lf 864796144030826654)) (lf 123710025195735) (lf 3195211))) (node (node (node (lf 2483101701) (lf 819754097288069172) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 8265105225299742343240) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 8781505945485701529622) (lf 127008023109831) (lf 127008023109831)) (lf 136904835899593)) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 125358687895638) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 114361021104176) (lf 7449731143) (lf 7449731143)) (lf 16577650871)) (node (node (lf 14295408773) (lf 123155503644696) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 1103512761730449446) (lf 100617327796375) (lf 100617327796375)) (lf 12618104422856248672278) (lf 3195163)) (node (node (lf 120957017735308) (lf 125356406194228) (lf 120957017735308) (lf 120957017735308)) (node (lf 141300197630113) (lf 7674755336560062316552) (lf 141300197630113) (lf 141300197630113)) (lf 193520556703776) (lf 3408225))) (node (node (node (lf 13221798021) (lf 963870384875814966) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 125358554316884) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874249) (lf 8560226083593100328986) (lf 57729796874249) (lf 57729796874249)) (lf 131407076245678)) (node (node (lf 3288473609) (lf 1867915) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1035953273654001760) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 1071965575314260038) (lf 6510223433) (lf 6510223433)) (lf 2105589)) (node (node (lf 118209782161559) (lf 12886310976) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 1103509465343000646) (lf 136901614297241) (lf 136901614297241)) (lf 1558295504352788506) (lf 3244331)) (node (node (lf 14966595743) (lf 7896161326730020814902) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 7305604284502109274124) (lf 13624729795) (lf 13624729795)) (lf 15369789635) (lf 3424633))) (node (node (node (lf 9740205143287027277830) (lf 1116998269764829248) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 16644669560) (lf 12416589991) (lf 12416589991)) (node (lf 1044949476249747592) (lf 122056528871456) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 679987)) (node (node (lf 1543675923) (lf 1026919681287946264) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1103464381204840456) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 122058542137406) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 88520954929301) (lf 15302230142) (lf 88520954929301) (lf 88520954929301)) (node (lf 12752076954) (lf 828747002958528520) (lf 12752076954) (lf 12752076954)) (lf 1810645) (lf 3350935)) (node (node (lf 10805829785) (lf 125356540411958) (lf 10805829785) (lf 10805829785)) (node (lf 125907840344261) (lf 122055186694156) (lf 125907840344261) (lf 125907840344261)) (lf 57731273252903) (lf 105562176487435)))) (node (node (node (node (lf 1204359) (lf 98967590330420) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8486511185782886891584) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 91269531746326) (lf 56630687899719) (lf 56630687899719)) (lf 9076870068535266164902)) (node (node (lf 13758505101) (lf 963886877550231636) (lf 13758505101) (lf 13758505101)) (node (lf 1044936280432230536) (lf 1035944470984310868) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 990906280989769868) (lf 107763280150566) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147479)) (node (node (lf 99516071190675) (lf 8043744270026546003992) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 1103473178908606496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 117112149942421) (lf 130855172161606) (lf 117112149942421) (lf 117112149942421)) (lf 3293455)) (node (node (lf 14698143899) (lf 1026938374864945204) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028256) (lf 1071957875511640072) (lf 175926223028256) (lf 175926223028256)) (lf 1008928926708973774) (lf 3490133))) (node (node (node (lf 4630618117) (lf 125356406267956) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 8265123239698251857992) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489772093574) (lf 114359276273686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1117020816129425608)) (node (node (lf 1302663) (lf 1117012563415990362) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 14362329174) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 891817192172601406) (lf 14966989007) (lf 14966989007)) (lf 206716307161192)) (node (node (lf 30238247673875) (lf 125354527146008) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 1103503966308384816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122609976631495) (lf 3244321)) (node (node (lf 2214846491) (lf 136351522422836) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 8191291192222633558024) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 141302345490593) (lf 3539297))) (node (node (node (lf 188423) (lf 1035927978913873974) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 1035945575730430038) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147973) (lf 96767761055776) (lf 128106595147973) (lf 128106595147973)) (lf 7449944145)) (node (node (lf 5436219409) (lf 15301927038) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1035951068054077536) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 999913478834339920) (lf 123709085573321) (lf 123709085573321)) (lf 69826438225983)) (node (node (lf 7895918115861830975622) (lf 125358554054740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 16443375696) (lf 16711622837) (lf 16711622837)) (lf 120410684874907) (lf 3260721)) (node (node (lf 12819095703) (lf 954863185017077814) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 87970325725196) (lf 15235375299) (lf 15235375299)) (lf 1035953273856082082) (lf 3539321))) (node (node (node (lf 13490135177) (lf 963880280480464968) (lf 13490135177) (lf 13490135177)) (node (lf 15637880999) (lf 1026938377012428884) (lf 15637880999) (lf 15637880999)) (node (lf 1486230763019452426) (lf 107763145932836) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007251)) (node (node (lf 5570224147) (lf 1026920780799590424) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 1103489669972656136) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 7674737355146901635140) (lf 6107619411) (lf 6107619411)) (lf 3449251)) (node (node (lf 101715094462601) (lf 136350985601144) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956087) (lf 8559982879317617229832) (lf 69823350956087) (lf 69823350956087)) (lf 69825498701915) (lf 3506497)) (node (node (lf 12953329817) (lf 918844288031850560) (lf 12953329817) (lf 12953329817)) (node (lf 125907571875973) (lf 828750302298767380) (lf 125907571875973) (lf 125907571875973)) (lf 108203214782563847118798918) (lf 9060728843))))))
set_option maxRecDepth 524288 in
private def p25585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c0b2408180ca02020b0c06702c1057e033815e8bdf1a4c2f745eb8d2617aa2f6c6930bd914ae34a852a8a4f1a5429345238d2a148a294c6950a510c7634b831c86431a5c190431b8d2e0c6a367c6910d9d1b4e34886d28da31a44368443d80d610f221fc06b087d10e603584389af71a5c6bd4d7587ae35d269cc0691a7105f603381d302fa057271ace3500e11d460e9806702ee1d4207cc08701f138c624d84ec9ba7035c6e947758d5e1b32396c2bf01b60e6c1724589839201841938e308b0b161470a814f0b121cb43ba83868b0b161c2c28e39070d110603584409cc716942d385090acd1dd63d887749cc31b641dd4e5f83961d4a72ec0f702d2052272dc1d301951c7621885488c27132c3094469809611a212dc06104b502b638e80ac81f303e40cb4e5981e2395e25e80ca9cab03c4729c4bf019539463c487069c9f05f41a14e4d86a60cea3cbc7e30f2d380e04882cb01951236049848c8f17032c04681b68e3702b4701814a8e2f02b438b871b0fc21f44383878b00e6001c211449181261242309c2d90c2539262668e489c9712fc2d44e4985b2194a723c3270ea5391605384a2813300cc04c46fd80ba113421240958dfa0252721c2db0ca5390616a86528e431c840564e3f815a1c5c3f0870700e938f638b80ac9c7737ac12d4e399c7202b23f2c0c7018a194a3e7c7e50f9e19e2704c21b057137ce02e8df280ef035402e80769be700dc038465782da035415e87528c27184c32b475380ba38243d8875304b2002c0028df29c130174387872d1c1138e638e87738f8e1dca39cc7290e7137d600880ad1bea1bd21c2c1c9010e0e123c3c7d10f0d1e4610d82b48e771ddc3c84385870a065c3ba87b10e751bf637e80ac8e331c640564e379c5a0e8a71ace1703e138ce02e80cd012a01cc38587149c6303ec0a44e2f89fe15f42aa42a381120a8a716c7d70ef938ae27c8ddc8e071c0c3cf4e2989e616c2713c69b0d7d38963f587ab8fca1eaa3ebc7d90fad1c7e38f80ac9c471e9c3de87ee8f371f943cd4e219ba20c3a70fc6a50b021b9270ec76b0f061f7c3604e1b8982194a3f3c7e90fce375270cc4cd0ca51d3e3e8874e9c2f1cfc385c7d10e15374e0308dd29c2b017c0568e03029d37fe6e886be9aff01246bf4dd3806a01c23c7cdd30d7d1c4e3f187128e97081c1e046fd8e2e1f8438846f38e961d4c37986fd0e0e1e3c6ff4e138e3602b26ffcdff00e9384605684250e36383e3e8878a9c1b1d4c3d8878e9c1703ec7004e0980e2000c0a4475b812a0b9438987e30eb5381e0498e058976032a700ce0101591ca63e887289c071ca43e8871a9c031c746be81488ec31bf43b04dff800e1092392c7e10e4937f602f803701aa05b46fdc0711bd302b46f487069bdf37bc3a54df98fc21d2a39bc7e30e6d1e263f087889bef02b439b8df58fc61c6239ec73d03e51d46080815c8e571cac3e387509be705240388df18e4a37be3f087069ae7024c6b94ded8dfa1d4a6f5c753015a1bf438f475985ca02b43ac8de98fc21c5a3e4c28707811c0638087c89bcf351435e4d89848e36226a4c69b1a91365626b86291b29379634a83f50aea148a6f1c6950da1378611182250d1d367e2bc8d9e9bbf1a4431886cc9bbb14646edc79f0d821c0e38187dc8e0b1c143f34dd982ae0cfa6ebc09f0945375634d86e49ba70c446e8c7d50ecb1f943b24dcf8faa1b026e4c6971b911c1638287d30d8137363548dcb883e14d26e4c2fb0639371e06485a69b8b044c1884dc38d621a4437583510da1370633b83109b7f1a6c3604dbd9aee00c26ddc7bb0e0636e63bf839e9b6f1a9c3724db583da0e7a3b6c7e90ed91d9e34a85010aee04b429246ff8ece0e7c37f877c9b671f9c3f487629b630bdc1884d198c86107c68c4daf828a0cb23cec7d90f391cd638187348f531fa43d44dad840e17326d5c6ff0ede0cb26d4c7990f471fa43d14da786ea0ddc18482aa9b4b1f643b34da3805600b42ef4da18af2027c10281b69b3f080c04f81b69b3b1aac6cdc1450a6d07a617181e90745366616882aa9b2f1a0c33e86e90d99365635e8d938b5e13ce3eb87d90f7113a627480b709e5179e34985e69b231a9c1bf832a9b1f13dc28b421d843a086c1bc4d8d86ea0de4048821b05a60aaa6c5c09309860f5c2484d898d2e0d6418d4d8794e218945364d85977a112c5d946d58dd21b526c1c0b3016e16926c0c06b08761acc21c4d7f80ca039c0c080809afb1f1c3954d7b85fa0c6a6bcc0bd018600c26bbc21d043e1a3a6bac06b098610e26b9c4c5092135c603586cd0d5a1abc2204d6f899a032a6b6c1070a2535ae34186890a8d35a637586d49acf1ab43694d658afe16ca6b1c5710945358634886d49abf16f42a5c4bf09e115162a586850a8917062e185c10db935762dd85b90db9356e25f84f1016616926acc5470a8a1acc2d14d5781260f446ab45a3897a01ac22e83cf0875167e2d180c70b3d355625e8d5488d3019407584690101355e24984bb0911355623184f09aa7094411e80309aa315e436e4d4f8ae21b726a6c5890ab212cc3704d4b820e043c0da44df89be139c0654d498d7e351e3718d458fa6350e3f487e69a831a7c3604d3f8d421b0269ec5050a0e00c269dc6c10ce20c3a69cc22105a209ba69bc57d09fe154a22cc41f08b1) (q (ReplayFast.packedGroup 6 0x5f41448245046a08fc1238031182628145e58ae9188e18a45244c479c4e1f7c3c0839f14412f2e34e862517961afc3ef8781073e28925e5c6431a912816573897f0d46190c3718bcb0fe2189c3c0839f1409304e35985db0c312f2e6098c47179605ac47947e78fce1f4a7a7cd35194e17ec68e442b9ece3d8c1b582fd03aa082c7b885bd072e02ec06082d306f206a40d0831f1e9e091411a842b08ed3dc60ea8f7101920e5a7b8cf5f03aa3da47ac80bb06f206a40d0831f02fa091411a8545085710ac0184f5f80ce3d7a7b7c5091ddd3b162b985011d893db60ea8e0c9ed7015c7434f699eb2032c04783789ecf3d8c1b582fd03aa0a2c18f81a91e5a0de27b2ced31a7d3d8e0ea820b1eb715cc3488f5a9d733ae42114f4f85120c7c7a74f619c4a15527afc06b0a893d76029813a9eb71ba436e4f5583aa3d520cbc1c701f6065a04cc0cd01313d6604882d301953d5e06b80709eab0b341cb4f5380e21f863f087088e37017c38d4f5180ae00c27a7c36b0d5e1ba414a86cc9e9b12dc2f984249e97076408481649e93132421f4f2589863c926d2cda50ef93d1e1c4830306e53d162bc80a703751d5e3ab83c09e87350c37047578eae17327a0c4f70a313cf627b8f3c9e7f1ec43f74f3d9c3e14643ce87ec9e770d946b44f39847e0c6a79bc6eb0db93cd62b785229e67148c798c6890bcd3cbe2818de49e5b0b4c1cb4f2b8a06148a794c0e509dd3c9e37583670da13c961eb843a8827029c15c44098812006c2094f2380a2125c790c3d108153c7e34585ec9e3b15fc2d84f1b8ad2140c2924f1985fa0de22acc5870ab13c5e27b879b0a2d3c56126831e9e2715ac0538f11834a06e2787c4010a513c360ab8f0b8d6e1532784c6b706793c1e28085269e0b16042d84f0387f614aa780c07f03250cb617b837f06593bfe34485e90bce015c1e9840a9dfb14042924efb880217b277cc6b702ae0cf277bc20707793bd61bd83749de715b47774ef18f6e16ba777c1a50ac53bb61fd85e69dd717640184ee98aee148a773c07f08f13b963db87b90f361f5c28c866f0d813b8e0f685b69dbf3b7c1884ee18bb2175c0184edf8ce21b0276ec5190a2e044c1f181bb09463b6e0f284d10b6d3b6634986dc9daf1a7c76ac6c11da738b41cf41fb840a07ec0654ed182720c7a767c12d0a493b36123831a87770bac1dd4ecb9c5e3b263d68ec78fae1b02762c1390a493b0e27c85568f1715e46cf878a9d8315ac2b34d63891a12441e88d629d7f0f242278ebd884a394672880749ca7075c0778e529d7715cc0dd4eb99ca201ca659c4491965166e2cd85090ac13ade05b80b50ca5172e2e586d90b8d3ad60bc815c9d670e6c0e181be9d630d4c0b24eaf83960c9c0a44ead83aa082a755c5df0d1d3aa62bb86dc87b70f6c1ec868e9d4f38cc20543b7876e1b72752c4bd08753a8e09d8577036d3a8628085229bdf083c6f98def04b13a7e17d831a9d3b019c0ef80ca9d3716f41054e9983c2057274bce91072d396e0338e5a9d2b15d436e4e9386460e5a748c30306f13a3e1c680ca8eaf0b340f18e548547078c6b7421184220a8c3ab82309d1b14046f24e8b8786108a744c10102c93a1e719840e9d0b13347364d6f85b635ba741c5750a493a0625e84389cff0c3c3b2877b0739098639582608df335f437c4e7d81c61f4273dc1e5031539e61d486dc9cef00bc206470d8e1a1d040f94e75824608d4018473d8f2a1cf2739c3cf088139c66bb82529cdf0f3c21d4e6d85b61952735c3c3084939a625e84409ccf077c732c10102b939761e7845f081d3966015810b063a094a71ec5e5081d38ee38580709c730f3c2074e358f020e7a719c3d507a61a3a706c2db072d37f62df86dc8eaf1d1c3ab4d718f6216ba3f4c2bd0fc7034401e875a8fc31c4c04b47d9869a082a3e8c5c109e10d0635b833a86730ce434383408f9b097c3e5ce0d084916160e785848eb702143ad4095810a02523e3c0611c751bce03186f28f8b07046fe47c3810a38ca3e0c6911ae11ef60e08e5c8f7701ac72c46578382195a37ec4a90df90266042809880eb017403a407180ba01c2039c05d00e5065e043819684b3018412c409b810a026a0ccc08703311096031842488ff022c23f442380c6108a214c0630851109e031842684bb018412e426180c2098212fc06104bd053e02f814e8297017c0a5414d80be05320a4c05f029111f6045847c812f021404b47758d221dd23d9c7d90f851e963ec87a48edf1f643b747338fb21cca37bc7d10ded1d1e3e887468e471f4439147958fc238f2378c7e10de11e0e3f087948f031e0c3c0476b8f061daa3d8c7bd0f751e9e3de87a68f3f1ef43cf47af8f961f123c9c7cb0f2519e63f486788eef1ddc3d945d38f62174a3a4c7b10e911e163e387ae8e831f1c3a046f58fc61bd23a2c7e30f091bee3f187448cf31f3433c45d38f82174a008c6fb00211be637c80108def1bdc00846f58dea0042378c6f1002106fe06a805d1c6903e60df80f89bc71abc6f14d998122366236ac6910da9359e3488d669ad31a446b44d5581d635526afc0ef1abd122604984888153023405445e98d2617a218fc697063d122e049848a891f024c247426f80d209ba155c09105551b3634886cc8a4b1a54292443b80d610ea0aec06702b9058e033816282cb) (ReplayFast.packedGroup 6 0x15c42054fcb8bf23f2c7fe441d857a083c04a8097083a1c543a7825a9fef01945804fcb80ca2c046ae4bf59bfe36c2451c02300261a54349840e911f007c00986970d2a04ea2fec1a51f9517e64478bf50886030c05f85f91146113422785fd118a40a42d38ff68bfb110c03485fd1fa2328a451c8a30886030c058806b00ca2f142788d84914717e44478bf5018602fc03480650c462f0c5c585fd118a40a42d345fd9fe623242fe85fb0d7a1f4c7a188ca8bf3223c22180c30162019481288a3175611142fc48a397ea3fcc46488a300ca4094221806b07c63f446c288c2a04b2fd47f988c9111e112422788a311870f34361488f8886030c058806b00ca223c5d98d0108a64092447cbf5111e409c8178401118540c605f80b100d6060c10581af07321fa45f7502f89a2110c06180c100d601940118013081e2ecc66886790c5e0a4465a86630caa347a7ecc7d518131d946d84b0d80d601a465046799a2a115c68e43cd8faa1e6c28e432980d6302c816844f182240b422183291fa20f2e2268c0c8653110c8168449089a0ca46078c0d018602fc03380650b7a30245fe8c01031605b47ec83cb1e3616a21e5c023002618bc2074329981e3e3c6068b0d0046004c2dd8c091aa2102a10bc217042a19e2192c5fb058e384c7078429001a0f341e58e1506520c9435e86790fa540b60328b70a0471c0c35e4bf58b56135c5fa90229753111c5d450238886030c05880650bf313c45de413f8baa17a207fc6890d06152207ec2bd00b61c6438f87c70dea37b42fe85f901fa03fc12c8679027e1f4c35e881a97eb408c31184d7202e2fd2815c2c51c8d407e1488cb6a033096c1918e0c97eb408c80f901909ae110c7f980c3016201a42788ca30516320c01b820f052232dc06b82bd0fc6206c0388def06c60d4c3838e0d1bf2096a3f1c06919460af40338c3f017e02c40b3816d18ea082c0d783990fc62fd2813c443204d40a63599002a04f030c058806b2049408e26b8443018602c40359023204b13c468a5023889e135c22180c3016213c4694461f8eca0c5230dc61f0d06186a810c5751df9407e26b84431fa23032586c02300261a54349840f161940760198dfaa033135c22180c30162406280dcc2902da319a80cc4f119b9405e6c986c2a02b110c7e84e3d8046004c71e50138e06363a808c06b1815403e0b68bfca01b025c5f74f0f8a0215d4787500b80ca01ac5d95009874e082a803ce290d853af61e4847c9beb02fc058816704162dba007c3551fd9001600780051d792dbe033806516dd04fe0a1813f1be91b3e35883510d9d3fe6358834b1fad39fe17b8e7e978f01ac0328bc70bf62eca706c0bf00d6019c61f8d15064e17ec67a8e0d1a553fce7f98ff89fe3030c05f806b00ce169c7f885a4a00b0dec1a14fff818602c47ff500380d6019c800c5010a913ffe31b84f09ff33fe41b28069194a019c6208ffd1ff2030405f80b11ffe082c63b816d06aa2014193839719ed3ffe1b48ff89ffb01945e14ffb83da31da7fccff319c53fde06180b109e2349a7fac63d0da53fce06180bf00d6019c2d385a50d5e3fc6284854897ff01945cc4b6f97f62ffc5b7806700ca05a45b94bff80ce2fec0328b8097f72ffc0b6816f17f52ffe5ff816b18293fbe3728d710fdd3fb603480670d623fae181833e9fd30dfc6db8fe7873a1e043f84fe58ada06940da4fe38eca0c427f0c6dd0aee3f7e2bc840a9fbb15b436e4fdb80d6019c0328c25172605b46314fd9902e202420f880e9faf01a403382fb067d3f5603580691fa7175430e4fd1818602c42784da989ee3f3c6d48d9c9f9f045c7a047c7857a1f1a379c6f304b53f36344868d04553f2e18183749f93083c7e3c2c704b502ae21280ab04b53f1602380e1010112266bc843a829f0f4424440fb838e03ec0a74fc380be073438f4fc187be1a3a7dfc0b1015e0f4402a803082ef05dc0af459b8ad6120c2cd4fbd880e014c2f64fbb9da61b0a7dcc0ef0b913ede1a683bc8413019c032820903153ed634e86bc9f6714047d8c6b70d1d3ebe37686dc9cd311d473484789f5b1ac41aa86d09d4719bc3388ea286930d246e44f5983aa3d627d5c3650d9d3e6e2ea8f9a9e4317a42f380571e41049e1808127063d3ea62bf85529f4f029c15a4fa587da0ffc0184fa38d5a1b3e37586ce9f430234048824d056d3e7e1fd84749f3b1e8c29b4f9b8c5a179a7ccc093011e15b42b24f97828a30aa7c1c0bd015e024c0468f829f2b18f43674f938af2127a7c8c1171c3b38741884ee59dca16c27c6c08d011e3e3238ec6b30e393e3e2b78efc9f1b15cc10381b69f1713e428c4daf8d5636ba751c5190f430c443b5c76b0f4106ce0468025002a023c75181b29f13023404882b49f0f023404882b69d7f12bc75f45d38ba600426d5cdab0fd93e1634b86dc9f0713c424f4f818afe15527bfc1ff07793df6046808f0ae608040db4f7b8e0614627bcc6af0da13dde35786eb0da137c66f881489eeb01440544f73844e08a43474f718b4e02cc2774f6d81e213ba378c061041e1bc27b3c2c5039e384a7b1c20f045d34ee35186e2988f03b40ea80ca9827075c0654bcb9992114c66e4a05873e1dec3be87650fae34ea215cf631ece3db421581d506d60bf41bd81e5072e02ec06082d705a60de40d481a1063e))) (q (q (ReplayFast.packedGroup 6 0x40bc0b58bef179e2c346e987090df60a2c640820f04612f3e0358443018602c45e786790b8213aa61ec0230026124c6ab8f1b08152fbe817816b01ae00d40358b0d1ba61c24389900c97db1c34805806b17de01ac2218b530fa12d2e5f682911695302e605845308aa345a605ccff08ae340a5f7cd0108a634525f6c29100d6110c33c87d1818602c43e84bcf8cf2126c6f54b4b888601ac4518b5708aa2d2a386c70d00d631c23fdc1cb20551c3603580670ff61c340e08c3a8e1b01ac68a900b00de05bc06a803509ae1c325d4c16f006a06fe0e081be970f374c15e8de88ff71fec0e0806700d6071461e8b151aba40523fdc443018602c4278900b00de05bc06a80350ff638ec39f47fb8b56402c037816f01aa07ca3fbc0cf012d1f8e7af88b68f8b15dc77e47538046004c2b790248bf31a2429445c780d601a4359861c8a43112c5d4441d8baa179a1d9c3b30db9106610782588797190c2ff43298e061b0a192c06b00ce1a24341854c85c7190c1bf8d3a81fb1a34343854c80df01bc2b980fc83631c0c28b40fd81fa01bc22180c3016215e427540fd80de0ca4221806b0046004c5a883cb01fa402c68a84531a0214847ef40fd8ae606c42dd857b1ebe01a403387f7089a328c61f8c7502da37cc80f406f865215ec7af806900ce01942fc82e316a20f2c037900b096a16ec5c68bbd16ea2e2c06f82bd0a621fe41458fc3170e37b4107825906460c9c5d080fd1fee171207ec0bf01621fdc0c1900880df2d44037806b0cf22c342bd80671a2a32d461d80d909560af40e6828b190200dc07e903118e216b43fd87c481fb01ac02d85c7035e02545f7406f96a215ec7af806900ce12d42dc844f089a328c61f8cb70516073429880d71be6320c3fc816700de083c3f187c70b8a106436580fc85c717e41948443018602c4033805b05c60c9480a87530892113c8198ca117da308461c8c4301ae0a2c2e08c1909da305c01b849b038a10745e74bed88860ca42fc82e3064a40543a98449089e3284819857b1ebe2fb465d8df30b8205b463c4bed86521d4c22185f905c60c94224844f194214c40e68443089240cc2bd8f5f018602c402d84ed181632cc06b8df300de05b41458c6f18fe39f420e8bec994315ec7af80c3016201a40338c1f193e329c2988e468ea701ac0348ca100d6019c61d85f900d61d4c65a4e47981613b23a9c2e3202a01ac3a9816d16a617046384753857a0b8c06b8329039a40543a98e47064601ac5a98ced0dba3fde06080bf0dda0e5a6f9c4b500b6073429887f917ff035c15e87950e361c1c0018070864b110c06180b109e20b8c0358bff06510b8e0328b99202a17e4194857b00d6019c0328b8d17662dd425a81cd0a6237cc7af80651602188c3fc80691716019c5ba806b1766016c36e8faf0b821b2c4368b83116e22e4171839b064a35226f9c06b00ca2ecc58086dd0dd23fda605c28b09360ae441445f980ca17e45b885f92022113c608829118090f2e035902d0796302a2fcc32900ca17e45cc8b510886030c058806b09e22ffe6688b510af63d7c221806700ca11248198c290a6217040c8901b101d2d460358bff19a21f862268cdc8bf31f842fc45bb8b7216ea3f0c32916a2110c06180b100ce0a4427884ed05061ba42e18df31fee3514227849b18f2310c64387e117f13fde194857b1ebe019c0328b75178a14c47fb4df38162110c06184ed00d601946f98bb29fef18a445b4df380d6019c6f5849b190231c461d8bef0fc303540b680370fc237ca6f5cd0108aa34725a8c57b0886030c058806b0dba223c45181831fee17242788b509a8b11242278d1096a32d4422684491a112d465a8845316951fde2bd8f5f00ce01945c18bbd16ea16b429888ae8bf30b7c14885bb0b7235122ddc06b00ca36145e245b9889a113c694432988860ca42fc8deb0fee113422485b90b7540d606a816d03821c32813ccc9052234422dcd0271a1e16e468445bb9bd61fdc2dd85f88e1b1c3403845bb8886112481985bb0db940ce4518b4c8fef0ca42fc8deb0b761fdc03584431a2a2d4c2298d01204e1b723fbc5f91bd61fdc2dd806b0b722d4c36e47f780d6346a2ddc06b0fee33bc6688d450b76346a6a2c06b0cf20a4465a4cef889a113c3ff85bb1a52407c66e47ff99c634c41488cb88fef110c06180b100d2019c02d80d70fee1134224844f0ffe33ac6718d0f1a4e3104698828b0b8613b46428c77093600dc0e0841d17ed33ae37680c1017e019c2df85bb18ea30fc32b8323064e0e5c67a47ff994a16ec65147f780d6334458687f700d6346c64085bb051619e23fbd02f0dd21bb40358ceb19de083c15e80d70cae1fdc3e287fd0ffe18a47138d451b6d40be0358067187533ae37486ed09a640cc67588770c5240ba819c06b19df346c2df8c7099d71bb406080bf00d6019c1cd8ceb072e0c8c32b8c3a99d733ac2dd8ceea05f21dc43c8e270d3619246a286e09f970e6c6a44deb8bf20ca403580651f962ecc5ff806b00ca36147fe844316022ef45e2844509522eac813828b170e1b7403480651716083c5e2806716ea030405f805b0dda1ba42df829117062e340e080dd057a1fdc5d08397064609643a78e130ffa1ffc3318d488fef0af40e0805b064e0e6c12c87f71bd540a63f38e26a04f008c0098521204b) (ReplayFast.packedGroup 6 0x193e2ee80308c9b1a6c6f386e08c030f3c740446d81d611b404045bb844236622c9c0cd1ea51576262855d0b49161601a8f56866304041988eb48aa7086413745338c9a032432744eb8c861b8c3f6876f0f660cac33a86008853012c235808080df17ec7e3403b80ce110c386803b0852113461f8fd100761c34037844300ce10a42248c39089a30fc58681131d7610a4033844d187e2c642e0442980ce01945ba441b8af206ea20bc4f90a2d097e38286e08413008c009849f081503e60e080db0e3500ee03784170e1a044c034803b089a05ac27580f90b76328c12f8209052232dc06b8dd3057a1c1c6fc828b190637bc107901884bf110c275870d0076113422480f91a121d4c0348ca30b7601bc0b584170b0a349c12f85cd203e01a4651816b01ee035c6e982bd0e0e1c946fc828b1d5e320c67a8def041e0e9c80c425f8e1a11346758cee81f313ac037803b02d61c34224803501ee044c034806700ca016c299818b0fe616142c9825f101e3e3c2cb880d103a204427c85170f321ea42a98555095e0f240e3814b0e4e1cbc39b86f50e7610a4351821701f2316a12fc06f007605ac38680650226019c299818b0fe6113c224806900b6106c12f8c9f204e31bc65980d503822e1a12fc70d0836107c275806f007605ac032811300ce14cc0c587f30886113c20b806900b62c3437b8bdf18f2316c066829118be374c15e87071bf21e540a3825e8def16ac01a90348b27110c386844900de044c6878c3d161a1bda2c2c57b0a623d7c407453389d6110c386803b00de05ac07b81130b7a3d7c2c28c3d161a14cc40785310ded161627585bd1ebe01bc01d816b0e1a113c2248069193e343c8138df3196514ce037811309d608242de8f5f03ca16ac221870d007605ac22780f7082e016c61e8b0d0dee073425a8531169614cc3fc886d0e5e1ddc36185910b261f7c3c0839f07460dfc1c080d70b091bde386844f00de00d420b80691a6232945fb8d250ffe02141e48dd30e0e1bc41458c848a6714c406744eb80de00ec0b5870d082e13ac299857b0a623d7c067880e8a671c342758533007601bc0b5844d01ee105c089806900ce01947f9881b031607942da87bf0f0240542dd8ca306c621dc1488cb71ba61c1c3928eaf073d14ce46485331fe513ae22180c3016213c427545338af614c47af88ae89d701bc01d816b0e1a113c2268449082e044c221806b00ce16ec68484eb0a8a15ec0fa90170a66204a0fac06700d6151406180bf03e914ce0348ca30046004c207836306a618bc42d8e0d118913ae386803b089a112468485bb089e01bc0898443018602fc011801309d6107c29885331a4e1af42d087dd1e361ec420785af0c5e2312275c06f007605ac386844f089a044c0338065115e203c361818b0fba07943d885b683eb3c6c2d240cf86d222da01dc06f01ee1c34089844300ce019427586f71706062c0e0803b0952106c2578bbd02962ee43938c3d0e262eac021880b0fee12545b6403b89d60194037811300ce1bdc0c587f3170601a45c584170e1a110c02d80cf06460c9c5d087d103ea2f142238bab187a2c345dc8b6d079200ea3e8c06500de044c033818b0e1a110c5de844509ae2eac40987531fee17320fac1c100d201945c580c30162016c1488b8d057a036c056874109e2030405f85ab03ea0e641cb40cf8fe6070403280f70886016c40287d11c02037406780db177a2db45c68b0d1756111c1488bc48fa301a40328b8b057a2e341488bc506aa18a440d46f78886019438686f7177a11145d587f50ea61f423fac0bf00ca01bc20b80f709d61c3437b85bb177a12a45be8ba10fea030474984170e1a1bdc0328bbd00de03dc27584a90fea02fc058820b09ae0d4c42d4b7d80ca2df40348b8b00b60b1419381cb1c02037c1488b8c96fb02140438b6d03562df23fac06900ca2e2c02d83b1074e2e345d082bd01be0c9c0e58e010fe60d3c3fa46f789d61c3422180c301621bdc2784b518f621dfa37bc0650b7a3d7c5e185310402203a275c0651602105c386806f088602fc058816702d22e0c37b8bab088a2ef4275820b0b8616f47af8bc30a62354444644eb876a081c06180b11aa213aa37bc06500de05a45c181671602105c22180bf0162008c00986f704160ed47f046f788861d4c032806f02d22e0c37b87d18e1a01945de84a900d636142dd8b0100d22e2c03780f7082e1b7414886cb0b7e2e347af8bc3057a037c0e685310ff222dc45c86631c2a0c9c6a446f780ca2c043e8441780de019420b86f702d62e6237bc0671851095e1938856807700ec04280f703821fdc06787150e221ca437b879504ae052220bc065082e2e62586c0c3016238c220bc417019a1c342248443018602c45a884ed17ca126c66448a38e9208c220bc06f006a01c45a888a3082e019c61480650e1a01bc089844300ce063c7e885bd1ebe338c298880e882f1c1c392870900de00d43868113088601a4033806500b606243f9841718ce30a46468c3d0f7a070407b8cdb095e0f24586441780ca01bc089806703121fcc38387250e121c34226803500d2016c6328c2719161ef40e080f70296105c20d8b0d961a1bd25a5c1cd0a62052a586c2570f29228e386844919911c360358cd10e1a402c0358b4b196a110c5f688a30e1a01bc805803500d6)) (q (ReplayFast.packedGroup 6 0x44c70e4e3b87f63e6a6e2cdc50a51155e0ca8556961b0e247a386b7161937ae3198fa2844f18cc6b3404f92e638ec1e8804f08f6089c1fb8fa912da25844be895912d6135c2bf8ef11bd5089e247856d044e1d1a71dc04f1c763b262b687471f52089a71dc04f1d92256c4b686930af21b744b08e3b0dd625ea71dc97d0dde107423d896b1c7625e2830ca8920b62a6a764c04f12da25844b58ec912f919d601883090ce9013e027897296973d1c1c48b4a809f013c82fc40112b5013e027905d8ad23caa027c973009e10041e8848e809f013c4ad4f438d46190c2c08f42a0b715fc718404f8aea148c2ba8f7701261a2428285ed092212ec251804f1a7a415c10e50598c52292a82bc1ad0a5537466e88314a0ab04b42954aa58afe2a92829c37f1c3d414635a85dd0d1d2ab62c3857f1559413e0f6904885a70de41ba82d3055541361818beca097161c55550499c521b02823c3d1208b015420650438bb208dc2f450418d661a3a81fc05700a614a281ecdd51deb065477a503b8d220c0c358868e9adf35bc15550399b26389a73fc37f1cfd292616f8a489baf15e46eb5037822e14626b7c5d91add3b2623d8ec89b9f0bdc3e78dcea04f09b48135035822e317a3d0c7a10a393bae2c086e09bd317bc2f484051dd51e9e3d887a70f3e1a9427b85811bd13ea62b581a7090606943a385630d121a346c683750bda0b4c24b8405055606dc7d480211eb140ce3458d8ca0630c0c817c6b5067d3a4e27b8e931b613f0679285429c43388469f4fa9813e06dc7d481b8969716ec38b4b0d8b760d3438b4a4983ca0e8a464c2f7061d1d1e2b68a48891b0f747e0422f8e8e08ba113cb0d169623242dd8093091a06945c681b70192031c2438d790ac606e46d382270d0a04ec0bb818303fe0cfc1cb502d86060e241ba50278d6a1c5a812c11318bd2c36015802d1619407e136861c98bf3a8c62f46ff86fe1bfa0d3c511034e158a75cceb9138138d671a87f09c430bdc710410f87ba043c6bc8490a03715d424984bb0a46141428184909a4312ec2784ad18d66188230fc61f0d812af65688abd15ea294c6908af0a03326fc4e08f37137137466e886c2a02f124425d84a2a02b031c1cb44f389e61af2552c58115493b1e34d8ec6a0230d3419c500d80762222433c03b10cd3d961bf8f64910f00ec4434b5196a20e8a778c7ab1de1402e016801b027534863218d20a01313e47fbc0a71dba1b0a189c2f706253f861fb8bb889c7138c0654fdf814e32027bbc0231eed3f660f2839e9c6f38dc3604fc7822e38aa7e1c6a706fe1b8a7d9c1f701953ea60fe813a9eef030c2484f7187be124276ec5790faa1f743cd87b11db908a6114821b0bd13b2634d8ec91bd53dbe3128cdb9c62336c3f64f678a1a00c27b1c3f719153d5e34486830a853d4e31486bc9e770fdc7cd4f378c8618946a44eb986fe261275acd95131d3ace31186c298bf1b043ea87650f36317a749c76b0a313a061f185ec9cfb03bc2784e759c421b0a37fc6ff1b61396631785e69c8f18ac2ea8e0c9c8b18e4645441d8c561072640c2eb190134862c38d209c7715fc6f58e251c631a8c32186e09b5315fc6d44e15872a0cf2156c29f055a0a72706c6ad0c2d37ce3218a269a43107c6904def8c862a6a53dc57f0b0229ea30fc61f0fa937ae27c8fa89bd3145c29a84450b5d379e018830b0cf3143434745b98b7219e26eec3a31c5a1afa5e5cbcb17311d6e15f875a9a0713dc6814dd38f7e06426e0c2ef057136663488f369b0b031410547e78fce1b026b7c21b0bd9351671386bd0d3e269269dc6210c3218c421c4d2585d60ae2687c62f0bd1340e34f8ddc99ff015c2514cf587f2128a677cfd91a7d33ae202824f0bd9336e3eb8e269977190c69d4cb583a2032a659c4050945328e2fb864c98b72a845518a9b1502189462d4ca1848617b264fc03b1071322e12185ee9907090c2f44c8184860ae263fc03b10f931c631a861a98df090415c4c0d980230342d68c0e98bf370428c4c5b8c86311e2c0864c987b091473a4c39820239623adc0d10eb50f2e35183ca984f01847b34bfb897e3dc23a9c69f0ea51c162688704895b02342564097807a025a290c44f0a412fbe6a28dea97db1a547d94bdf806e3d8a5e7c2cd188d156627f85588f8700cc3e14a4d8ada293242dc56910b515760ee855c83eb3e3c0fa4bb98af239120bbc1d302ed2e861bf8db6971b15b47b747bd80be1ef25c3c2fd06e52df63748f78869304ac1a44b6d86ce3dda464c8c9169602a2246c48d09160f747774b4b8032006c586c2ab0192122a579c5fb000929360d28564949306942b1868d06f1232605a80b7055600bc24548c58d0e0dca457c69f1bb63f3a42dc1a501a5204e31586cc8e2f0c0c19d40098c7a3cea000c7170002002475c47ff8d1618723fcc0d700091fde346833e88570e9c21547f582de00d475947d185fa0dd23dfc1631d12064a379c4c705ab0b543284005800a1bca173c2e704a51e563128ae48ea713dc29c473797f62e62397c56f0a491cae354869f0d4a2bca38dc6b70d6a10f2386c6270c522b9a382c44d18151bde52a864314a116e62dc8d848cf32f142dcc5b90cf11bd652686251491164e0198592895b01940708d6e829b1cac0a640d38a06158a04ac0d3095a025233ac68f1c66) (ReplayFast.packedGroup 6 0x1812104c40507ee0fc42bc89ab003a18341b9837706120c2c84181ad1af202c47bb84f10411181683283f1080a1c6c302801f00ca019c39b4605a0ca0fc4202871b0c0a023c05c80bb017a1e2a302c40507e242140159096899f15e47b483b5009e0fdc20283f120ca4204267860d126e0ea464f8674876b167c4d5804f080a0fc483285790d26179430286ef135e0e644cd8c85076a338c1d483b3003a206465c8abd194a1fa4343907717ed0ed64d7899b0dde167c2bc8c0f126e0ed41d483b319ee0a543fa46059356013c20283f120ca3da438b84cf1ada1c6c302905f157b35b42f086930d1e0c2c1b1813a803b023c00e908a8e3707fc1d781a90276007c8454605880a0fc4302871b1cd20b4c84281a11e9623160328737832204ea38dc30b027635e438d83b9052606440338f4b21151c6e1c5838d06da3a243c5860b80ca0642302d05f20e1133e38b8f69009e10141fb83f120ca15e484084cf0c1a182c1da83af118a1812305c04f07e210142bc9081099e183438b8f6907ee41944d5860b07520dcc8418c7f0076231c1b1887f109e22044458da91011182e2bc81b51e960fdc20283f10e361814341860b0bd1183611482aa8c1715e4840840507ee0fc40dd849b1f8a1cdc11b908500d616e440446058af226ac38d908120ca415c84282ab003e02c40618f771faa144c2788abd093e2dbc0d583af06ed133e2bc90810e2e3da42cf804f080a0fdc1f89065135617842f2860d076a0ea40da81bb1032067404f8f230936303434386b90c0a182c1b984cf18b60aaa606c59f1356415c84288c718fe00ec1b190991819183602785e50af2420438b86931ed20fdc20283f120ca1c6c30683b704060ebc0408819052d415e015851320e1206603485bb0ceb420c1b9460d93560fdc2f285e10af242042cf840507e206d482b81bb033a06847a5809f1e46126c7e28737157a19d434386050c161834267881918b7008411582a9019519d634990710cea35e4034806b0182194c3104abd8d7241c440cc81921091c6e0ff81b51e96063238bcf691356013c1fb840507e20f8c181902d1e8e39a40ce81a10b761c5c38d82ab0452188c62d811315790aae155908498b740b40d08389069a42840ff83b90526064a55ed02d033a06847a385bb0e2e1ad434c8abd2146316a55ed02d033a06847a385bb0e2e1ad429986990b3e429435e8abca14b1f543cd851d151d428e28e879f0fba1af44bd509d8872186a84cc1171011425e11b8de89ed31bbc8324e69811e009c1694e5f846e42126b7c0ef1bad24de2cf89af1336338a497cc29191a2e646568c0519820b14193816b01ae397a16ec0b121390b2e48990970945013e83285791356013c79d86ef05ba405c04680a31ade3d1c35c82cb00ca18ec734492586c6064216ec5d720e50b2e2bc90172132023405190712109013e2cf82cb125e00b483286ef0bae17b42f3801b051609d414682870c5e188c4d5813b005224dc16e8203075e013c489c579094212740d584f10192369a16ec02d2142058429980230af206ec0da83b90e6e027c0ca819d05ba0e2c7b48481093a13444928913213f1a6c350869d13f524be2bc9017011a028c04f909d210a17642f386231ade420c1bc819520ca1bbc1b983af075226ac84c90710d320b2c7a3802b02c204ec7e289370e6e427c24e84d1122624964978ef1124d244e35e87dd1226251c49287a71239427e2cf804e926f167c16590650dde26ac2bc8693213e00a4016801b0bae04ec2f385ed0c5e0a2c13a8287051a14cc49b90a10d721a3c16e81b5075e369c064843f009e0f8216ec023005215e40ce836d06e20ee416e82030356032c24084a0a14340b41c4819d02be0ce249bc02d005e15e434683dd05a612840ce81ab02be1cdc49b509f8af2405c04680a3013e427484d9084a13b030c7bb84f10939426e2ec82370bd935be6b780c10552421284cc6890d1a144c2f681a11b190b2e83286ef03fe0b2c2eb85e70bda0a2c143828d0772064c0c88389071a3a22165d0650dde07fc4d58579202e0234051809f0596415c84c849d09e2030c06480c7210a420c6b7802b0bb20dcc1bc81650bce17b41d481ad051a063a84cc579202e0b2c051808d1eee42142ec90710bce417e31786b8a0af352c28949aba0be26aa795d06512b53bc6717857d1de126ae2bb8f2b20ad09ae30e861704d6194a4cdc99b135615f44d2499b8b0215fc4cd5097890213c284ac5a50649424e032806b0162030c84942ab81820aaa849c4ef08e5424683e8375211f07540da508d8c52263a1a7c5770a550b2e1a782caa1170dd41bb809121054226047809106ed421e05780b9041606ca842d08300620684169508386120c2c0185081811e02340dc47f5978631dc3fa8cb8a0ff082c0db50578aee415c291507d836a06e4071820aa0af256c282868d0d1215dc77d8d8d20ae405e80b84a0a0f7128483cc0e509e141de0d68374a0eb03242d050738c76179a838c69306121764347506f8afa3bc469b4e0b80be382a836c62b0da541562bb9054a0d71ad413685d50c5e18626e2c4f50cee37127f3cfe70dc51c5e1c4830306861c5c1a7815ea067179c81985ee859740b47a38389035635bc16583b8a0d3187430c84cb0871419e06281e31b4d41963498d50a0c73f0c1bf8fe69f37)))) (q (q (ReplayFast.packedGroup 6 0x1b9409e9004990b06941ba4c5b8b0e2af2606c6a5028a2e84586ce230a6d2b8627c8abd8faa1f4c3d58d43207a15523f3c69b0fcd2a8670f8ec70fd92a7e7ce87d28b3b06945c6859d13d108d611a8245006128ce35a826d0bb610b430e49138d6e244a514c07f08e91c463c18710942f1a846e74a07815a1e142c849eb8d4a13fc2c38f610dc926f63cd8f409357028c20d49a585ee25fe08b8310926f06540da491f86ca37aa337c66f0aa9239e2bb8ea0809f013c4b948c386d21b4a3d6c57f0b02247a3cecdb51b4a0c4238dc3f520a9138e26e84e28c1b069484844cf82261472155c63d0ee908762be85b0841b151c2a484c90b4906c6026813a809f06c4106895b043a069417e8d8d1af60b4c010804f20ca0aac365897a809f08740d284cf0d76013c17e8d8d05a60084306895a8ce3351c360460d85fa0c7c08982ab0bda188c1f188c289031a7c76543a9821a0582165c0ef041608f606384ee843b256c832821d0d76013c17e8d890ddd087610e879d047a26bc57088c70c6e0aac4ad423d843a1e744ad83f720ca0b2c11e804f11ce0ea211ec6eb04790ea631d82aa847b18dc81985e70bde023c0d0819d0bae19c41d4823d13363fca16ec2fd06be3b3210ec21d009e0bf46c482dc8697142c34742dd843a3da44ad42ab85fa1c6c0d082511cd20ea42f385e907e2354a10ec6390f3a1eb44ad857905963e0c16e83f1055626bc4d5896112b615e47c182dd07c625ac27c85170f321ea44be857f09023fcc0ca821c8557183417e8b8706f2076c0d0823d1af637a41a58021055508f611e8d531ff20aae17e8e6900620aac0608397170d094609a8251063d1eb63ce894b0dd60d6c6b0479d861a0836027820d0dd63caa38bc5811c610c2e02881b8841b013c4d589a5041a15b40d2897f0af61c5c7f9821d0f3a27a4346856701260c2a3cec1a5126d0dde1aa86d285bb0b2c2bc82dd0752179a106c9a512da013c1bb895b009e1ab42ea857905963cec2f38f8304190dde3ce895b13560b2c1bb819512c225f44b5857f090238944de4377a06608741f883768f3b256c181871b032a0b2c73489ab12c225f44b5857f09023fcc3d683a90f3a179c1f1841693d30de47968374937b26f43538ba11be61b824dece3113f124de181871a8617133c185893686ef02fc060839706ed269631c804e843b15e481983f7080a3e0c10e4993898a122a4bfc1a50ada3b242b249379e423bfc2b3430b8e3640cc184830b1f492456133861c92270d4c6ec48c58d6a10c430e481983da0e8a3fac6a11bb6105a3e3cd930d811e2e08b89148e6f0064017840a8e37133c6c685e8809f013c4ad448189f23e021e6c2490bdd0ea62ec85d7210908361f8820c843b133c2f385e907e20874842436d87e217b2106c62f1faa397c2f441b193562582027c1b1099e013c1fb9072809f3da40d88d9f0af2013c83289ab1f0608345c685090b3616742b384f1090a18841bb838b07520ebc0658e9d036a007c462420d8af23da47c181b1205a013c83289ab05960834311862f06da12041f183f106ee0ebc0da811312f6427c1e686bc890315e47c182cb041a367c26785ed05ba363414582870d1a1a1c84184811b4e0ee406280c9122616946c5854289030e2c1c680cb09021cda1b6c36d12f5083626790650bce17a41f88d8d06ee420c1d483ad04190db6311862f06d918862bc80a3196506c6027808f034a06740d082cb0ce206c42f485e707e208dc6bc90850b4a3d7a165c5790036028c20290168363188c0d28f69009e26ac33881b105960f8c3178b0d12f60db484f86bd0faa1e6c20b896a86db427c35e87d31a862a3c830897c8597069404785790bda18ec1458287046e0b741dc9085035635bc16541b1809e19c4311808f1ed241944d5837b06de0db41d483ad0e360f8c1f885e50c5e1fd412a901907120dec0d287c7036225ea275c6a709d506c684f86bd0fa61db40d8878b09f218823fac22b052e019484247c79542427c35e87d31a8606945479061154506c60d886c286530ca428d478b85ee1a84195471b9ed20e2c02786710c4606740d2808f0af217b4116863b0c5e08dc16e90850a161c6c39b84950af241947b483af0376044c1bd90191ba225ea39bc71b0af212841f0809f1cad1c6e2bc8dd7093a12040654671834206740d2808f0bb2175c6bc9095210918864f48f3713d518163a88d58899f1a2c2ec82d286ef0dd41bb801d06120aaa114c11303ca106a106c06500d20a7a027c04f034a26ac267871720ca15e42d380bd0186032425284bf0906132426686051b4e3b041f884050d1a14440188379041a16ec114902d07520ebc1d68165189e33746738cad185233446468c67010e071c06e85fb0f8d08a62bc804f1356133c0d287170b4e181420284831d82144406180bd07e200c434683790452188c34284c9099a1a242dd862107ee13d40648da706f60f8c2bd8671137e351481487d3137a264c4d287a31b9919c63388aa115c2145c3cc879d0f72350c2d881e5036a044c75186e512fd19c636190290faa1f4c3ef87650f361e8c3c0871b073e07940da81130622146c3388a33150a372c54f471b942e281c6e68a288e2f02e48334605897e120c24e44cf9f5229321dac4c50b4d082601d8808809f26ac0279065076a3da426782090752) (q (ReplayFast.packedGroup 6 0x204286ec6b51ede205a77ac7e71dea120286dc0c3000602fc2d390d306c6338a86cc03b10fd435e0358069194a346c65188b30d6a215c3f390d580d2019c65283271881433e0618003017e169c867488d807621fc6f2888ca1a7000c46590d18af6433e3428ef2a19318ec41f4e1782da16c2651c5fb19452a7e3f38327153e3502039ce1700e530c631d88d89113000c61890c9116e22a446380c3017e169c4758d450dcb13dc035806900ce01946528c411a361b943f587ef0f361ec43d385170b5e2224866c3e32197134423846e58d321b9437083270bf6218c35a88e2a193000c46390c91fe534362248d0c9197231c46585810afe22b2864c009007630da777c81d0b02203a618c003118e00ec6188ff3001230de43f8581111530c600190c9069a0d8c777881a983b01ac0348067186e30742fd8c309ddf22dc4318145118e00ec4448685018602fc03580690b4e23ac6a286b90c6a186c3208b0d09fe22fc2b48eeea193000c46380c3017e169c6718d4591d6160445b442b90ae160443240038d0a000c6a2842b10f715d4291442b800600ec215887a9a8b00ec2158c8590f600ec20088828857030c05f8e8d1ebe169482e83fb1121000e35780c3017e3d7c2bd85a50006212c42686871909000e06180bf1ebe16942bd86b30d0e231c2158d4500062394642c7e706f63212001cf5f0af614b41cc869900ce0194864904900762e640018c28a1933d7c2bd83631ede20726a2c8c708563d7c2bd869900ce019400f801302ce04ec3608d4516e110ae06180bf1ebe169435b86af0d0e02c4033806511524324865881b022e2dc4602842b1909432e033806503fe062a864c06700ca007c009813b0e7f07fc492400381aa07040f8873f0e161ca403980030295431e2bd8f5ea18b01ac0338548a18715ec81450c182d20e7a647c06b00d232242988c8ea17f01a403390bd8d161a0c19f50bb81ae03541d04f7b9ef61af2819c5f90bd93b3e0b490329d1f029c7474dcf8ada373a519c5771d9d12b631a8a3281a3078c256409781a2025a0d3c56d034d05de08081769c03017c70048138d5a204a3e5c5fb0f9601ba819c1c120650bbe17782e9019542e60248080a16f107c66850b58bce410c7d250b380aa102a769ced30d7d42c60ab818ea15f30145cc816b1851370604e8dc08fd332b463e8be50fd23232832c08f011a4192856c08d012612827d9c08f0126159a5f7cbef17563ecc5e250ab82b203fa854c159214f15247db8546a14b056419f50a38a62334233ccc2b0cf142860a8833e841b1a1c106509f8802179a00ec08f012202e405d8e97003941a635a826d20d1427607080a8a13309941154ebb840e3aea506c3a31419425e35a861ca12b15dc840812d210d42462ec823b0bd1421608381b8958f02d46c24aad80aa04ea53dcaad14f62b1a55dc0310342422a1f0c50b07c102561818dd8807f00fc04a434b8d6e0d2a395c72b157538b671683a0a0ff07544f45077825a3c6a839c3f30a0a14a2833c08f01220de2832c0af017241fa5c1c093170541860f18374a0bf12fc2d34ddf9bbe427282bce630ac940f60ec815ea01f0bf418e4c0183b204240ae4b8387a200c25b8cb831802403c5b8503381ee052a5c1cb8316ea05bc60b4b8382d205ac5c15019867e0cec802c1df02bd36a6346868b1b5129360598a4c9ff304ac0c74fd59fe23d7a7e5c3b50acd3ede264843a8337066c0da81d302210cb6353832c9f630bec7d84fb3888e2eca245c56d09153ea66608f9d99c61b7c673448b8a22068c2458f819326159a245c56d1cd2158c24581a31af131ee63d8fcb19793dde0cf85629ed31a1c7ea90829ec31ad4615868e9e5b0f3c2444f2b867e3c8e086868e8cf31adc33c4f218bd21a2c2eb85d9063e3bfe091803085ff0bfc180803098570c146154ecd83c20642698c0c7087532be2848e6898d334d467c86df1a6130ae18380308ce31a6c338425f8d36097a5ffc06117fd2aa66478b9b195e30ac32b8c6894f71604554492b94f624aa765c57d1509049e093831f05fe00c2465c8cb118215f445c4ec98d6e1434183868e9d8f15dc69e8031024a14926ecc6b71bb12a1e0538f928b272e642c98be494fb04ac190439b998232b41cd8c66925729f42c38a868f5b1eb44958587124124c649889298afa24a2000c06300013b0608281070d1d3a8e05b80c704153a760eb85a69d3307f47d94e8f8af21282734c56d0ac1397e08181b69caf02740db4abb8d3a2aea714c0a71c4b090c15b438b87163a3a711c01300460194035841108e137ce009802300ca01ac20884749adb00946b64d739e5e35ca6efc6b30c31376e2a48e990a8537464e3890d028a28520b9c44902e535ce2b983f509c237942958505094612740d78d730b95373e0d285669b9b02d405983969b9708b414b4da987c2420a6d3c3cf087932ce3528cb29b13161c6c44da5a13e1af26d0c6ed040e0e247db4d9f828a30a26cdc57b1741364e11a831a9b1b0dfc1ce4d8989fe366a6b6c015027642025c6c59717192c363528b0d0dc135663568d588b330e4c1ca85989ab31ba46ef4a4d816e16a22ccce69009e06941698da10042032c24185991499351e2bb852493d70dfc4f54d4583ca38a265cc6b30d1e193e2ed864e922b177448a4cb38f46350c27f85870a6e) (ReplayFast.packedGroup 6 0x14bc65180f7039605ac0a4821704c1052e12b83851b7e1f543cd88c7066a030c05f85a7107a052c4658f1b113e0e9c407811706a214621d3cf1b113e00ec43f8dbf0fba1ec43ea879b00d6019c032818b03ca16dc268847107c6145c1a8c4f51de5052e01d806b00d2019c0328d1b194a31045e18c0f04be1f9c65184b7084e03dc0e5816b0f1a35f40a54257870a0cd406180bf0b4e019c03284a7107a22dc7f988cb1e36227c1b4880f022e2ff45b880bf016201a4407820b022e0e9c1a88c0704ae300a253c8c700d601a4033806500b616043528ff31ffa346c6528c41181e1ff401a852f02d603dc40d818b03ca129c4548f1b117e16c43db87b50f56350c10b8d371c5e387c1e486f90b11129e29786a50b0216c43db87b50f36350c10b8d8f1c3e0f0c37c8eae870b0cd40338065109a0e140c581e5094e0da447544a78076222c45c88c700d601946a087d50fba1e6c3d885b111963c6c35c88aa870b22e446380bf0162019c032881d16e20794105836511d635043ea87dd0f361ec47e788ab1e36232c2d84335866a0e1401d888b025a207425388eb1fe6232c2818de51139129e45c80c3017e169c46380671a821f7442d87b111963ff470b8c40870b0cd445c81130006231c0338065003e004c455813b1e821e7c3cd87dd0f6e0e140c881e50b3a16c21c2c8b9018602fc2d380c11a8223ac7f98f2706ae232c1cb8ef3034a1a341ba43358226030c05f85a7118e01a4033801f00260cd409d8167070a16047fe8ff3194a3104671818318ee03540e0902b0b021f9c79e88a8870b007c00983350276231c08980c3017e169c001883d113e129c1c28c5f1a8a3c9c1b4856d018202fc034806700ca06440d485630d1a0cfc1cb88bd1981129e46583859fe6317c45b4335818602fc2d38003066a232c7f98385107a22dc25388570c3e044c6ea8c090fd5187e25390d510ad129e03480670fce0dec1818342870b0cd446580c3017e169c1c280c3017e169c7fe8ff30162019c671812d103631040a2816d10c61f6463b43858d4a231c0348ca500ce31040358d1b0a5e2a7c7fe812d070a05b406a81c110221a943f382c5094d0e1646386a520910cd606180bf0b4e216a164cde51131000e30f800305920e14061852d017e169c7f988eb118e0cd434280b10dca22a4519881b04163fea30fc00305920cd41c28ff30186030405f806b00d222dc35b86b310c6238c475839706fe33b464b85fb0caa33ea1c2c00305920cd446380c1017e01ac034857b070a1f8c35886ad0d5e0e5c21588b311720dfc6608ced192e1b242fb8cf8870b0b24463852d070a35122cec06b00ce33442988c28870b231c2c0852d00060b2419a806b00d21ab4472803b186e0e1431e836919ca33442fb8c8c870b1ac4463858110ca14b405f80b100ce082c77781ed028a305a19ac8c710ee3fcc35783848593000c19a82c90af6231c7af838590da160443c4335859215ec46386990d061a1419a86c10faa1d943cd83850b3a431c30f857d0a6e2324446822d113e105c1f185ed1161187e1c282c9118e0cd401d861f0cae431c2ce86990d821f7c3c087dd0f621f543d5879b0d0e1a140338065115a216444082f71c3a044c0c588c700d601940f2839f14661fe435ccd8f219a16da32bc8110afe207230fc2c9070a167434c88c7066a1b043ef87810d76000c034806502ce07b41d182df06d637d40898dcb0c3d167635b88ca8a6f01ac033854510ad0e1686882c8866b0b24426857b118e01ac03385810a8a20f2164c2c90006030c05f83850a5a16742d3887306461a6436087df0f0201a403380650a6e0e7c1ce81e505be2aa419a8c991746195c61a453780d2019c1bd83530671129e36087dd0f621f4c3d187d50f5613fc2408d370b5e14dc04384a71c15167606183850a5a02fc2d386990d820b2434386850b3a2194519885309ee3bcc55e88588b3b167435c88c70d321b043ee87b1070a1f4c6a187d50f3600ec164868500d601945d0888b146622ac6c785af07c6134431a84728d731aec1c2852d0d71201e31d885c8ff30dec1ba8195034a38bc450459d870a0b2446380030d321a142ce8a3310d5167643386c10fba1ec43ea879b00d601946c785af07c61344239863b10dd0e161c280bf00061fe434380c300d6019c2a2859d0b491fe634c86c10fa6350c4368857174222e21c2c0c3017e1adc44485a721ad0b2646380030d32030c05f80b100d601a4032820b070a201c01d87f910e21adc43685a7059121c63fc88c7070a000c40387e7016202fc10586bb00d20dac7ed88bd0d66319c0f688711946323245ec86d06fe215a3fcc385017e201c00180b104161a64463803b018602fc29685a700d601a4032887305931f9c12f82c903da31746398b851c6e12dc65187f8900f0e1400188070fce0dfc86e880491131adc45c460d8ada18323e5c4b7041e1f2a1c2c003118e1a6443c904f1039000e46380031112434c86790db070a22e4460881d09fe350424087d3032a1e8c6ce902d10c90e1686d90cf0186000c05f85a721a6231c44490d707321a6403580691dea35043f3825f0fa6190416487a3117a186c86f8d890709437e01d8635110122f63f3825f05921aec1cc86990d720c8c1c2864311790e166a087d30f4613fc240853702820e1277ac6871dea))) (q (q (ReplayFast.packedGroup 6 0x252c74f89b4a1e33bec3448d0e98f743ac37489bf211a263c4a589b513821a6c376898b1ea61f6c3809057137214cc3218d2b0cda170c16f8c7aa1df415c12189b90bda173c1e550ed89c23f8270bc5731c2d359e6b390c4845f08bc38a50eb936a265c3498d4ea1d318e44da50e79e7626d2863c3690da940764dc8d67936a415c4a546058c0a3cd268ac237218d2ece5d98d1498db18c46b34c2f8c862bc200ec01d171d2e7e6368c2f02da2e7a066c08500ba033480e50e5898213c2389c74d0e26025a3e6c4b70bf61f32302c5c50c0a1722820c5d52081438e076820aa1c315240808dda865f05141974b898c721b3a1eacc59183605b45c442d785ae09ba198c35b06361a1c36841798a023bf42918055081a00b41ea83cf0a8615240f0817902ba0cc45f641bf82da06fa86fc3f70bdd40f6259903ca1bb0154805840ea1b70f6c21c50d7805600bc39b8de9081d3a1e02a8e8686330c647ae44278892109a728c1b7009a06d2213ce51084d37661328dd8a1a30d4c86850d59dc209342f650d387b610f278fcf1f063d4346136809495c71904311864c8e1b29ec57146f58e1a1bd2150c07f0c6a0a8253ec35d14f9431e77085eaa16b04d486350698a02141483443cda16a410c7708fa5079936ce4648db31f8538560aa83031c29433e17f831e98e310c41368c70a19b08fc63b50c78496156a609c093098a304a301c41f0c053bde3768ef697673ff42298bb2a18b18944dc421980d2086278ac0f10a953bb66208c668603140468741238602048c78a43b586060ed26e7c6831dd9316e27f8c5a876b3bcc1da8dcea1730bdc43c87d51a810ed666a83b4a16300c469e83ef0a4d42760588d6f01de1f6424f507d8aee028c20184a0a0c31a2c341833aa0af090c4564fd580063f52827c6d9037540f61e2847ea05702340518aba8ab70bf418f42198432156a80fc3cf08711d2611887490e1d3d461b783b89cd712a42228e6a9e9b13b42b884f08c2b113c7a64259864e0962308c6110c2a1a3a791c1df02c91ce60858f228ab738cc7a8400b801609620cbc4c50ab503ee07d8739032d404e04e81ba9ffb3ff45d5844d1a113ff622284491779154e2a982a09eef15b47bb4b598af21272161c08905852cde5b58b570bf62cd224bc0510d261a541e8849696632cc42fa85f716b12cc659b85f31661268e02889a29ff7169470080ca9feb03ac85c4b5183da2d442d84baf889a11145d74fe388a234527edc019005e103a7dcc50120813c9e09c8f269d63064c758818a9e7b09b414f4f299efa013a793c57721013c6612388ac9deb15d420090ac9da7024c046849e9c0302f405c8093011e415a630c6d920c90b0e1618e0098471a1c3458616803b31840b68c22802b00a400a801c9817188c2278c0a86ef1ac41bb4e919f060fdc8564e258122023c74848d791ae02340488e2510611ffe34387fe9cab1b643ba4e098122023c78c45f98aea10042fc8efa85d337941fa8505202d067e05381a3033e00c41748e091f4d0ba617482ef0906158472a849e9d53176411d8efa9d3f100473bcbb920363a3a71fc67d0cf610c480f4215841e08541874dff8d4237fc4644e2f834a40b2607c49501ca303a70bc2070b91382e14983c09c0b0b1c15e8b429beb0af412d4497892e10422aec55d0371372e07682b89b6f1a847694dab83160a540c649bb86a642c24d1c6930d2a38e24a1c67b0cfe4312493c9a3022e249a498c943022e26ea3d6c7ad126224e26d4c6b50685330e6488c2d064e330a2adc3dd0ab612426c4c2a706f135f600c8e769a8b044c77e4d0f8aea100429146798cf200c267dc299053601fc1b54cd583ba4182652c0330b110be617c83108ceb00bc0138021003219d2651c5010d6e055c2a447f98aee1fe2023c047213932667c7856f192f01542914c77868e3a7a639c6db03692bce25b8af298bb033403a47a98386037439046e1897a10fa337c57f1a861ea433786e08ebf3ee42e247418e821d7a620cb9902da30a261ac56f0b91305e329861890e317944384c0f897613b2604c10d02c91d6600b8758980f07840b14759805a103215dc08905761d62601c49309d92ff66448327197d2e8e35883551fe92e1631e8fc4957b039c0e9820a955336a41b94a9f8dd21732465c5d50c5617a245fd07d03a606d2084c109207922f6024813a9173039c10548b382c6058405980170101110626183d7088122b62ea8d0e91433f1414b489d82f2223608081609113077c0b14879822e3f8a43bc5630ace13141e8838b211521ce0ab819090e3015c129486d8dd21dd2435c6af0da51ff617f8031023e0c722edc5db086a18721efc6890ac6159c1ef89928ff334f429147e387220ee21a2c3451b911f6602b8b828f1b125479446f98dd21b32372d0131b7d1b262fd85f519a9195e3538dab1b6d187e152804e8b3b074404780ef1c09162602e8e3e8a5f1b5427844a781220b440654427895e0f2421140d38ad2034a1d3c6951d510e16646832719810d4606b8074866b17b440a426187ea202a12bc06b00d231c20a5c6a51b56387a0a4c0c3017e169c46383350292052a0b5ceef1fe5052e0338065031e42bc7778ce282930cd406180bf0b4e231c035806900ce0e1412b869b1b7e1f4c6a1814b0b02387c7fe8d1b194a310460790d5058a) (ReplayFast.packedGroup 6 0x1a547dc47238c6a38fa38fc1d71d35122e015848a8e2f3c9c84a4701895e3af2170c67d05c11bf607890e48dbb1bb470b466d86d2089a019c03318b9198e0bd8abc8bb71acc2ed464989761e32323c4c71c81129e03484a68b371aec2cd46458a023262318c3071e5518b63568d3a8917005c245461781ae3afa306c0171871180634b8fb08b371a6c3954595860a4142087c55f021d154e51a8a430b0228fa27ecd750c02127a27dc553053d13560298dbc88b70da45be4459830a3fd2005c7290e9e002c757406f80be072c38f4007841e01bc3a686fb08b61164003823088b7198c65644598bf63f243aa873b0f961bf42258b9905263392211c4bb1805107637d8230875b0eb436e43e5858e1f32198c6850fed0cae7fe8bb31a010bbe2b786e90b890b86341868b21a507ae09b81250c9d05063758330801b40740a0898b07ca26bc20e81e505de079c0f581ef001907ae1f289af0282262c0f589bf0656265c7da87db0e020b84323866d136a134426b894b1fc2263a177c3e5135e07ac4df82ef13320cac4cb8fb50fba1ec43ed87af0d3a135432285af129612d405385ff0ce63b72006c843108e02b43c28e130f0e1c8c70781eb137e0cac1f289af0282262c17789991f6a1f743d88423001a263c26b85b7132e252c0f688f908b2029c4d0811b89ee3b72006c1eb137e0cac1f289af0282262c17789990d3a110c20e81ed08b60f9c00684fb02363dea22dc1eb137e0bbc4cc832b08863ed43ed87af0faa1e6c34e80431ef63d043398e8b0b29108e0f589bf06560f944d7814113160bbc4cc8fb50fb61ebc3ea879b0a3a363c28b867309fa13ec22d84230b2b0f2c4e0445b8fba1ec43ed879309ae116c2db803503da046a22cc32b03d626fc1f289af0282262c17789991f6a263c4a587d50d3a36542bd852d0fa6350c3cd85f107c6265c7a280a71d1e044c76e8f251f1613d4786859505c6261220ec3e5135e05044c581eb137e0cac7da87dd0f6216dc34e86691c6d0cae0f58d67137d0bbe0f589bf05de43148468e3b13690bbe17789a1132e0c044da42ef932e07ac4df869f05de26e40f589bf0d7a1f743d883e5135e05044c5832b0b6e252c0f281ed1e8a04b447c432b87ca26bc26b841d131d0bbe1f289af132e0bbc26884d7131e0fd45dc894a85df265c0f589bf0d3e1af43ed879312960bbc22c898f07ea39da177c1eb137e1a7c1f289af0d7a252c3ea87ab07c63a3c23d8d3720ba26a20bcc1791bc507ae4da894b03d6415c4dc85330c4e270432186391a69067e2c08fee83331dbc195414187ca26bc0a089a11382160430689bf132e0664326865b207105064cb860d137e05040ccc199218905064a5860d137e05044cb89c11c4e1f543cd87ab0fba1ec430b89a90a123ddc65784850af2158c2cd88451092029c1778c6f033d185e34d857907ca26bc2bf85b11b2a07944c785550ead07ae0f5898e85e30bc410183c08c1b265c2bc8d9888f315fc7f7441d936a3cec4cb41eb936a18ec4a58f63132d05062bd89c10d3605020f0c4791ce611da0ccd0e721190506306898f083a0f944d78617028236544df4141931e0f944d784d711f214b42cf854f1382210c423862d0b4e02cc0de81d703c207743f2854b18ea30fc62a8d2b03d605040cc86490c9637da316c98f07ca26bc26b84cd099212fc68c89b91c8e26d2306c61707ca1074296859f13821ea44df860d0c5a2662306c4f707ca26bc47c87a70b5e1edc3dc87b50f361e946a18f411b3a14d438b8eeb0226261420a89b90c8218c43678c230c191e9e1f289af132e15ac3348b511b32262a30bc3e5083a14b42cf89c10c2e263c3d389bf0f530f944d78d410fba1ec42d783e5135e35043e987a304be192c32186491542210c42389971e5e266427b86e5209214d43d4873b1cd51e9e30b898f0f4e00244c547a78c2e263c1f2841d0a5a167c63687eb0fda1fbc3cd87a50f621e9c2688c0898db27041f289af0e2e387c4dc8eb906ae31b2604c62d133213dc6c7853507c61054874846e8f4f0f942d789ae8c5b41741fd89b48c2f0f9420e852d0b3e26bc4e08d95137e185c31687ef0f4e41dc4cc462d931627041f289af0e2e387c4dc837b1d720d5c813461787ca26bc26b83670c2e1fbc38b89b91f4618ac4da461787ca35c44d7441d934227041f289af136a10744df86170c46336c4dc862d1d69185e20e89bf1382185c4dc90c519b5185e20e89bf0d6630242ea8fd31c92185a604c3e5135e10c475a441d8d5e107449bc639118510764e0841d0c7226e471887ef0f6223e435783e5135e1b34375898b0eef07b42d8441d8d5e1a4c424862b0baa1ddc21a853f1196107434780571ed11dde2ea862b1fa6392470647579d1a2662390c6e90da11c666048e890a49164637685730eae3bda1e6c63b0799155627c8f8b0aaa044c49b43e587ca265a26dc3f709a718ec64543e5a1d626d44a58c7b04860f9423fc63b21bd0f964da894b20ae26e4332865b13821ba44df869b0dda262c2d58843108e263c87984d309b626647a98f370c9a1f543ed837b07063ae41c0879b0f561ebc38c872106061e5c3bb8375032a34bc2c884171d860f9423f4d2fa0ae26e46c7841f07c643ba63dc9b521d6270437489bf18f63cec27089b90a664314321863b1a5d133e1f184cea1e7)) (q (ReplayFast.packedGroup 6 0xb24035806900ce01940c88cd118522e6464681e50a6216d406c87fb073d01ce3818bb5118e0074000886f00d601a403380650a8a182c395857b03ca044c095883b0006152419888530d420bdc6d8878f0ed2188c3d8847709a216ca00ec001003a2ed44544001803a0004039884b05922ecc40d40018592219c0348067000204640c4837b067220141bf881c831306244078d410fbe1e043e98d431dae1fcc034806700b6073440e8dd50ce21f0c2c7858d21761cf416388b6839b15ec3f3881c831301ac0338f5f01fe15ec40e8ad12052189440b411980021c0c463400180e60b24000811903ca182c033806906720dec85f8331100618044078aa1103904662d580bf016204641058c668233019c034800106720dec0398867039a0d2476b883c800301cc08c80010312073441e812b201d073603580670a8a1cac2bd81131dc9062600081190b56219c16480bf016201ac034806700ca1fcc1058805182a318c62c8b810d4234fc19390490fbe12d40e6878117fe0e82000c11910ce01cc16481e503de079c3058803100a34fc3ea87d30f36350c3b680010226403a000c2c9100a21bc2218867018202fc03580650a3219dc40e839717423f0c2c1837f1b222e3c1638001197d046603982c900ce01946a084f70faa1e6c28c8113023207940c4900f100504666a087d50f36363c1f187dd0f6221bc0358065219616da039c2c910de0074433806700ca14540898073031e0c34001881b029204642bd81f30d3620720f9c6c10fa6350c0f9881c823301ac03387310a9a0c9440285091c42204411687f507c60cd2039c119022601ca45bcc8f18351f0e035806700ca2dcc2988b9283e701a403387e717420dec0f940738b56110c035806900ce1cac40d8073101e3d7c07f857b103a2b4440b862520520dec1bf81f386722012039c06700ca1a7c6a08c2917321f7c3c087c30382035403981f28f8701a403380651c6e0e7c16f837b125d145662f85148e07019c03282f48a2b007443782c90886019c032881b0322063c0d78b990f862f9217ac20103210b260338065003e004c0b387030592145445b42c990de007417a88a911d60b2457a8862859301a4033833105912bd643380c1017e0c8c1bf839719810bd6381806700ca26f477680c1017e01a403382f506460e5c1c2c38518510bd605f806700ca42bc0d481130e062bd441b88650d3627a417a8e1c95eb019c0f28069067242fc1bd904d2062166c76a8866937b059c0338065003e004c45bc13b215d1c0e03380650e063bb2398c06b00d2019c1988f0a8e071a5c0b3801d017e02c410585730e061cc457a88b68e6300746048703115230bc08981e510ce01a40338731028a218c19c837b1b721e7c7a0473183ca05c44de87308e071c0c19180bf185e06a406083970fa11c0e05f80b102ce082c2b986970e062bd66fe8f5e8e0730bc08981e51812219c03480670e060ce47eb837b0d323b52381caf510ae214c38186c0985f019c03290ae9813019c5fbc065027242ba381c7031e8121be5fb886e8c17019c3054bf7803a40345fb8866980704e4293868d06392fde0f2803b18062fdc4274c0380d2019c19c90bf06f600ec0358069073e3eec3be86230fae425c360869d11092fde01d8f6511152f660898f4097831adc8004bb5825a1caa437c06700ca0644776820887ab188c811401d9fda007431c83d5085700ec44143d58c7a007643380c1017e02c4034806700ca0e5c36a886b118e3fcc215886f1dde082c0f683d5003a0c9c60a486f90de2ece03380651ff121be36a886b029121a603580691e9d219e433806b00ca21bc31d847507ee21a25d7c06b00ce2b8e68f8531188928fe51f8c3295a301ac03485c715c62b425a8c2031cad0c2e02a830a95eb1a7c35088568e0b1c145e08d0d1a2d1cae0328067031d1c16382872b17692b5631b83fb0d9a1b6479949378d5e24da55ec69320e2379a521c6951d82147c26a49a7805a007c4c58c3d18ed26760478cb49337266c4ce89a6888f111c7f147459a2234742228d288e4f02140458bd8858703dc16146798d6e152407f868d0cf10f9e393874507cd19e61a58678947f33dc2988cec947b018c25b8e10939b14444e64a358e3a142c7b349e1840215cc0da49cd8a1e00c23d4c6890f510b0e0e582c28ebb17340eb85c484b30c9c39682bf00161d720a6c1cb064e053412c49c1939a27bc20f89e0936302cc06384f0933b26c42c3899c937f412c56e49b98afe15f451e49af8d2a3a523fbc7f71ad526a6284854693431bd431f8ce48d9333a43648c909333420c4f44071806a03540b78070932f03c4278400799ce31f466e8cd1000e32324c7cc2f15e9262e1a38dc8846b1a342828507046a3b424c2ce35197523e6343868b0c31212605390168ed71dac7c5484782ae0d4c7844845879e3eda392c5011dfa328c09083cf0a45173e2e785ec8dff1c9476742b38dfe36c40f287630b92350c6cd408d811a0aca421c22d027d1fde7db80fe8fb7015c2f28e5c8f9b08cc12080308f6b140479a47af873e1dec3be87650fae3b7a3d4c1110c9d1e9e1aa8f788f2718e4641478d8006400a3c3c6870a911e160018ff08eaf2fdc3e18bc28eab13fc2c38534826329ec56a4121824204c40184259858a096239dc6a51dd51cae2258bae8e53) (ReplayFast.packedGroup 6 0x44c857881487431a647eb832886c300041ac862300ce01940c78113114a14743cf87dd1f6a233a19ac00100d201941ac829e86531a8434e863510bd0b260f982c900d601948648476859307cc164800100d2019c194838920210ca6194806900ca201c14d824310b90ca60008329069a2082194c06900ca004c010829f052e18ec12942c983ea07cc035806508ee18ec1648e230d2a15dc189c0011f5e03fa164c06500d611dc31a84710d420b243ea876505ee0004034801300420fd41948253052e0d8c18988a4865301ac0348413150e3e9c14586f3119e0c966688c8d0bf6339a189c97f10290b2603580650d7e188c23b41f591b207cc03580650c7611cc1fb889883e707cc0fa856f0002095e3768dac83eb07cc00081f5007640341a68359109e052464f86a10a020bdc7cd803b190a149a0fac1f300d601a4033806503ea095c28082c90006153414f82970046004c01085770a4e21c42f2840d014e157454342c98642091c215425783ea07cc035806700ca008c009872b029242bc190831d10121a34123832b0a4a15d420641f5a01a095c01d811300d2019414f82970c4608b40fa884f1a7e1f543b28313064a327a12bc1f3027205220f9d00d041207cc0898257007601a4032887d10fe0a7c34f83d51e81095e806820903e601a4032825705920a5c192c24711050b26806820903e6095c035806700ca0cac2dc8e3d06360986346878684af0824000806700ca007c009813b03fe0642104c001007631fc1b1834d06b2082442788390d4242e47e3887f11022e347ea41f380ce01940c781f283eb0004034806720221cc41bd90c3111507ce035806900ce01948578809053e0a5c71e832a83df1bb43a5407380e60c7a0c4c1391da21a34292401d800201a403282eb0039033e37c86850e5d03066fc870706a101ce3468528801f08fc7684001807600040078073110600ec000800f00e618d446740738c5e18ec442400f801e030403580690c36030c329400f800200ec0358065110a11dc00784e11125003e032806b0076221423b8475018602c427783f7119d000606781890be2000443380c3018202fc32a881511be003c42e839706fe261460e816d00e5033e0c480cf11b1079e3c681488313033c0c4863b0c7240320c4c0cf00d60194443847507ee22644438065016201ac23b847507ee030c27786f90d06320c4ad40d999fa32742fb8cf2819f221c06c863b0c4a17c406180c111be19547b78643019e15ec7af88b081b318942f880c301821944434407380d201945e38b8a800300041a98072819f2ebc3264073910e01cc06780d9031200041b4835d045a079c12b864110ce20fc6d988de83cf236446786251bfe20fa0c4c0010516090c413806b00ca3e7a099c625119d03660008369019e0364454812d0aee3c0c46c40d98266033c0398867018602c4035806700ca1a840c480d903ce04b438d818b03ca080427784770c4637720f3c6a11076079c35f8625114a415c45341e790ce019c03287d50fbe1d943c08db10746044c73d4189819e209c38d88248267033c0b3803b018602fc058806700ca04cc413812d20ee1d9c82a871b031620a47ba8201118e16843ab857d105504ce16f841300d2019414d863b1121033e0348065019e0b7c099829b0c760b7c4168413112104ce000835d045a04cc40f8243107d04ce0998e2100e504ce000836901b230c4067800106d20b7c034883319f6090c46c40ff800601ac03381491fe21512067c00106ba033c03980ff118e00041b484f700d6019c03281331a821f543ee879b0f623d0428b811307c6062c76d8470826730c406180b100d6019423b847509de0fdc46c40ff80020da4035806700ca08040c5811302660624471863508ee138407f418989ee01ac0328d410faa1d943cd8db10a3621041f1863508e904ce03280670316044c000836909ee01ac07f84e108ee11c4311829107c60ca42f8813311d503fe6818898819f03fc067818900e6219c03580670a8a15ec7f488ea819f033c00040ff80e622d4350886700d6019c032854501fe15ec0f382010316044c09581ef0d7e188c2e3862510ce3fa447241ef8faa1f4c3b28d431b622e8442641e78af6019c03288c70f0a41240958e7a823301ac034806508ee0a6c27082431be503661ae800080e7000408c80d90af614dc039806b00ca079a06cc07300d6019406c88570312218c0f3c1e703de11da0f3c69f0c461afc0f381ef89c221420f3c7d50f3601ac032847107c6363c42983f510a106261b480008267030c06086430caa32f206cc00110ca0464035806701fe2b447b7885e80e701cc03380650316044c06c812d10a5036606c80011e821e7c3ee8d4102330da443140d980e6019c03288570a6e15ec0c58ff30226218c06c885318be04ac41b40d982661e32039c8c700d6019c0f2807310ae14dc07f857b1fe6218c824869d0b62217c3dc85c70fae3aca039c00103060794463852d00e6218c1b0814880e701ac0328d410faa1f743cd87b1043a216478d86b910a5007611f8296800321bc035806505920074039800108e21384405400185920074437800104c22032039c2c900020074406807303ea04e43c64073803a0b24000880d029204e4807401d803a1c0c4638001176a01cc44f8d410fbe1e043ee87b110ce))))) (q (q (q (ReplayFast.packedGroup 6 0x199c32c90628bcb36c400645c78a0215bc3028f8e8b6b154c2bf8587146d16860538579036d052e0a2814a846b3c9c11a4473840e3e3423986dc815315e405443bf8a020efa2cec0d50a49165e3338e3680e714a403985070a0a092c11c80308b2302d416c80810535163e0e981628b1b08b42ae43a58aee029c0dc81a1210242d42ad82390749160e4648db1045a044c2ae400f85fa003a2a6c54d146515767a28a49082503a607480808aaf042445f4555980222fa11ac577027208d4292454d8d1241a229bc1db211d00060008a428a3300044ce4515800219e2279c0010f51138e0008a3489bf000455e44d580021c9224ac00109a908d6000823488f700043e641218002048223bc001133107ae00081ea88e700042c8442b8002433a20dc00121a90f760008c1287ab000486b43cd8002193a1dfc00119710ede000902a8767000470343b180021f621d2c00121610e860008f6087170004770436180023fea1adc0011bcd0d1600087f8867b00045544335800221da194c0010b390c8600087fc863700041e6431380022aea17fc0011d310b760008f20859300045c142a380020e2a14fc0011d8d095e00082fe824f00040934253800230aa104c00109c507ee000908283eb000484541f3800237a20f7c0011f49079e0008f58839b0004701416b80022f3a0a4c00103f505060008e528277000461e413580020a8a08cc0011aa5032e00080ca81ff000426f4031800200c206ac0011a79030e084833c817f00040538f4517723a3c2ce81b8816304ac7a240a9814e3a3c0dc847b0aad01ae175841280d3029c15b40679a26341c2a88c5280cb00046c9405b9b7616da01dc0011a29008e1538579014e008c1e983dd0941008e0008abb00620dbc842402180021d1c77982a71399007e1f7887a803b000409a8efe802704040af40038e72057a000c0011eb6004a000c00100261bac7f9857b1ebe007c01180131fe615ec0018f5f003e007400086eb06361a1c7ca40038026007400081410856000c009863900263eac000401d8002004c1b28013003a01940108b7d21b1008601d80131fe615ec4638065003a01ac033887f0d5e153428488810afe222a00ec01d00b6019c5fb852d0042004c034816b118d01a600080130dd600740f9805a803b14b40008149040e007202dc05b00cb004c004800080b7004c02d803b05ba220a02dc021007626f4404402380061b42010c0130e063fcc463800116da35a401180210b02237a011c0131fe6231c03580651ffe18dc2f2832b186d0086000801316da22c200fc01300020d6c0a4401d8002004c37587c90da9004e02d80130042008c03484110af2000407f801f015204ec1ac888f003a019c03281cd076e3bb2034c001002603fc010801f015204ec1ac811900d20194123863b053902a6000801d05d602c400980bf01523aec02740bf818602fc000801d0af20eca061c0c30002007417580ff16de2002061c001040e007405f805b0232030c035806501aa18ec1fb8f6d08ed0356000801d00b600840118013082215e41db40bf8d26234a02dc0210232000400e80ff073201ac0348065003e004c05f835905220ec41d2834d050604ec23981e7212615e42f7841b10ba12541d9805b01aa0c9c58f8afb164a00dc0df40d58002007405f83b1074a004c07f8021003e0d6409d811900ca01ac148847303ce424c20d84950af20ecc02d839916422c2c5d48afc80b701ac034806700ca016c58b8b0f16122c5457b8b13011612bc06a803502de070c6fd82c51621079e08c806500d6007405f829108e6004c07f8021003e00041ac813b05d602c427081ee817f046400e806b00ca02fc6bd828708e902fe00980ff0042007c09d801d00020bac0338065215e2002010c119000201ac03286950aee008475080bf180605242388d5d0db902fe0108119003a01ac032829108e900862bb8695000200741d9811907ea0fec2bb801d00020bac03480650026008405f8253053a119c12b81e6817f007400082eb002602c4054857700d601a409c834506420c740dd82870ffe0eac4288899003a0a1c0348067017e330a0e6c0ff003a0004175880082670f0c3e54119803a000401d82eb104503fe000806700ca1cfa05fc2470265007605f801d000201a40328363053d007605f80ff03ea007408c80b10292250c035806508ea030c27784990625046600080b1003e004c27081cd027604640f7c0a91d75073634a856f062503fe05f81f5000201a4032829b053e08b41a6803b201a327c710884e817f000403380650e7e188c0fa801d066a0b240f78467065203fc35f87d50f561e6c00080c3017e1bb410386dd077e15ec1bd90290412073482e85a8839b000436e820700ce019400f801302762dc40e6420980021b742bd8573040e1ed42cb88ab0aaa23020f7c2c9000200740f782090d2a15dc7d78fd083df000406180b103de13c219ac001069a07bc07f42c9986240320fac01d03ea00041ac86ed07821a5c2e041f580ca00041ac8069052e091c00e88d9118e0cd4311806500020d6426880671fa20e8427985af0b6e15ec0f28c411ebe249477741f38ade3e1200ec2c903ea07cc000806b00ca11c423b83e306b218ec1d0801d07ea224200ec6350c7600041ac801d0c460d84413806700ca1af43ea879b0a3a) (q (ReplayFast.packedGroup 6 0x362c24e422b854e08aa1f4c3f71dcd054e359843111ae188c514891507d20fe4018815309c51ae61fd84d28d3b064c080819087d724fc47f837f1211049e82b8a6e80e715dc09c807307fa0fac11f81268cf3068401846718fa22e1c0ce861f0195183634e860c8cdf045c48246298a16376a16ec1e303be1512150c3630541094616e85e90d160942306c69f0d4227920c4c6290c4a183452841198aee04e483981890a4a141c08c44df8baa1acc28086450f6a0fcc26f46598baa427c4ad4651848e29f2326c8c91b6208b4089855d14dd0efe34a83be8a43302c2908ba508a22ec2320ccd1089e2e6230dcacd0afa2ada306d05920ae18a44ac460b8ec61db46c845978d42165a2e9c3cd0c31165e17b8f908b2b031483a41e180fa07822acc0b705e51206286848089df141c2a641e9a1be256a04ac1e90c4a29d42ac8625012a123e26d8978885f15cc7d741e989de025434988d70c461ad42ea826d20d63f4c75b87e50996032c16781e90606123a0f4c6230d6a09b47e985d511ae0d4c0f48299085e1532277c0950b2a090c04a84ef0c4a25e22cac595012a13bc31190df0c4a29d22cac09509de1566312862914a113be34986230baa09b42ed8ec909dd15361248237006113be46b8623115a410c1248030895b02d406484ee891f1ad43f28e43000636a2240c6b7215110be1e785e6882b2e64602816f18cd0f1e2008f311a1d0e861f885e683e717bc1f881f2872b15f456f43938bae1fda1c1c3eb053d0e064df8ac286931a543474347840e00c217dcf170fd50bd61f18d8e84bf0e4c1ca80ca848b123c1fc80a5202d04862ba821b0a4a148c1f78120843715d428280d50242100c29541dd8b4e07742b3413b8aee04ea061c30301860dd2103cc970a49055634d857f0f8d04ee34481eb0a490256312813b15d204ec312809502aa1aec37a820712762e34564869b0b2e3f1c71589b30226262a09dc6bb012a055431482070436293c488826d0d3604ec4c68245145e3f1c5c68a40848b188c2ed88d70d2a14047c7864503d60e8210dc15508621adc46b862304da12b430d8c71122a42ac7ab80311c3201ec167847500ae0a6a103c15721a21bd41a9807f05e907a618390a082ab055435d86f5012a166c3128ab115d207a43768207069a0f04175897083d3189447084431442086c5648587048a24ec6a087e704be1f543e987df06f60e041c187ab0f461e0418183750eaa06542ac81e9079228f2122c20106a601fc0c98113025a340c549421b8c4a2884122867082ab02546d080950c52086c0aa826d0d6a0d1c52782fb14010d1e10d826d0d6a235c31184ad0692284c5128a0f0d3e35041a387d3078e28621a4c095043618a40aa826d0d6a0bec1a443c78f4632cc3aa84150ffd0d2604a821b153229cc1fa84e1177225da1a3c6950a0612042ca829d826e0a7a0aac62306a60a742398154853b1534517421b812a086c6d0813b053a26244578a12853b059c09d826d0d6a0a7417dc2fb06f619c217dc303068e0dd214ed035136d086e3278629012a086c50081551211086e13686b5043624fc491869b0d8219c43e9837b060617f4659892c843718a404a835302aa293c338837b204d05561a9820104da1ad446b8623095a01fc0c981911e7a0a74094811d02aa094c1e680311c9a425c30c821b05b610bc3dd8e970196172c0d28a4c812b188c04a860b0c4a2b5c136813b135a0bec30d83c70d162a34489903512650bee04a862515ae0bec3278a1c868f04241a142fb812a2aac56e862515ae35043e986b504da19c41bd83030bfa32cc561413b8d6a0d2417d88d70c46262c4d3834718ee09b409d833b067e176c80244818d2a140c2ca852707fa0fd41f5848b00610f1e2bb88d70c461832122c37b0bf9025604a8625219a25c41a38244842701046a087d50f361a7c27b81151b1e1f3c1e382130ba5025604a83890bfa18943278ae915921a6c2bf825f0cbe1f1a04ac0950c4a0d4c24086b91441165e5498e8d1b0d1206314809506a6120435d86ef0b2d183633c861a8b2f18a43068a4f12221a6c0f685968c1b09b4181860d136e24fc320837b06ea36a408487231aa229ca320c1ed0f5e0e7c08981170efa2a643eb85771a823bf455b460d84da0c0c306837b06ea36a408487231aa229ba306c65903da1942240ca0104da0c0c512860d0c9a1f4c1bd85fd06ea36a450c81950212190433740958c4a025451084810d7324ec57481ed0c4a1a6c6df86711c6e1f741bd866b0f6217f46b28ac889031894240837b0ce22ba2240c3030bfa0dd477c8ac9032a120455846719b7e1f7c3c086710ccf19841ce40958c52409c1bd80950cce293c500891103da1962333c6b5060609b419f813d204e0dec333864c8cf307ac77e466784da188c32881ed0cb226dc6da8a050efa08b4399829d00da05d232cc6711b7e19847164651927e2a8433889230c831904638464d944a194463886410ce10256813837b04da18a404a864d204e0dec13680950d6a0c0c19f815111ae188c256807f053a11ec4bb8aa112c519465128aa11425193e1c4834d204d19365278aa1147118366df8a24848b35ec12290cd0d2e0c0c46b86230d6a09b419f860d00ca0f341ed90968c6318c480c461b84da2312305c6291489181617e83591e7102fe2bc80be8c03) (ReplayFast.packedGroup 6 0x19210dc24d063e086c345836c843709347d0831f08561a2c67542179f16105c08983e31e3d084634986ef1fb902c610080b083d30e2c74040a586260294018419b9dea3aa410d8d0e83173df42b98201146604b40dd81b5069e3d2c2038401031603540238dab212105be328800e824f140c7c080d2824700340898bf4823317e477d8137024a0e2a052c1a10a6e11da038cbb905922a1a01ed05704860ac469c86290c760a62007c00f00d61b0c3ea879b007a27d44a9811913ba091c091403d801e254c038800f120627d44e3800d0d760dac03586c30fbe1e04430824320ae00f44fc89f113fa190c0cd903513b900f60f683a305be049a007c16f00d61a8435e87d31a861f543cd8071001e00f4052821712e6091c027835d0ab62e340898f8b15a60b8c567403d801e01ac35086bd0faa1d94038800d1b62044c3e281e8801f05bc03586a10d7a1f4c6a187d50f36003c10880a5047e00f41ae8123824642d42ad84cf083500f6108806b14de08fc209830d007a35ea108c16f00d61a8435e87df0f021f543b286bb06d600344648db1045a0104089822f20ae146c31482df07460e740f2837d042233946548293055e10542c9422f80d61a8435e87d50eca05bc00687df0f021932007c00f0aee01c403586a10d7a1f543b2800d1a8a36c20b7c957045e08fc511825102de282a117c071121a01ac35086bd0faa1d940068a231b62165c50581131e1e284210bcec5009d07a647889a512c1066e26f81738a66339a039c4d714cd01c6038807303d2254c123825113aa05be20982911af501ce03880a50c1a01ac35e87d31a86066c0b7807103d20294039896111e213dc035860d0d7a1f7439a87d30f461f543cd81450ea6085c4ac841f02e6044c27f42178bd6256a0b7c07100d6029430686bd0fa6350c0b7819b957228541718abe82df01cc03880a500d6183435e87d31a8607a412384e10faa1e6c17a816f121a095c4a0416f89ee01ac35e87d30f460c340a28753033605bc148829504fe08bc5ba8c191842307c06b8037057a085c5ef87430df637e4384825b083e01d217ac2f509a51386508835d95360b8c55141e992e607a4559425785c6251a0f4c07300e20294035860d0d7a2a543ea823f0f36095a038c073001a18dc00680710d760dac039806b0d421af43ea876503d20d744d288f086bb24740cd8a8083d30034038806b0d421af43ea8765119208b4270863b03d101c600680730c6e01ac27090570c1a1af43ef87810faa1d94121800d0d760dac03982f706ba23246d880410a3618a467282df052609ec1d18b99191a01c4107874889c301cc27089f48c6f277481a89028c5f34e414b42519f4209422f5c63b048e437a28dc63b19c9095e5ec855a82e705cc28d416f9886058c44e88b303a630445e2816f18f1066e0cd88b31b3d08be0b08f4b1112042c1ba419b9b3e058c44681d3082901ce039819b0c76046412b412788262752039c9f5033601cc31d83fb0232134c2f5894a80e7049c317819b009e285443a890d0aee1aec039822f06d6367a093c62f009e18bc0cd81270c1a01ac35e87df0f021f543b2871700e61934006462f833635cc537423581aa0a9c7e6419b8d76066c11a836b024e14ec4a988610a7210044ea453b8d76268229cc243053b15dc2f690332136175c14e419b833625640cd81270d7614e41b5800d19de044c4bc857712e641cc21e90b712cd14e608c897289ff156c1238ae48337066c5258e9f1459066e093819b0c1a01ac35e87d30f46374450a8a27083e14e429d84f509fe15ec50d8e691eee069c6ba815f187518a615882b91a7222820cdc1270c1a01ac35e87df0f021f543b286bb001e0dac00688c91b6208b4089855d14ea298420f819b028a246a0cdc5770fa61e8c3ea87650a7213d46e28da7184a05840b1810b03350fa621e83d90a450ba679782e8874b18ec1f443938baa0e4a09cc139074900867cc802087ab009c1ea41199e4e0462312c56d1e21181631b8dce8c0303bc38f448b805a122a1d0c5d70741123e0438726886b027c84e43359f660cd20bcc6af02f10ba62ba82e8867b422419e44278072109a1eac01907a910c61638af288373e8420d435d942221e448642578d760dac0358ce4845f22342aa4127824e27d43178229a0ae1962093c0a5001a01ac36187df0f02049c6778e2114de25cc089822d0aba288a093c62f10863882052c229047e0c340358d7b024e104c01ec29104ee321c653820f0079026e00d80a500aa405a01ec0a717f200f4117809a845701542084127824e08a678c897284271a3c719851f2165062601684350c5101961ae825700c9054e133822a81530f8c054413f8c0a013a035c1890c46189409f806b012a27d2035c48f00d6054c35086c10fba19945378973136a2b643d885b7014e08a467741538c4606240a9848f0861054e300806b091e2a5424787950c4a06244da88d511a20bdc7108cef14de084c0a98ab28c0301ac24784e1927a26d42cb8a9480d7123c0358a230c022bb2247c6250312188c09fc48f1e7604fc121895a891f123c53a432185d6256a032c321005601921f4c4e107d117ae6778e21022608b429386890bd51b760d289e880d729bc4b9823f00d510c62b78a6f09c20fd4797843108dd1a764d78a6e89c7064434e8f228863))) (q (q (ReplayFast.packedGroup 6 0x375a199c12913550c9e67885fb19350a861b1807f05d60ac4150862e8643091c4ca431b81d613b20a9c5dd02a500ee00c803a80170c9c005401f8a0a007a184c60515a9091600d8244859f0b3c2c8429d848e39c20f7c5790869054e184815280470244011403b804e00ea0cfc6a5033d002e162800a836b24f481a8a94822333542d340f980ca415c4ad4065864206d407c806507f61c5c14e406592b603e426980651c4a0c0c07c806b07c60c6c01581a103de18ec2f486890a3a044c088833319c903e635d81b506421bbc07c858314f106d603281b50642256c1818015053a101c1f9829f0bb20a9c84c41b5871601ac032855b0c7606d20a8c303034204740a88d4b022106d60da838b848e102a0dac321002a256c2b9806504020e4c2f685d90bae06d41c5811d00610e4e1c9859b00d61afc3ea879b07c60fb21c9c95b00ca1adc123858d0bda0e4c205438b8bde028472882b705720dbc14883fe836b06d40dd81a101420e2a2c6c32100d61b0c3ef87810ae63b6403283030a661a4c7198ea72166028418582b7057206ec1b782df03ca16fc5068c6905223ea20b7c16f0b99160e5348a2d0b0629922adc35319c9102e52d800d206a246a1f6ca5b1b1e2982190c32107d9093618183891e8e16ec12643ff8bda17bc13d906087db01944ad82b9069a0e241dc81ab20590e4e0ab8392831b055c0c643df8b3e338c6688cdd173211340c5424ba15e08fc12541f983f21f8a032c06513a907be1ff83ed062501962ad895b00ca1a8403586bf0fa6350c82b8a6914ca29d482d8a7880cb256c007855b0ada37040d281ef07be17b4185806508160f4c19a455b8ab6003a2c5c4670b89160e26b815483df15b42458e01034a0f7c2f683ff07da07bc2aec1fb1b11156e349842e8a3b1b0c3ea879b0a3a296a11ec0b30479133e71984ce89e7009c01485de899f35dc755446b8d1613ca1bcc57910910c5e5418a9d083e28c2128cab51e822a5a109c3170425091e12390cd04a108fe11f890e848f25cc1238c7704a10936126837486bf03ac14b42fd88d6148a02dc1ed00b5094609f8379048e0bf41af800f099e0944148841314ed0de609f82fd06be003c57541df980227a40ef837483b70dcc1cb837303b60de22acc1d30e31058e603816303a617222a9cecd1ba514de69084a085fb35ec12382fd1e7225ca290c0c92029146e6f78aa2861b0c3424e44ff8bea17cc64a44e1816a02dc32a41998d4e1b8c0cc87ec89bf2a44542906f1515111e3a284471a12112c68044cf801e25ea240c0c90ab111de6008e6706e904c62cf8130885709d4672441b8c7a1b3a20ac09512e90f6e7e58562826304c4671438187022a9430d413194f61c34098857d15810df6299800686db0f6c2a4435d805a12021acc55117750d3e016840e827f0d64239813e863f1bdc5cf430d89d235d425e907a84230844186845108a62f12186cbbd08aa34a217ac5770af2102212dcfc904b60af465e4257a05a0e24126c1090671092e3d68d26847f135c48b423989d216e2117c6f71a6908762ba84a08437086c2fa85f719ad086e64485f31925085e66887e1173105b663c8bc502da310a108cd111a12115c5d5419b80aa103a0c5c5b50aa626e4523417d8a421c120b7c4bf0b9104e6264901e8237046c09c845708a22e4209ccb9d08a63332097c40109d104ae10787131be9047e08f8cc8824f263c0b9411f97321124668411b99c22e5c22a8cc6822b18f436a40f98ada3b62058c38b04a62fb2032c503024e0f442b3400f81f2003c032811b022a02c44a9411581f2003c0328115023e277408d8201001a254c8128f44823703e44ea406581f2254c08a80f913aa003c03280f913aa27c4007811b13ce1d9c4ee89c700d600343618ff718be1f7c33b81130f02163473a411b81f227c4035869f0d7a2754007811512a6029c0cd811b13b9047e3b3818a822b27d407cc139001a047c097812b001e05bc4ab86a100d61afc3ef87810fa61db46a187d50f560bdc3c781131bfe08b42fc85730402059c7948fe5036a26ac0ca81a1071617b44b5897d12c20f8c27c8ec306fe3f0c1968d8d0dca353408a808b073e0b0407c416f823e256a09cc16f025504be08f804e8257047c4b941239f8619746c6411f8d42003c035811f0d7e1f543ef87650f0204ac09185831e8a00340f28201027215746db823904960dec0978f45040207f42bc80a7037242040d0900f0ce201c40be84bd097e1512097cf4503ca15e405381b90fba1ec4097821b014e01ac789821120122b62108cac502362a9a097ca81151e08740974123801e047c350806b0d7e1f543b2812b0fbe1e043e98d430f56059c09189e10b56065444b8895034a2994108876714b629e427c837f1f862e846a6858b1b1a0e7c06d82c10e7908460078123023e1a8403586bf0faa1d9409589e1032a06945328a6113d629e2097c1a51511048e00786a100d61afc3ea879b0d76048c3b38a6f14b6085c0068dff045a04bc1088a64842f1d9c52d824d0422085c532412b822604ac2f24123823e1a8403586bf0fa6350c5348a7920a6298208fc6a1001e01ac08f82010246282a08fca0b023e288a091c0b102463d12097c4f90fea285c1f185ce823f15e476c86bb0ddd02a67c58417022602a2032cfa1043604bc08f841b07e2) (ReplayFast.packedGroup 6 0x28ec5718d3284f70a4413d800685c3029c7c981050c4215e476981a3042635e4153806883471a4c6b18fdd0b7e0082082cfdf0d2604143778d50820b3f7c75181a30c720e8408241a3950e03bc17041058af23a440d18fdf1d46041424841a38c7217aa082cfdf1d46029c2bc8693034614440d381b91d3a18040eb81050d5e2ee4871868f0bc6104a17dcf450b42040c0538579034a0fb2170ca871d1e0fdc27842998606211a04ec6d9013a372c80942098412102c038427584122a1a131c4931aae108c6be84090eb23efc78d42238fd63f0a0edc2630446076a139c247136d095e2a7859e84a305146d786570ede15ec3be8fd90b91093e3198fb684971bac125424d8d5a41b2125c6391ac108ee17b837f0f3908663b2879b062219dc81b40d18cda18cc11d85050a0e140434686890d0a1a5437c8ea30aee03440dc819d0416438c05a8653009e18b410c82b884771a1438b86330df1084e127823b0061080e15e841883f306ec0db81031179071e2a485450a12360a0dfcb95173615445bb41b184223a945f7404389ee1a8c2c0873b05f62c343f587ed0fde1e6c3d287b11e8214d42d880430f7a10841f341779aea1b846d3849c82eb29cc4e9837f141105ce75184e11b0a19520afc93911fa0dfc48341318dba16a2093c1bb0bca06e2086d07f06e9041e00b834e81a3149c29586850db21b3203ec697042501ee7518e7c8007000c5a2838901a201f46028d4700f5034629d804680cb0ae44b9404780060194023407d86061472032c22702622d141c483b4808f000c02389a100061ac42d386d10db201f40328fc5117a35fc72f406580ca01f466890dd19920f0c6468323023e0f940b9407d8d6204941819018808f01f4098804719a215b41ec407d8d62169c36886d90a4a301403dc3b502e90196170903a808f3c6c60283170b7624c420f8926800725cc13689a106ee01ec274826d1342000c140827b04ea01940238cdd047e0ae40d881af02023bb2023c00304da268403d828104f60194132813701aa0ed4132800304da268403d828104f609d40328125026e00c4023807d068a1ac43488e33066e3bb203ec1af05710196358807d0da232b436c806480fb15dc2ab8f1b09d2167c125407b84da26841bb827b04ea104a036c6d9209e06e40e888b880cb30142ab81751852057c0e381a5189d011e2cf84e9047e1eb466f403589821952009c5750b21000e001834d04ad000e001826d002609cc01a847f00ca011a01ac34d1f8a32041264013806a09b40018693069a0e645cc8047012a339413d827503f232b40328c7d0026354401b8c29037e319c1d781af19821d6c5f24035869a00d460284731c5e05d2023cb8904da049a01ac003006a15bc220403584da2e241a684ef1e3604c404a842b00c9000e1a684730c0a106c1a68323006a011c00188bd020e04040818c29189e01ec19c839100da167c0988ce3012a339423290a301f501ee1a68279050207e46728095026201b62b683da80070d34302841b006a193c00182eb052610546724003869a181420d8047180a2d1401a806d021a0e24001841b069a0e440ba807d071e032c03d8399024e0254672828d08da11943f4800701a2131c7344127869a049a0bac59f19c61eb44cd811712562a2c7658a9080072d141c48e6107720ce483081e5027a04240e983db0006167c098869919c6025435e87ad0fba1cd40ba410d869a181420d80350502339404a8126808f1a543028035069a15dc086820305d609e41c48047075a0ce2023c10902ee06dc6f2804684070d3430280350aee080c34a838905fa01ec4b982990705080e302803504ca01ec1c1410d8d2a01ec2ce82650712149201ac34d006a09b412b4035869a095c01a860508360d3413d820302260434672809504a104361018265021a1812101c03504f60bac302841b069a339404a88f3040642ba1c4c6850b3500d61c4834d006a0ce4101c109205900d61a683b90c0a110c1348035198232b45cc8c2901ae0afc0e5815f040606a462781f9019606bc04384a5194a2f920afcc2917320c8c8578c050b0a03dc6f8410d826e0e0a01ac34d1cc20ee4221810902ee074c0af810d07b6167c3068ce3198232b45cc8c4f180a073c3d6899b01ae0afc0438035022e162449584b10956137a306c34d1cc20ee40e9815f021a05dc29246059b860d3432789a08bf318e41bb425195b62b9c5778251156a3d0c3cc45ef898a16922f5d0910062093c0f945e583a2438a183c6b7060d11063498fae887b01e401883a107e20a342f643d99e92110421e83d90ac11766358872089df007c87884ef1a1d173e2c085af8b5e3cfc71845cd8c862bb2164c2c9093d147635a851c8a6f14dc274424d96961adc12645bb8f162642183c307214916d60d582b48b5715dc09b830b0a4d169e35886910b371a2434686308b2f18f44354591803e0a7c20181370a551636741840d0a4d067e26b819e85f70bec39d44fd9aea13f425045838ad2160a1dec6d9077908d623d82348b07140c1ed451da05e040480c4305860a376214cc26504660a62269c2a70ce90ff6149828d08250236048808c80b30284120807b07fa04dc02c438387060d12207c04b081d10d62bc80a319fd102e2bc80a319e90ffe600854687db402c556901687273f14250438b81d6)) (q (ReplayFast.packedGroup 6 0x6ce0be89af0aea0c0c3b383bf1da63e0c2e182470365006e00d821f9d1a05f60588a6e803715dc280801b0a4901360be822e803702c418186b70a021a547c3821f059a006400d804d057241342ef82f10c2210dc1a182ed04bd0b3616683371f0e04940184337843e0c0c5f682cd0bba1fda178c21f17810b36181821f0d6e1a541b6422583d62fb210fcf8701620c0c35b85010d2a056447380551c6610340188f7300d1056e7b982b681631ae40828501048602c4203864502b63b64294804d0681056e0828575034629da058c2431f0e0c0c5f685d70a020cdc1ae80b0820b0c0c35b85010d2a15dc08281571c4a0d5c19f8de109a904162bb835506061adc34a82f11c662fb477e8501040e091c092800916fa0bd4832821f1ee6089408282b1056e42f416681ad02b63a5a18ec3b90ddd0bd6843803085e33a8436c87a68547258481a88f08497134c027421195d629dc081897a833f1acc0c4418b8a56012c2ce410b85460dd2004c3650011005e00b82110eb235f40c540178a02376c2a4810b002d062e0cf8f2c802f1434016801703163c1a108c5011e0e15244228546833f005c00d8d3102b9062e1a485e10b1905862dc8da70421010e01580171b460d6a004c34f033e1bac6b08f79001215ec31e863914960bd402184730701010e3758f791bd6358431e8da70c721b44342856104c6085c1788428801300243758d611ef21a4431c8d5114b900260b080091c621fb43d987a50086190c0cf86eb1ac2188c36886991bd63de431e86391b4e292c301841f04aa0f2c339853d17fa335c7428cd2808700240b086eb1ac23de46e1863d0c7211cc10189e3076a27b2004c0090496067c0b080431bd61bac7bc8dc31b4e11cc0c5831d077642dc55743bb9b861bac7bc80430496067c239818b063a135c66e84e90932366218eca3b07b60514614888d1809062e23986eb1ef237ac0cf8da70da21a146e1818b03fe154c2718dd303220ef44d88f4b0ac60f7a139c3e50eb1092e3758d610c72370c4fb419f801237ac3758f790316067c08f86e11795067e1258a4a83171bac6b0829300861bac1e08d7f180905863758d610c7237ac57486eb1ef237ac6b084730c7a2b5c4b88ab114960eec1bd819e8087010c37586d10d0e044c18e8deb02c2358431c89b282c30d3c37586911aa210140218deb14b2045c48c40438dd63de402182730da2044c6b086851a8e18e453f40438dd6358431c863d04e6044c368868508e6010c7418a8f14960ed455140438226370c3758f791bd61b44342804304e6358431e863908e60d3c1f88f1b0a4e369c3ac8161216e167c1ed818b1f2d0fc65478a2b076a2a62139c273022e0fc43758d610c720d3c49f427387e21bac6b0863904e50fc623986eb0da21a1c089831d07e20fdc3758d611ef218e44cf43f787e21bac6b08f79022e18e41a7892287e31bac368868702260c7400686eb1ac2045c1a7863d0c720f6c1da89328087102c20283f10dd63de46e184730086275c54783b50012272a021c473069e102c1fb83f10dd63de46e1811711f6010c47e440b880a0fdc6f58dc313b6045c1a78900880b1bac36886850226351a1fbc1131b861bac3688687063a358431c898087e31bac368868702260c746e189870d0a351c1a7866f13bd0d3e3758d611ef2370c1a781ff1c16138a021c643076a010a1f6c5f718750f9e28090e087cb00ac0128121020d011e35d8ba306ee0d5431c804686d7091c1b543db9496243c08188ee87b33bf436c8de2876b135c2e741dd899a07721d7c76b1b610b8635482e0831b0d5c0c643ad9dea13ba182c3530609054e1198152807700ac01d425b841e096a1b6c50b06d90d9e70486708297052c33b8c0c869f0d9c1a743a19caa3bf2169d0670cf20b4a1c7c0f914ed080e5258391071d030601b80c104050e462fc8a53034625621c7ca4b1392040c4a6438993de2b7c1bf8a1e81531e6c3d580a8869f1bac7bf434d96062d5c2248b4e868f18ec1e343419a4a1bba19cc8f511ee040c476421b84361b2219bc69320810c5e00f834683f33f140fc41a38206068a17ec6930206013c217800f060616642fe42fb83fe15e405381b706c60bac7a88fa6815313e405441b5848e06d400642e1884217442ff427b8af6151a129c37f1fcd081622f8da683fb1c4423e41dd83ba167a0f9c54f092103360e780cc839b0bdc3058db0829f153c0a741a3848603e208ec7631b6104661d0854d03e504161298340820738a408e81051e8a1684081808f0d26046410983f11d1e0dc42464119882604142d0808f1e8a040c0f98119014e0a4c148824705f6059c2c9411d9c5204142d0808f1e8a040c3418ceb048617b41f882a7006104160d18621020a090c2bc80a7037201a415381a100e1041608281fd014e068c7c98bb907e215e4769811d042601a40fb8413039a130c263827b0bd5068e0d181050402029c2bc8e9105c208140c081b907fa06842f542e1820a08042bc81fd014e060c0dc85791d22029c12184db00d2104c29b836f052210148488312840b04140b380a70b25068e1f885d7194104163498105034600bc016801b0b8201c20d1c1050d26170412182e1014e3e4c08286210af23b4c0d184c3098a131c876820501023f7c209905703f6068408681b906ba040413d85b90dee) (ReplayFast.packedGroup 6 0x2d945a984311665015e0878693011a25ca019c6db0d2a1a5c25f8033015e02e405d80e106c100ce5b1800500ae00e434986910c7e110c019809716022d1c59180d700ea1c3c3b0872c812f043c59e4033821e2cf434986910c7e11845a9800500ae00cc01cc03915fe011457c4033800a2cac0a085bd0d221a4c31f844300ae00cc582864916022d345ad80d700ea109c383852d0f0616542a7870080671a44349863f0886025c38a870b00662c0202bc6930d222d8c233863e800b049c02b815b168a0a2c13886910cf619f430e800515e214cc5988b36800b2d1409382710cf60a2c33e805702b618740b583e3021e1a4c34a806b0a662d5c5ae8b0316822cd45b58e05095e0f2406b85fb0a36001422180ad08121f5424d879b160e105c0fe8098824f04a4035812682fb17dc5784129825205f42308b6282fb04a423a828b168904a65a2828b01fa05f40948b0282fb2d3407e817988aa2c020b5c6930d2a0f44249841082b71a4c34a845d1c7104a65a6845516c500e601c80371651049633d86811c9e0cea087c10f0249049e349869115d50496349869115d601ac5b1411b8d2625ca087c2911689042e348869312e903f6525839101fa042c48f8a4b021e255408189fe821f29544e7810b01fa043c52588cb045a046c1238948823736cc32e8e7e821f042c82b8a4a8217294408583230405042e52a86a312b217c44e78247001a03f437b810b0012280a085cdb304a608b416f8413145904061bf825081fb256452581a314a503ce13f8b4481d3091c006409f8af2027c6b781b681c315cc7be8d6c8023228c00840d992d6105c4b040d5932a38844e940cb947e026c037c06f01b102fe7518e5a815b00c46d2409b956225940818a5e80df13fc193401d803a01ba045c01d140d022600e8588810f00743784085803a309a041c01d0159017e00e8e1280230074008405388060352026c2db0069010e1258312807f045c10c4031812a1b0a00ec8d5003a040c417401d803a235407c8243105d0076018803f1eb6007201ec1170475008e08b8a8e803b20bc00e805f112e00f402185ef0045010e01e8579010e021404480b3018e06745e885a10372079c0fb84910fa2402c1e882e90099008e02f801d112e00f42bc8087010a02240218bd117b616840dc82a50c8e362c04d8bdd17ae008c029839713d21d445ea80fd179a1b7c29888ba80a7021c042903b17a63dc40c18ea28087017c042808900860dbc5f1404389a6068402f801d112e00f40818579008602d4064861f06ce01a47d383b105ce091402640438342017c00e8897007a15e4041820900862ee4038843500aa012c03484130c8e049c6c58369010a19b410b86f717d1010e04181a1041200f42bc86911aa2124c25d83b3071602fc0be84131f4e014c1b883791ee2043c246903b0d5a1b1436384fa807b020c045808501123e4c5f0848f054a06741b78e1b04ea2fac5f98d5b17e21b7c474401d80be020c0438085011215b40d28625091e06dc5e882a7054a007424580431d4600f404181a5091e021c044808517a20a9c152801d048e020c31281a5091e15b40db8087011202145e882a7054a122c021900b1326032a021c2ff0252121c6bc401d8ada06940db86250d22040c241848505fe007401e80cb032e3a740eb814106c21abc6eb8fbf0336010c080871c819715b40d281b70c4a069c2b18f5d0d1a0ae40b58374807b00f42b681b701a6075c2c1405f814e225a01fc0090063236c41a8103113500a61e79044802b14046a385011dd2049401e80310b561d9c2bb8105003600545a88335005207d40588e67071a3e3410690668053140477485770ece16ac01f812500520fcc1e78ddb0d0e1acc23b810b0c7e151425f80ca802b005405883cf1bb61a1c1ba82dd13d101360538537177100fe6bf808101c206da01ec8e70ece15dc77e801b0a021abc87083cf024a002401885ab02f21ba463080b080631d9c00d85010d2a023c60087c5026e04940d6803d0d5e239c2a483cf006212540ad403d807a023c3e28137024a0f3400d8729011e04dc3598767031207ea01ec04d0f8a06a40d681370ece006c600808f020a14cc0798213043e046c074803d0dea33a46168be7196231ac6668ce100be0704160803e823703cc10f804d0f8a06a43b3801b1802041408d81b2843f1ed402687c5035206b42bb810509d205f47d389af06de0c7208dc105011e03cc109804d0235084e29c863e836714cc18f83da82fb03c429b40f3809a04144d087c5024a023c18083f304260e3a026c7c5035a1d9c00d836b19020134376869c809b1d9c00d836b0f8a06b4175804d0569032e2dc8a4a809b1d9c00d836b0f8a06b408282eb0352023c69281590512067415280cb0f8a1d9c00d836b035a04146408d25011e049423d828b051210cc02683ef0472292a026c08f020a006c3b387c5024a0dac0d68d2508f610cc05b8c8104e20a2c2ed85330dea0a242bb85370099032e09285770a02032c079831709d105e64d781051db205e20acc7910571041608288e6804b009c01282f4820b3a341fd8a6e81631574018401b843e006c05885010aee40fc34a86b7060635dc08284cf17da13cc1a241058036090418181b3004a089418186950d6e05f44d781b304da05641a18575060e39e40828f8f0ddd)))) (q (q (ReplayFast.packedGroup 6 0x3f2035c4091991011642d8074801f003c4bd4031801e29c2010c211001f00c4010800f0aee011400a80a709fa01ac7d382b7050a0a0c143808880d70114018800f00d60fbc20182a701220a7a046c1a700e901de2e68ae480d700c4007857702360116022897280bb140c03a404580620eb4007403194de068c4ad4021801e016401086b914dd0086007805912b5003e00781a300d5003e0da806b03460234035800f00621f540958113004215e405380a9037200de0d280748043008400780310fba1ec401b81e500ba29745338f0514e500de046800f004204ac089803100d60c0c7f2807515b2049c5394021801e00c43ea876500d603a41008021062a044c7a28a6e8043003c1a980310faa1d940108095064601ac07486bb0ab618fc2f8826d191a085412e874d0df608c401b8045173233241fe8408804308040b380e9088601fc0928c671732044c03b831505f21c2401b841c801f003c010806b048e0bec150822d01a9023603581a3152901ae027806b001e02344ad406b92fa01ac71387d50eca25cc07480d9045a08dc124830f0cee0c0c4be806b1c4e1f543cd896112e603a44ad82a3106215c41d2835301fa145c10082d307c605442eb80c31cb210f408f40d992fa01ac71387d50f3625cc07480f90ae60a8c41882fd04020ccc06c815103d1047e0bb811e8257317c0744129836203f2093c57f18b62b8454a801514b904961008f008237029c10e901b0945034e2b080748107034c03a405d83fe003c100808303ca07fc01887df0f02287402e839e810707940ff80310fbe1e043ee87b1012a0c8c2db90070956046c46e8a2507460e7c06f80828237079401887dd0f620254803857b02ae1adc78e89a900e9020e15f81cf01061dcc1c34089811203f2087c51f0335042e6658cc50aa23122084cb790aa22e9a07fc32b08e203f207ac0ad208900160028f6a81e7001414e40e1800a145206dc00521b5035e0028e86818700141a540c1800a3b0205dc0051aa102b60028e328157001434740a39d1e25ca04cc6ab065d01661a380591e5e01d202cc57507ea42b42a7897306f201640178382812f13f425e9078811715ac03a4073800a40fc14e4021801e25cc045809705d601cc05384131f120564116824101322b6401084d117722a1c03883d1053e041a010c69b02aa1f1c03a857b0041026671089f680e729cc035809709d203f404b82eb00e6026453380a30cba32da051cc4714ba00540da40998732059c0ff836307723194655837b01b640a46a481c50c9607c43a082e4812f0014217408d8dda00e2045c13f136902263208ce4810f189c07e408581b6022a03acacb12d6040c532405d86f60a6202bc0a31f2500e60028d4e803b1d8c3b28d430ef6199c3714005803a00e45a28005021e015c13e8b3d16c60174231866b16bd01765998b630cfa19ec3488b530c3a05f202bcb45052a001200ec01d168a001402e810f023609f4158818502fe059c02b8b23167a2c645998259168e0dbc639405d8512001200ec01d00af00e45a28005030e0a247e2810f0572042a01ccb4500d6001414a8b62803b001436d86950d2e07e2002c00516be19a404b4005821e2cf402b8005003a188c23a80390cc2184c5b24005803a001401c805d010a01d45ad4085892e124c042407580ae110c580810f167a0014595803706a21c1c3c4845d16a600e400e83c90c2e18542f8807516c9021636d86930d2a0f440b5822b06160ca40dd4057803a001407e808502f22d3424d8056810b007431180050d2603f434a840917de12f427680e500af043c15c86930d22015a03ac2d9006901763488693021e0b44158805780d625d201cc01d0c46001404c401d960200e4221801d000a2d8c595846708c22d3403a805701e62cca02bc037021e2cf41a887070f122d4c1e1870b01ae017433d867f057a0304099808706462d9407a8e8516c2150c25a8f2300be3a2c0a38b1880732c040028b2b0d261a440028b630c7e17c401c860f0c0e043c59e8b651666096c095874d160a1e5c60789a316b640f45a6403996c603f408786930d2a00e4595403383c60e5a00ec033000a015c00e863516590076019801d00ae01d622185f1021e2d8c5808b3d16a6119c01b80d7169a01d41e187070f1237e421284b716ca1824599820f0155015e00e80330be2001408786930d2a03f45958b63160200e659e8b5308922d34204849b160a2d14095827f166500760028b2b021e00cc5b184610c0e183c2f88b01167a2d1c5b28b3300ba035c15f8fc902561d343a78ded160a1e5c60789a316b62d341e284b308fa021402f801d0a9e2d840de8b190a82392a019c033000a015c0468b630dae19ec002810f0db61a4c348867f0c7e1184221858b0a86172401c8b01168e02b459f8b55057e02240de81cb039203fc58d8b1d1e96042413481248113043c59f80d7011212dc2998b68815b043c0e78b3d16a6035c15f84b501110236046869314dd0236002810f0d261a4408d82b90562039424d808d01fa13c431f84bd0699023633d80330a660014087867f0886137405d84610a862c04061808d01ae02b45a140c3894e34e413f8e15018502ee0878b0316822cb45a48b6716d6035c01b82bf039e12e404440ad821e2ce459d8b2702662cba04cc10f05350236221853308c2) (q (ReplayFast.packedGroup 6 0x7ac0ed802502b2027c075809501b503ae017801901e607cc08d40218076028c7ed802f046e008427889971cfa03ac072812904ce07240c1829b03e209a418c904e804300bc00c81e9004213940fe8081023a04a211bc4e9063607a409481c903e100ee04182370075028e051818909d1028e25d8fdb014504760e4809312290466041811881b713c44cb835e806715dc07f852309921a3408e80da8013002401940878012021a05fc009017d0086863802084db00245634047808e0082134c8c30041097e004838884bb1e4c01040d18042002406840958012025212dc009059501ee004807a831b0634010425990d600820b9c00902e5057e004815e82eb00240ba410d80120432036c00900d9095600483ea84a7176401042518b2e0082127c00912ad093600490e28493002450442458012148208ac1150041077e00481de814b002405242438012155211dc309004108e622d8020845f0aac010422d85de0082115c3770041089e0048c60844b2e1401042218012198a10fc0091171087654f8020843314bc01042178df2008210ac86d0041084e0048dcc84230024751420d9ab20082105c00913d108267228020840f2df401042039f5a00820ffcf79004107f63e0802083f31b5401041f79ac200820f8c6cd004107ae365802083d31ba401041e18d8e00820edc6c5004107663588020839f1abc01041c98d5a00820e2c0091445070600489c6837f002450a41bd801228420ddc009143906de00482f2836b002410541b3801224220d8c0091385069e3698020834b1b4401041a3801228920cfcab70afe2aaa0cec0090901066e081891a83330da4010419793b22744081894e81db002407680be8323002475641899eb60082098c0090a4204c20c3c009144106165d180208307089c0104179805e056e0fd82a706e5054656e896f020629aa0a3c5770002369c1f441258e42008208fc0211ab218f405b84e703c1042e373865b0b65016e0a0805a81f30d54010401b80360492047c08f04ae03e401b83750d1a047a084c63d0041020e31c802080770f5401d402380460032012d07b09d1003e0078067010604240a3802516f50426682855118a1020e0ad81510211019e033815b02a22eb2033cbbf028e342a007c08300ce0584007401b8036042a0b7c037023d055601b837480130024010414b926a25142c0809a812f025c4948938812f161c04b412f813627bc2c089fa803706fc0bc801a825700847ad80bb09d104162bb888d0752149204bc57f1241024e3198020811f023c1ee403180ba00c2047c0c51b8d01f60ec81d1032101ce6ba830c80df01bc0df816b0037334c6258551199d005e04b84e8802b026c2c38394801f315c69685511a450006010800107b20da40008efd0db20e841558633002d000600086af001e04143b383e711ce00a42808575040e007c43d800f0d5e1d9c1f381050002002400d85471cca02e406280b3018e005414f82f3010239bc03982670c660a6a00dc01f00fa14042ba8207001e1abc3b383e7020a00042648fb7003618cc00a829f03d601cc1338ddf059e194a03ec00f0d5e1d9c1f381050dd21be412785c6804b2edc2a88bbe8037023c049801a802f408478383a100021abc00780168003000449b83090d5e003c280802507ce3ba473783f3018e399485340258c720e82000c93706020c243578009001e0934409862b0baa067c37483a11f7a179c2f4807d004a0002007c12b0bf2003a00dc0b91cc5003e00d800e8257006c4b9411d8a7e03fa055c12b0155043e2e4816f026502c668d8d2702d62f0a046c08d00ea043c058406f80de3362089c03701f2049206cc0d501a5020e5e4835916fd01be66f8551189900c606c80d2803b0074041806f00621bd2067c58106fe052a043cdcd0a4213c2037c3fb025d0076311801d00de01641fd837713a501be00e80830c46021c274840106ee27ca00ec08309a201bc04384e908020fbc2018ad7010e091c4d9800915d22884353837f003a36c4089858d08f20172037c0830b460fec037409980ba0364292406f801201641908a0900b229b402c8623095a00d4191823d00120e5c17b8a730c860dfc0cc825500dd020e2d1815507f6060c04180590641020e0188623019e044c00486e90ade061408e8623019e002437487751a8602641718e31142a15ec2c38083186902661918623019e1b5444e8ab7218e026449f418594420acc5744099828a0bdc3b683ed0131060e311815507f6060c1bb803180b200c20c1c05913a505563118183218e060c00486230daa21b412380cf0df21ac444e84590d32365c2d180870136061c0aa89fb030a25120aac11302aa0ce44808db106fe00720aac09b0b4605540a289f30f2625420c3c90b138a06160a28155987605545ba40838b7a06a404141838c461bd41f9840711ae410c14f40fd888a03f20bfc44b01f905f626c80fc82f3112407e416b889a03f20b0c45301f9056e22b80fc82ab113c07e415188a203f20a3c45501f9050626b80fc827f107c07e41338a9e16a2095c54f0a25049e2a785a480eb158c03a41258aca01d208fc56700e9046e2af8074821f143c03a40f98ada01d206cc56900e903562848074817f2b1c05f409584420252061c3d3021d02a61d58f54812b09940ed409188de111c07e408982c2) (ReplayFast.packedGroup 6 0xac0028009040e001c00c801b82a206ec1bf89ec803300241288140800f33040c180050012094412c84d1048a002c7368047051a001c004818304a2001412281ff0db213440158a6f1e4a39bc24e400b812a0b5a004c0090212060c2998ce50cbe339a004c003030600246d38c6701ba0014268802b19a2018c0bf84a900d63394149804b051a0a046568c7d000e323410784e10102059c139800b1cda0b54660839b1952070c15d400b818e1334122816519c6330461485310299002600284d10006060c6648c6701fa334421f8f490996091467185cb1f5216b40a840058012060c0c280050056332407e8cd1087e132c03b8ce6801308ac0c18185000a0024140828d09a208141be4009803201ac1028cd0800b00ac0c1818504061b6411584d1000600041ae8005031a00247ed8409001601ac00d80511cba334200dc20300060014827400b809608941644009800600140c6802b030a08ac00c8293051a08940324005830a060c1ae8001048e001455688bd00310016000818503060d7401582030db213440018873060a055c712804901c212241eb8e39093a29ba001c02b030602a408480030012001410182530db208440058027003600d40358cd102ee38e402a89ba806b00ac05481090012000c00282530306080c36c800b00363f6c083821103b233746af84bb02260c0c05680d70bbe26ec055401b816e006466e8d5f097612f429b81ab0035009e054800504a6002c0048109005613a42048cdd003333240b08b988017076414082211fd5001600283e3000606240548109001612ec2748e8f009d002e00280a9021200ac0c18cdd004e002c7928018804f000c122802b02ea3302005c3e316b1001600181890422059c1228009019202a4084802b030633246608fdb081209bc64682c5001600140bd8b99004e33740358cd10986015c71c402781520424004802b0812000c2528d5f0936338c0668be4800b073c2968009015204240158c29029a083c63e80050fb60982005c003048a33040648183005602a408480091fb609bc64682c500c2041c0c4821102ce129406380b7040a05946688c29070a072c00589c10ee2017c047838702fa3e7401a8cdc8013009c00180a9021200241298211146641540298cdd00d60a04110833080a702f425d84e920fa014c13285070a0a08d4027406b82d62e62004c003001201ac03780a3025a0842051c003001201bc12281250d0e06a41ba406f8aee14940c78685024a0842035c003048a02a40848577017a35fc0c585250d0a04941254027815204240c1814719a100262bb80010ab1000e00180a9021200241008e7c8013000c0b380a90212060c66e804701ce05ec0c08293051a0a046468cad18fa30a460280df041e009c21f852d047205340048cc0804f30a466e8183000e334473682d5095233041c282c3195100260f382b1009d000e05481090306000c00081cf040e07fc73e822719ba009c1ae80090502011e5cc816102d633247378cd0801302a40848feb044202fc00480a9021200ac0768221017e0a5c5cc81ef02c201aa013c0a90212000c1038e7d19ba07fc36c826d03060004296802704de011c017c7510485009e017843b004d011e06d8047198203940a0815e808f313c614838501f5000e05481090306091c21f80d3000601bc0b9826d1d3a028c05c81d503a6011c013826f070a338c192812e814709b405481090056060c12381b5049a087c05780a301fe02c4023826f020e43742c78297215e0ec404b811280df034c0f48253034a1a1c03785730b8a04cc098815480df07540e883748007034c0c180a9021210fc015824711ae038c0018e9d0b1e01bc06dc213032101be02288d70aee337406d8013047e03941ba868d0a4614940a78d7f00dd03960e881a9043e42ba071c57703d208b412981250eba04cc34380370415036e125867505520522069c0a9021239f40f481090255032e256823d17f60ecc06940b59362417c27884bb01a502a60fc822b03ee069c34380b501521a1436c82590056060c1ba83730a6606547a581d11a720a9c15680e7043e01e40c0807f0a4a023c0d081ab006e01c427e8a6e80e307e411582590056060c065807109a2086c04d8ef104bd01c60488071081102a6109824503ce02a42da810c816b00ac4b9403b8bea04ba015c083034e1a0c0fc825d009d00562f98014804f00ec07f8091051a03fc048829505020df200cc53301fa01dc68f4009801202d410980db000200bc00c802703f6028c059802b03b203e41329019025a3ac206dc0b7005e036c21d802b00123f6c07f80e5042603e412980e281cb002405ac02f004e00640ad89728013020c004403b80763f6a004c0db016a00bc0948019004e07ec05180b301ca1cdc0008577011213a40f482170ebe043c0ec800902a90396072802700560462072c0db005e04a40518fdb1afa00042bb808901d603c40728159009d03ae272821c81c7008427440db812607240f881e902a6013a05dc57d0b0e0542051c0ef01ce00bc05b80a3000210e407f8019023a0224041840d0aee038c05d81e9093e3a7405b8577005e07cc04c805d035201d205dc3a7014703bc07380b7016a00bc0158027003200ec7ed80ff087636040498267013f194c2e94021804200ec0518fdb017613c407289970af2))) (q (q (ReplayFast.packedGroup 6 0x40f481bd02ce215400385730c8626140b181e502d2009c61981351889003e000800d000a045c0de837f0312000408b81bd001e008a002c00501d1006600081bd13b2033c53f40058032001400a81c08033001400c8189002a27c200cc005001f000400a800f0ef600fc0cb400f800200540cb800b807e002a004c0d5045e1b6400b4005800200140de82f70f420f8c1278209038900166d887650ef61d8c6a181230002003c0028db10eca1dec3b487b1150a08540048a8e800b00046d887690f3e1cd40a28171000a062454740139b621d943bd87630eda350c19681cd17423f0c1bf814309720b1c1ce8085073d003e6d887690f3e1d943bd87631a863f3c0078db10ec6350c3b487b10f3e3e2c17b87a1206e13d41f1876d02ce0c8c0e7821503e21b6400980170af61ddc56e820912d9005e0e783ff00e9004e0e7832d174204f413d400f8246298c55b810312d100061d3800100b208ec53740018042000401680351f8a0ae40154001800200540108105001e1b6400181e90076006402380170026007407f801f16e2411c06180f5184607740f4800101620114012819e803f007407f81e9000208fc01480b1003e025c82380988053007407f80010db207a412b805d0132411c0b7401d8002005408281e9007635d400e823f003e04e4019401f83d2000401880971a4d007600786d9000607a401d800116e205b401485230066017403380bb033d004e00b80150032011c0008021020a003c36c801f003a100c009901f09fa091449e8b71035a07d2009c1e90db23e0c00c80030076004a00ec6d903d201cc07f40178032000436c800303d200ec27480171f06004e48a80128033000400a8021020a003c00181e90112021c27483c7003e04a400e816d04aa33e2007c00303d20004007802100f600640444047800608a2021c2f70fd61fb43f887650ede1e0418890c10659000e0f580028077078400140378522000a01ac28f000500be1458002805b0a240014025845a02ec058400f8126000c0cc81c903e207a4113821104da00bc36c80250276003c29280d10a0a0284016829e801f07240f881e9004a04dc0d481af0422000474e8227027609b4017865304d600d41e7800e804b00bc12381c903e207a41138015042209b401281af0352402c32980350d16043201ac0030392030430c847b04ee0ae2016c267182d00960e481f103d209b4108802f002a036c012802d013a146436c81b503ae06e4050822708d6010c0e481f103d200bc0508211001e0f3c135400f806a07240f881e9044e00bc36c8091085a0f5c00c800f011900b600181c903e207a411386d904e2090411980a5005a027a01ac003039207c40f48227002a036c108826d005e1b6403d825b01de016405385190372091c8058035057201a413b803707f23a3c32388f906e900de80581e9044e010a01ac241008500be0e481f1005707a4027402583d21b6401740218332000a00cc1e91f8a35fc036401581f2000a002cfcf0009002e3db8009903219a4771400793b6045c4c1400583da06f2001c183000a33740038251022a04240fb81a70db21a14672800919c6000c05b84dd098212f40658ce7002a3342001c00919c6001c0848ce50006061408a82510306006473688890016339c6148c8d0bea026c0978145029500660048ce3000e04246728003034e1a1c0c2811504a2060c0ef83731a720b541c28c8d0076339a004c0070212069c343811504a2001466e84bf0221000e003818504a2000c03f8dd3000a33740038115047a02cc06281850212000c0c1807f00fa13ec2d081b6800f001466e800904a626c400c905f0056060c003809b19c62ba42c08ad6800f001466e818300321b840158021000e2ada010c021000a337400482530306000c3218ce7009a1bf41cd4021803206fc0028cdd03061b840158cd1027e061a00cc02b030600640c380190012094c015818315ae006400482530056060c10186d9000a33742748f830006319c0f6893b10e60c1401a40198012094c01281510032060c1ae80010056080c36c800519ba13a47c1800318ce07b449f802110e600d60ab83331aaa0382012c183000a0024129802b04061b640128ad88033002412980050056060c10186d9006a00ac0d14009800a00ac0c180090032081c0ff86d9030e068c01ac1bb004b073c2d7857b0afe03547e080d8803300240c1802b030e00240df800519ba060c37080068013000c00c8213000a33741228f4d010e009c10381e9034a1a1c0044019800a33740158183003200040e7820703fe26c436c802504c6168c083803502ba011c2a184bf024e00dc73140478002000c015850b0186103c0c94025803207fc36c800519ba081c2748183004a011c05b84bb097e14dc7ab83e104960eda023c00519ba000c4cb839a804b12f47928024806b073c0e3854b0a89009e0f485c88033000c1cd802b14de001466e80f103061b8400c829304f207dc0fc82190db21bf478a84bb033a009c03c803509360abc19e403583ee1b640fc800519ba069c34280b5043212ec05e89b10d0e060c370802b094209cc0b2837502f206540908070804f11a41c94019804e000c0028cdd1362374c3df8eed00560062013c003005607a42b885c90aa6058c776801984aa3302004c1e30261001e09f8cd0800b) (ReplayFast.packedGroup 3 0x540de81b1022e26941d7808b000206f408b801500421d8c3b48d430f3e38c47e790371f1615ec0df84f5002d003e0048aec800f26140038db28013020c002400786fe190c2758cbb00c2083c3f587ed0eca1dbc3d98db1065a010407b823100221d0c17086fe800b008400288f1000e00140cd4007927a0016123801500020014006811715460004007800d000a045c0de80070312000402d8022800f00040078167001a001408b81bd000e008c6da81ed0ef21dfc4c28d430f62387c085857b0afe002400c809b20ae2572003c001001e00340028117037a07a410a820d023e001c17b804305c6026c2b98100800f)) (q (ReplayFast.packedGroup 2 0x1604980048007001400480150042000c47f8003001e190c3118009002a008400681b304aa001a001c003001600040048a5680170024001800f0c8600341248009002a00fc11189d28007000401780370012000c209895e8007003400780090006004400a803f0ef61fac0058cbb0072006a008c0010012) (ReplayFast.packedGroup 1 0x247001200140018001002a008400680070006003c466893b13e6045c01e83af0015003e0018ae880030004549400b9d26004a003c003030e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25585 : (runProg 6 (evenMask 217) (s25585,get4 s25585 0) p25585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z797 78),(R Z5592 u50 50),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1755,(R (R Z7078 u44 44) u108 108),Z1755,Z1755⟩,Z2635⟩,⟨⟨Z189,Z4482,Z189,Z189⟩,⟨(R u84 Z1006 84),(R (R Z5757 u53 53) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1898,(R (R Z7548 u44 44) u108 108),Z1898,Z1898⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z415 65),Z4808,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R Z6014 u44 44) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),(R (R Z7799 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3335⟩,⟨⟨Z583,(R Z5321 u50 50),Z583,Z583⟩,⟨Z1562,(R Z6783 u28 28),Z1562,Z1562⟩,Z2407,Z3619⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4194 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5638 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R (R Z7244 u44 44) u108 108),Z1779,Z1779⟩,Z2665⟩,⟨⟨(R u78 Z290 78),Z4558,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1022 84),(R (R Z5784 u53 53) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1975 u118 118),(R (R Z7614 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨Z470,Z4869,Z470,Z470⟩,⟨(R Z1340 u94 94),Z6314,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2180,Z7831,Z2180,Z2180⟩,Z3390⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z5386 u53 53) u117 117),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z6852 u44 44) u108 108),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2449,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5681 u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1817,(R (R Z7287 u44 44) u108 108),Z1817,Z1817⟩,Z2825⟩,⟨⟨(R u71 Z328 71),(R Z4646 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5816 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z497,(R (R Z4894 u53 53) u117 117),Z497,Z497⟩,⟨Z1392,Z6526,Z1392,Z1392⟩,Z2233,Z3472⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),Z6876,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2495,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4356 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R (R Z5721 u38 38) u53 53) u117 117),Z943,Z943⟩,⟨Z1850,(R Z7444 u28 28),Z1850,Z1850⟩,(R u56 Z2885 56)⟩,⟨⟨(R u71 Z361 71),(R (R Z4695 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1191 56),(R (R Z5848 u53 53) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2067,(R Z7761 u28 28),Z2067,Z2067⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z543,(R (R (R Z5273 u22 22) u53 53) u117 117),Z543,Z543⟩,⟨Z1436,(R (R Z6690 u44 44) u108 108),Z1436,Z1436⟩,(R Z2342 u125 125),Z3550⟩,⟨⟨(R u71 Z749 71),Z5474,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z6976,Z1706,Z1706⟩,Z2589,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4002,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z803,(R (R Z5602 u38 38) u50 50),Z803,Z803⟩,⟨Z1759,(R (R Z7148 u44 44) u108 108),Z1759,Z1759⟩,Z2646⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5764 u53 53) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,(R Z7590 u28 28),Z1919,Z1919⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z424 65),(R Z4832 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6102,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2121 121),(R (R Z7808 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3352⟩,⟨⟨Z593,(R Z5346 u50 50),Z593,Z593⟩,⟨(R u93 Z1580 93),(R Z6808 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2415,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4218 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5646 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1791,Z1791⟩,(R u56 Z2683 56)⟩,⟨⟨Z296,Z4582,Z296,Z296⟩,⟨(R u93 Z1060 93),Z5794,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1984 7),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u78 Z477 78),(R Z4875 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1361,Z6370,Z1361,Z1361⟩,⟨Z2187,(R (R Z7844 u44 44) u108 108),Z2187,Z2187⟩,Z3425⟩,⟨⟨(R u78 Z679 78),(R (R Z5393 u53 53) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1639,Z6858,Z1639,Z1639⟩,(R Z2453 u127 127),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4300 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z5693 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,(R Z7354 u28 28),Z1822,Z1822⟩,(R u56 Z2833 56)⟩,⟨⟨(R u71 Z332 71),Z4666,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5823 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3106⟩,⟨⟨Z514,(R Z5196 u22 22),Z514,Z514⟩,⟨Z1423,Z6594,Z1423,Z1423⟩,(R Z2239 u108 108),Z3495⟩,⟨⟨(R u7 Z719 7),(R Z5443 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6881,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2503 u108 108),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4426 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1857,(R Z7450 u28 28),Z1857,Z1857⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z5856 u50 50) u127 127),Z1210,Z1210⟩,⟨(R Z2077 u120 120),(R Z7768 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨Z547,(R (R Z5284 u22 22) u127 127),Z547,Z547⟩,⟨(R u84 Z1440 84),Z6706,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 Z2380 126),Z3569⟩,⟨⟨Z775,Z5483,Z775,Z775⟩,⟨Z1739,(R Z7000 u28 28),Z1739,Z1739⟩,(R Z2608 u118 118),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4018,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5613 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R (R Z7168 u44 44) u108 108),Z1763,Z1763⟩,Z2655⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4530 u38 38) u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5773 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1923 u117 117),(R Z7595 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z436,(R Z4843 u50 50),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6182,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z7813 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨(R Z597 u108 108),Z5361,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1585,(R Z6840 u28 28),Z1585,Z1585⟩,Z2423,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5670,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1799,Z7258,Z1799,Z1799⟩,Z2700⟩,⟨⟨(R u71 Z319 71),(R Z4598 u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5802 u50 50),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z7695 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z481,(R Z4882 u127 127),Z481,Z481⟩,⟨Z1370,Z6422,Z1370,Z1370⟩,⟨Z2207,(R (R Z7849 u44 44) u108 108),Z2207,Z2207⟩,Z3433⟩,⟨⟨(R u78 Z691 78),(R Z5402 u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1649,Z6864,Z1649,Z1649⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4326 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R (R Z5698 u53 53) u117 117),Z910,Z910⟩,⟨Z1830,Z7372,Z1830,Z1830⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4677 u50 50) u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5833 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2030,Z2030⟩,(R Z3120 u108 108)⟩,⟨⟨Z522,(R Z5217 u22 22),Z522,Z522⟩,⟨Z1427,Z6634,Z1427,Z1427⟩,Z2310,Z3503⟩,⟨⟨(R u71 Z733 71),(R Z5454 u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6920,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2521 57),Z3854⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4450,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5741 u38 38) u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1866 u108 108),(R (R Z7470 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2081 u120 120),Z7780,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3317⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5298 u22 22) u50 50),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1490 93),(R (R Z6744 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u126 Z2388 126),Z3609⟩,⟨⟨(R Z779 u14 14),(R (R Z5490 u53 53) u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1744,Z7024,Z1744,Z1744⟩,Z2613,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4034 u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5626 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R (R Z7211 u44 44) u108 108),Z1768,Z1768⟩,Z2661⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4546 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1018 84),(R (R Z5778 u50 50) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1961,Z7602,Z1961,Z1961⟩,Z3018⟩,⟨⟨Z460,(R Z4854 u38 38),Z460,Z460⟩,⟨Z1328,(R (R Z6218 u44 44) u108 108),Z1328,Z1328⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7826,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R Z621 u14 14),(R (R Z5378 u53 53) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1606,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1606,Z1606⟩,Z2429,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4266,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,(R Z5674 u50 50),Z895,Z895⟩,⟨Z1813,(R (R Z7268 u44 44) u108 108),Z1813,Z1813⟩,(R u84 Z2707 84)⟩,⟨⟨(R u71 Z324 71),(R Z4618 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5807 u53 53) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z7727 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u78 Z485 78),(R Z4888 u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1388,Z6502,Z1388,Z1388⟩,(R Z2213 u44 44),Z3445⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5408 u53 53) u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1653 u94 94),(R (R Z6870 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2482,Z3760⟩⟩,⟨⟨⟨Z87,Z4338,Z87,Z87⟩,⟨(R Z938 u20 20),(R Z5712 u38 38),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u44 44),(R Z7413 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u56 (R u54 Z2879 54) 56)⟩,⟨⟨(R u7 Z341 7),(R Z4686 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R Z7754 u28 28),Z2048,Z2048⟩,(R u126 Z3202 126)⟩,⟨⟨Z535,(R (R (R Z5254 u22 22) u53 53) u117 117),Z535,Z535⟩,⟨(R u84 Z1431 84),Z6650,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2321 u61 61),Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5467 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z6926,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2542 121),Z3861⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4466 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1870 u108 108),(R (R Z7484 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z392 1),(R (R Z4795 u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5974,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R (R Z7792 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨Z575,(R (R (R Z5303 u22 22) u53 53) u117 117),Z575,Z575⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6771,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u126 (R u78 Z2394 78) 126),Z3614⟩,⟨⟨(R u78 Z787 78),(R (R Z5499 u53 53) u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1751,(R (R Z7032 u44 44) u108 108),Z1751,Z1751⟩,Z2629,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z798 78),(R (R Z5594 u53 53) u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1756,(R (R Z7103 u44 44) u108 108),Z1756,Z1756⟩,Z2638⟩,⟨⟨Z194,(R Z4490 u50 50),Z194,Z194⟩,⟨(R u84 Z1007 84),Z5759,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,(R (R Z7557 u44 44) u108 108),Z1899,Z1899⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4809 u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6022,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2115 121),Z7801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337⟩,⟨⟨Z584,Z5322,Z584,Z584⟩,⟨Z1563,(R (R Z6789 u44 44) u108 108),Z1563,Z1563⟩,Z2409,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4206 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z7248 u28 28),Z1787,Z1787⟩,Z2666⟩,⟨⟨(R u78 Z291 78),Z4562,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5785 u53 53) u117 117) u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z1976 u118 118),(R (R Z7623 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u78 Z472 78),(R Z4870 u50 50),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,(R (R Z6334 u44 44) u108 108),Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z7835,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3415⟩,⟨⟨(R u78 Z632 78),Z5388,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6853,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2450 u127 127),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4297 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R Z5686 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,(R (R Z7288 u44 44) u108 108),Z1818,Z1818⟩,(R u56 Z2830 56)⟩,⟨⟨(R u71 Z329 71),(R Z4650 u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5817 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z7739 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z499,Z4896,Z499,Z499⟩,⟨Z1393,Z6530,Z1393,Z1393⟩,(R Z2236 u108 108),Z3488⟩,⟨⟨(R u7 Z713 7),(R Z5437 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R (R Z6878 u44 44) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2500,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4362,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5724 u38 38) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1851,(R Z7446 u28 28),Z1851,Z1851⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z362 71),Z4702,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1202 56),(R Z5852 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2069,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2069,Z2069⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z544,(R (R Z5279 u22 22) u50 50),Z544,Z544⟩,⟨(R u84 Z1437 84),(R (R Z6694 u44 44) u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2344 u125 125),Z3563⟩,⟨⟨(R u71 Z751 71),(R Z5475 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z6978 u44 44) u108 108),Z1712,Z1712⟩,Z2596,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4006 u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,(R (R (R Z5604 u38 38) u53 53) u117 117),Z809,Z809⟩,⟨Z1760,(R (R Z7154 u44 44) u108 108),Z1760,Z1760⟩,Z2647⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1011 84),(R Z5767 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1920 u117 117),(R Z7592 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z427 65),Z4833,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6134,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2123 121),Z7809,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3353⟩,⟨⟨(R Z594 u108 108),(R (R Z5348 u53 53) u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u93 Z1581 93),(R (R Z6814 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2417,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4222 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5653 u38 38),Z859,Z859⟩,⟨Z1793,(R Z7254 u28 28),Z1793,Z1793⟩,Z2694⟩,⟨⟨(R u7 Z316 7),(R Z4586 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u117 117),(R Z5796 u50 50),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z7692 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u78 Z478 78),Z4876,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1363 u28 28),(R (R Z6386 u44 44) u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u108 108),(R (R Z7845 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3427⟩,⟨⟨(R u78 Z680 78),(R Z5396 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1640,(R (R Z6859 u44 44) u108 108),Z1640,Z1640⟩,Z2454,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4306,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R (R (R Z5694 u50 50) u53 53) u117 117),Z907,Z907⟩,⟨Z1824,(R Z7355 u28 28),Z1824,Z1824⟩,(R u56 Z2834 56)⟩,⟨⟨(R u71 Z333 71),(R Z4670 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z7745 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3115⟩,⟨⟨Z515,(R (R (R Z5204 u22 22) u53 53) u117 117),Z515,Z515⟩,⟨Z1424,Z6602,Z1424,Z1424⟩,(R Z2240 u108 108),Z3498⟩,⟨⟨(R u7 Z722 7),Z5444,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z6883,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2505 u108 108),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4430,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5737 u38 38) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1860,(R Z7451 u28 28),Z1860,Z1860⟩,(R u56 Z2897 56)⟩,⟨⟨(R u71 Z367 71),(R Z4730 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2078,Z7777,Z2078,Z2078⟩,(R u126 Z3303 126)⟩,⟨⟨Z548,(R (R (R Z5288 u22 22) u53 53) u117 117),Z548,Z548⟩,⟨Z1443,Z6710,Z1443,Z1443⟩,(R u126 Z2382 126),Z3570⟩,⟨⟨Z776,(R Z5487 u127 127),Z776,Z776⟩,⟨Z1740,Z7003,Z1740,Z1740⟩,Z2610,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4022,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z821 1),(R Z5619 u50 50),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1764,Z7172,Z1764,Z1764⟩,Z2658⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4534 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),(R Z5774 u50 50),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1951,(R Z7596 u28 28),Z1951,Z1951⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z440,(R (R Z4845 u53 53) u117 117),Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z6198,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2131,Z7815,Z2131,Z2131⟩,Z3373⟩,⟨⟨(R Z598 u108 108),(R Z5362 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u93 Z1590 93),(R Z6841 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2426,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4246 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R Z5671 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1802,(R (R Z7261 u44 44) u108 108),Z1802,Z1802⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z320 71),Z4602,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5803 u50 50) u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z7708 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z482,(R Z4883 u50 50),Z482,Z482⟩,⟨Z1373,(R (R Z6434 u44 44) u108 108),Z1373,Z1373⟩,⟨Z2209,(R (R Z7850 u44 44) u108 108),Z2209,Z2209⟩,Z3434⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5403 u50 50),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1650,(R (R Z6865 u44 44) u108 108),Z1650,Z1650⟩,(R (R Z2478 u46 46) u64 64),Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4330,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R (R Z5703 u53 53) u117 117),Z915,Z915⟩,⟨Z1831,Z7375,Z1831,Z1831⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4678 u50 50) u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),(R Z7751 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R Z3121 u108 108)⟩,⟨⟨Z523,(R (R (R Z5218 u22 22) u53 53) u117 117),Z523,Z523⟩,⟨(R u84 Z1428 84),(R (R Z6638 u44 44) u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2316 u46 46) u61 61),Z3505⟩,⟨⟨(R u71 Z736 71),(R (R Z5458 u38 38) u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z6922 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2530 u50 50) u53 53),Z3858⟩⟩,⟨⟨⟨Z163,(R (R Z4454 u53 53) u117 117),Z163,Z163⟩,⟨(R u84 Z999 84),(R (R (R Z5742 u38 38) u50 50) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1867,Z7471,Z1867,Z1867⟩,(R u57 Z2945 57)⟩,⟨⟨Z386,(R Z4782 u22 22),Z386,Z386⟩,⟨(R Z1232 u120 120),(R Z5868 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2082 u120 120),Z7781,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3318⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6754 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u126 (R u78 Z2390 78) 126),Z3610⟩,⟨⟨(R Z780 u14 14),(R Z5494 u50 50),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1746,Z7026,Z1746,Z1746⟩,Z2619,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z5628 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z7217 u28 28),Z1770,Z1770⟩,Z2662⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R Z4547 u38 38),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u84 Z1019 84),(R (R Z5779 u53 53) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1963,Z7603,Z1963,Z1963⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4855 u38 38) u53 53) u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),Z6222,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7827 u44 44) u108 108),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3385⟩,⟨⟨(R u78 Z626 78),Z5382,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1614,(R Z6845 u28 28),Z1614,Z1614⟩,Z2438,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R (R Z5676 u53 53) u117 117),Z897,Z897⟩,⟨Z1814,(R (R Z7274 u44 44) u108 108),Z1814,Z1814⟩,(R u84 Z2708 84)⟩,⟨⟨(R u71 Z325 71),(R Z4619 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5810 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z7728 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨Z490,(R Z4889 u50 50),Z490,Z490⟩,⟨Z1389,Z6506,Z1389,Z1389⟩,(R Z2214 u44 44),Z3447⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5410,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1654 u94 94),Z6872,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2488,Z3762⟩⟩,⟨⟨⟨Z88,Z4342,Z88,Z88⟩,⟨(R Z940 u20 20),(R (R (R Z5713 u38 38) u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1844 u44 44),(R (R Z7419 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨(R u7 Z342 7),(R Z4687 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5841 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2049 56),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u126 Z3205 126)⟩,⟨⟨Z538,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z538,Z538⟩,⟨Z1433,(R (R Z6658 u44 44) u108 108),Z1433,Z1433⟩,Z2332,Z3546⟩,⟨⟨(R u71 Z745 71),Z5468,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6929,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2547 121),Z3862⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4470 u38 38),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1003 84),Z5753,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,(R (R Z7485 u44 44) u108 108),Z1871,Z1871⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z398 1),Z4804,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5978,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),(R (R Z7793 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3325⟩,⟨⟨Z577,(R (R (R Z5308 u22 22) u53 53) u117 117),Z577,Z577⟩,⟨Z1553,Z6774,Z1553,Z1553⟩,Z2401,Z3615⟩,⟨⟨(R u78 Z788 78),(R Z5502 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1752,(R Z7043 u28 28),Z1752,Z1752⟩,Z2632,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z799 78),Z5596,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1757,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1757,Z1757⟩,Z2644⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5760 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,(R (R Z7561 u44 44) u108 108),Z1902,Z1902⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z421 65),(R Z4812 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z6086 u44 44) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z7803,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨Z586,(R (R Z5323 u53 53) u117 117),Z586,Z586⟩,⟨(R Z1574 u29 29),Z6790,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2412,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4210 u22 22) u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5642 u50 50) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z7250 u28 28),Z1788,Z1788⟩,(R u56 Z2671 56)⟩,⟨⟨Z292,(R Z4566 u50 50),Z292,Z292⟩,⟨(R u93 Z1051 93),(R Z5790 u50 50),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R (R Z7627 u44 44) u108 108),Z1977,Z1977⟩,(R u57 Z3030 57)⟩,⟨⟨(R u78 Z473 78),(R (R Z4872 u53 53) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R (R Z7837 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3422⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5389 u127 127),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1637,Z6856,Z1637,Z1637⟩,(R Z2451 u127 127),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4298 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z5687 u50 50),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1819,(R (R Z7289 u44 44) u108 108),Z1819,Z1819⟩,(R u56 Z2831 56)⟩,⟨⟨(R u71 Z330 71),Z4654,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5819 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z7742 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3102⟩,⟨⟨Z503,(R Z4897 u127 127),Z503,Z503⟩,⟨Z1421,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1421,Z1421⟩,(R Z2237 u108 108),Z3489⟩,⟨⟨(R u7 Z714 7),Z5438,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R Z6879 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2501 u108 108),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4366 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1854,(R Z7448 u28 28),Z1854,Z1854⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u71 Z364 71),(R Z4706 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2071,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2071,Z2071⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z545,(R Z5280 u22 22),Z545,Z545⟩,⟨(R u84 Z1438 84),(R (R Z6698 u44 44) u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2345 u125 125),Z3564⟩,⟨⟨Z758,Z5476,Z758,Z758⟩,⟨Z1714,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1714,Z1714⟩,Z2602,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4010,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5607 u38 38) u127 127),Z811,Z811⟩,⟨Z1761,(R (R Z7163 u44 44) u108 108),Z1761,Z1761⟩,Z2648⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4518 u38 38),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5768 u50 50),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1921 u117 117),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4834 u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z6138,Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z7810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3355⟩,⟨⟨(R Z595 u108 108),(R Z5357 u50 50),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u93 Z1582 93),(R (R Z6835 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2418,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4230 u22 22) u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R (R Z5659 u38 38) u53 53) u117 117),Z864,Z864⟩,⟨Z1794,(R Z7255 u28 28),Z1794,Z1794⟩,Z2695⟩,⟨⟨(R u7 Z317 7),Z4590,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5800,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z479 78),(R Z4877 u50 50),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1364 u28 28),Z6394,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z7846,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u78 Z683 78),(R Z5397 u50 50),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1641,Z6860,Z1641,Z1641⟩,Z2463,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4310 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z5696 u50 50),Z908,Z908⟩,⟨Z1825,(R Z7357 u28 28),Z1825,Z1825⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z4673 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5827 u50 50) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z7746 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3118 u108 108)⟩,⟨⟨Z518,(R Z5210 u22 22),Z518,Z518⟩,⟨(R u84 Z1425 84),(R (R Z6614 u44 44) u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2241,Z3500⟩,⟨⟨(R u7 Z723 7),Z5447,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z6901,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2506 u108 108),Z3833⟩⟩,⟨⟨⟨Z141,Z4434,Z141,Z141⟩,⟨(R u84 Z952 84),(R (R Z5738 u38 38) u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1863,(R Z7452 u28 28),Z1863,Z1863⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4768 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2079 u120 120),(R (R Z7778 u44 44) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3306 126)⟩,⟨⟨Z551,(R (R (R Z5294 u22 22) u53 53) u117 117),Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z6727 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u126 (R u78 Z2384 78) 126),Z3572⟩,⟨⟨Z777,(R Z5488 u50 50),Z777,Z777⟩,⟨Z1741,(R (R Z7012 u44 44) u108 108),Z1741,Z1741⟩,(R Z2611 u118 118),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R (R Z5621 u53 53) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z7192 u28 28),Z1765,Z1765⟩,Z2659⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4537 u38 38) u53 53) u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1016 84),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1954,Z7598,Z1954,Z1954⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z450,Z4847,Z450,Z450⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6206,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R (R Z7823 u44 44) u108 108),Z2136,Z2136⟩,Z3375⟩,⟨⟨Z599,(R (R Z5367 u38 38) u50 50),Z599,Z599⟩,⟨(R u93 Z1591 93),(R Z6842 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2427,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4247 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5672,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1805,Z7262,Z1805,Z1805⟩,(R u84 Z2702 84)⟩,⟨⟨(R u71 Z321 71),(R (R Z4606 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5805 u50 50),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R (R Z7714 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z483 78),Z4884,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1374,Z6442,Z1374,Z1374⟩,⟨(R Z2210 u44 44),(R (R Z7851 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3437⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z5404 u50 50) u53 53) u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1651,Z6867,Z1651,Z1651⟩,(R (R Z2479 u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4332,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R (R (R Z5704 u53 53) u117 117) u127 127),Z917,Z917⟩,⟨Z1834,(R (R Z7388 u44 44) u108 108),Z1834,Z1834⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5837 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2038 56),(R Z7752 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3123 u108 108)⟩,⟨⟨Z525,(R Z5235 u22 22),Z525,Z525⟩,⟨(R u84 Z1429 84),Z6642,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2318 u46 46) u61 61),Z3506⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z6923,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2535 121),Z3859⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4456 u53 53) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1000 84),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1868 u108 108),(R (R Z7479 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z2946 57)⟩,⟨⟨Z387,(R Z4788 u38 38),Z387,Z387⟩,⟨Z1235,(R (R (R Z5871 u53 53) u117 117) u127 127),Z1235,Z1235⟩,⟨Z2083,(R (R Z7787 u44 44) u108 108),Z2083,Z2083⟩,Z3319⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5301 u22 22) u50 50),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z6760 u44 44) u108 108),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u126 Z2391 126),Z3611⟩,⟨⟨Z783,(R (R (R Z5495 u50 50) u53 53) u117 117),Z783,Z783⟩,⟨Z1749,(R (R Z7027 u44 44) u108 108),Z1749,Z1749⟩,Z2620,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z5632 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z7218,Z1771,Z1771⟩,Z2663⟩,⟨⟨(R u78 Z287 78),(R (R Z4550 u38 38) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1020 84),Z5781,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1971 u118 118),Z7604,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z467 78),(R (R Z4864 u53 53) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1337 u94 94),Z6282,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7828 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z5383,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6846 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2440,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4278,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,(R Z5679 u127 127),Z899,Z899⟩,⟨Z1815,Z7275,Z1815,Z1815⟩,(R u84 Z2712 84)⟩,⟨⟨(R u71 Z326 71),Z4630,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5812 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R (R Z7729 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z493,(R (R (R Z4890 u50 50) u53 53) u117 117),Z493,Z493⟩,⟨Z1390,(R (R Z6518 u44 44) u108 108),Z1390,Z1390⟩,Z2215,Z3469⟩,⟨⟨Z705,(R Z5411 u127 127),Z705,Z705⟩,⟨(R Z1655 u94 94),(R (R Z6874 u44 44) u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2489,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4346 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5719 u38 38) u50 50),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,Z7420,Z1845,Z1845⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R u7 Z343 7),(R (R Z4689 u50 50) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R (R Z5842 u50 50) u127 127),Z1177,Z1177⟩,⟨Z2057,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2057,Z2057⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z540,(R Z5268 u22 22),Z540,Z540⟩,⟨(R u84 Z1434 84),Z6666,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2336,Z3547⟩,⟨⟨(R u71 Z746 71),(R (R Z5469 u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6931,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),Z3863⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4474,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1004 84),Z5754,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1893 u38 38),(R (R (R Z7527 u28 28) u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u1 Z401 1),Z4806,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5994,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2093 57),Z7796,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3326⟩,⟨⟨Z578,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z578,Z578⟩,⟨Z1558,(R (R Z6775 u44 44) u108 108),Z1558,Z1558⟩,Z2402,Z3616⟩,⟨⟨(R u78 Z795 78),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1753,(R (R Z7049 u44 44) u108 108),Z1753,Z1753⟩,Z2633,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z800 78),(R Z5597 u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1758,(R (R Z7141 u44 44) u108 108),Z1758,Z1758⟩,Z2645⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4498 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1009 84),Z5761,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1908,(R (R Z7562 u44 44) u108 108),Z1908,Z1908⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z422 65),Z4831,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z6094,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z7806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨Z589,(R Z5326 u127 127),Z589,Z589⟩,⟨(R Z1579 u29 29),(R (R Z6802 u44 44) u108 108),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2413,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4214 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5643 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z7252 u28 28),Z1790,Z1790⟩,(R u56 Z2672 56)⟩,⟨⟨(R u78 Z293 78),Z4570,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1054 93),(R (R Z5792 u53 53) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R (R Z7628 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z476,Z4874,Z476,Z476⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R (R Z7843 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3424⟩,⟨⟨(R u93 Z644 93),Z5390,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1638,Z6857,Z1638,Z1638⟩,(R Z2452 u127 127),Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4299 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z5692 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1821,Z7292,Z1821,Z1821⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 Z331 71),(R (R Z4658 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5821,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z7743 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3104⟩,⟨⟨Z512,(R (R (R Z4900 u53 53) u117 117) u127 127),Z512,Z512⟩,⟨(R u84 Z1422 84),(R (R Z6586 u44 44) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2238 u108 108),Z3491⟩,⟨⟨(R u7 Z716 7),(R (R Z5439 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1669 1),(R (R Z6880 u44 44) u108 108),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2502 u108 108),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5732 u38 38) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1856,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1856,Z1856⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u71 Z365 71),(R (R Z4714 u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5855 u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2074,Z2074⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z546,(R (R (R Z5281 u22 22) u53 53) u117 117),Z546,Z546⟩,⟨Z1439,Z6702,Z1439,Z1439⟩,(R Z2346 u125 125),Z3566⟩,⟨⟨Z768,(R (R Z5477 u53 53) u117 117),Z768,Z768⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6999 u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R Z2607 u118 118),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4014,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5611 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R (R Z7167 u44 44) u108 108),Z1762,Z1762⟩,Z2649⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4526 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5770 u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u117 117),(R Z7594 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4838 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6174,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R (R Z7812 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3357⟩,⟨⟨(R Z596 u108 108),(R (R Z5359 u53 53) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1584,(R Z6839 u28 28),Z1584,Z1584⟩,Z2420,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5666 u50 50),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1797,(R Z7256 u28 28),Z1797,Z1797⟩,(R u84 Z2696 84)⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z5801 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z7694 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z480,Z4881,Z480,Z480⟩,⟨(R Z1365 u28 28),Z6406,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,Z7848,Z2204,Z2204⟩,Z3430⟩,⟨⟨(R u78 Z689 78),(R (R Z5399 u53 53) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1642,Z6861,Z1642,Z1642⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R (R Z5697 u50 50) u127 127),Z909,Z909⟩,⟨Z1828,(R (R (R Z7358 u28 28) u44 44) u108 108),Z1828,Z1828⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z4674 u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5828 u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,(R Z7748 u28 28),Z2024,Z2024⟩,Z3119⟩,⟨⟨Z519,(R Z5212 u22 22),Z519,Z519⟩,⟨Z1426,Z6622,Z1426,Z1426⟩,Z2295,Z3501⟩,⟨⟨(R u7 Z725 7),(R (R Z5450 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R Z6913 u44 44) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2507,Z3835⟩⟩,⟨⟨⟨Z156,(R Z4446 u50 50),Z156,Z156⟩,⟨Z969,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z969,Z969⟩,⟨(R Z1865 u108 108),(R (R Z7464 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),(R Z4772 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R (R Z5862 u50 50) u127 127),Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z7779,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z557,(R (R Z5297 u22 22) u127 127),Z557,Z557⟩,⟨(R u93 Z1487 93),(R Z6738 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 Z2386 126),Z3575⟩,⟨⟨Z778,Z5489,Z778,Z778⟩,⟨Z1743,(R (R Z7018 u44 44) u108 108),Z1743,Z1743⟩,(R Z2612 u118 118),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z5624 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R (R Z7198 u44 44) u108 108),Z1767,Z1767⟩,Z2660⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4539 u38 38) u53 53) u117 117),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1017 84),(R Z5777 u50 50),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,(R (R Z7601 u44 44) u108 108),Z1957,Z1957⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z456,(R Z4852 u38 38),Z456,Z456⟩,⟨Z1317,Z6210,Z1317,Z1317⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7825,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5369 u38 38) u53 53) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1604 u127 127),(R Z6843 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2428,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4254,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5673,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1808,Z7264,Z1808,Z1808⟩,Z2706⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5806 u50 50) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z7723 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u78 Z484 78),(R (R Z4885 u53 53) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1381,Z6446,Z1381,Z1381⟩,(R Z2212 u44 44),Z3443⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5407 u50 50) u127 127),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1652,Z6869,Z1652,Z1652⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4334,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R (R Z5711 u38 38) u50 50),Z928,Z928⟩,⟨Z1837,Z7390,Z1837,Z1837⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5838 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),(R Z7753 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3200 126)⟩,⟨⟨Z529,(R (R (R Z5243 u22 22) u53 53) u117 117),Z529,Z529⟩,⟨Z1430,Z6646,Z1430,Z1430⟩,(R (R Z2320 u46 46) u61 61),Z3521⟩,⟨⟨(R u71 Z740 71),Z5464,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6925,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2541 121),Z3860⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4462,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1869 u108 108),(R (R Z7483 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R Z4793 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5962,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R (R Z7791 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨Z573,(R (R (R Z5302 u22 22) u50 50) u127 127),Z573,Z573⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6769 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u126 (R u78 Z2393 78) 126),Z3613⟩,⟨⟨(R u78 Z785 78),(R (R Z5498 u50 50) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1750,(R (R Z7031 u44 44) u108 108),Z1750,Z1750⟩,Z2623,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4190 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5633,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R (R Z7223 u44 44) u108 108),Z1773,Z1773⟩,Z2664⟩,⟨⟨(R u78 Z288 78),Z4554,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1021 84),(R Z5782 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1974 u118 118),(R (R Z7608 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨Z469,Z4868,Z469,Z469⟩,⟨(R Z1339 u94 94),Z6298,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2171,(R (R Z7829 u44 44) u108 108),Z2171,Z2171⟩,Z3388⟩,⟨⟨(R u78 Z629 78),(R Z5384 u50 50),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6847 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2448 u127 127),Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4290 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5680,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1816,(R (R Z7283 u44 44) u108 108),Z1816,Z1816⟩,(R Z2713 u120 120)⟩,⟨⟨(R u71 Z327 71),Z4642,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5813 u53 53) u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z7734 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z496,(R (R Z4893 u50 50) u127 127),Z496,Z496⟩,⟨Z1391,Z6522,Z1391,Z1391⟩,Z2226,Z3471⟩,⟨⟨(R u7 Z707 7),(R (R Z5413 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),Z6875,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2490,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4350,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5720 u38 38),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1847,(R (R Z7440 u44 44) u108 108),Z1847,Z1847⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z344 7),(R (R Z4690 u50 50) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5846 u127 127),Z1182,Z1182⟩,⟨Z2061,(R Z7760 u28 28),Z2061,Z2061⟩,Z3231⟩,⟨⟨Z541,(R (R Z5271 u22 22) u50 50),Z541,Z541⟩,⟨(R u84 Z1435 84),(R (R Z6674 u44 44) u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2339,Z3548⟩,⟨⟨(R u71 Z748 71),(R Z5472 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z6942 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2556 u117 117),Z3864⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4478,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1005 84),(R Z5755 u50 50),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z7542 u44 44) u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z402 1),(R Z4807 u50 50),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z5998,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z7798,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333⟩,⟨⟨Z580,(R (R Z5312 u22 22) u127 127),Z580,Z580⟩,⟨Z1560,Z6777,Z1560,Z1560⟩,Z2404,Z3618⟩,⟨⟨(R u78 Z796 78),(R Z5587 u38 38),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1754,(R Z7072 u28 28),Z1754,Z1754⟩,Z2634,(R Z3971 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25585 ok25585)
