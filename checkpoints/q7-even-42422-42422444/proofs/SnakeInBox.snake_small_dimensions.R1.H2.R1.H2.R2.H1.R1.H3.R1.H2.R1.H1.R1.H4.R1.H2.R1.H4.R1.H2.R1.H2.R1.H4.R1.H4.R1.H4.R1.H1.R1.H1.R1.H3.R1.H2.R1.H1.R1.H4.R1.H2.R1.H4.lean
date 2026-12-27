import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 1044936280029069354) (lf 57349)) (node (lf 1843393) (lf 1117015862219309152) (lf 1843393) (lf 1843393)) (node (lf 106115691405471) (lf 1116994970223247418) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 1103509465611436106) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 614411) (lf 3539285) (lf 614411) (lf 614411)) (node (lf 15637880969) (lf 1008892085149630492) (lf 15637880969) (lf 15637880969)) (node (lf 954875284611965122) (lf 1053952271484534856) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13208400242012188368994) (lf 6051198665889813790732) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1543675923) (lf 85771235917852) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 7527109350565335220276) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921925) (lf 1053959967663226966) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 7453160227091591118868) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 32437673615379) (lf 1008908580441292858) (lf 32437673615379) (lf 32437673615379)) (node (lf 135802102669479) (lf 918834387058524214) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 134702523645972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936127) (lf 8560199059796312801302) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1597573) (lf 3326257) (lf 1044942878038360132) (lf 1597573)) (node (lf 15235113123) (lf 136348770959472) (lf 15235113123) (lf 15235113123)) (node (lf 21475369022) (lf 8265105220901695832128) (lf 21475369022) (lf 21475369022)) (node (lf 53332690034767) (lf 6272559592575707807752) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 819749697698054188) (lf 129204227498147) (lf 129204227498147)) (node (lf 117661570236610) (lf 981896876469731404) (lf 117661570236610) (lf 117661570236610)) (node (lf 57731273498697) (lf 7453160222693544607756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801122323) (lf 981879282806915083) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 900818888232075316) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 1035947768579670106) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7453250299084138692628) (lf 974899) (lf 974899))) (node (node (lf 8043618172539877081226) (lf 105562445217856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 981884781841825846) (lf 16711622839) (lf 16711622839)) (node (lf 14698569875) (lf 1103492969715548186) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 819740901605031964) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570650179) (lf 1035933474928508992) (lf 5570650179) (lf 5570650179)) (node (lf 14967070879) (lf 6272586614173472079880) (lf 14967070879) (lf 14967070879))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 3020251149) (lf 9150503889449974857772) (lf 3020251149) (lf 3020251149)) (node (lf 14027399365) (lf 8265105231896812109908) (lf 14027399365) (lf 14027399365)) (node (lf 7181459499) (lf 8560027917512914272268) (lf 7181459499) (lf 7181459499))) (node (node (lf 14295408773) (lf 981883680853491723) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 8265123228703135580212) (lf 12550824099) (lf 12550824099)) (node (lf 14966989007) (lf 1053968764158951526) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 6493947550754970746902) (lf 2007253) (lf 2007253))) (node (node (lf 8117414155484147122316) (lf 112157702848523) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559987) (lf 864793390553235514) (lf 105016045559987) (lf 105016045559987)) (node (lf 16577716439) (lf 1103496269055787046) (lf 16577716439) (lf 16577716439)) (node (lf 3244301) (lf 8781587012478017601562) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 900805694092541980) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 963880278131654728) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 8781442887394336833544) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 94565517000748) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 1117009263874310228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925797) (lf 8781442889593360089100) (lf 925797) (lf 925797))) (node (node (lf 14429708439) (lf 981884780365135883) (lf 14429708439) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 7822257256844736544822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901283135817486237712) (lf 1103509461182251016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 7231889371298733047830) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579351) (lf 1008923970718318603) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 963872581550260282) (lf 12953559213) (lf 12953559213)) (node (lf 1549304248956256328) (lf 1103512762401538096) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548869) (lf 3309863) (lf 8191264189316566958122) (lf 548869)) (node (lf 2617548835) (lf 128652189450340) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 900825485301841984) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 1103512766159634536) (lf 14832853205) (lf 14832853205))) (node (node (lf 1663115) (lf 3342681) (lf 1663115) (lf 1663115)) (node (lf 1044936279761125512) (lf 1035913683048103964) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 954875284410613892) (lf 8265096220299510841420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 828743704692031500) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 819749693805658123) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 837768494254080052) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 1053959968065929302) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 6051225691885624573972) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897410068490) (lf 102262098051083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 954863183272247350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933443) (lf 1103509461987557396) (lf 5704933443) (lf 5704933443)) (node (lf 16040845503) (lf 828752501724708890) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1071967774337515594) (lf 1335443)) (node (lf 55528894341157) (lf 7527082315773431414812) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575613) (lf 9150548936441364922432) (lf 12953575613) (lf 12953575613)) (node (lf 12913153249393488019486) (lf 7674512142180183867400) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552966797) (lf 3391845) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 7822284272944942678060) (lf 129205167055019) (lf 129205167055019)) (node (lf 126458200178882) (lf 1008918474234003532) (lf 126458200178882) (lf 126458200178882)) (node (lf 66528037642341) (lf 6125012663782550487052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182981046450943836164) (lf 94567328940076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864788446912544912) (lf 918833286741590068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990904631520952460) (lf 1053965465221365856) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669))) (node (node (lf 156132597514252) (lf 1116998270033264704) (lf 156132597514252) (lf 156132597514252)) (node (lf 1515701) (lf 9150593966940080570422) (lf 1515701) (lf 1515701)) (node (lf 5704818709) (lf 134702523777060) (lf 5704818709) (lf 5704818709)) (node (lf 3318163) (lf 7453277323980437848090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3326271) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 7527109337371195686940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 8265060189303468556360) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 7453178234893030866952) (lf 1843297) (lf 1843297))) (node (node (lf 1302673) (lf 3473779) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399305) (lf 9150548947436481200212) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962059) (lf 7453232280287582666764) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283269) (lf 1035926879670681652) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 1008905279289163828) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040714443) (lf 1103463281693196296) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 8781343815899115896854) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596059) (lf 963886874261880843) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 900822186766958650) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272597) (lf 134702523826218) (lf 6510272597) (lf 6510272597)) (node (lf 3211535) (lf 8560054952304818077732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 918820093407363100) (lf 12416508041) (lf 12416508041)) (node (lf 97926090784102505085681668) (lf 981894676641169480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442787) (lf 1044936277747367944) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219409) (lf 774704907143184412) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1053936878321745964) (lf 7449485359) (lf 7449485359)) (node (lf 120410282221763) (lf 9150639019429028773972) (lf 120410282221763) (lf 120410282221763)) (node (lf 827437) (lf 936849886958714892) (lf 827437) (lf 827437))) (node (node (lf 1237141) (lf 100064887078966) (lf 1237141) (lf 1237141)) (node (lf 30239992635415) (lf 9150422830154240180278) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858317001) (lf 1103475376589717516) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315284664) (lf 8781415873493153955862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15100797085) (lf 117657073221718) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 981886980865081402) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 134704134553680) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 999900283486847014) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3244331) (lf 7453340386469849055280) (lf 286731)) (node (lf 11208532131) (lf 136348770959460) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 918839884616663104) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217805837) (lf 3490139) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1035913683719208988) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503794371) (lf 9150539935839179931724) (lf 15503794371) (lf 15503794371)) (node (lf 15504007335) (lf 7674512144379207122956) (lf 15504007335) (lf 15504007335))) (node (node (lf 10403111059) (lf 900814488306286603) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 7822284277342989189172) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 8634085152666482901082) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 7231817312605183361044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120407060603027) (lf 954868679756480523) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150867) (lf 134702523662358) (lf 14430150867) (lf 14430150867)) (node (lf 140753462083774) (lf 6494001596149522546714) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1089541) (lf 3424567) (lf 7674755366246876266558) (lf 1089541)) (node (lf 12148056227) (lf 810733702350274588) (lf 12148056227) (lf 12148056227)) (node (lf 17248559295) (lf 1008911876358930496) (lf 17248559295) (lf 17248559295)) (node (lf 123710025195679) (lf 6272568599774962565128) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046286980976582794) (lf 3342697) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 7822320301741961707564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120437257) (lf 112157703045196) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7453178237092054122508) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14295408787) (lf 1116987274916986924) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 8265096207105371308084) (lf 3959873587) (lf 3959873587)) (node (lf 6376005711) (lf 1053965465624068192) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7453340371076686266388) (lf 2023651) (lf 2023651))) (node (node (lf 10537361549) (lf 109960491728968) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 1116992771199893558) (lf 16711688377) (lf 16711688377)) (node (lf 1098999269653364884) (lf 1103509463061299236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178761) (lf 909828290133966874) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150422815860589019164) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 7896161336625625464904) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 6494001586253917896712) (lf 15101321425) (lf 15101321425))) (node (node (lf 1433739) (lf 3375481) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 981879283478380588) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 7453250294686092181516) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10256632915856606773254) (lf 98965375549492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 1053941275965554740) (lf 169328347742228) (lf 169328347742228)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7674584207470803320854) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302683) (lf 1008922871206674439) (lf 1302683) (lf 1302683)) (node (lf 855787295844155546) (lf 918836586081779770) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120967255) (lf 1103509463463952426) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 7453340379872779288612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13490004101) (lf 3178833) (lf 13490004101) (lf 13490004101)) (node (lf 11879620745) (lf 954848890426392604) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943860034904068) (lf 1008916275210747976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026940557) (lf 864776899690758172) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 7084369478396991160372) (lf 4228243495) (lf 4228243495)) (node (lf 129206509461699) (lf 8634058128869695373398) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929871) (lf 7674755338759085572108) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220745) (lf 864793387331960843) (lf 1220745) (lf 1220745)) (node (lf 11437260579116744491030) (lf 864791191529979958) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 114912724066449) (lf 1103496267310956556) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105565) (lf 8560081966206000955414) (lf 2105565) (lf 2105565))) (node (node (lf 1286289) (lf 119856096378970) (lf 1286289) (lf 1286289)) (node (lf 35738356244527) (lf 9150593969139103825978) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350219) (lf 1103489673596534846) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293467) (lf 7674755353052736733222) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 8781560002974881234992) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 128652189499498) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 954868680830386240) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 7674476113383164837896) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017453136196747268) (lf 3244383) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 7527082324569524437036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430101699) (lf 963882477960216652) (lf 14430101699) (lf 14430101699)) (node (lf 9076870068535266394278) (lf 5682272791614206427148) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 9150449850652492824628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 112713566560397) (lf 1053962166686482522) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 7453223277486374420500) (lf 7584161841) (lf 7584161841))) (node (node (lf 6862900449933387776138) (lf 981890281211904064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 9150548930943806783542) (lf 12416639157) (lf 12416639157)) (node (lf 14698602707) (lf 1103509462121775126) (lf 14698602707) (lf 14698602707)) (node (lf 2105537) (lf 7674593216869081333786) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 12148056197) (lf 7527091322972686172188) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 1035933474257403968) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 122610245099727) (lf 7674521149379438624776) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385041) (lf 3260783) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 9150621000632472748108) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 6272631652368769122316) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537312389) (lf 864790088797028363) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 8265105214304626065460) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 1117019159478976612) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8781559987581718446100) (lf 1859763) (lf 1859763))) (node (node (lf 12684861589) (lf 981896874993221643) (lf 12684861589) (lf 12684861589)) (node (lf 32439015923739) (lf 7379562422871689527354) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761367) (lf 134702523793446) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 8781532969282489057306) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652258) (lf 864776897878818844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 8634031099575349706824) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 7453250292487068925960) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 1008900882047959084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979639883) (lf 9150593983432754987092) (lf 58829979639883) (lf 58829979639883)) (node (lf 925803) (lf 7231916387398939181068) (lf 925803) (lf 925803))) (node (node (lf 84023517546408279781031942) (lf 864791193341919286) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 9150620987438333214772) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418185) (lf 1103486371437723656) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023639) (lf 7453232285785140805654) (lf 2023639) (lf 2023639))) (node (node (lf 10671579287) (lf 116557561495636) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 954865382295502906) (lf 12685107381) (lf 12685107381)) (node (lf 8120868937) (lf 1103492971191943216) (lf 8120868937) (lf 8120868937)) (node (lf 3277077) (lf 828755801064947750) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138699) (lf 3342673) (lf 1138699) (lf 1138699)) (node (lf 15637717129) (lf 8634040082585348653084) (lf 15637717129) (lf 15637717129)) (node (lf 117111747322053) (lf 109958679789640) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 8781559980984648679432) (lf 1892455) (lf 1892455))) (node (node (lf 1450129) (lf 954848892238331932) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 819754095744565300) (lf 11879702695) (lf 11879702695)) (node (lf 8634004080183119200394) (lf 8634085150467459645526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666798638) (lf 6124994653782087483412) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 101165137297544) (lf 954865381221548043) (lf 101165137297544) (lf 101165137297544)) (node (lf 101717107957927) (lf 900819987743703094) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265082710607389065360) (lf 1103472078591655956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 7453367393773962166294) (lf 1810621) (lf 1810621))) (node (node (lf 15100780689) (lf 1117012563684425818) (lf 15100780689) (lf 15100780689)) (node (lf 11732417495893935505438) (lf 1116994970223149114) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 1103492972534120516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7453277332776530870314) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 7453340383171314171946) (lf 90117)) (node (lf 15101075601) (lf 126450683117579) (lf 15101075601) (lf 15101075601)) (node (lf 12953575611) (lf 7822320312737077985344) (lf 12953575611) (lf 12953575611)) (node (lf 990912328639266970) (lf 1103509466014089296) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1155211) (lf 3178841) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8486511165991677591580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 9150639012831959007304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 1035913685531148316) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 7822257255745224917044) (lf 16040452267) (lf 16040452267)) (node (lf 5436448843) (lf 117655261184086) (lf 5436448843) (lf 5436448843)) (node (lf 131407411994799) (lf 7674521155976508391444) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738740763) (lf 102261292744715) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 9150503894947532996662) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 1103486372243030036) (lf 1728595) (lf 1728595)) (node (lf 17248805055) (lf 8781559988681230073878) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1204363) (lf 3375413) (lf 936859785516154954) (lf 1204363)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028272) (lf 963875880085143616) (lf 175926223028272) (lf 175926223028272)) (node (lf 52232909938767) (lf 6493920521460625080328) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 7527109346167288709164) (lf 129205167038635) (lf 129205167038635)) (node (lf 126457663258818) (lf 9150566957436944203852) (lf 126457663258818) (lf 126457663258818)) (node (lf 66528037642343) (lf 7674521151578461880332) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 29139004465157) (lf 1008900880973791243) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 900818889037381684) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989769924) (lf 1053962167089184858) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 7674611227969055965204) (lf 811059) (lf 811059))) (node (node (lf 1286173) (lf 1053947873035026443) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 1008906378800791606) (lf 16711622839) (lf 16711622839)) (node (lf 8043744303020015894674) (lf 1103509462390210586) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 7674611231267590848538) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 9150404801462079504412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6644392003) (lf 1053947873438023744) (lf 6644392003) (lf 6644392003)) (node (lf 14967038159) (lf 6493947543058389352456) (lf 14967038159) (lf 14967038159))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 963886875201421396) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 8781388846397831544844) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295670933) (lf 981883684142137396) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 981883681524891700) (lf 12550824083) (lf 12550824083)) (node (lf 16040730831) (lf 1117019159479058534) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 828747003898052630) (lf 2007221) (lf 2007221))) (node (node (lf 1302559) (lf 112159515082828) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 9150449853951027707962) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038103) (lf 1103509463195516966) (lf 14967038103) (lf 14967038103)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 900805694897848348) (lf 12416589991) (lf 12416589991)) (node (lf 55530505183301) (lf 8634040106774604464200) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 882806691161735176) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 1116987273641754668) (lf 3288719403) (lf 3288719403)) (node (lf 113813212455107) (lf 1035944470044786772) (lf 113813212455107) (lf 113813212455107)) (node (lf 925773) (lf 855785093665898508) (lf 925773) (lf 925773))) (node (node (lf 14429905047) (lf 981884783653765174) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424645268) (lf 837769592960401462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461298487312) (lf 1103512759717183496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 7453250300183650320406) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 1008923973604081750) (lf 14966841503) (lf 14966841503)) (node (lf 12953559197) (lf 963872582355566650) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 134702926594110) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 8560199070791429079082) (lf 155655)) (node (lf 2885984291) (lf 7517011979) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 900825486107148352) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 5460866824533992112136) (lf 14832853197) (lf 14832853197))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230536) (lf 1053928081826021404) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 954875284611965060) (lf 954875277900152908) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 7010429357724455305228) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403094675) (lf 819749699509993516) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 9150422829054728552500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167996941) (lf 1117010363386036310) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 6125012668180596998164) (lf 16040911023) (lf 16040911023))) (node (node (lf 102815008792731) (lf 102263910432826) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 8486457137089800208438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107619411) (lf 1103512760522489876) (lf 6107619411) (lf 6107619411)) (node (lf 140753999085790) (lf 7453223280784909303834) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1044949475108126800) (lf 1597587)) (node (lf 10773132750418740527108) (lf 7822230220953321111580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389105) (lf 981890278594658368) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 8781316786604770230280) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 6346382602072256233604) (lf 3359079) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 864785693166534700) (lf 129205167022243) (lf 129205167022243)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 6272586616372495335436) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981059645083369476) (lf 1053936880133685292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 918833287546896436) (lf 1466419) (lf 1466419)) (node (lf 990906280989720716) (lf 123152819322976) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007267) (lf 8781442893991406600212) (lf 2007267) (lf 2007267))) (node (node (lf 1279038238836817932) (lf 954873077803057159) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 1035927976699265078) (lf 16711622837) (lf 16711622837)) (node (lf 1531270608053633044) (lf 1103489671851704356) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 7674638252865355120666) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 8264979100320919928860) (lf 12282290339) (lf 12282290339)) (node (lf 14161584323) (lf 918844281857867848) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 7674539163777948139528) (lf 6510338129) (lf 6510338129))) (node (node (lf 1433745) (lf 3506547) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 8265105209906579554348) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012041) (lf 8265123246295321624660) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962027) (lf 7674593209172499939340) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822230220957683957892) (lf 1053941278180196404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347856932) (lf 1008905280094470196) (lf 169328347856932) (lf 169328347856932)) (node (lf 1827023) (lf 1103464381204840456) (lf 1827023) (lf 1827023)) (node (lf 8121147447) (lf 6272631657866327261206) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 963886877818667092) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 900822187572265018) (lf 102816351084699) (lf 102816351084699)) (node (lf 5839167561) (lf 1103486373719425066) (lf 5839167561) (lf 5839167561)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989884648439812) (lf 3195211) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637880999) (lf 7896161312436369653788) (lf 15637880999) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 981894677446475848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258211) (lf 7453340364479616499720) (lf 7047258211) (lf 7047258211))) (node (node (lf 9731940489) (lf 837755296490422283) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 9150638997438796218412) (lf 3154468903) (lf 3154468903)) (node (lf 129206375243971) (lf 1117009263874408532) (lf 129206375243971) (lf 129206375243971)) (node (lf 630829) (lf 1044936278015803404) (lf 630829) (lf 630829))) (node (node (lf 12416376981) (lf 1053942375476805643) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573325) (lf 1103478675124649996) (lf 123709085573325) (lf 123709085573325)) (node (lf 1121531563521933496) (lf 7231916392896497319958) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581215) (lf 1117010364661170262) (lf 1581215) (lf 1581215)) (node (lf 7084401006900703232156) (lf 9150566947541339553850) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1558297154224209946) (lf 134705074077790) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 1044936279760633894) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 7453367408067613327408) (lf 286739)) (node (lf 11476967587) (lf 126451354222603) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 7896161332227578953792) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 6272523563778688778248) (lf 15101304989) (lf 15101304989))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 9150620974244193681436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430101705) (lf 8265105227498765598796) (lf 14430101705) (lf 14430101705)) (node (lf 16577847527) (lf 8191020978444014092300) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 900814492802809900) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 8265006135112823734324) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301387) (lf 1008926170815397978) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856913457) (lf 7453178241490100633620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073885339) (lf 954868683447631936) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 963870382527004726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698586323) (lf 1103486372377247766) (lf 14698586323) (lf 14698586323)) (node (lf 135255903944894) (lf 828753601236353050) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 872488965) (lf 3522871) (lf 8191264200311683235902) (lf 872488965)) (node (lf 99517413499043) (lf 9150395794262824747036) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559217) (lf 8634085138372831739968) (lf 12953559217) (lf 12953559217)) (node (lf 15101321431) (lf 6493929528659879837704) (lf 15101321431) (lf 15101321431))) (node (node (lf 139275) (lf 3162479) (lf 139275) (lf 139275)) (node (lf 8633913990596238000266) (lf 900814490185564204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7047028805) (lf 1117004865827799116) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 7674539165976971395084) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339626131) (lf 819754091852234763) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 954862083760619572) (lf 12282405043) (lf 12282405043)) (node (lf 7449747535) (lf 1117015860944175200) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7453367392674450538516) (lf 2023635) (lf 2023635))) (node (node (lf 12684861595) (lf 109960491827272) (lf 12684861595) (lf 12684861595)) (node (lf 2039993) (lf 1035927977370370102) (lf 2039993) (lf 2039993)) (node (lf 1098995421161226388) (lf 1103512761596231716) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 936849887898239002) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 7379562406379015110684) (lf 15503646887) (lf 15503646887)) (node (lf 1859779) (lf 8043735289215570313288) (lf 1859779) (lf 1859779)) (node (lf 17248821471) (lf 828753600028393480) (lf 17248821471) (lf 17248821471))) (node (node (lf 1695883) (lf 3408249) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 981879284283686956) (lf 103915728511117) (lf 103915728511117)) (node (lf 50033081294923) (lf 1008922871475208276) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857655943338) (lf 7674611223571009454092) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10256777031044682629126) (lf 1116991672963498036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973740197) (lf 98963563511860) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434573) (lf 1103475376321282056) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040055) (lf 6272640665065582018582) (lf 2040055) (lf 2040055))) (node (node (lf 1302679) (lf 1008922871206674443) (lf 1302679) (lf 1302679)) (node (lf 846779546229620890) (lf 9150503897146556252218) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120885321) (lf 134702523875376) (lf 8120885321) (lf 8120885321)) (node (lf 3178773) (lf 7453367401470543560740) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (node (lf 15637815461) (lf 9150539909450900865052) (lf 15637815461) (lf 15637815461)) (node (lf 112713432342723) (lf 9150593976835685220424) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 7674755336560062316552) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187977) (lf 900805696709787676) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 7822239241346715402292) (lf 7449468967) (lf 7449468967)) (node (lf 129207314800843) (lf 981902374027870294) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897103) (lf 8560199054298754662412) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1515669) (lf 900822189384204346) (lf 1515669) (lf 1515669)) (node (lf 11437512784544503578662) (lf 7822320307239519846454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 1103509461450686476) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 8781442895090918227990) (lf 2105533) (lf 2105533))) (node (node (lf 1581213) (lf 1035947770391609434) (lf 1581213) (lf 1581213)) (node (lf 35738356244511) (lf 1035930175722520634) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350171) (lf 1103492972131467326) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 8191264187117543702566) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 909831590682116158) (lf 1138821)) (node (lf 12013854883) (lf 1117021359777448042) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 8634031095177303195712) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 8781280757807751200776) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082665643) (lf 7822230229749414133804) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503843523) (lf 981896875664425036) (lf 15503843523) (lf 15503843523)) (node (lf 1908841) (lf 6124994649384040972300) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 954857688331354156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 7822320306140008218676) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849485) (lf 119854284439642) (lf 121509793849485) (lf 121509793849485)) (node (lf 7583965233) (lf 828753600833699860) (lf 7583965233) (lf 7583965233))) (node (node (lf 8043492070650799079562) (lf 1008911876090232843) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 981884781036519478) (lf 12953526455) (lf 12953526455)) (node (lf 14430134467) (lf 1103512760656707606) (lf 14430134467) (lf 14430134467)) (node (lf 17249018081) (lf 8781397861293667696666) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 8781587038866296668234) (lf 1409392645)) (node (lf 99517413499013) (lf 7822239228152575868956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 1053947873035321408) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 8781325793804024987656) (lf 14967070935) (lf 14967070935))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 7896125292435443646508) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416009) (lf 1053954470507790412) (lf 5436416009) (lf 5436416009)) (node (lf 16712016073) (lf 6493992581253686394892) (lf 16712016073) (lf 16712016073))) (node (node (lf 12147990677) (lf 918833285130780683) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 963869283015376948) (lf 12550856883) (lf 12550856883)) (node (lf 12322920488879407095882) (lf 128650377511012) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1728691) (lf 8781587009179482718228) (lf 1728691) (lf 1728691))) (node (node (lf 12684861581) (lf 981896878281670732) (lf 12684861581) (lf 12684861581)) (node (lf 1414164371814629418) (lf 7527136375461634375738) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376054807) (lf 1103486373450989606) (lf 6376054807) (lf 6376054807)) (node (lf 3326217) (lf 7674755346455666966554) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3457347) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 9150449837458353291292) (lf 11879637157) (lf 11879637157)) (node (lf 42336097181763) (lf 954873079682203720) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 7674611221371986198536) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837191354318986) (lf 3506553) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 846773498580123788) (lf 9150593961442522431532) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99739700883462732043010058) (lf 1035944469373681748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876645) (lf 7453277316283856453644) (lf 876645) (lf 876645))) (node (node (lf 12282159251) (lf 918834384642424843) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 1053941276368257076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 1103489669972656136) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023607) (lf 7674593214670058078230) (lf 2023607) (lf 2023607))) (node (node (lf 12819095707) (lf 1035944471856726100) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 954865383100809274) (lf 12685107373) (lf 12685107373)) (node (lf 8120967241) (lf 1103496269726875696) (lf 8120967241) (lf 8120967241)) (node (lf 3326229) (lf 7453250308979743342630) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106507) (lf 3391829) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 963856089681149980) (lf 12416589961) (lf 12416589961)) (node (lf 112713432342661) (lf 1117002666804543560) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273482279) (lf 8560226073697495678984) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1712273) (lf 981870486713761803) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 9150404814656219037748) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478226456714) (lf 1008923971792142422) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143398363182) (lf 6272568606372032331796) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269787) (lf 954865384912748602) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 900819988549009462) (lf 105015777091751) (lf 105015777091751)) (node (lf 941365585509941392) (lf 1103473178103300116) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753864720572) (lf 7674728322658879438870) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 15101075613) (lf 123152013983755) (lf 15101075613) (lf 15101075613)) (node (lf 11732412989545260630046) (lf 1035930176393625658) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 1103496271069052996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 8560081977201117233194) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 7453367404769078444074) (lf 155653)) (node (lf 1008911880251736208) (lf 126453166162020) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 106115691372719) (lf 8043681241621995257920) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 1103512764549021776) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1269899) (lf 3227993) (lf 1269899) (lf 1269899)) (node (lf 1044936280432230564) (lf 1008892085954936860) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 918844288368394372) (lf 1117002666804641864) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257891) (lf 6272559594774731063308) (lf 15638257891) (lf 15638257891))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 8264979113515059462196) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921869) (lf 1117010363385938006) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 8559964871516177481748) (lf 16040943823) (lf 16040943823))) (node (node (lf 85231410240267290920763402) (lf 102263910334522) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 7896161326730020814902) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839167571) (lf 1103489670777962516) (lf 5839167571) (lf 5839167571)) (node (lf 16577847487) (lf 8781587010278994346006) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1335435) (lf 3391797) (lf 999910180299456586) (lf 1335435)) (node (lf 1351717) (lf 774704905331245084) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 8634040102376557953088) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756520526) (lf 7231790284410349322248) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 837764095402262572) (lf 102816082649251) (lf 102816082649251)) (node (lf 126458200129730) (lf 1008918473428697164) (lf 126458200129730) (lf 126458200129730)) (node (lf 62129454243913) (lf 8781325796003048243212) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801187861) (lf 1008900883859898412) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 9150485879449511854132) (lf 106114751766673) (lf 106114751766673)) (node (lf 936861435992506508) (lf 1117012562409291866) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 8781415872393642328084) (lf 679987) (lf 679987))) (node (node (lf 15944730714125) (lf 1053947875249963072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 8486511180285328752694) (lf 12953526453) (lf 12953526453)) (node (lf 1744981) (lf 1103475378200330276) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 8781415875692177211418) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 7084387479601361141788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11880144581317376901187) (lf 1116998268758130752) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 14967038111) (lf 828747002958528520) (lf 14967038111) (lf 14967038111))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703013) (lf 954857685714108460) (lf 3288703013) (lf 3288703013)) (node (lf 13490495625) (lf 8634040113371674230868) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801067) (lf 6494001588452941152268) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 99516339626117) (lf 98962757812235) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 981883682330198068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695947) (lf 1117021358502314090) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 7453178242589612261398) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1117004867103031372) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 7822320309438543102010) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577650839) (lf 1103512761730449446) (lf 16577650839) (lf 16577650839)) (node (lf 3326221) (lf 7453232293481722200100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188959098322862084) (lf 3260741) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637129) (lf 9150485866255372320796) (lf 11879637129) (lf 11879637129)) (node (lf 55531042054213) (lf 963880278936961096) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 909828288926007304) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473609) (lf 3383707) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1035922479812231212) (lf 3288719399) (lf 3288719399)) (node (lf 120410416455883) (lf 9150621005030519259220) (lf 120410416455883) (lf 120410416455883)) (node (lf 925741) (lf 882806691430170636) (lf 925741) (lf 925741))) (node (node (lf 118209782145171) (lf 1008906381418037302) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 8633913996089433210934) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298454544) (lf 1103463281961631756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161192) (lf 7674611229068567592982) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302685) (lf 117654455762955) (lf 1302685) (lf 1302685)) (node (lf 12685058221) (lf 9150548933142830039098) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 134703329247300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3162411) (lf 8781559999676346351658) (lf 548871)) (node (lf 2886000675) (lf 9329049700) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309487) (lf 9150485886046581620800) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853149) (lf 5534653800828964536328) (lf 14832853149) (lf 14832853149))) (node (node (lf 42334217707533) (lf 3391835) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936280432214152) (lf 85769423978524) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893181635) (lf 8634031101774372962380) (lf 13893181635) (lf 13893181635)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 837764092583575563) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 7379562419573154644020) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1008926170010091610) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 6272586620770541846548) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 120407194837147) (lf 1116994971498381370) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 954863184077553718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586627) (lf 1103472078725873686) (lf 6107586627) (lf 6107586627)) (node (lf 140753999085758) (lf 8781388854094412939290) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1597603) (lf 3359031) (lf 1071984267011932264) (lf 1597603)) (node (lf 10773348923200854310916) (lf 8264952078723155656732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575609) (lf 981890279399964736) (lf 12953575609) (lf 12953575609)) (node (lf 123710025195727) (lf 5682272789415183171592) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 864785693971841068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416069) (lf 1035940071327170636) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 6493947545257412608012) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10537312403) (lf 94565516541963) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 7896161325630509187124) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 1117015860944076896) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 855785094202769428) (lf 2007251) (lf 2007251))) (node (node (lf 156132597465100) (lf 954873081494143048) (lf 156132597465100) (lf 156132597465100)) (node (lf 1581241) (lf 1053942375477182518) (lf 1581241) (lf 1581241)) (node (lf 117112149942421) (lf 1103492970386636836) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 8781442897289941483546) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 837755299309240348) (lf 15503515811) (lf 15503515811)) (node (lf 15235326147) (lf 918844282663174216) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818512) (lf 8781343808202534502408) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1695889) (lf 3539315) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 963864884968865836) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 981901273710936148) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411765419) (lf 6494019602851450667020) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237015) (lf 98963563118599) (lf 1237015) (lf 1237015)) (node (lf 169328347856916) (lf 9150593965840568942644) (lf 169328347856916) (lf 169328347856916)) (node (lf 1958095) (lf 1103466580228128776) (lf 1958095) (lf 1958095)) (node (lf 7986798679) (lf 6493992586751244533782) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 981901273039798283) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 918836585276473402) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120885333) (lf 1103489672254357546) (lf 8120885333) (lf 8120885333)) (node (lf 3260687) (lf 855785095276511268) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188989885118226438) (lf 3244363) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15637733513) (lf 8265096193911231774748) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 1008916274405441608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778806309) (lf 7453367386077380771848) (lf 6778806309) (lf 6778806309))) (node (node (lf 1187981) (lf 837755301926486044) (lf 1187981) (lf 1187981)) (node (lf 4228243499) (lf 1116987273641852972) (lf 4228243499) (lf 4228243499)) (node (lf 129207314784459) (lf 981902373222563926) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 7453340366678639755276) (lf 1957999) (lf 1957999))) (node (node (lf 1237129) (lf 100064887177270) (lf 1237129) (lf 1237129)) (node (lf 65425170161703) (lf 8265006136212335362102) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085573321) (lf 134702523580428) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410180968632) (lf 7453277321781414592534) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1843359) (lf 1008926172627337306) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 1008908577824047162) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 134705745166440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 7674755358550294872112) (lf 548883)) (node (lf 12013838499) (lf 126453166243942) (lf 12013838499) (lf 12013838499)) (node (lf 12819292335) (lf 8043735284817523802176) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3162463) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1053928082228723740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843529) (lf 963882477154910284) (lf 15503843529) (lf 15503843529)) (node (lf 16040911015) (lf 8559955859918876213260) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 918828887084204043) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 864790091213045812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 7674539170375017906196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073901723) (lf 963875879145439243) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 8486466144289054965814) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 2105593) (lf 7231871359099246788634) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8560199081786545356862) (lf 1409359877)) (node (lf 12148121765) (lf 6863008536317934354460) (lf 12148121765) (lf 12148121765)) (node (lf 12953526449) (lf 1008911877164236864) (lf 12953526449) (lf 12953526449)) (node (lf 15101321423) (lf 7231799291609604079624) (lf 15101321423) (lf 15101321423))) (node (node (lf 139271) (lf 3211631) (lf 139271) (lf 139271)) (node (lf 8633913991695749628042) (lf 900814490990870572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4899512329) (lf 8634112166567665778764) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605860044872) (lf 8559982881516640485388) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117108525670547) (lf 819754097556504628) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 954862084565925940) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 1053968763756265572) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7674755343157132083220) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230797) (lf 954875276826345483) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 1053942375879884854) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 1103475378334548006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 1044936278955327514) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 8265006121918684200988) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 8265096218100487585864) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 7453232278088559411208) (lf 15101305041) (lf 15101305041))) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 1008900881242652716) (lf 103915460010125) (lf 103915460010125)) (node (lf 50032947060803) (lf 8634085149367948017748) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207784521898) (lf 8560054939110678544396) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10256777044238822162438) (lf 837769590141796363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973740181) (lf 1116991671688265780) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434569) (lf 1103478674856214536) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 6494001593950499291158) (lf 16712130775) (lf 16712130775))) (node (node (lf 1564831) (lf 1008922874092453972) (lf 1564831) (lf 1564831)) (node (lf 855786745484361882) (lf 7896161328929044070458) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510256201) (lf 1103486374122078256) (lf 6510256201) (lf 6510256201)) (node (lf 3195157) (lf 7674755351953225105444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13490069641) (lf 3244369) (lf 13490069641) (lf 13490069641)) (node (lf 12416491657) (lf 8265105201110486532124) (lf 12416491657) (lf 12416491657)) (node (lf 117111478853827) (lf 1035937872303915080) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778560549) (lf 8191264170624869285896) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456905) (lf 918820090991050763) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8264961099116549947444) (lf 7449600047) (lf 7449600047)) (node (lf 129207314768067) (lf 9150566962934502342742) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143666995246) (lf 8781559983183671934988) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12416360585) (lf 918836583665713163) (lf 12416360585) (lf 12416360585)) (node (lf 11437512784544503578646) (lf 8043681236124437119030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085524113) (lf 1103512759985618956) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 909828289865531414) (lf 2007261) (lf 2007261))) (node (node (lf 1843357) (lf 1053962168901124186) (lf 1843357) (lf 1843357)) (node (lf 35738356211759) (lf 1053944574500438074) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 1103503967247908926) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 8560199068592405823526) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 909834889216999492) (lf 1204357)) (node (lf 15235080355) (lf 136347495825415) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028272) (lf 954868681635692608) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 810742497637990444) (lf 129204361732267) (lf 129204361732267)) (node (lf 15503909059) (lf 8486484170782192386124) (lf 15503909059) (lf 15503909059)) (node (lf 62129454243941) (lf 6272568601973985820684) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 963864884028997643) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 8043681235024925491252) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 1117012562409193562) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 7453232284685629177876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8043618172539944263818) (lf 1008911878976176192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526455) (lf 8486484158687564480566) (lf 12953526455) (lf 12953526455)) (node (lf 14430134419) (lf 134702523695130) (lf 14430134419) (lf 14430134419)) (node (lf 17249018049) (lf 6494019610548032061466) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 8264961085922410414108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033730115) (lf 105560633278528) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 6051225685288554807304) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 253963) (lf 3309935) (lf 253963) (lf 253963)) (node (lf 3288703019) (lf 918828888695078956) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874249) (lf 9150639015030982262860) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 7010501415318493364236) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14295474325) (lf 954862082686615563) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 963869283820683316) (lf 12282388643) (lf 12282388643)) (node (lf 14027448523) (lf 1117021358502264932) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 6125012669280108625942) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14832345229) (lf 112159514984524) (lf 14832345229) (lf 14832345229)) (node (lf 1414164371814629402) (lf 7822284280641524072506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038163) (lf 1103489671985922086) (lf 14967038163) (lf 14967038163)) (node (lf 3178765) (lf 8781559990880253329434) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3490115) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 7822320292945868685340) (lf 12416508069) (lf 12416508069)) (node (lf 55530236715075) (lf 9150539933640156676168) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 7453277314084833198088) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 1035922479141126188) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99740291179273090748661770) (lf 1053958868151599188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876621) (lf 7674638245168773726220) (lf 876621) (lf 876621))) (node (node (lf 14429642899) (lf 954863185889493046) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9150639001836842729524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 1103492968507588616) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 8781397859094644441110) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579355) (lf 116557561593940) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 9150539925943575281722) (lf 12685107357) (lf 12685107357)) (node (lf 1549291054145634376) (lf 1103503966308384816) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 221195) (lf 3424597) (lf 221195) (lf 221195)) (node (lf 15637881009) (lf 9150548916650155622428) (lf 15637881009) (lf 15637881009)) (node (lf 117111478853765) (lf 1035937872975020104) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 1008892087766876188) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 7084387492795500675124) (lf 16040468655) (lf 16040468655)) (node (lf 8634058124478159274122) (lf 9150593984532266614870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 6493929535256949604372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 963872580610506763) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091735) (lf 9150485880549023481910) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322190992) (lf 1103475377126588436) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249001711) (lf 8781532967083465801750) (lf 17249001711) (lf 17249001711))) (node (node (lf 1581201) (lf 123154631262304) (lf 1581201) (lf 1581201)) (node (lf 106115691405495) (lf 1053944574903140410) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 1103509465208782916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195173) (lf 855785095679164458) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 7674755355251759988778) (lf 286725)) (node (lf 1335331) (lf 128649974808587) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 1103509466953613406) (lf 15101305051) (lf 15101305051))) (node (node (lf 1400971) (lf 3277145) (lf 1400971) (lf 1400971)) (node (lf 1044931881714614408) (lf 9150593952646429409308) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 954873085387358340) (lf 7896161338824648720460) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 6493920523659648335884) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570256915) (lf 810742494416699403) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 837768493448773684) (lf 16040452263) (lf 16040452263)) (node (lf 5167996997) (lf 1035945569556414550) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 8781325800401094754324) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590831888008332066826) (lf 1053944574500093963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (node (lf 16577716415) (lf 6493992588950267789338) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1044946176573243466) (lf 1597579)) (node (lf 55528894275619) (lf 7379508363183486566428) (lf 55528894275619) (lf 55528894275619)) (node (lf 21475369008) (lf 963875880890449984) (lf 21475369008) (lf 21475369008)) (node (lf 105784551419033653416149022) (lf 7453151213295266594824) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552835717) (lf 3539297) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361715875) (lf 837764096207568940) (lf 129204361715875) (lf 129204361715875)) (node (lf 126458200178888) (lf 8634085144969901506636) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500755017) (lf 6051225687487578062860) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182836931262867980292) (lf 94564711235595) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 8043699249423435006004) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989769868) (lf 1035951066443448416) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1666396739890462770) (lf 7453277320681902964756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 156132597514260) (lf 105560632983563) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953526453) (lf 1008906379606097974) (lf 12953526453) (lf 12953526453)) (node (lf 5704933397) (lf 1103478676735262756) (lf 5704933397) (lf 5704933397)) (node (lf 3293443) (lf 828759098794573850) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3309887) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 7379535384781250838556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1614019) (lf 7822338331533634011208) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 7231817306008113594376) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187979) (lf 3424627) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 954857686519414828) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 963886876006727764) (lf 15638077641) (lf 15638077641)) (node (lf 61030076604459) (lf 828753600296828940) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525670533) (lf 98965375451188) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 9150566944242804670516) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 1103458883646619656) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7674539171474529533974) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 963886874261880839) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 8265042167208377647162) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568553951382) (lf 1103478677137915946) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 7453250307880231714852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 918820092602056732) (lf 15637815463) (lf 15637815463)) (node (lf 55531042086981) (lf 9150548940839411433544) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 936849886690279432) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957257) (lf 774704900767711243) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 9150620983040286703660) (lf 4228259887) (lf 4228259887)) (node (lf 129206509478091) (lf 1053958868554301524) (lf 129206509478091) (lf 129206509478091)) (node (lf 827469) (lf 909828289194442764) (lf 827469) (lf 827469))) (node (node (lf 963870386419851410) (lf 100062269456395) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638307680295) (lf 837769593765707830) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553901350691461164236816) (lf 1103472078054785036) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153058410315284712) (lf 8560054944608236683286) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12953313437) (lf 117657073123414) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 981886980059775034) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224275530) (lf 134703731900490) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 909828291610361904) (lf 155659)) (node (lf 6644097059) (lf 136347495727115) (lf 6644097059) (lf 6644097059)) (node (lf 12819325111) (lf 918839883811356736) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 5682227753418909384712) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217674757) (lf 3440987) (lf 42334217674757) (lf 42334217674757)) (node (lf 1400875) (lf 1116978477548732444) (lf 1400875) (lf 1400875)) (node (lf 14430052547) (lf 954875278705459276) (lf 14430052547) (lf 14430052547)) (node (lf 16040911075) (lf 7453151215494289850380) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161191059) (lf 864785690750451723) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 7527136372163099492404) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448781) (lf 8486511200076538052698) (lf 5436448781) (lf 5436448781)) (node (lf 7584210993) (lf 6493947549655459119124) (lf 7584210993) (lf 7584210993))) (node (node (lf 102814874558611) (lf 918839886428602432) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107586579) (lf 1103478675795738646) (lf 6107586579) (lf 6107586579)) (node (lf 140753998954686) (lf 6272640667264605274138) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 873787397950750852) (lf 3408183) (lf 7453367415764194721854) (lf 873787397950750852)) (node (lf 11611185315) (lf 810733701544968220) (lf 11611185315) (lf 11611185315)) (node (lf 12953575601) (lf 9150566950839874437184) (lf 12953575601) (lf 12953575601)) (node (lf 15101321435) (lf 6051207670890045292552) (lf 15101321435) (lf 15101321435))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 9150449846254446313516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1053954470105088076) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 828747003226963980) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925139) (lf 94567329038380) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 8043735278220454035508) (lf 3959857203) (lf 3959857203)) (node (lf 5436465227) (lf 1035951067114553440) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 909828289731313684) (lf 2007219) (lf 2007219))) (node (node (lf 10537361557) (lf 981894679258415176) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 100063075139638) (lf 16711688377) (lf 16711688377)) (node (lf 1098999269653364932) (lf 1103496268921569316) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3383707) (lf 855785094605422618) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 837755300114546716) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 9150503904843137646664) (lf 1663171) (lf 1663171)) (node (lf 15101321437) (lf 7453223270889304653832) (lf 15101321437) (lf 15101321437))) (node (node (lf 1302667) (lf 3252619) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 963864885774172204) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044949476249731208) (lf 981901274516242516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857656139978) (lf 828755799320117260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 30238650327059) (lf 98963563118603) (lf 30238650327059) (lf 30238650327059)) (node (lf 1387137825643986964) (lf 1035926877187637300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7453223278585886048278) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 981901276328181844) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 8633995063081749282874) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510272585) (lf 1103496269324222506) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 909828290805055524) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122437) (lf 3457359) (lf 1122437) (lf 1122437)) (node (lf 12416589989) (lf 954848889621086236) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 8634085142770878251080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879456909) (lf 864776894657298443) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 6863008549512073887796) (lf 7449468971) (lf 7449468971)) (node (lf 120410416439491) (lf 8486484176279750525014) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929895) (lf 7453367388276404027404) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1515671) (lf 1116992772475125814) (lf 1515671) (lf 1515671)) (node (lf 65424633159703) (lf 864791190724673590) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 1103486371706159116) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 7674638250666331865110) (lf 2105589) (lf 2105589))) (node (node (lf 15101075615) (lf 119853479051275) (lf 15101075615) (lf 15101075615)) (node (lf 35738356244535) (lf 1008908578629353530) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287405265141786) (lf 134706147819630) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8191264192615101841456) (lf 548899)) (node (lf 15235063971) (lf 128650377510923) (lf 15235063971) (lf 15235063971)) (node (lf 12819292319) (lf 8265096213702441074752) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 7453115184498247565320) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3211615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1116978477548830748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15503909065) (lf 8634040108973627719756) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 8781316788803793485836) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 918828891312324652) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 864790092018352180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793849541) (lf 1035947767908565082) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161873) (lf 8781343814799604269076) (lf 7584161873) (lf 7584161873))) (node (node (lf 120409073868947) (lf 981890277923356683) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 963870383332311094) (lf 12416639157) (lf 12416639157)) (node (lf 14295916691) (lf 1103496267982045206) (lf 14295916691) (lf 14295916691)) (node (lf 2105569) (lf 7453232287984164061210) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 8781560010671462629438) (lf 2483101701)) (node (lf 11611185285) (lf 7379517370382741323804) (lf 11611185285) (lf 11611185285)) (node (lf 17248559281) (lf 9150593972437638709312) (lf 17248559281) (lf 17248559281)) (node (lf 15101321375) (lf 7453160220494521352200) (lf 15101321375) (lf 15101321375))) (node (node (lf 253969) (lf 3244399) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1035940071998275660) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 8781343810401557757964) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 837768490630152203) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 9150539922645040398388) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 126451354222692) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 8191264177221939052564) (lf 1859795) (lf 1859795))) (node (node (lf 10537312397) (lf 954875280517398604) (lf 10537312397) (lf 10537312397)) (node (lf 34638576050203) (lf 1116992771199991862) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098999269653250196) (lf 1103478676869480486) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260681) (lf 7453340374375221149722) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 864776897073512476) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235375299) (lf 954873078876897352) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 6494019600652427411464) (lf 17248821457) (lf 17248821457))) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 8634085127377715462188) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 58829979623499) (lf 1008922872280514644) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 8781415867995595816972) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256777044239291965446) (lf 864791188308672523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 1035926877858742324) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 134702523547656) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 828753600967917590) (lf 2023655) (lf 2023655))) (node (node (lf 1826975) (lf 116554944118795) (lf 1826975) (lf 1826975)) (node (lf 12953559227) (lf 8265096210403906191418) (lf 12953559227) (lf 12953559227)) (node (lf 8120967253) (lf 1103489672657010736) (lf 8120967253) (lf 8120967253)) (node (lf 3227925) (lf 8560199067492894195748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646729) (lf 3293521) (lf 1646729) (lf 1646729)) (node (lf 15637880997) (lf 963856088875843612) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289283) (lf 1053952271081832520) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 8560199052099731406856) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 14026940553) (lf 918820095219302428) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 819754094939258932) (lf 11879702699) (lf 11879702699)) (node (lf 8043708269824413548682) (lf 1008923970986836054) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 6051207677487115059220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1515657) (lf 918836587893719098) (lf 1515657) (lf 1515657)) (node (lf 11437512780695877238806) (lf 8265042165009354391606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008921229322191048) (lf 1103464382010146836) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 7453340372176197894166) (lf 2007229) (lf 2007229))) (node (node (lf 12953297041) (lf 119856096477274) (lf 12953297041) (lf 12953297041)) (node (lf 34638576148511) (lf 102262098395194) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 1103509464806129726) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 8781559997477323096102) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 936856486981271620) (lf 1335429)) (node (lf 12013887651) (lf 136347495825419) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028272) (lf 9150539929242110165056) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 5682263782215928414216) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 810742498443296812) (lf 102815948431523) (lf 102815948431523)) (node (lf 15503909071) (lf 8634058123372137234508) (lf 15503909071) (lf 15503909071)) (node (lf 66527500755045) (lf 6493929530858903093260) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004465171) (lf 963864887586111532) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 8265042163909842763828) (lf 12953460911) (lf 12953460911)) (node (lf 114912724033677) (lf 8634112174264247173210) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 6494019607249497178132) (lf 974931) (lf 974931))) (node (node (lf 8043618171440365453450) (lf 105559827677195) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515703) (lf 8634058111277509328950) (lf 1515703) (lf 1515703)) (node (lf 14698569923) (lf 1103489671180615706) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 7231889373497756303386) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3162431) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 819740900799725596) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 1116998268758032448) (lf 5570601027) (lf 5570601027)) (node (lf 14967070927) (lf 6125012661583527231496) (lf 14967070927) (lf 14967070927))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 918828889500385324) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 1117004865827897420) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 7453223273088327909388) (lf 1925227) (lf 1925227))) (node (node (lf 12147925125) (lf 963869282075574283) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 9150548929844295155764) (lf 12282388627) (lf 12282388627)) (node (lf 1712335) (lf 136347495825508) (lf 1712335) (lf 1712335)) (node (lf 2040053) (lf 6272586621870053474326) (lf 2040053) (lf 2040053))) (node (node (lf 121506572181645) (lf 1053954472319729740) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414162721943142426) (lf 864793389747929146) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134423) (lf 1103492970520854566) (lf 14430134423) (lf 14430134423)) (node (lf 3195149) (lf 8560226083593100328986) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 8265042150715703230492) (lf 11208532105) (lf 11208532105)) (node (lf 46734412128323) (lf 8265105225299742343240) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 7674638242969750470664) (lf 6913024067) (lf 6913024067))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580074636) (lf 1053936877919043628) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99740291233317385855918090) (lf 116555749556308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876589) (lf 8560081960708442816524) (lf 876589) (lf 876589))) (node (node (lf 12282224791) (lf 963870381587218443) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 1116991671688364084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553310987325458780586000) (lf 1103496267042521096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 6494019608349008805910) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095703) (lf 1117009265149542484) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 8265105217603160948794) (lf 12953559221) (lf 12953559221)) (node (lf 1549304248285167688) (lf 1103509463866605616) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3211543) (lf 7453277330577507614758) (lf 3211543) (lf 3211543)))) (node (node (node (lf 352267) (lf 3490133) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 981870488190664732) (lf 15637815433) (lf 15637815433)) (node (lf 117111747289221) (lf 9150620998433449492552) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 5682263784414951669772) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1204243) (lf 85768618082315) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 7379535397975390371892) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 1035945568885309526) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 7231799298206673846292) (lf 16040943847) (lf 16040943847))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 918834386253217846) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 1103478675661520916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248936159) (lf 7674755344256643710998) (lf 17248936159) (lf 17248936159))) (node (node (lf 1843345) (lf 123154631360608) (lf 1843345) (lf 1843345)) (node (lf 106115691405487) (lf 9150639005135377612858) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 1103512763743715396) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227941) (lf 909828291207708714) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec14c8811101e205446788e1113a1ed43e488190f8601a40628317012e12ac296855509fe3dfc07d857a908f227442351c98ee21de421c51c79fca0dac7ba51c58f7a470e46f87e8a38301ec07082c3007a024a8dfc02b091146f604281dd236146ee085802ea373074c06d51b7805a12228dac15b023544268848298848b018412247cd8f9a03128c0c061230146ce07e853f01b546c607e91af8a82036a899d133012d46b61048242a3570c7c06d47d991761f628d4c7150ac1469e1cf838aa34b0bac87c486b91c221aa8d1c08705ee036a27dc08909f51f1e02e80c50f8e237c3d88069000e43ea40fc0c5103e054a27ec08909f9468617c80daa33f12c42af519d845a1b8418b519b86d644128ccc033012d465e3248628a32b4544408519390e215828b4c05d006e082c8b482988fa31f4406244e18d8e13828c8d15110e9463e3e380c4a1f743ec1225183a3060312462c8e3118a1c9a8c3c05d230d46368a8881aa317111c250518980ba01b28c3c03700c9461602e9118a253017401c84b700cd441602e9129113a20241218013000e4412894c05d0f721f9489451838f9a211645d8844a30304140e2807f076e0dac0c2917522ff447c3f6517d913a2052886c0872219218e4678862a26744cc062517b8f920312885c0c5221606128bcc05d01be024c0339177a2a21f028bac10502a145ce2c5861f0bd10a4e03f8292906f238c41b51719176204a8b7c815113a1f0a8b6c08301de0b4489e516b91aa21428b4c815003222743d348b5916a1bf287ac0c521ea019a446c8e31119434e88f8810906b434c41a48d591ae23528b3c7cf018921ee471887aa2cb0cbc1a650a1901a428418a5163841a44e689c90f8a2c3107c86bd0d71069457e12d838aa1c7438c1a5515d865e0d2a88ec0ed22391f563ea88e10f65456e19783bd106a23944688764a2b3150c06d512f81d644ba879c0c9019e43ca8a6c32f2299455e14a9109818a4424407515591be20328a9c8cf1009454646787b4a28701848a1514f80be031440f8158a29b0d2c86383bca297239441a5149857a0a528a3d0e30ec945164079125062d450e01a8064a2830cbc872d0e50ec91efe47087bea1ef43dc18b513f8f8e20340628183053144f602880aaa27701fc030820d225644e614a8803226f2384407513580c244aa899c7c711be1ef2898c0e105860c5a897c083008e02aa3e5c7cb018944b6400912b841a0912894c065000a0542893c7bf224b238440c51238112448629e80daa23f233c3f0481f8fc2233c3e547a98f52207a88ec083036e43ca88dc8df0fb944660329117818a43d687a87b0a22b22ec3f75101a2022002889c1c502a14446182838ea21f237c40047eb91c21faa886c2130569442e3f5910991c21f220cec0850339441e3f188bb100d44160a8806522071f74880c8df0f6143fe47087d4a10b022484250fd8f52202287dc809018a1ea43e741a1810a068287cc20d0485068608881a0a1ef031440b90f591be1f1a879c04f015543c636c8aeca1df02140d050ed8ec20e740b1833d071920ce3a084790c2a16ba3d6c7ad1065431e8638834a1d71d043b450d18436087439e47afa1a21ebc41a888b077a1c942f450e982c60e3a873c17f034d43961a690e391a620964718824a1bf1d0c86f50e1861a107a86fc33306b9437608e834ca1b71c941a650d9842e00ba86bc7af109943562c385e8a1a71ebc868c84d0841433e2108375219b2134416c8e51059432e39f83b30ed143262c585e8a18b1d042c88617027a16c2413c3d921891eae41384210f562142863c8e5104543161d490c0a1870cb41a650c18e820cd40a1835ca17f182c3bd48c7918e1c9a43ec8d710f942f644588e50fe542ee3a9878ca173239444550b78f5620c41ba50b5879e0f441a082aea1671fdc858c8d7104d42be18082ac8b1f0bfc15745818b0e163c234801910be237c3d045778aee03342c042cb84260b2c15650ad88060f3a855c5c30b7a046a833c44f20cd42a60448545089e13f2853c743074a0f7c1ad50a5a14a32e6853869d0d5232e2853ccbf0d3e32da852ccb319621a8c6564bd3979a2f4c3548bd08edb1e6c3b64001800e0004172824521470c5c40090a191be205a84fc3db07a51dae3a9876aa13b152c0f085c30c8d20fe46f883ea1371e6484cc3e10ef5425e251875d0941425645d87e2a127128c848c6850d161cf2847c3d9066a0d6a846c75920ed422e069802e842f085410b873ca1131d742a284a2a10f151425050858a8e13f2841caed07b63002840c54f01b541fe08785a2a0fb1844293507b8e621cdc2e350798a8241de0eb8646a0eb14bc2b1489591be2252839c6110a552abe55783db178541c639f87530ed141be328906d8a8215fa835c0d5040941a607c8328a0cf02242a284f6a0cb195c32a877aa0bb0224224905ca0c714fc2609061888e128a82cc53f20b1417e29f84c909454176288853d09ed416e29f84c909414166264857ea0af1cb482ac61920a70fa43bd50518e5a0f8c827c6190ef5413610c82ac9153238c454504b8e761ccc1cf8253071d412634a903e8aeb15b42ba80daa08f04640cd5045a08a335c2e68cfaa08b17442eb8cc6a08716542cb802ea0830cc41f783baa07f086417f8258a07b187c655c58b0bcd15762ac855d1955) (ReplayFast.packedGroup 6 0x1f8e39f87e29167235c463483191ae20c23fac8e30fe91e9646787a4910b233c44247ff919e1ffa3ebc8cf0fad229646f918e8f43237c3d0486991be22ca42cc8df10d1215e42c8856907b216441e482b90b220aa3fdc8590ff51e9e45287a6914722944514891914a224243fc8a510fd1fe645287f88a77230429d444591821112456c8c11159216e472885a91572394455484b909622fa458c84b1161227e425889e9113212c4444879909621e2433c84b10cd227644e88bc915f2274457489b9176226a443c8bb110d1e8e47087a290c3238443047fd91c21ff2393c8cd0e4d21be465872690bb2324393485b91861c9a29dc86f0a75111642d84448f4f217422240198f4e00623d2c7a500311e8e3d180188f431e8400c50af80c24692850c10500be444a847c75521d5421e1ec90c08b1f021c2c75079810e42ba3b6c73f0ed90b2e04382caa0b303dc82c506f81f641ba27bc08909ed02be04180ae86bf1d0c1af43618e860d8227cc08909f10ad604382b4855b021c15642af810e0aba158c08705614136043904c8567021c15947678e7e1d9a2d8c7410b6102b604180ac8157020c05540b1810602c22dbc7410b6d16ce3a085b28b5f1d042d745b58e8216d21aec74306b90d8e3a1836286b71d0c1ad47698e7e1da2823c085208d066e042819a833302140cc419f810a067a808c743211d222e2279086901b1e5c3bd47f186124562034c0690fe220347f74841a1420a52406c1691e623edc0b68e6b2022400c072820d00fa0b9440691428f6b204446787b51009205671381a51c2d1fc603487f102de403a3f8c0690fe2203a409c667005d203e0b78ffe90031ed4467881b062a1b9418c47f180fe0b9c3f88069100208340b78169101e233c4088299076e3ec2407c7b51cca2026797880581ca450a400c06902de3f923f8c16d00d11f8e3aa87668fbb0aec15c8ebe8aa701fc0e383b7239e0612062d125101d01a603480c50aa51f3e7e882752035154e0bb901a818b03147d48fdf1ff23db422dc07d038e0edc178820d06d60a6440788e110820fea062c2e708b61f743f18fa11ec63b4403e81c7020a0dac0628fc704ea3ffa062c0e100c20824161803d04862024400889d11be1f3c3d387c30fca205c0628019012e056418b843b0aa616e482d90068fc70b9c03f820d0fc63d1475083b70532204440788cf11c21ffc40288191eea0aec070820d00c209d47a7803d22560c5c116869d05023e023f1c36b041a01fc03082e70fc63ac415d91388fc70dac106807f00c20b9c1db91cc8fbb0b9c7ed8f971eb23b2403f81c7076e041415d8297102a22743f88185034a05c478e445b88b61f747d08f6306d61fbc3f188bb100e0b9c7ff806104ea46b47e347dd85ce1f747a2836b041a01fc03090f9100a233c408829505723e2c13a8fb08fbb083403f82e7076e0a6440888cf100a018417387dd21f11fbe0e3806106d645d222dc45b1f2d1fa632890788fc309d47f2445b9eb2017c0e38fdb076e03ac173845b034644f440888cf0fc245d43eec177238d116e7ac810500be071c1db807f05ce06143f687ef119e22ec3f0881322ea0a648e3820b04ea3f12034c06908b63fbc8088fb7200639ac7bb901b0fd21f74445480d8f62237c40691488fbb04140e280e5041a01f41728061006a450c3d888df0f421f7489f801902a614b421d85b900cb018403284a90f6219e446f912c80db00b411e406580ca01b401c84ab231640ba3f4c105038a0394106807d05ca1fa414a8811119e1ed48a1888b82e63cc23f4c0ed01ca01f404182b7057244747e88f3100a2450c05587b10346237c3f481868f9301f48e8445b80d2116c7ef8fdb1caa3e5c7ac807f076e071c08291d3031206140d185e301ca017403f82e7011603b489e8811101e233c47087b50fc21f248e580c51fe614b40a985b90b1641dc2f3865111163fc447284bb0fe6019c01a81aca397203c47087c91022233c3f091caa27b01fc0418299052e082c15b913d1f89474e07283b700fe0b9c3f687ef119e22ec3da88130532001c8c1c05d00c915562aa815922c71f9442383fa8aab188c8c183fa88b70bc422d91c706d63d147b68e371ec601f41db820d0532204446787b501ca05cc8a18f0088b70bc422d8e491f523d1407281cb2209116e178806100fa474c0e382f108b63fe2034c0690aaa471c8b18fdf1fb639547cb8ec905ce01fc1db80e500660aec14b8815113a1f0c04981a523ab05cc78e51cb81ca017417380c50c46054a8b1c36b23963d122aac06922c601a403e81c70aaa3f7c7ed8e551eb23b2417383b700ba0aec14b8811119e1f848ba4555838e01f403082f10aaa39747fc8f6d1db60edc106810501be00cc14c8811101e233c47087a50fc220143e4801902b20924062843b0b7219e429684a88aab0bc4030807d0aaa474e1db820d239b0a6440888cf100a43e22aac2f1038e116e8e68f6280d33fbc8088fb7200639ac7bb8eed00c20b9403e820d01ca0714082803305760a5489d8811101e205433c88cf11c222743d287b50f9220643e1801900d2031418b809708b6155481790632061458e7cb8fa91d623e8403082f100f60aec8b151d18312473e8b88298a39b39640729104a2e345c43f751cb838e01f403082f106d63db471b8f631d4203941db820d0066)) (q (ReplayFast.packedGroup 6 0x200c87e91370f720a5440291891e660adc25d80af0a3e3cd279bd11701da0754072820d00c20b8c03f8243226a0d943a786791e321ec43d9915521fe0a5414c82b7076a0ee4055841903460c2479b8103006a049c3d0812922ba197c8124f37a386446c7808f39038a04144528153030e14cc29c85b90bc63cd43f48f369e33039440291891e6612ec8318f348f6b445c7e7911701da039403082e300fe05cc0b791cf0f6a3c647a781a3056e040c40281c501561ec445280212236443c2968153226a474e2dc867909513cce0728805230600e479951cf841a0184171807f0f6a0ae478c8103100a00d43d887b3221e45543d090ff048644d414c865f024e04a43a783b921d74574812c5891ceb216c41147b581ca08341719175052a1ed478c4e6d8ea61d9a2b1c4190eb214ee184878a861f14ec070830f1c2e03840bb8ee6861f14ec07480dd089a01a42b18d5d1ce6409402886f31cea0adc187911d015602bc0de851f0ef610c473691d51c4d39d6034844d0ac603a473980b701ba083417188bb052a19e4408911f1cea3992814d065040939d60ea842d02e6389c081816f1c6e054c2dc85bb1cea19442a087e9040a12a430690eaa04b08340308e4f057222ec81291d11c4d40961718e4f05720a54408911f0cf203a473980b700fe040c0208e650f4a10ec0b78e3702a616e46d6c53f095121061da80d90831158e0b8804701d203740348563056e0ae41878313015e210413a91ce90830adc89781bd03763c646d68fd50a3e1dec7e985b7086216a460e456380d203a406e844d1176158c13a86f304f221040de88539bce409c3bd867d0f0240a2420c1d50106214c8118047015a148479791d3204d1f763ac878a8ac7083417182951022447c45d867901d202dc030807f02da05dc7978f7520463f3c081804102a616ec3d285b9204a10ec2a084a88a7711340348563041a0184171807f0a76385c15d88bb052a19e4408917d223e1f0c3ee81691c6e0714082815322ce16e429684a90876111c00c803f1cd91f7670b881523ae389a29dc17107da1f7413a820d02da3b9c15d870f041a0184171807f052a14ec42051d9861243e62a680da8fbb08343ee870f07da05dc0b6820d21f201841718311052a14ee4089137223e14ea87cc07f21f2210415d8ebea3af00ec049485390a6409a2b1c56302e247460b98e648e1f0b8c8a282948ac71134034870f0ac6399273bc4470986121a379c05101da0b540dd80aa8ac7389c0818d5d01da083403082e300fe0fb421686f3056e0ae47278051015602bc0d181bb037a13fc0b78e37038a472c1b783691cee158c739851f0ef639b42db8781008616a4369812918361f4c210910f0f42213c89a865f087e23122b1c5630a6214cc8e84563914a1f3443890950ac615842e781529cef389c6ae83111cee39cc28f877b1cda47562db87810b521b4c60d4e778e3a09dc73b46f38206083403082e300fe22ec14a8811226e45f488f8819062e05bc71b81c502a6459c2dd86f323a339d43c48e788e1f01a43878177239f0adc89782b9008e03b405781bb037a3cbc0ea80831f9e47448e791d39bce01dc8e9851f0ef640742db8781096616a43698c58a3a7379c81184b90ef61e043698c80a3a3214c8e7c279204d4736014811306ba08f28e5d0af220e42823ffc30901b51c3e034844d041a0b8c14a8811226e1ffc40c831702ee03b40ea80831e5e214c813870f04f23f3a429c71d0e26408c3f890288e1f0104370822c8a770b8c03f84211e5e3dd44298103038a054c8bd85bb0e1e1c6c29d51ad8126001c14a51a5876a106c20c519fa2a246228ccc2e300fe0c54420881b000e43ea8c7c3730f5a1c9a8bcc447090d45d61058037222545be15e8316a2d300f4105915b812645268b78294a1f301fc15c820b1081113687c844ca28704a42e581528fc30d941be90a11eb1113676480e1057611347e288cf1e3a069401d80930f8245443f091831ca944fe8819182a2774654033444d81c20aec171803d04160a5440891370ffe20648ce444b889a112c39e5139a306440c85050f9a1f23f92899c7150a661582895c79520e143e687c8e5501ca01a488b91d51f8a014421680ed03aa36fc1f68103006a05bc8c18f590f620714895911b0346054c05580ad040a16ec16a86111fe6194c3bd512d8f2e1d64319878aa25700d408181c523061ec43d9911b21fe05440a98127065a1d441a58373224b20b4411511781ca0b8c01b82b90416444e14a881121f745448c150f982ee3f92875c59f0c0543063ff8810a11306941c848e581f615e2471d1171009238615b823c91bf05cc79048d7a0ca15fa1c8c1030aa50e261c487350721233e0b98fe48aab073c2aa484185c62102036c02100d9233603d91329197018487d48c98e96456a2c0c58d0b01231e03f9168918742242e3455385da154a460c0e7233d138604084e0917f01ec8bc476b8e7e1daa45ec07b233122ee175913a80d70174035406780ba019a0c2c07d0309090e0308242812f01ec04b409980f6026214ac07f0529061e03e8186831301f40c4409380f6024a26ec08109b909260308248848f0184123415980be05620a9c05f02a5055602f815482af017c0ab415180be054226dc08109b5137e04084de812b01ec04a429980fe0a6214bc07f052d) (q (ReplayFast.packedGroup 6 0x39568e390ae8fc309ec7ba45538fc20c3c1068e551cd6154c8c081031ce738dc0b48e269cab1f841878e551dda46047394e558fc20c3c034827b1caa06dc764d01b041a154c0818f2e9cf309ec80d47e18fc2068c18782eb041a01fc0308e551cd6385c1db81c701060a644089137223e45ec3f7852d237238da72ac30f05d608340348e551dda0edc14c8811223e1fbc739c16d1d413956175820d225e0adc14a8811223e05b413d901b0fde3dd25b2c1c7038a3dda3f0c1a30fc20c3a467d11f0fdd1f8603482eb041a018476487e100d20bf406a82050cae19443c847e180d20bf403f87e11caa2d9473588cf1cf12d9618d912e8fc301a48188e731de21f841db816d02ee0b4c1c491c707a22d92764c31d086a3b9c8978e649cab01fc7768ef5119f0edc0e3853322111f86739912f1de10c3e7cb8fdb061e39543f08ec9119e037c01991830f661efc1608092a3f713fc04a4f1d81be083a467c1a5119e3c728fcc2ef0f9547de07c90650af147d632882049fef1e643c64ff58a6622927f9c6150ef53fc67f787b12306001400385529fdf0edc17691c322aa3fdc00982988fc31f847f24fc5885e0bec07782d106511f867fa8083061e39547ed8f9700d23fcc0db8f1d020600d43f087b12306039c7f88fc50aa63fbc89ec2fb03aa46ca7e2c20b04de3f123f0cf97020610d47ed911b23863fdc7f782fb03aa05bc3f08f59083207148cc4ff7876e071c0c24ff583463f947f9c0691f2e3f6c1878ff51fde10bc0ea82fb1caa45b47e280370416020c0b78f591fe6039c8d98ff09fe704140e2918322721ec41b2911b22aa10640a983b50b760a647f982ef0f123fda7face5522da3f1401b80ef05da0edc89e881122a201ac7f284bf04fa3fd25b2c6d316c90c3e1878fe48803100406d51b185f6078c8d84fdf83c63f7a860c20b052a430411651eb8cc21b52807c59110650c3e13d806980d20c3c80747f183be1fc2187c069061e3ffa8efc44b090d45a62a591de90bb0b9433e87130ded1116222885c9fbf0c24840483d8b0e20f2187c069061e3ec278cd1892322157a290c54b094101a629080691e323f7a7fcd1c3030d3c9e15f91689e333fe47d48edb02ee397406f803323d63c9c0b58f6d038a3c628a1d1510fae447c8a18066a3d70694081803301be083403e82eb00c2460c3d887b3221e45543d090ff215e44d414a82990e9e197c15f83b91e6d475e19783baa39f457486383baa00b143404a48e386ca1062226c6150b6101a622682e50a4201a47d08eb1041a0aec0708295102245440bb8e49041f00cc8c14069889a1484034830f1da205dc72c80e105ca083c420c16f1ec5083e01991830f6643fc3d8911b00fa01840e281052272054c452836f06d2238c8039005041e082446f81a5024e04a41a585851ce911367cb844d1fb5148603481770a423f7c4208e5ca02f14fc250501386962094427841e9e3301f408282eb041a01848ed918290833ea47fc816f02e63db4793803500fa071478c8105085a0754175820d00c2472c1b2884100d61ec488d910f23aa1e840a9913501b2475a420c42d03aa37642559013034606ec8b8884111ad404e80b80532025405e07680ad0a3e404e25a9012a02b14fc2bc48d781da235a78cc0ed0106405407382eb00c2460c3d89017114914860bb80691e323f6c72c852111bd40162dc852d221e018412286790952418c21d900500721e823ffc83b1122179a290c521200e03c47d0810301ca01f4172806101060754216816f1ec6071440287b12236470c45281530b721ffc8068539201219443f491cf04091ffe29687fe91c714cc298900d0f124022290c0e51f4201f41728061010603b48f5816f1ec6071447142d585aa1dea0dfc0f1037e14840564f1981da3c628f7c4470905406601684849e33406410682e302ee01a41f6830f1c92445c0b9816f1f163c4c7a28f1900a200d44028101056e1ec43d980ab22aa43fc0d191eea3e712ec8c451f1897e46228f7c299229a049a851c2e50cfa1c4c8518244a3db446c3e95019889a3e5a80bc5312032078c80b50198a5a14cc06d8309203147ae29891eb03c640228c9c8a5232547ae296853301b60c24806483d907a1c9a8f4c5a90251479e3c1877aa3cb13fc2b0453b8a7610628f1c6d50cd208f28f0c447095147768c180331dcd4756106910f22aa1bce121829906ca0ed420c430f8de60c3c072844d041a0b8c8ea81731dce444e15d803322254756379830f089a47748ea51df8b8612a28eec0e5041a0184171807f02de3c6415d8e8f1d42040c01a8805038a476e3d888a52236443c3d0852d02a644d48ebc43b23a53c6610682e311760a5433c881122a23c628eac20d05c63b9c79782bb100a465414a51cf8bc6068c0c35171830a45c414c5199876a0612379c30f089a1bcc0345133842e08f2799d101215d20268a880668f6b153483046f383aa039410682e30f6a1bcc7998809223a06dc15b9199052a106c4089151231240960768de7205212ec81148099e66409487e87b91011409679987b500a2445c076820d05c6090c89a874f204943ae07284bb22654096106806105c601fc7978103100a00d43d887b30f42455487f865f052a0a6415b83b90156068c79bc12721d604a2799c7b500a203b4072820d05c610b40b9816f1e6e) (ReplayFast.packedGroup 6 0x2cc05c830f00d20e441b38f2f020600d43e7901a886710dc219877a86cf05bc05c80e7072202cc1b38103006a1f3c7bb91ff086a02dc05c827d206a233c0108053205e12dc03587b12236443c0a991350b7219e46d648cf9be602e406e88cf11be06ec8328329015214fc2be48df8172037405580ad056e147c8608673205d233e6f980d905fa0c6c81b80ab0cfa06ec89a88d721fa12ac3dc806a8f9f083403083b7053220448a891530f4a01ac89a843b095619e43e4c53f09450d9e79883671e010e461069031076e0a64408911f0fde3dfc0b7902286db01a43e78065061e01a41b687c9072205c4732816b22ae38da429c5910b5d0e463e491d101ba02e40db83908f931f2442988151dea45c2429c27b02da3b9c7788ef51ee91f2605980b70172214c7138e651f8a393c02081d5020605bc71b820d00c2472c7ed836f06d20ed414c87c91022447c8a987a502a644d432f858d0b7622cc44785e690a7037405c839103463bd413d816d1ee90e460ea827b085e011c1068205225e02b430882b705a60a54408915304fe214c89a436d86da01a41878065072205c47324391817209ec0b488ce86db0c3c034806501720db4764830f041a01a403280b906da09ec73583911c4d233e1068e6b1c6e0edc3f78553a1a60a621b6c5531cca068c73c816d041a0db4773912f056e0a54408901b119e3dd22a9c16f04f60db67358e3706cf0dac8e5406580d201942a9836706da3ffa420c5870bcd0db646f842b05f63e841b68ed1034a21021b6cfa108560bec1b68841908200d48c187b12386040c0e29139030a0d941da81d508310db60778083006a460c3d8911b020610ac17d81a302de3d8c0e2815303aa08142dd90090c6a036a1b3c0651ffe0194187855300d23e848018eef1da200cc8c187b321fe1efc0e3806100fa0bc43d8910f23363d8c1378fc704123f5c122836706da3fc40b48f209ddf400c7778fa09faf08248c3910104853bbe077808305e2071c8cd8f6300fa0184137827d1f8e402c10491870f62443c45282450a5a19f480682fd23711bce199835a8aa701940348e59041f09ec7ff4065861e01a42a98065041e1bcc758803305d608348c187b122aa45ea379c20f1f6203bc215826f1f160bec175910922e90fde2a584a8841f0fdc379820f03860bec175842f1fad0fde379820f1dde0fda7eacfc51fa93bbe0e182fb05d6461c3d8842f23a91bce10781c305f60bac21591d50f62461c379918886fb130c251420f841e08341758eef052a0df41608ee69faf47543d891dc86fb08341758eef05320ed41be842b05f60bac0ea91d5083209bc3d88365230e472c7a74e7383be036a379c26f04fa12fc7eb43f79f8a3f3a107c1d5085e03bc04182fb1ce61bca032c553061e01a40328fb72112476c10783f70f61083e1078eb0a3b7154c0328069061e422475882eb041a3bbc8bdc295057e3e2c1378fb0a1133edc84483f70f62461c8c18f8b006a45b40db8f1287ef0bac106910f22aa42bc1fb8298a1133ec47db82eb233605bc7a250338eb21e5c319878e80cb01a407c80649fa300cc258850d16cb019c22fd17701290ee68ed8ee683033a848448f0080cb154c18782eb041a01fc030806916ca053403281c707723bb401991830f621ecc8aa87bf21fe0a6414a817d03020afc0b480950f423f4479884ff087604a42d2845f205e1f8602c84888773071c175820d00fe01843f0911d1e62040c01a91830f621ecc88791550f4243fc85791350532197c3a783b902fa04a42c487270f5a0dd2032c069061e154c5b282eb041a01fc03080651dde0a641db83b91dda00cc8c187b10f66443c3df90ff215e44d43a78ff102d23cc27f8d1c323f93bbe175807f00c2204489b915122a645ec8c19189226a14b401c8033095619e48308eee80cb01a4187855300ca2d927e9c2fd065101967e982eb0fc2020c175820d00fe01840e9911d1e62040c01a91830f6222943d0852d0876036c17e8065206e170c29c90329fa70bac106807f00c20edc7f882990346204489b916d22a2454c8bd91872306462489a852d007212ac33c90611fa547f608181a50f42061c04a81290cbe163422f8444a3b742247974b6585d608345b28f77076e3fc414c81a3102245448c391831e9e00cc8fe4b6585d62d94882836b203604148ed91ff84de3f428edc2eb041a01fc030803723b6461a8fed16d1d411f8615b82d122ea3f422a9c30f00d2154c3f087cea3031c143c547e181f21f827edc2fb23960d94732842b08311f863f08fdb22e338dc0b78e649fb739947ed91579dea05cc40a4fdb88563f6a884c2b706513f6e0e282fb03aa1bcc0ea808305f639ce29680da8fc31f8413d816d05d63bc47938ef51ce53bc60d281711e5d0df60ef82fb08560df420c47e182da1f82379c2eb041a01fc03087cb22ce454c8be86f28fc33bc40d187e11deb075421782fb05d608340e2810522e20ed420c836523953bc60ea82fb02ee3dd4175820d00c20714773807f010644bc06d82b70a5a455a2a9c06901f201a42a987cf9c9209ec7d84553861e01a43e785529ce709c47a747cf841a39e43e78e6b2112460473947cf85d63c9c77887ce9cf3022c175820d1cf239ac40a83b70532204488f87ef02d238da73cce791de30bac10683b7053220448a9816d04f6)))) (q (q (ReplayFast.packedGroup 6 0x12ec0d28fd1117e3d8416184471e563d2a14bc03b05c60aec77b8297102245f48a887c32306024c0d28e2c9def0aec35f90a91dee38ec3638e369def00ec8c187b30f7e22f40498505034a3d1276bcefb1e06387425d82e3057600cc03387b122aa3c7c1498ef7041a097477c4e3d8b7238f4769807b1e123c8c78a8f3b05c60aec0e2810502a6207c3ef8537226e3b5c79a4f0980f63c247868f25038a04141748eb29e1301ec17182bb1e72387c25d803300ce1ec43dc87bb22aa1ea443c8f1f1e9a3c2412e8f0a9e7307140828153103e1f7c299852f226e3ce476bc2970d7e42a2769ce851d2e39fc748807f05c607140828eb38a66207a71ec5b9020238f47598ed71da63aac174853300fa071440f4eb3820201fc1718eb3038a054c40f90950f6e3e3470c85331c353e3601a91829d670b8c7078eb31d6e00d48c187150a661ec443486f91cb71afc36390a91d6138f62dc83651f1a396c7d28e411c9a0b8c15d8715228a3c7c1498e3d041a097471f481f80be207a7d2c101034a06160e2818522fe054a72dc03b0202396c7d28e4a9f1b16e47308f8c9f4b06940e282bb030a47140494f8d9f4a3f047d18f8d05d20aec1068805232a0a4a7d2c03b22853e367cc8fc11f4609ac12c825d05763efc24b82d90e2612fc55a4e61807604048c187b10f721eec8aa911b0f5221e40a980bf038a3d34730825d1e1e3e3478f8fa49e9b3c3c7d282bb041a0a4a787c71521d60c5c27f85050576419c7d04e619f3643ac27f850520ce3e5a72fcf0f1e9a390c70a8e5f1c66398472b807d034a040c0e2805f0a660bbc8854f4d806a487425d80670f62470c7a68ecd1f3a3d7c0d28103038a061290ec0351dba3dbc7d59143820206940e291430fda06127a6d1551e523dcc1778e9f1e3e3dbc90e8f4d244b111c795c059005d3ca6434911b22aa04040a980bf018207147d68f2905321bf4106867904b23e42794c6bf0d8e42a47d44f1f84160afc1494f0f9c463bf47948e871e563c7c787805d097601ec019853305de071487a522388320c2431992218f2e1e2a90fc6630ebe1cf290ece9f1dfa3dac7a081a51fa1486e19283e101420b6a062c2e3062a0314149521985c6082c15c8294a42f07640888166a3a315148e8521586660f9c1ae521383b60f241808418a4230f2483c520f81de02ba906d0b110a1482e09d835ca41308d41ad520782860e9c1ae52058f3a1dea901c60f0ef5480630785aea3ff16642ff51fd821606628fac593106547762c985aea3b703c42be51d1889e128a245c0a905bd120624080210915472e07880aea38f18242c985b0a35f0cd41e951ad8b2616d28bdc3a706c545d63b0838ca2e316442d9515b8b2216c28abc33306bd44f641c90b122c9444e3b0816307194426151909ea1a7182c27685fca1131d840b185c6a06f064c2ff4a1380ee133a501ca13140540d62c985fca0630f6c3bd41f9a2d610820f4c1f903d2036a817c13d0b6140a6184870ca04b04940d5500d87da1082805c4ed0e561b3a804d14b0fe5401e15186d094271b84509500385460f327ffc32f077d3fc610982ae9fb70c8421c4fd78a921c327eac5870bd93f3e040853711493f1604180ed01b53ede3bc85229f63182c3014f7780a602b27bac4fb09fa11248394f4f8976019a798c0fb23e939e607380df01ca3b722fcc54b03a216f473c85f903f2191a797c1d701f646ba77ac03901ca12dc0334ef18cc21b3a777c0e10a1200fc04b4eed808e02b231cc6391da316642fe4ec983b204440cc4e798bf2411a735c117066a0662732c1cb06d605422c4d11705d6083402e807f006a201408087b10f661e84887915521fe42bc89a82990e9e0da41b5865f229a0ef409588390b1222ca72ac0e505d608348894e4f8b32181c31585fc9be7042c0e881af0331148622385c30a413686175820d22b5237e071803f0a1a025a467c199033a04642fe48138f7e44dc8d6470f8572082c387480f83761dea3f7c03700cd1f3e334881288a700ac086810f0952114634786930e790ee61378f4e8723185c3bd436785f60ca2187c6330cb106fe4df86eb1255060622984510e7902e61f3835a80d31844291406580d20c3c03280b9030206fc72c80e701be401c7688fa106ce3f1c1378ffe86cf020c89e836686db440412243678412400c107880f1ec5083e1b587ef220e090a0dfc069041e060603280b7017203741878069041a0db407380df030236847dd8eb106ce3c4c027911d036e06fc15b82d308660a54814881103aa074c0b991531caa3eda1b3c083227a3edc1b38f4502de3ec21b3c36b020242bc8838150830301941b680df01720c3c0348367030205cc77341819d1e060477681d5085e0bec01a91d50f6201ac773827d097e3bca0c0c20d076e0a64408911f0fde06040b783b886cf01941b680b9061e01a41b3839105f610bc0ea911d036e05cc8ea82d305a23f3c3d88037204a01aa1c8c36700ca0c3c05c820d223a0adc14a881122a642bc0b48173238e406a1b3c06506da0c3c034836701ce02dc05c839120460bec0ea808323650e4621782fb03aa47543d880830722040c01a806b236612ac0b781d5085e0bec1068fd51efe472c1b28419076a0a6446388110876447c8a98153226a16e433c84a48723075417d91b31e690d9e032836d01ce) (ReplayFast.packedGroup 6 0x135431d894b0b723c4c7d08fbd05de12ec03387b10f721eec8aa87a910f206fc20c83b50682203c730826f1e5106fe7d082ef01be0bec7878fa8829f0d940b9873b0e6a05bc2e387c3030a19fc39c81d5085a1e242a5858909aa18ec4a5832b0b7206fc05f80c10f42068c4df8419060a0bec0a783531e263ef403284451f51053e2a58f9d1e1a3e3c7d1814f100a13043d987bf087d0d4e06f80331c1e0d4c78b8fad1f360aec4028813a2ee024a1a9c0df00661cd4397832b0e760d943638f2710263e447c38da1042e0d4c15b8345116b007411e481381be053c15d9063102619e445a4e0f9f823e647d586c71ca926fe1e081d50f12152c2c4873912961b5c045817303ea070430c841101b615f47dd8fa31f821b1c28589be901f3e8478f8f8a837f037c02e807b037e203c3e087bd223e054c0808f171e1a3c4c1778fce901f3cc40d180df0066152c21f84ab0982025403387b12236054c0808f110a123c4a0dfcf151f763e8c7e0810105de06fa33fc5b90066037c08281c5227e054a21fc0df00663cc43288579034647ea0dfc537103d06161b281d5085a1cec39a816f0b8e152c3e185890e7210fc0df817302ee13540c28fc50822075433f87350e5e488c3c1880f040938360ea8189030e0ed40d192230409231e02191e88f5b1b1c37c4589810e0c0406d41858b7204140e281530fca22743ef87eb226e447c03e805f03aa1e243d081a3218a06140c383b50bc61064170830505f61eb42c488c71c363844709820d1296385c3638537052a1be418987ca92971b4485448c7820a07140a987df0fd6061c2f190950f6e01f4072881f0faa00e401a8e971d1a14dc82e8e8e8fab03948c147ad82a61f7c87f805f1d8a3a1c7668e151dc200d410681290f4616a421d8ed90f5a39e4260906e8f5b054c84a87b7103e461c03385330a6e3aec2558edd1db6016428884828f43075431982048b13054c84a87b70b12386c70c80e91d65162673c8ed3006a201403384bb1d9510fe0df836503aa10b439d873502de171c26a87c30a9605cc0bb8589078a0d043d0830504b209747e280db087e098c135849705b23a9c7558e0f1d6a0ae425f89128f4316241e083c503aa13543c4854b0f421f543d6830d05f610fa3eac62b040a18340e047a183aa152c2088fc48b130d940ea84d50f121cd4397841924460c1417d83010c761e0c10287ad0cfe203a0a7c0e500be16247888f171e1a3c4c7858039096a10f403f820d00ce1ec47e7814f0f4116260728101006a1f5440287b321fe16248f48f9e8b13039408087d5100a1ec401a805f00fe08342c484450f423ef421e8fb88fab00d47ca86c5896a16a43ea8066888b01fc01a810100be1b143638f97100a0dbc10687b10f661e8487f81290b52169c22247ad9d563ab473f8e0f1d6e3aa472d858889ab045c1e3863b21dd10fe1b281d50f121ce419585b907da106406d86330c760ed41e283c1066a0f1c04482050dae068c0e086190882061421f8e0e888304040828e7e887f02240c28eab1d6e3ac417786c709a906fe1b281d5085a1cec39a816f0b8e1e243e1854b02e605dc39c832b07da06fc220843f1c1a3a9474f82fb0832036c319863b076a0f141e08335078e02241028e9d1d321b5c75081c105de040c363861909ab27d44d2894b137e13544639012887f1f0c39a873b02de171c2a58177085a07547e282fb1c6610fc07387ad1edd1f563ea81288f5b075479881bb0cfe1cbc8f3443f82de1cd439d81d50b8e152c7e282fb060a3d540bb8e33085a1f0c01a87891ee60c047af82e106560fb43d6843f040a040c0d88f408f5b05bc0bb87350e7607542e3854b1f8a0bec719803506ca10b43c48f7306023d7c1828f5505c20cac1f69223078e3d04393c103087d19fe32781bd040910fe03f820d00c2460c3d8910f0f4244d421d865f0cf21d3c33e84a306ea3dc441784c3118a10fc7b5444183aa3bf473e82fb1f8906fe1b281d5085a1cec39a816f0b8e1f0c0b9872f037e39f422082052446194c32783c10ef5110639781bb037a479a083d1830f6601fc106806123061ec488791350cf21d3c33f867d06ea3c1441788c5020e1e8c21d843f0946130c77f41bf86ca05cc0b7873b0e6a171c2a587c3061a06fc180830505c20754216878902ee0fb477b92230c761e0c1028441022e43ba220c1a306561c9c0dd84408e4f383474e81271d3511063978f08824f00d402e8805041a1ec43d99155221e43fc89a874f06ea20bc3d68825106e110488b829922ba049c08183bc888301fc35f865d21523c8c3638f490e4e040c22087a09e473d1439381030b4e04a2784c1bd0ef53bde0b7873b0e6a171c3c48ef6837f075421687890e7210641e283c1078e06fa77bc3c707820f1418687350e7605bc2e3854b02e61ce420881be9d47201403384bb1eb5397e21e8e3d8f461eca0dfc42d03aa3f1406d86331d4a3a7404482050dae3a840e086c70c320b6c0df47c38e761cd40b785c702e605dc2dc842d03aa0d9406380cb01ba03ec07680f9083218ec3c483b5078a0f1c1a183411cbe38f43e18e7d1d3a38347518ea505c63e3438a85330f6221a437c86bf0d8e42a475047c39dae00ec3e18f651c723d1c17182bb034a22fc04984b50f7a3dec8aa84471e3e00bc02c8f508f8700ec14b8e311e7e)) (q (ReplayFast.packedGroup 6 0x43144ae85d703ea25924c2c74b066226061f790ce92f7008c067816f11da059c068897b0ee60fa41f183e708320224041801b010e1da44b789a912620fbc7fe8ee305220afc50d91e31f9925ee01180cf02ce23b40688089010602140f9816902de10640e087710c321da44e2896f13520fbc771850b203523b60b48023019e26144768167218a25ec0b781f5130238443b98da09c23020c04281c10ee236862eb898d0ed31d543b44985819e008c0b38e111b42384c4c6820102d226042ed85d71309384e3aa879d0ed138461d68da0930b25ec4b9917108f225de4bb86e71309383e3aa87950ed138362cc863b0c0936860d180cf0046059c0688419018e40cc10249bf9f5e3b8c0d28f2c93771d643c749b7843e088439e49a580fe0b8c8b3498f81fa15f21bec44706f92056082881e901f13e427e860b23fd201617881cf0f951f0e09f83628c53192c31447a183b60f240cc479b81f21c9e0ea80da8cff03e426bc1d701b513562a684a689a714fc2bd444585ee0b1c221c213055910fe0ea82fb085e1062212c6ad0d5231f21e0c6a30d4e1a7c63c43b98b3240da1b8c58901b602141e943538a0a140474642c18c26203214bc54d0f1506fe07d80ed1d21061615c8292829f1c54093c6c70e1d041e01985050129026634a8258811f1e6c3bd408d8c66171a032c6c709b9003639c87350e7607541b2817702e605bc2e3854b0f861e2426a8589030a022c31d894b020e00347248e1f1c82393401d82ef0d8e01941a9830505f638fc721820d01c20aec8a4809680cb152c27f85050a12392c0938e46801b05dc0b9816f0e761cd42e387c306ca0754216878909aa061431d87390a9616244a58107001a0cac2dc81c5020a054c3ef91370fd638340328007007638847158e2705de1b1c0a7808f052901960e2810502a61f7c3df808b03aa152c2c48365085a1e2404681bf1c4e396440a8fa501320ed41488419060a01920dfc1c5020a054c3ef90ff0f7e21ac1b2814f1f4a06941da80950132106405d80e1060a0bec72b8e51057e0a441b784dd08863cda0a7c1c5020a054c3ef886b226e01ec7108e2b05de1b1c29b84dd103e005c07082991c460ed417d8418811b07542a5858909fe023471385050a1238a471281278ca213042bc408d820a071403d8fa5034a0ed420c82e1060a0bec0468e571cb20384269881e811b054c3ef87bf226e01ec0468093103e0aec2698e5c811b02340708e5d1ca2135c1068294801b07542a585891c6e387471d8e311c5a00ec08181a505de1b1c29b800d1c721944093814f09fe14242bc84c11c69053e04a809901c20afc719826f1c5d049e3e087bd0fae21a409486fd0b5219e48318e34801b14dc36382ef01c6141404a87bd22aa216426e84df001a005c7e781830531041e39c87350e7605bc1b281d5085a171c3c4854b0f8616240b981850c76252c0bb803301be053c0df8127020e0a5c1b885050582460a1b8c0331eda3c040d284bb117e0afc1dc42c18f7621e43d987bf01be00cc04a81a3034a08147838649097614cc2af429781be00cc77d8f63097606942828b64820f037c01987390e6a1cec2e387891296041c7b48f63097614cc38a850500ce46442b041078aa2037c1b2873b0e6a171c3c4854b06560fb40838305052d041e15d82e301be00cc1608f07020e3be2160c0df006606944098ea2852f154439d87350b8e13543c48419076a0a5c76b412786ca1f0c0c2814f037e0754216873b0e6a05bc2e387890a96162439c817309aa022c31d894b0dae049c20c80db0c660f0410281c10c320b0418682db06e20aec49586dd122d0dc6102843f1ec50b060ea87c3085a1cec39a816f0b8e0d9426a818502e6022c31d814f037e049c319820508320f040e08619218a0d042a580db0b121e2439782c11ed23d7c77d8f6523ee09f424b84c11ece09647b0867f1ea50b060ea87c3085a1cec39a816f0b8e0d9426a818502e6022c31d814f037e049c319820508320f040e08619218a068c2a580db0f12162439c894b0dae0cac1f682c106e220c44288425088a1b1c7b682631eb111167b982631eb9109621289a48583037c019807b0582111478386c71e01111610687350e76171c2a5872f020611147b68f831efe47dc13e849709823e047bc867f8cfa16a44ed444580ba1cbc3638f731f0a47dc25584c100ce397c7be42c181be00cc1608da0824f037c019873903aa10b43c4854b0b12252c0b7817306560fb4170830505f6049c77e8f731eaa1c9c7af4127888a3cc40d1843f1e023d8c0938f58888b3c0c7b28f5b034a049a21fc0df0066068c21f90fb0f8110fe06f80330a960254049850905763d847b284c1087d06fe39c87350e7605bc0ea842d0b8e1e242a5858909aa18ec4a58f451e923cfc36381bf0f4226fc20c830505f63cf472a8f40837f05bc0ea873b0e6a171c26a87891e921ce42a58589011618ec4a58f4501be00cc7a785050f760d4c43c82fb21d63d020a7c18501be00cc0ea87350e7605bc2e387c306ca10b40b9814f037e141429791830f661eec3df8879012a068c10286490976157a1a9c42d02e61cec39a816f0b8e075426a863b0a9618741f6841901b618cc1e082050382431430c89b7131e26ec2c385e90842215c44941bf8cfe037c019873903aa10b43c4854b0b12) (q (ReplayFast.packedGroup 6 0x1cf2720c5fb20cd38de1758248996f0be41648219055d273e08a85bf02cd22ee0e5815886270204363820d1196091445d880b0626212c37b409f8e8e1d2c3cb809f206644b43198309139e32dc3ff8e3713162d9c5ed841713ba17645e54e37813e1d2c3a39033225a273c3198cb70ffe103c5c68797061225b420989dd0bb22dea65bc611196e103c71b86dd170132de5fd8bd10dfe1b745fe49dd8aea19624e7c09f206644b4184874713ba390450a8d410e0a273c0f48a90939f027c819912d06121d1c7208a150e96277471b84171a821c1406d89cf1a420fb4390871f02fe0ef441d87f9112217b42688e431c8e32da720c09f20661d2c3a3912d13ba38dc20b89cf07da1c8438f87090dfe348c7208a9502fe0ef441d87f9112217b42689033225a0c2450c80db1c8632ec723c5731f8a41f2721c50b03513906819912d06121c2437f8a1903d127761da809f206644b418487470e9627745d9896d0e12075420c8e3f8406036a4eec9dd0c2238ee36e86db196138e636e8cb693bb027c89686330f2e27742a1865893bb027c3ff86330f2e38e44ee86dd138619642b785d9136538e63cb809f206618cc20b8659013e40cc896830901f6036a708c6dd191d273e1da809f225a18cc3a286071c2216648ff8e4f0a92273a71bcbb30dfe2ed270fccb70dce34da4f4c5490d92115c27c49cfa06644b418486330b8e07a476447ff941205a44e7409f8f2e1d1c3a4874b0e8a2e5c4f48d07013e33cc317878f0f16105420b87090dfe036c68486070e921b7464c85730cb1027e3a387491a0e1d2c5cb87210e3e38dc1f68415082e103c5f18e1f0c3a18d43c4809f0cc21c8438f87fe813f27a406d809f17c5387e4f487970e8a1e2c3848e1e8fff3bc436884d1051e1ffc1dd409f9a121b7464c809f077a38d671a883a9c6f1d243a287471a0e27a43cb878f0f1a18dc31a870b1c3f1bfc06d8d090dba32642b98d090bc61b7c56780a11eea41f204fc5730bc605fc53d809f1eea387a71ac8910bd138ce2f48e31a17a06a2717c3d70ef538b63ab878a9c5716443b0873c8f3f1e7c84c4dad9b5a133a714c7610b8d389e1cc921491db1d6c20388ec9c4b07542c44e2389da14a2710c3e901520b6a70fc6110ae6027c2934e1d803a46fa70dc089010e47aa70ccfd91fca1b1c7f64e159226020c0438321046a0b624a9c23506c50db61b68066926b1874326491392261e7449a8930920b254c09289049c1f0f7c1ad4e0d8112021430686008f3b1e741d6907093fb034c0638089010638524e7c5910c661d642e349bf8112020c013801b1c1d257637489fc923f1864293491b8dd626fa489c95d1226246c2eb82011249245e30389ce9227080449289130ba2247c70685911066245a70bce0d122d383e29485270ade121a706c6e712512826307915a93ff14dc4fcc6fb113a459a4e7c089010a18bc30049bf8dd226f24b1c089010a18244b149a98e821dea440c82b11012596041808705b5258e2c986028763020c04382dc857b0ec415e48ed8f321e3a15ec963057a25944768023019e059c068841902de383c4828085133227e40bf8fae92170f944854963857a23b401180cf02ce0ec44b189938f2a25be1d9876892c725bc1f789a887631e64067802302ce0af41d88a2112861b94498494387c2020c0438958926b1b9451043b187621da215ec993057a24d4067802302ce0fb4819894312bb1b943748a0c928724bc49285d713fe246a489c9250bb6244a49ac993057a0fb44b280cf0046059c81980c7040a23a604380830ef2256215ec99312ca0af449a87790106021c4a1895911d1250e3748900926b264c4768023019e059c0a68935023a26644df895d1286258a4aec9cf12ba27fe30a89c492bb38744ae49cf823a25b44ff89cf12a2050c2eb89dc937f26643078611138a25b44fb833102fe0ef441d87f9112206ac4e289bf13ed271637186e1137926fe4ee89c30a163f524ccc089010a383249ac993057a24d421783ad0ef2034404480830036021c01282db133205b436a86610e7209641ae91e3050526664cc8a190dca24aa4ccc6d90dbe24ba4acc32105b524d60b4816f010602144df48f191e21b8436d8a1891e3282436c8a0c857b264c47682bd11e22562485c23505b923c63bc8083010e385c48582db05ba0c34112841f109e20948ae823512690af64c9877912ca23b40a68083010e0cc43a5899911e20dd44178831106e2144820841f061a0af416d88e89333033c4b288ed0046059c0638089138a26647278204938b1d2c198814d1c35264e067802302ce38440b4915b1326266410089c4933323b44b1814d130a26624f6c837105d264e067802302ce05a48ad88ed01a227b420c8993206625724c9c023019e059c0a689852066264a4f6c201019e008c0b3816922b62594476895d0046033c0b3915b13da1d2c198817f029a386401180cf02ce0fb43ac87990b861e3a4f6c9ed11f938763a583311c3705fc70cc3bd216e20e24a1c9cf1286050c4e24e178dd225a270ac57f0a4d384604480851b43166430149ed8bae23e24bdc03300ce45dc45e496591da008c0678167029a25944bd49cf8e960cc41a6912506e927164e785d713d925960f989c492bb25742eb89649327264c2eb899c938b43144e289851326175c0fa899c938b) (ReplayFast.packedGroup 6 0x1e649294adfa4f21b843728adea4f334ec3748ae8a4ef013c0555275827a16da631c5d10bb6318a939c04f01de02aa938c3d3079e0c04157526fa18a3182936c33b1c5549ae39c83cca4d3174c67b526780ae1212932c75d0e79498e1cf8f7ea4c31d7c7a6525f8c12164c02c80550b69497619d83d4a4b70c342134cf58b0a33d292cc059090d3dfe1298f7ea4af175c5d1525581da02aa929c4031f0122ae45588d0a4a3196c3a78e74a49f0cb43a7885aa1c30fb4870524d84a6469a925d249159148c63a39230a49308a4923c32d0695115e22a8456a48b17342eb8cf6a4871cb43bd52418a92036a7bfc75f1efd2b5e3748ad6a47f01440565237865a48da91ec6db191548ee18682d688471fec42b83db213e0f340bd83ed0352108c045830d05b5329e91d8d290dce329a91dc6dd0db6329291cc6dd0db632ca91bc225069548d61468eed05bd48ce39a8f96a4631a7c3b250dba1b616aa917c5c91a0948b6227854509f13e067c0878e94eb173453a522b8db2282a914c7590e79489e8b2834d065a2d8a81bc3e1206d488e35486ad164546ee04485af0b6211248dd4c838d521aac641521d87360e22827c3e1209d485690a86db0db231e290acc810dc231da67cc5db0ba633e2621cc431f49482e3ca8fc0a40f05ec7ff52058db6346a8fdc7250bd947de2b880da811f1cfc04751e98b3600ba8f3c1e501b546fe20791bea39b1e5c71651c58f321e2a8dfc75b0f2545fe2a4830322fd46563ad838aa2ff0ad401684fca2fb1b64674516b8bae176463751498bae17646384e75865a39d48615145871a450e0ec8111033544fe07d857e9f9f100c7e74c518ba2176c6285135805e0d0c892c59d0e79445e092910ba186433e9068426a17703a48c950b7884e45ac3b250ad8e521dea84cc6db16913f3e3cc8fcea09f1cfc902504d9ffe431c8ae503786420b7a5facbfd0dc22fd27fec56f0cb1310e36d8ffc987730ec621502d8db61b6468150279a021b84684501b952e0494675501383a2036a802cd290dc234c2800c837208129962ea85d714c93ff636c8d3e9fef17542eb8c7a9fa31b846734fcf8f221e3c3ab8f6698771b8461d4fcd8196032415a802903313f063a9878e9f7f042c0a54c678baa175c2e48c669f7b342c7ddc6e11a093ee636d86d918793ebe0e882049f5b0c8c16f4fab8db21b6c5464fa98db21b6c6954a958db21b6c66f4a8b95161b8454a4fa59a8a1b8469e4b5d96aa1b6c5ae4b5b8baa175c5924b5196b62d4436c8b5296b71b8436d8b5a9d33039c74c4f79821247327b8c0431ef139e621e8e78900b018440246298a6218a2107c2f1041d114e2a684529e1f03e47b84f0b82063c3a01ec03d1e153c560308f149c47182c7114e2b8e8238aa212c69f08493e8e07190049f3f03f4269479b85f61e6a7cec0e31fa1138629b84e0917f00cc45f4f878c1a3e1a26dc52f09b50f0e0ee83c29f370f9c9054ed98c323b624dfc611137d3e661ef920681330c1c04c43b98c1a0ee2798c1d71e6122f606f88bc9f2f0f5c8564f7d8f323df27bdc3351ef50b2e18082ca9cdb1e547364e278276389a7cac79521753e4617f904c9f1f014411e4f8d9f0a260a7c3c1930c013e1603e807f1ffd3e0e2a7830301b53e0639a83cc9eff0cec1c5476b8d6e1daa7bec4071ca13dee1ec83cc9ef316a40954f738eb23fda7b8c43504093dbe88091829edb1cec1c74f6b866a0f641e74f6981e202c27b3c54906061b343864e37841a38da7b2c63b23fd3d8e3cb878e9ec301540a54e3b8d521a8c5f94d35a04e40b4363900099771aa43518d34995f38ec65d86e30dc232ba65dce3b1a761b9c65d4e3b8db238ea7afc60f0b613d7635586a50d5e34e27adcb2118ae04945304c7f8d3a1aac3548c7e9eb331ec1e08c74902700cc4094f55a20e055a7a9c20905e2090a776c0eb1dd93d462c985fe9e9f07748fe4f4d8e7a112c7a5c665005d3d26223901689b710f428084da9e8f1a1c72e458f8432163a409c0df1026460a7a2c66709d61b3a3eac0350fa93d0610882589e7f0a8c16b4f3d8dd6158279dc05301553ce632d8ef78d3e3bdc3b24f378c2a16d2796c1b101593ca64018244878717ec0cd42cb87860b2a793c36524253c968e384829e470c442134f1783963b8a78ac07f041a1e8a788c76107253c3e01d81a502513c363eb87ec9e170b0c04b4f098c4e227c3f34f07a1de0f740cd4f0581ca0b94452881f0f6200148c14f03841a232a780c2eb22693bfe37f8ef09dfb454c1224efb8e963be68a390c29def216c4684ead8e863ab2771c2f123353b8641283509dbb18548ad4edb89da1b3a76cc0a90a553b5e1048ea2902b071440a4ed3904a0d2a1d0c3a10ed53b362358ecb90c21eca120d1870f6209044524ec59cea0d2a75dd18d062d3ade43084689d6b0ecc8954eb38492441c0ac4eb1844a0c341434ead87ce413a754c60d0ef53a963b081809d470b944654ea18e6e1cec1114e9f94ee17445404e9d84120bcc1224e9b8c2e16ba74cc55f1013202443a4e798a5e140426d84691cc3218c4364e5fa116128a72ec54d0945396e33086d69cb3146472bc44909ed395608181a5030d39463ad878c8f4b1e9440882949c9b0f748274e4b839e0bd41fd4e49838a04140ac4e4780be07348b34e4381da06c4055445788ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3c54794539189da3ec29c7c6070c5e17fa9c6c3d707fe3dec8d18438a71718247b2538982860d8a75dc0e51d76019a9c3c059236e08f29c2d15d15452b069bf8ac1157e1aa455e53838a5e15829c0c05904794dfe34d8e6ca6fb4b7c017812f06b90dde1b983770396054a9bdc7590f1618ec9bcc54709ed225e39d87350b8d1fae31381870fd6225a9bbc6150a554dd682185aea6e70a3c8eb536d87be4db29b8c4f50bf94dbe1ca90dea6db0e54379536b80b22f1a8edc51523b54da69478111005d40ee29a85310a7240ea9b3cc310bae30629b2c2a905361b7a890c1d1010a03ec89051a981d246a29b1c5c10b7a26da87ac05d21e91db63b6857ea6c31a341be535f81d20c5c2b0887910414d760e685bb25d14d6e22790a9129619842545359810e0bfc06d4b65896a14245b2535785620ab411086cea6ab04441e146c5806a1b129a9c1c502a510c621884290ef54d46078853d0a2a02b401084f6a67f4cfc4274f518c123d429a7c74107214d361f68f10a697039403353498d760e829a3c7b700cd4d163309006a6870fbc99d53418d9a13e299fc837267545ce0bf9172a67b0494861533b865e0ef299cc6bf0e194cde30a85aea66b0cbc42d53338c121dea998ce3d00cd4cbe19883ef06e54cb605682dea0070f6c801532ba00e0a8c9354ffd8c223ff296ac0a925a930361f38c0ca59b1834966502f8c2e40ba8bfc6cd22fd3cfe1ed8f3e807b038401e4f9f898e3e7a97bc60725ed10063068400a5d70f64975424180c209022aac05f0aa927fe04089fea3ab0bac8ea5329896200e40335327900e1edc8c180070489205603e8814a19f433c8b2431d864a0c7406d53258f2e26a2904c3e524114c8e3ab870b0f194c86112828f05b14c7e0929164a0e31e5c838531d87ca1dea98dc1d50612196498cc0fb22b1224e447889311aa215c3b28719084d4c5e87390b3a166459298ac78d06064a0c1e8811703354c4e5da86e117594c46101930883f307e43b244e589ca17f2987c79724054c3621c930b85fa19fa984c40b0812036a91cc07722d7058c0bc4c59a2d631642ed8cd4997b48e46a286e319794c1e04180890a514c1604280890c054c0e0b2838e87270e3412e8392a603056c1c7527f8ebe094c93f52ff81d602ba31cc60d0c714bf639c873107192dce12582228c734b4c301863903ba036a5a6cb7316994bee30b813d25094be60e890eea5ef18ac8ff52f5827a471a892c75d22494bce042808707a52f1e0448bc6a5e3078c1e752ef87de0ef2200c19108014b3e96784a0a5db0bdc17e86d09f4700fc7d152eb866a0d727cdc3351f352f1e224802e978b2f145e385d917ad2f162eb8bc490931be44258848a5d304040a94c6788aa13da5b9cc670bb62dca3d5c7ab06954b062a584a299eb13a42914b7d8b3a046a5bbd2c119ea33420c6c18d0bfd2dce5b98b770bae2df2973c75f25cb2b6c39e52e3888e4b7a5e2c5db17894b863b09124826704cc01752df866e0ce40174adb867a4b7a55bcab715b6175456452df867e00ba2bcc5410af10c4e17983129e0b018478252dd8c2e410c01781350b6107960e081e521dd43a63b090e8a5b702a448f4c3782c60e22606c13b06c5301e39d838a969b2d345c74b1f963e303460f85d5186d2c7e58f85d90bae301a96cc10d021e1cf296bc33f0715479e0f891e6a5ab186429452d38c1a17f2200c5a10bfd0ffe1ff8400a5a32cf42e98b22a59f1d7434c4b578d3e1aa45ab52cd8326180a965c2c310254b2622384a48d431a846a152c7a5660d6a961c46725851a063778680861f1e5c18752c595da08a45af487390d621ca961c465189d4b062c3858b19914a0e208928307994afe2b9856b01b54aee95d90c519ed4aee2e992baa57b185c2d852bba55231b295cc5d119854ade3738b26a56b1d7439e8f4b8cc63d2a587c4770b692c36587900f16194ace1188239005d4a563b0929495d31ba437086db15d14ac6321878a910322042d5529ba536208a957c1f701b54ab6233846518994aae3e6889b0c4d3b161968ec495bf185c42946df95be1b6436f86db15c1029609c80a503814836210920d06993f063ca8f950a9e3f02954c47924e947de2b491f6a54f1aec73652a58d761f8a951c18109514a862a78646a53f1d5c3c6529d8b3648a27cdc3a71f354a6e85c85e8a533014c0e052978a8e13e294ac39f21d14a4e1ce91129e2318743c74d118eb24a0267ec1631e210ee631d83b896b71d2c3a38b8a969b2ea42ea8b7c964b0cb43a58372963f33f460b4b1b96362c945a685d5166d2c6e58f8b5b0bb62c6a58fcb1f0bb22cc267ec5db1805319e5c385d916ed314636c8d108b97172c6338c512525330694383cc98bf088c15280da8b97330462f85ca9983330466c85d318a9317e2e685d918bd172e63985cb19f94a4e66485cf18b94a4630b85b6a51f0f3c1e88087250d4a36042808707a14a2e2a79076a5131644914528786820d0c0175285810a020c0e05233a4664a02941c3030f194a063cc84030f1d43c622484f895d72bac36f90f0a4eb185c93a50dd8b061c9486e524d8ebe493293fc69924fb153425050dda1ba16d293dc33b081e0f3a93cc33b081e0f327a6c02f06823d328eec60923b92bae6a286e515d5494e92986a90d5e31da929cd3b0d5a32027e7c3d71f9e) (ReplayFast.packedGroup 6 0x364395872923c2094434c870314f129ee53d86e10e8633ec59d518f8dc21b8c64a48f98eea1dbc32c84c10eea1dbc32c812111f216a48b5c4c71bf923e63ba876f0cb2192403b84ab0242177444387b7098e23e27deca7b198f1b8466148f99bfa3584021806a8adb07d40f681210eea1dbc3a08cc71f7a19642b68575098e3f140428dfd1ae6368c2d481a511f13ef60f681ff0e5619442a58fc501b641cc04380890daa32ba663c1ed03fe3ef253cccc714ee1b6c53c4cc78e8604945a84a7b8e821d0c53d8cc69f7b1dd43b784c1088e19642a58fc527ea036a758c72f0eee034497984189b371d2c0fc4c598e561b3c3a08da91b92379c6f78ab70d8e316255bc7430e7e1d0458d8ab7045234e66708ff71a592e0e2ec8b8299d31b6c6744ce5873e45aa481cc6d1fee315a090c12112052e0e2ed8cd2951301348bc49818e8245e2481c98112061cfc4eecc7b13b71b8464249039302240c39f87430baa276c5aa8d2d024a07d454749db92061cfc3a186ab16be34cc09281f5152d240e39f8741120526063a089db13021ab43578cde93b717642eb93ef0e86488c354812514c607d463849818e82315c482c6a918b5240e6708ceb0d56317233dc73f0e8205366708ceb0d3a3392090cfbd092e1cfc090814d1a861cfc20ec6e11a71053639f87410e864ff42eb814d27262d3c09281f5151105369fe87430d522d5c697812503ea2a42090c11d1f7a252448180770e7e24140a6869d27ee04845db43778dce2e0a090c077120604747de8949029a1a7439f8a9700ee240c08e8fbd1292053434e873f0e862d7c08e807703e61d3c4818fbd1292053432d869b0e5e1ddc39f8741065a10744c081211aa219f46b18303061219ec1e68d591046216c2d38c1f07de2f72090c1f3095600d403587b7110e177c2d3812106ed26063958777060e0be417f825d0da20b5c36f441d8e521dbc20e437780ee240c394876f06ee107620e8db9060e0c143c6441d8d3608fc33e828b05fa37ba1bbc077120604747de8949029a1a7432d841d065a1d3c2558077120604747de8949029a1a7432d87770e7e216c4628823105e26041bb90950f6e01ac6a882f905fe09746aa8d5305ae353c15c8aec93031a6c11f867d06d605bc6cd867b85fa48dc9ea441d865a1d3c8c7832d0e9e1a6c39f823f10b63114411884d248e3ac420e414d823a1ca439787770ede1cfc3a0874319c22d545d885a7024a0cb43a78a8f029a0eb461f928317f20fbc210884f10a22314418867b265d053639f8bb10e9e1d0c5aa832d0e521cbc3bb876f02f205340f98c3f250626045fc4949873e48e2482c69f0d464ff42eb89051a5607d454649058e8604945a949039f7a124c08e87750eee1d043a18905092e277494289030d3e27644a381251201240e08e87750eee4a143a0874313b6240c092894893bb125c9fc849301b607fc9fe85d7280234ac34f89dca8031cfc3a086a30d524e4a9fec74127fa4ffe35186a919b54ff63a093fb99be1a7c67153f98e521cb40b081d70b8d277624b87750e521dbc39693f90b8e05844ee8d2ea7f3125c24981d701b607fc6974905920a1cfc3a0874327f233845aa812523ce2a3a9fcc9051f7a125c9fc4905823a1dd43bb873f0e821d0c942890513bd4fe639f93f8a7e71cbc3bb93f2a7f3479c54993f78e7e1d043a193f70d3a33ac0928b5ea7ef1cfc3a0874319ca04945ac53f58eea1d0400d80890a4e12229f9d2f305792a4e549869d152d4fc63708b5e9f7b1cfc7de93f10bae1d0c53d86a9248a2cec0fa8cfb824a29da53dccfb167a07d40928a7aa7e31d0466186a9198d4fbe3a0874318da07d47ad530d8e7e1d0498653ed8eea1cb406993050c8d4c368228d0aa46719843684fc183ae07449194f9588063f049058f9507ae1e6498653eb8cc21bfc368523b87de410420f828f24750e463a083e90721473e19791ce88ab11542fb84fca7d31e641f084071fb54f9e2018438a7cb3ec47a7cf4f0bf94f8e35b8e6ca033007c80c53e18d720a229efc0e5230d4f760bf914ca7b71bfc7be53d9823a456a985c54f26153e1e2768f86a7af1d64322878ea7ab01dc14352f183ba4bc29e9c7570dfe1a62930cadb24c11a962cc8c668d031a94340518da31a461a9e8c6a915114cce3a09332a79f181c309819aa6eb1de416d4e618c2e4dd2235c43d09ba398423552ff808e4bfa9e6c16b22b54f2e2c89088a7932824307919d80ae16ba070c2a307a20f3439c811707861b52004c2c301c2005c004880322a61ff440d919c8de7185c2da4397872e1bca9e3c08706064c629e2c2f1048d301e3998c069d9b00e421e85091d9a4f0e06f8066a7831c342a7878ea77f0c0c15a53bd8a7e129a8b0d04107de45829ddc79926121e3a9dcc6150b6d4ede07d8658812700cc04953b5820a054a9d9c703054e1b424d4c60f13514ec64db82aca75f076c1e488cea75b151c72b53ab936e41e28c6d18d06294ea629e857aa74f13047a453a58dca1b8455950f18a7a43c29cfc01d273d4e8e19883bca74307740cc4eab80fe01f475540c584160ae40624f1585d63c529cfc02b0909116e7458e7d1cfe3a0c22d8e84a73b00b4015834508954e6e33c9399841209129cbc5110af54e5643387c4a727349c66d85d71a713ca62a2844f09511bf629c86fc9e2b)) (q (ReplayFast.packedGroup 6 0x1ddc3b786b9018a099c21c8387060a4fcc12c8e730052124c0b340c58032131c35c8009075a047403b81fd040205e425581210e521cbc3a08a791aae37a42d4804300d61edc44385dd0c9637ac2e1854b1192272c98491a6803300241d681210eea1cac3bb876f0e7e1d0400c807300de260410085cb20b2031435e868704f209fc24f843903d607cc2c482d70da244bc295922d18b103161d68dec80330eb408e873f0e8207cc0bc81d3040207f42e58ce50b8605749f980191bd901066fe8059130100663a0873f0b961cac3bb876f0d7a1a343438679093e12742bf80db063e10e42c483ff0da206644078deb1b7237bc6e98dc91b3a379c81d81c90625002600480c500de26040048177024237b439f80c5001201cc03787d50d7a09e4136827f1b5219e400c8de500821ddc3a087430b52330c4e48b2d138e118c22e8227045236e46e98c8715860b9416f80a9048a29ac401811f0f45006602086790eea1cac3978de5095a37a46dc8dd3093e127482c857b00c2082417281ed09fe4c1c122880321fa1efc01e8d6d0a2a379c7278081087a006407f8101020600bc6c88d9d18be06823eac00902421f546fe82811bc91f5606287411b2d002606281210e823eec7b780090faa300c6f08fbb018a35347b780090faa300c03587b1221e1cfc3a086bd04d609dc13e8d970cf236f46d586871b1a4e62601c4b5097637ea3eac0c51f763dbc00481210e7e300c25a8dfd0d7a1a34343827704fa19e46de8dff1b56375c74e91010fa9300e0628fbb1ede00240908741180637866fe8d978b5245ba601cfbb018a353403587b7110e1ecc43087b1221e14fc7b780090eee1cfc3a086bd0d1a1a1c13b827d0cf2365c6de8db70b52316c60185dd062219248b54d978e8236341228017041236ac2d48c5b0dc611a26c6c2f305ca37826bac20918ab0b9412240098e521cb4004816f20de171c7a440098e82120427f8d4d0eea260400f801b00a60164293888b0012474252fcc55024a297a004c39f02421ca4396816f0b8e002425d806b0f621ecc3dd911b221e1efc43c8d751b1a36c4974868704fa03046d991a91b4d35d66cb82630d1a02646ba8dde9b2f1cac3948d97050e4c2c34c4d978cf21a1c13e8d751b6e3a746f04d75807a43ac6ba40098cf201747018d971b5e35c4346868704fa040403d80df1b8238146ed918304120bcc74e80091c793dbe7dd80c51a9a04847de873f1bda379435e867913021a1c346805300b237bc6dc8d6d1b523a7406f8f6e9f7b3eec06287410b5212d48b74fbb818a3eec7de8d571ab616a46a7873f0242358435e86791a9a1ddc3a0826b04fa35446aa806105ca082412288030f7e488c2568d5f246e351c16f82c3007a118c56252378a7e03c42bd85151aba020421e87a3020205bc6a552238e8245be62d86e118ad45ae558857f0aee028416f4fbd9f76353c062873f0242358435e86790e82120427f8d5704d609f46a88d5505ca082412288030f7e00f46a380531ced3eee0908f0f9ac2365613b8d569a9b04843a08031006a010c6b08e771ab52d6e3708d32955323e453dcca50dc634aa47cc6e70dc232a2464c7750e5a170c84e92171e52180a437c51909111e9e28f8f768cbf13048b5456d8cb6493a1bac7bf01290dbe39f874316aa049454743698eea1ddc3a084491cae12242fd9298818b29ec08e88f9129201dc25581210a96170c0bc80c50b52169c1ba803500d61ec43dc911b0f520da46fe8d99098204049749353103a380c05f80b71b4637dc04292130f121e6c6e88e091bbe1c548b74369895600d403587b1221e446c8aa805d0986131c135827704fa36546fd8dbd1b56375c08092e926a6055440e80e706d2082417280bd1b3e0dbc6f89331048a484c3c4865f1b9a37fc43792190d8e1e9a1bacd610986356a062c0c5006a1d043a18375166a1b84599437580ee047447c8a7b0b8605e43a08497129212ac062806b0f6e221c2ef8b5b0ada04843b288dd10ae234441688d3104a1ecc87f87b122364fe4464810102aa20741ba48c98e82366426184c704ee09f46ca8d971b1a363c33a871b19bd20760e592e886eb0cb43bb874106ea040409481a308420814787834b26ce03b4112822905be2aa2062c077023a23e453d85c302f2252425581211ac2352c26184c704d609dc13e81011ab6357c6a88d4f1aaa03a440e87d9212a221c7b88e6526a605542ef8d59119235346cd9213018a354a40ec0e904120b943a08743100e2074121836b1ab21e246b1871519be2cd41148316998f335c3708cd294f723e403b84ab02421ca439685c702de29ec6f68d571bd6131c01a806b1bd21edc32588870bb929ee2d48a799bda130c6f248f98ada4c343a08cc70ada1cfc98688f90bae3eea47cc6e119ed15b625587410c9223e4328856d14f217744418885110e446c43a87b71f7a01dc26784ab023a170c0bc827d14f636546cb8d4b19f7039c9944a7ba5d2072c05b80c12312357c6ac8d550aca1e2438a8d6294f301dc47c86510ada07d432484ab0b52356c6fd803501ce01ac3d887bb223621e453d85c31b2a4ba40608e990dc615922b6c8f90ca215b40f681f50c9201dc25581210e82130c6b08e03006a01ac3d887b72236221c2ee8a790c56170c6cc810125d24d4c0608da31d32066c27f8e1c94f3) (q (ReplayFast.packedGroup 6 0x21761318e8886db1c4c18c4111940a036c2c482e1060a0bec7428e831d0e01fc10691d9048a0394751880b0222212c25e885d1d221b1c1b68e8ea8730bcc29686faa86f039c87a54358da21152a19c6950b7200b4a18c54d095150be0ef8166a85b03e48dc542b8a5e10f426e5429860e1534386542784d23a22a12c27d1d11508e25584b70946111c74651d9940a19f48ec8e9693f30bfc742807f05f23a1c1838e9700be0b8407485330e2a27e245cce970e2a14cc074867905c203642dc8497117239f402f81cb1d663a0c17f8e85134a227437d4eb38396017c1b58eb30f96453c8a9801304913ace00780111d6522e624e88b8a1771c5485d506d9d2e032c29985390a6e3a447498e8f2466125c854862b20d90c4e29b8312a84339f41c38e8aa83f082c1758244a34b359429785311d1e3a4ca008f28a31b0b8c15c918d234a0a4a9b1c5c31d2508862a58087003e00b4110936325ce12a2a0ece8904ba3a0207ac0f501b5506e03f82ed0f95440688082469e5702ec06081bf01f214bc29885331d0e3a3c7498e97001a3ca2225c44b1e55506601b941781ce019aa0ac1771d114eb6074871d0ac949c615c8316a1e3151c22a415f82be0e32851c37b1d113c0e0668301058e0ca276bc07f1e0521de9098e7e8deb144487842cb8bf642a2088c0b70cfa3c04405884b05961b1c0888e8e85971c4c33e82e50de90ac6389867d05ca018403f807d00223a1473f90a3048a0f2418082b710160ac442586bf0ded018617280611196459c76b90f7040e083444e8e81056e3a1437b82cb242241e435f83c524e113e633e8115275904460e180c1022215440df836d8a8a1c4c33e82e50b123a141068f012146202c88782b910961ec474086f70d7e48b42888e8d1dea382c13a8e8882231c4c33e80c103860b947488545089e0db427e8e8b022216247428f01101621e442591a90dee13fc35f84f889fb073c0e38e930bf639fa1b6c44f0a8a1c4c83384fd09fe1afc2b0885d113a21da088c545061a1a6c38982e5047e044473f81c51cfa03cc0b7828a822319f406085fb1d26073473e811106da1e847428f011016504e42586fa86db032c50291e6822b000c008836c801b19e40eb854b0d2a1a1c7418e9505ca28143858f2f01b63a440798e0b097a4974747811500194976040852f0f8d04563438e951d2203cc70584bd0d2a3a0c33c81d71aca1e24745925d1cfa04541b58e8d278a440477a525d892e19e4a098365278a443c2d1c7b1231100362a581d70d0e3a54502870b01b603cc70586951d060b946b2888b0b8616f473e919b08a24414745800d1d1111ee8c48e0a822b111c34a8e7d022a4a5c72086bf0d9a1e2422d41158d2a3a0c3438e95140a4c2c74382e50cf213fc2888e9101d21c743c48e8b0396022434a8e830892075c2a38d651d1611ec73f85fb1c8213f408a87032336036c0798e0a88f73a2c34a8e830892075c2a38d6502f611ec2e1811528264a5c3668e8524ba0edc5e8447b9cfa466c082836b1c164f142628807094242542dc8152822b14843478449011211ec23c849728264b9c08a85f70b45504e0b389cf022611428cdd19b1cf950460eb85fb078643bc3c18e4ca81f05bc744540d8c961592a05c25d1d1150261358e88a80f1e2474b48b985ea14cc25084a30b72170c33c8e93039e1bec314889b1171465e2dc85c31d2615fc29c81cf232d501689e933a9e8f130c7a354038b22171aa00c5bd0b8243429fbcf410519427e1ed909e9627175c58985d7024a295260fcc1f14b6049458c53f595b645d20c6c60d03193cd69fa8f350a123a429fac50d0a023a3a404c0e710124e0a9f9c1b727e125ee06f897aa7e3013c0a5486f80a61d0443753ef80ae052a437c44910dd4e0e2809382a36f1d0400f91b6a75b0bcc3e353a181ce12ec4048564a733145491647ad80a62602177c2ef0f5906560ca8f6aa13f427c0ed83cc8cab195447245f383ba17cc0ce530d822e0662932d2b306bd3b1628b85f1275928562c8926493c71d2c76249d584a60a2a4e5c13b2509180e30185cd0bae278a301c9cb0ba227521eac089010e02141e883d50ef21cec3014a05a6324c3450a8a0d0d46281250aca152619242e041808712154dfe4e289c2942b1a7c3548a14a6a71cdc36a533187ae4bca98cce1b11e1396e04480871cb54c369bf9236a51f089416c5283810e021419d909ea47303440638328a46f28443708a20a447021c042840f24b946be04480870da9469e3b887e292b3020c043891307c225628bbc087010a40ea7edc3e11fb545ae043808507b60f4281dc3d707a12866043808507b246ba497c92f14320a444c54fbda3a21f242934fbb805a00ac1a24fb1846a30327b7c13102ba05e2769c02b0b3e3ec49d085fc9d3b0f6c16482fb07a6076c06d4e3d87b638f414f8cc09c7b00bc0cb928e9bd70a8c1ed8f3f1bc30b7407780ac9b2f0f9411a82d68fbb18ec3ee4d4d8d72222a672d17711790106258804098bf139c3674c59a206055253ccb57169e1a8c5a949c991523b4c3918676938f039c0728dda9193468434c480f8e96451c92347d58a2a03c49d4445d81d20c52090d3f116a9006639f874100310316819912d061e10242059318803333843708cea801300241d681211bda00241d6811d003201dc0fe817903a6) (ReplayFast.packedGroup 6 0x62484a87b7282a382c2288e8306263a1c2a9d139231113669b08e9488b7131c2608e9522523a3222ad40f0052359429985311d2e3a4c04c92e1067e0b2c22a811a8627008c0e18d6502b20be48d990a106263a42228d4151c16062484a87b70fca43f425582f108b6114474380bb02b1114625582f108a2019a22dd34b08a3001c1214189a81e39f401581c31aca116c74584d90182071473f9415022e046470581891d060554254855308a23a440df8e97098e044474a4155a81e39f407f85b902a9154e0ac8e8705e200ac6b284a90cf211441238e9710161c54a094189816e0c140c444d9a81e39f407f815088b7503c73e80ff039605420acd40f1cfa017c17880ff0056116c17e82f905f60bdc74b8e831d163a140e5807f02b21f2c1078e9109b2131c74a867d1c6e43f43f28e6489b3128425185b90cf222ec8838e3688b7008c0e1943c8313008c0e180db281e39f407f802b1aca07340e28e931cfe50542fc81171c161b2c25484a30b7212ac62c9188801b0034743818907f7217474143138a5e3a5c747869525c21c320c4d40f1cfa072c03f805f05e20dac189852d0a9615343e68e931d2e2114725400da81e39f40e5805f05e203fc015800d1d060dac0c4852d0a9615344d28e9308b63a5a006c00d1cfe046408b940f1cfa072c02f80291aca1b2c1fd80d90a5a152c2a68259134a3a4c74b836508b7211c72543fb9aca003473f811702321b2c1fd8e8f00fe00ac01484a926b616e429b845b1d2e0d9404c43fb801a39fc08c811700fe00ac0148d650a8a0fec74186cb09524d6c2dc845b06ca02647448e9704d6097429c8e951d023a4c38982cb0d7e1c3a22dd40f1cfa072c17880ff22c622ea1fdc5450627503c73e81cb05e203fc015836b0313056442183fa82b3447c8a9815923a638da006d40f1cfa072c1f6828f01fe05ec88a81890bc61bdc348800d1d1e42a435f845a801b03fca078e7d039644540c482f100fe178c37b86911d060dac2aa8e93041a00ac00684a90b72453c72484d90aa5003633c8313001a3a5a37bc54b0a8a3a4c2f28e8e8d2301fc178940f1cfa072c02f828f02f62df43e69095134a2274015802921563a5c9ad86790d221a344a58e951d1e1c4c36386f6a6b7503c73e81cb00be0bc43e591510056128c2558e8904d2097470587ef1d0142ae1838695289d2df6a07802b005214b485580990d2a0cfc5be84a8a15714b474b85390a6e3a4c747935b12961ce48555115a81e39f40e5828f00fe017c178802b0fda44548a8911f0f9a14b4a268e8328a20c1c74b85331d22514c251906320be131c7468e0b1dea3a52a29c3071d2e14cc748852d005641b482d84a11c1612ac8c454518a5a503c73e802b004600a40e180db289e1a5474b8533037d513e12c84a906ca16e4724544d8fda454c106836b0485512e0039118a89312ac8499445897e3a52a1fc7c721ea511433c80391d2a0df47464ea389561f1a365c6910d2e1cf2178d44905e235943658e8f25c23a8c74b52e1805600a404c86950d920cfc9704ea39d460bc2365c2f1289650fc19f944905e200ac6b282f505da3a5c74286950d964b869709430a8971344a2482f105c200a412c80991de1512617894491d2e3a8e1748ea2a893153417882e10d2a1c32178c0231d060bc41728e8b1d0e1e6c74182f30a9a3a5aa1cc78b0e621b3aa13c4ab0c9614c41078879113e157c27f90670bc6507c31346259c1612ec325820f231214c410787b10f76225443c86250abd507e0e693c5a81e39f2312c4ff20ce178c31252cf80ba14c410787cb22a24ca2425c67d05e60914405884b287145662639016939f199433c86ed005a00a40e18d65041e456473e8167139e127c3ae8497136e085c86892cf1d0a3a04741827f1c16509ca0f51598cf245641268e82a2b3456401281c3278a01fc0408e851d1e0bdc2a2943d81f2036aa13d10f0f62461a9e2c2f30a66083c10388caa2b300940e681cb1d263a2c2a5879aa14314cc29b8e911d1e02248d94f558a660bd43e54f5385fa4562311c7891d150fd61b58f552789083e0738e468387391ca1e862307ea3a0c1b590a10fca43f41fa8e8306d6083c74a81c31dc63d4c0728e8104e63a1a107c3f51d06074c0e881d51cfa39fc745836b2142083c3f29095000e43f43db94270cf24f12a23d1032311511617984f8a88726dc15a54418cc21b3434c543d83aa3a2aa19c4bd28790fd675183f522730394723d4151c150fd61fa862383a639f21face8904d2188c74582e71c1651043dc87a903ae3a4c8a8805d2272097474094432386446c7238e9707ea0c5415c90491d09188ea21911b2272070c0ef81db1cfa110472381531d2e50cc04c43f58386074c0e881d5214239f473f84411d160fd41f7815300fa062431187caa8871ec4a20943a86db0ba41b65441a8823a5413382611d0e4f7c74054419d4603948f85139a81644e2a13d18300d6039c25b8e9123b3418c74651399d0244e475150a183a6074473e90a11cfd44e6a138e0b006e0d940728e8906fe39f489c91d8a87f428c745543d8a6243d2723c1d51c8d50eea138e0a9c8f509c723807d23b3074473f4e479c163a2c17a81c31d12098c135825d03ae3a1c74a8e811d26039438980370a72391c87a889d096e12f437d8e8d1d2219e48314ea39d0e)))) (q (q (ReplayFast.packedGroup 6 0x505470581c301b209248d9854b0a8a3a447498e8f0e2212f492e884b0392073c1068e7f1d163a141e4844504123a02124d4150492382a342ca050386154e17e90f888ab4d8c73e4451805e111c2278e8d1d1e12bc9c144419d0e1c7489c854d0a8a3a5c74784410422086474081271d0911062a28e8f0a963a4c2a68e972272003412c844128760c6625e8318888307340e794208633017404082e90a5a42ec87a83530062111c845418990ba12ec2a5805d0386359474383190952170ca008e7d0aa61ec48a8911b0882513c73f80850312036a220c20f060a0bfc1838e8b1d0a3a5c0e5807f1ea90c662238e8d0072113c74784bb0a96083c03388090e3a1c5474a8e97060e0c620c4c4411d0e3a240c4816f1cf906263d8915508a23a2c88d80cd1aca072c0c4836507020de40ab85b92545062606e80cb031209648d281be88a3032c12e8e8101ba070c1bd8259207e081c8c68e848883507401b80dd00cd10ae89c919e87eb111c89c93ad0aca3a5438a8f471d2d0306746803909761544031869110123a3c06084cf23a103063dd88790f62446c25d82e5227200346b2854523a23ca41be85b91d1a509c74985c31cfa0db474586910182054c22094111c81030606081c50aaa39fa1b6ce7d0396466a18cc7bb10f21ec442c852f06fa3a341a9843d2352137499c8e96862712d4746853f06f90bc634386bc85df3a541588e871d1203ec89c854305e20c6474287b122aa0c4c741830705dd0c66a0a8e0b0a86462425a8e8d0d0e0df2189c1c3221e3c04857867902de39f41b58e8b061210b438686bf23a90bc60e193c685df070c344935904c21c347428e810d7e4862176c4471e8d0ac6a128e948493281489c8e87041e3a440e1806323660016705940f1cfa44e474382f91d060bec745836b05fa3a5c33e82f71d0a3c0488787b1100e42541078e91016e0fd40a885b9000a01ac25584b71e923a320c4c05d207e3d047428e8100fe0bb401b911882b343bc73f415583864d6474287b110d2281406d91a1060e3a1c74b87130a6e0bba08dc0fd1ea502ee00680250036009c5028e950d0e131c72f4061a4261e64716400da81e39f402f82f11aca056433c800d00c23a0c34a868d1d2e3a5405d8e7f00fa071408d9167113a217474387130df5046e0ac80611d06094401181c301ba083c06d853f1d2102ee08b81190d950186a0a8e0b02b219e40aa8365281e39f40158d6506d601847458e89016e07340e28e931cfe152c21681170232484c7428f01221e1ec4a24918880c300ac011801d281e39f40aa836b1d160bc40ac8679001a505470580bb06ca070c74480611d0e10ac20c928723663a441078ed71d0a484c73f811b00fa167446587c7041212ac7408f0309410186a078e7d02aa3a241b58e8b085a0564030868f0d2615341789139001a19e4a0a8e0b1dae3a14a078e7d02aa0dac74580bb06ca00ac00e80230052070c6b28419242644d473f84a100fa3a8a030c2f1227200340ac86791dae3a14a078e7d02aa0dac74580bb06ca3a5c1588e95049201840c4807d083621da124c1590d161a1474b815506ca00ac00e80230052070c6b287151d22131c8ac859d226a10649d582b5225a426c2bb85131de1062689c80610632004477e881a81770bec1808e871d0a44e476b400d9c8e003405d80c10a5a056433c940f1cfa0bc407f802b231212ac25085b902a642549938e830d1a5112006c52d02aa503c73e800d1d2214bc29985311d1e3a5c74984551d060dac311400d805614b407f80c1281e39f43d8911b02a616e42508155098e3a542dd8e9303123a1c79587b90f521ec488780bb0a5a05640aa80230386036c1248e830d2a0c149ac8e971d163a141b683ef001909260ac867902aa503c73e81c306d63c0474585891d090626a078e7d0046070c1894159a81e39f407f802b02b212a425185b904923a442648e0b0312030405d81532206116a0c4c02b02b2128c1248e910992382c2608e8d0072503c25584a90b7239f407f81891d2607340a990950f6e01aa0c4c2491d2205640aa940f1cfa008c0e181891d0e0c4e8d880fd1d1646841b58e82831300ac0ac84a304923a442648e0b098e3a54a078e7d0046070c89c818903963a2c0df8fdf02223a5a124c02b02b2128c255940f1cfa0bc40118551041e092474994151c160c4c06081cb038a3a2c73f879b1d0e11442618e8d26521eec43c86910ac213fc7208f348d231c54a0345558072083c40485611d1e13fc72044519c16083c2558e9523121c743dc87bb0f5221e479e8316862700ac0ac84a9281e5054705820f094612ac2dc8e7d01fe511c0a94249841e503c73e81cd0a62391c0c4c02b02b2128c25584a90b72503c73e82f101fe054c40f909500064d1a0acd40f1cfa0bc407f852d0a96151429f8e931d1e3a440e68081041e207ca078e7d0a9616ec7494155a81e39f417880ff02aa14b42a585450a7e3a4c7478e91039a020410785bb229d055672381591d0e44e40158189094619e425082f102aa42543db93271d061a348f88e9482b30924748802b0312128c25080230386056407e91b31ea6468c836424980560624251867909420bc410794151c1611440aa84bb1d0e1f9484a831321fa1edc7418067000e0922228c02b031212840aa909509761edc2a941898956) (q (ReplayFast.packedGroup 6 0x44002854b283e3a4a002d4151c1600140aa8e830022030473e81cb1d1602ec0e181c51cfe02140e68e931fbe3a5c0888e9502b23a4438a85891d0a0b9489c81150f721ea49388e8904ee3a02060c0c102b23a4405d800502aa3a0c17294151c1600340e1816706ca04543d8910f215e090c1238e85000e19e40438f2923c2036c7478e8d0606092474b41158182056474894151c16001489c8cfb23123a34255918a8183056474894151c1600140aa8e832272070c08a8e8b0b123a1406086791e02443c3d891f281830454745801102b23a4405d94151c1600140aa8e832272070c0c18e7d038a073473f8e93010a3f7c74b84bb0222462474a837d0181060e2dc81591d2202ec0029139282a382c2e18e930976192c312842b1d1e21d42af83f506a5045600881cb039e1152008c1591d2202ec00281551d060b94a0a8e0b2272070c1078e85022a3a3401c84b119f643d43d880810022443c74782430a8a1624745836b278904561078e85010e056474880bb000a055474182e5282a382c89c805d0386111c0c187cb01023a3c2a2858901b63a2c1818e9704ae19e445c81150956222a12bc0811d1e15140aa8e8306fa280c33e8e948307083c742808702b23a4400281c30306095c251858901b6128474583031171095e0c185451d1e020415884a50cf2095a158c5b9000a055474182e522725054705805d0176151474780810fa2227c2a58e9302b218a4748420f82b23a4405d800502aa3a0c17294151c1644e402e807f1dae26943e58679113a454467d8e8d088e060c8e88e5d1d1e3a5c36387150df1060ea0a8e0b000a12ac2154159817600140aa8e8305ca5054705913900ba070c29f815905de281406d83031d0a01fc0c187cb1dae454433c8ef523b1060e0ac853f03860bbc50280db0612083c7454159a82a382c002913902b219e48318e8d0072060c87d886c83070bcc29f81590cf2128c21d82b11d1e3a5c0e183130616162474286c7017600346b284e109ba178c27f90150ca23a4c0e48e7f1e0e41920acc2b11d1e3a5c29f81c305e60c4c18585891d0a1b1c0aa8e83041a02ec00282e5001a3c04401913710d60a641da857b09fe137c2f1818302b10c4e1588e8f0102095c00281551d060b9489c82b11d1e0204a0a8e0b01763a5c29f943f062a3a5433c831284af02ec00281551d060b94a0a8e0b2272017412b431585e60ac47478e970a7e02ec00281551d060b94a0a8e0b227201740e187130cfa04444ff830b9d16073c8378e9285e73a5c05d800502aa3a0c17294151c1612ac263842b1d2a22dc389867d0df50ac674b80bb000a055474182e5282a382c89c82b11d160bcc79491d10956131c74a836d09f2170c0e78e9285e705540e19123000a0c3474b82b106163a2c29f80bb1d060b94a0a8e0b2272003433c82f30956125c263811506da059ca1f875f09fa510485442f39d2e0ac4745888b0176001489c81551d060b942dc8eb31cfa14fca0a8e0b264e226c8cb42b18a7e02eca0a8e0b000a055474181c30b1204447428e95098e474433c82b11e023a3488780390f6212d49a540bb800a055474182e5282a382c89c81c30a5a503c1b68e8b0b123a141798e9101760c5474b90630a6e3a34747803923a2460c26387b11d2a443c1fdc67d1e010bce1798e93000a055474182e522725054705940f06da3a2c299852f1d2e3a3c0448fde862b070c05d8e970a6e3a3c891852d000a055474182e522725054705940f06da3a2c2c48e850cf241b4780888b221e1ec422d40bb85e63a4c00281551d060b9489c94151c16503c1b68e8b01763f7a179c00502aa3a0c1729139282a382ca07836d1d16070c29885390a6a3a4474b8e8f0612448a12bd44b1195083e0e593c482ab502410782f3060e3a5c00284411d220c1474582ff1d0a0b8489c94151c163a5425e831504a23a048e88154841f0bcc1838e97000a110474887150a660bfc742807f060a3a2c17080d122725054705800d038612ac18a8e810422083c74a83fb1d26062433c849704ae059c73e81cb13f10feea0a8e0b00ba00340e79433114a00c44388450841f5054705868d041e0624749431580fe017401b82b90416019c3d887b922aa1ea490c829307f60c541f986f11149110617982ff1d0a0c1c74b80052272505470594091d2a1c4ca058e810e1e0fec35f86c710363a3c8a886f51dea3a320aac211000a505470582f301b203440068e8f02aa3bd49128e8c8633111c01742f385e63a440e1853f01b6009c5028e950d1a131c3e442f3800a0c340e194091d2a281406d8441282a382c74a8005227200340e186950a96151424f8e971d263a3c129824d02ce0bcc18c43fb85c649c2179c1cd1cf900160028e86856313349cb4005800a0ac2124c55109623cd4404843d282e1bbc3d8885909b9083e2618e8d282a382ca0f92ce800b0fec0028a05038619f42a98e96800b1a1474b8a05282a382c0e1820f1d0609248d180db1d0a0014780910f0f624624a0a84bf1c15083e17986851d2e28140e191a10a5a0be4502800d038646cc2a5849b1d223a4c1078031211609544e7420fa82a382c17c8a05038646cc74884bd0e22083ca0b87bb10f25032179c3fb0d0a3a5c5029415038609248d180db1d0a0014780910f0f6250547059423282a11ea124c2f3140a) (ReplayFast.packedGroup 6 0x1ae426748b7a3c2133a44ec14108fa16ca12ac25504450ece1d99070913711d42d74877849e094c386486d8c22203242ec75b24f60cec20791449097094c90e48478c2240c235bc6b70fc5211630786589087150c0074817a066003c896480b824a069a404c5430afd201e40191530f7e206c01e86e32261200652b86e114b11f9606d863f0e0a1f943b894388fcb18042fe88cf0e661cdc94091bf0f26484c36b47cd8c7e1c148e246398c7213cc06d863d03191f2e1558222869f0cbc1a747c985061f1e18282588f7b083478a47a182fe0fbc873900927451da60bf93a285df101c17747278c461e3a387d0cd06e51bee201862325011be61f693a286170fb418546f78f320f5c9f346f58c761bc62cc90d28ddf19b446246a1807e11a49ca80948d2702f439b939087470e8c3b44691a55a316c2318c8e8d0b164c27693e50b6918a63ab86350c4b1c243c546238f3210e4985878c8bf306640cf81dd0bf9001e29b80068ab300b4243455580ae477a29dc7570f1d13f629d878e88db19cc0358ecb08d913e608186c489c3075410280cb0831137e06380cf0409137612590e889b3043c8f444d78752183c0a184a78b62126e39d85950b2e499223dcf4f1b41116e085819a88ab042c0e8819a88a303b4220c04f01590fd636a82dd0a923962002c0051eba0fd435686a71a6d0fd67ae83f51a7d10ae318818c884b01dc35c828c87eb3d7435042b3805a0ab415983031e890e5e15183db05b90e0e2c8859524fd0e061f292df06c10de623f8f3686db0f7c8bd436b8ee214aa1a9c3df26da01549b7431986660e6409f835e862b0ccc1cc9112862716448ad85af028204c424e926084931b8468642478492091c686430b851e0eea124c749049244b467682478dc2091a184c055009605e2179c333073243a2158c3e5046a0e5a12bc2d905be1de41ed917f0a4d092612b824704920ac462842ef87be0ccc9b6839522be10e2158c2b10c221b643718c9e85631e5c384870b0e921d2c36c89f519e22e7c3199033082e4edc06d425784921d1c68f86d9048d09263a487470e961bfc383870513e634845ce8d0f19de18cc3cb9033082e036c12486e3193a184432c42498e8e15cc3718c9c848f027c689424381120c1c92042418a7a145427d42198112151c26b400d801a3b7c76082b91da9083e2b79072838732843738d1a837f1b8c3708c9a83131b8c85241838e661cec1c641598f7a1ec440b88bd2786156418b41558e864c720a8c4792771045627a86ce82230a8c36a40c1805e19a415580bd89da1b5205dc7710a4614a4032c0f1015500c61ee934e801f0c24393400d801a3fec15f8fca801b0b0c15d8fc8800f10f403240059eb2109463f8c848007001407c8e8700060b9c74582e31d0a0ba474b82e51d06428c8244003a81e001406e94151c16000c0df85310a66001c7498e971d060db43114007a82a382c29885331d263a5c34a81888007000c05d80071d0600341c18005037e503c73e81cd1d26071473f94151c1635940c485f90d9500360028003022a1ec48aa940f1cfa071473f80bb000e3a0c0608e8701ba032ca0a8e0b001a070c0188e85001e5072018c7a103ee484a007c20b2319000e05d80071d06000c00280dd282a382c02e9119006200e401b81591d19000ea078e7d000a037406594151c1600340e18d6500fe020403e80bd0006003c7428e8f1cfe460c1e487b121de446c2fa81510862238a003c0bb1d1210b4a0a8e0b0386001c7408209000a037406580bb02aa1ec4887824306ca45540608e87231a3a14122940f1cfa04449098241038a39fa0aac0071d0250547058037000a03748c14007800a03740608e87000e106c4008114800f030474380bb0222001c08a87b10f76443c43c8005281e39f40df81cd1d26071473f80bb019a031ca0a8e0b001a35942fc815503063a34348855483070164223802f040e085c12285c10cf247820aac005037e505425d8e0a822b00140df80dd282a47cc705400781823a1ca078e7d000a037406694151c16017445287cb22323c143d89153000e16e48c48245095619e42534111a81e39f400280dd282a382c03f807d017a3a1473f8f27220902ee00280bb000a0374a0a8e0b281e39f474581cb02223b8c7414111a81e39f474581cb282a382c02e800501ba044445287b1022a3a340aa8031006e05667408211000a031c006831882ab503c73e8e8b03965054705805d000a037408888a50f6204547468159037d045600294151c1633ec0df4111a81e3a2c00280dd282a382c088836d1d0504460028111037e5054705807f1d0a000c06e903f0cf23a241358e950e3a12f403387b110d21a5437d8e9682233a2c08a8e8302220554746800d00fe3a1410c80811d1e00149b58e81001e0d94a078e7d03960374a0a81831c150566a0a8e0b000a0374066815900cd060e0a89103230d0556088800f281e39f40e58005037e0d94a078e7d02aa446c0a84155a82a382c3d88cfa8223503c73e81cb000a0374a0a8e0b00ba22943d8811102aa33ec7464155a81e39f40e594151c16001406e80cd018e00346b28e8906f20e040aa8e81006e43d40acc4bd09b10556108844a822b503c73e8e8b0396001406e94151dc6382a088ce9101f60012060c0f9000902ee07c8e86802317442eb8c12800b))) (q (ReplayFast.packedGroup 6 0x176c2eb8a271456403c3d2420d906e0c2a08fc2eb1e820f9408f8763041a2c6a0cfc19f033a076c88949058dc228c2106cedf0419236e5a085d7165d23363708af8841b047c10683e505d62bcc7a085d715e9228656d802f0cd238aa3d2ca2f0dce28a208fc11d0ef2456c7a083e1023e083408e87630f4a2dac4a48b1e90b74d342f447a587c20fa408f8f4107ca2c4a2c6cc190dc2307208fc58d023a08343bc915b024a047c360cb890dc22e3208fc11d1292047a2d3ce1119cd16361f48779023a047c8ad820d0b1a252451d458d9e820fa408e811f041a175c4a48a3c86171dcc37f8e51061648ca1b9c6ad1501047e3bc811d22b60dcc7a08e9707d2169c52f85d9199629b40bf85630b4e1de408e915b07d23d0452f85d914da047c0918373041a1d8c5a687610ee60fb41f88e51056e3a5c7a083e9199627444e98a6d02fe1dcc3c7861d0d820cbc0d4808b0f4a109c4278825106e22342c647a5861a1dcc3c7861d07d23d045368e97199605fc1ed87770f4a3ffc82688391076089446a889105b217a418185830e3e510c3b286ff0e321a9c69747a5861a0a3c16c822522ba208c41590b911ba17a438f87650e32335a360c32f0fee1fcc85890b9229616368ae85e90bd60efc2c686c304161e922d3c20d0ec63d043bc811d22b62d343b08e9707d20dcc1978773056e175c2ed8a5d18a626ac091817f0ac60fb41f883f30f1e18742d384270d8206a471987f70fe61c7c85888d52172452c3b2915d0bd60efc48286c321811b06186861d07d2297474b8c5302fe0cbc04586c10c9a2284412883722ba4c841df46c18e36316a2d3c84f10aa1fd444688a3035217ac32680e31199158e99f842089c31d843c743738ef20f6c1f283e91e82083408e915b146a25245e2420d9e820fa41f283db041a0dcc2eb8a4b024a2c121b9c77907c20f6c1f4820d0e960d9408e8f410ee6456c5eb85a70eca0dcc27093d686e70d941ed83e10ee60dcc30e856313750dce3bc83e107b60f941f4820d06e61b0432688a710ae2bbc21346c187d20f941ed87171da5169e1068f4107b61dcc1f083e507d21de41b98bd706ca236c46e88a310ae108421383ed27ae1d6427e861d0c9a1c6c7694373823a291457e812522b62ef2106cf4107d20f941f0820d16260dcc106811d0ef20f848ad86e118310dce7a083e107d2083408e83e50ef2456c5898c1c85d71de49ec420d87de0cc43a5811d0b721de415b915b1e9e20dc82093a308422614428884d14b220c43ef8373226e0bac10682950db21b0442d85a71d2e3d640bf8cce9eb30fa45384f4f87de3d3a7a0c3db07c21dcc7a08f489eab152427b4f5387de0cc49064f4f909e1082577c7191da529465858aef14a13d263ac86330f1e075427e4f4183da058c3b087790ee618cc3c7912d061e10549db908920f64f1c2a691231e813d1e0bf8cd1024a2d1a7a0c6d520961c325fecbfd0dba2f4279ec6e113153ce6015802102953cde5e886e717ed3cd637086e317993cb67158f2b888e2b6a793c6e718213c566078f0d8dc630f2784c24721c93b5e0bf81251dad30169528c049e0f4a945dc4f0382fe4a6c8b24e359c6a4e8a5b0c0d115b63c0a577c12517b928d65778a35024a2d8273bc0591ced3c161178237005d3c0e3b0911127e93bf62c89200919b143c29788cc9dc707549eb4edf823a252260fd0b1183d33f68688cfc9d670fb41c64c1f983e459458c4eab87de4e8a52ac7790ee618ec7b287590f1e1a3c7594a5394a6175452a48c38b32230a751c6e11655323691e8c8c8fbb1b8436c8ea28d1f1d842cc87790eee1dcc31d87dd0f1e3aac20a85fd0a921b243474ed7a166202a769cbdb149e049458448c3918617f274ac5990c763a547b24ecb97b24cf4526468f8d1e1c32760cbaf0db62ed2759c1db09f9230e2cc91ff1d92230a758c9e90bf93aae2cc863b1eca1d643c7922903b64c3274bc63b1d2d3a8e6948d3d0bae337274bc5990ef20fa41ed877723fe3b2483d889724513a563ac8ec90b8d3a365ec8bed0bae2fe221ac7350e5e1ceca2142978c860a5a089c113285d059e39d834102ce10b67478f5e82cf0d0439d8e8f250e16cc8e381670e721cec44e888b24fa1b3a0b3c34306761cec817805708fa016402680530b6212843bc80d9019a035c0b3819b02f2081421a842d05be3a320cfc117033d3a4e81690269d2348146914e8f826205040174e8da51a42d2421c0fb108528563a08a1489d313a476940e187b60382745c0e523113a2629991a89d0f1404a154e85897a5062741c0fd10113a0634a94289cff03f47e94b0f8c2a2c3a73ec3a91f61033e0678eb09ccb0e6c9f44e558cc24f4a724c665276519ee9fe867a9c8f033c9f64e3780664f0a705c53d23b518a63cb86289b43182481a4451836e114222ac1af08a9359603d8eaa9a3f16449e441a183b206823d3c0f10f4d343e30785b699eb104498a4cf18e8e3ce2677c01d1ef1327e3058cf4814b18640524c9d9e124ba263fc88b1e92149a62cd3f7051531460768f769827130480a4b9f9caa3c347854b9d81da3cb25bec05521b129660e293b481270aec04949ff80a6112428c848493f314f49cb49f58bf642124f9c3030d9a3fc24e7c7331ed926960a1915a91c70e6c39348cb8c16426a393c7990e4d22ee10993be9173) (q (ReplayFast.packedGroup 6 0x1be45c7424786e6047c74b87af05d6091c3bc87730d76142c3fd915b201e04743b3817f0a0e0ddc5d847679a3a1b9c6514755a7b24c5a285c77907c20fa47a082470a151c3e68e86c38dc23492285c39f0a151aee1ed87af023e26342c882eb048e1de48ad85af0d760cb45b488f304411aee3bc915b023a16442d783db0f5e047c4c6837305d6091c35d834d16d220a488587f9061a253235dc5910442456c47985ae8a17142c11046b78e1e10821b9cf4107c20dcc61886e118690dce74b83e1048e047c1f283db0ef21ddc3b986b7185e0dcc60a85d518091ade08f83e10d7631141f0811f0d6e1aee35d87730eee1de41ed83e5048e0dcc1f0858c8d773d041f083e905d60f6c3b985d50d861d543b38f071dae1aec52946c387c2047c15b8aaf05d60fa452d817f0b4a0f94361933b07da1dcc3ac8f1121aa307c44742eb8f5e0baa1b9c3730fc51ebe3b9896e86e70e8c3aa885306e64e7426192c086e71d542c8883485d7047c1f28120848f0f943b9875d05d6091c30e885b0f15091e1f2811f06e60f6c1758b0b048e3a5c5a3817f07c22c6446d87ae91ef07740ce48db8eba1dcc1f6878d10b71bfc5a846c390761fe440542eb87c2047c1b982eb188a1ade3708c3e85d7047c1b982470eba0f6c3bc82eb11ee1644361898d0d6e2da4861910b10520c343fc81ad22b6022c46d85ae8d6f0dcc08f83db0d8623dc4c686b68d870bac7a0811f1d2e0dcc123875d0c42216c12382eb262d188698b8d148a0f430c8638eaa88d7161c86a8fd50b56175431086c30a0e19d4022846a91ef0bac7a0811f1d2e0dcc123875d07b623dc5f58bdd1202213c47e49018b0e209443d83510b5619d45fc48fd87b61dcc21083ed0f1a300437f86d917fd23de8b288290ff2069c0bf8d1510b74594412884f1052228c3b990cf08420fb43c78d250c3a1c6c32642eb823e0fa474b8373048e0f941ed8773024a0bac5288f470ac61be41f68b8f1ca233ac37f917c90a3456c66c4835a11e4f342e346f987de20d475546b78ef21ddc18943738ee61ada123c3e9023e4f8c0d5ca8f0dc22a5a08fc1ab0bb6047a110c59106e5047e12381ab04421be408f8f4107c221443568c3090a32674255832f0ec61de43bb877310a22c7c1898b6d0e964392428c76309562c7c3fdc5910b5e17ae3ac8447052e128a1b9c5af10a24f2a123c1ab0df20884197811f1d2e1dcc8b288232172452c1b985db0bd6091c87245eb8356176c7a086af0d5a34aa123c71f0e8a091c0bf885b07790dce0d58f4107d20dcc2ed85d914d90dce37c811f044206ac7a9832f1e820fa43bc87770bd623f41b98a3d21ca1d1c1898a828bd7176c0d5c6f90442047c74b83e90ef21ddc0d585eb1ea6274449a87fb10a6456c80789af11e6240437388f6935f28e43738a3e91e7403c23a847d0262228465747fba2ca20944278a3708420fb447985910ff524d62c89165104a213c41488a30ff21de43bb842121ce06b41f68935135e2dd43fdd15b0ff616ba49ac773201e274c5cd87611269274e37081c2926b326c3c7850f1269274637c811f044217ac8b288290ff206ac74b89d121ce274a4e8c11f0df206ac74b83e90bae08844e88a6e93a71dcc2eb9165104a213c41488a30842433c1f687590f1e1874326871b199d27468b288290ff21b8453890e7199d17ae0d583e10bae26ac2f5858c935730243708c0a8bd71be408f82211d2e403c8b288290ff20fa41f085eb14ae439c61545eb8dc23c9a285c4df13550c2e0b1839f22e906ae37c8221065e047c7a08e9707d20f843b9830b18622a046368d0d02fe459441188292172452c3fc83bd1d5606ac1f68ba30ec21e3c30e85e90bd6161c2858cd3201e3292185cf4107c21b8461a86e10df2088408f8f4122ca20ac46e92311a5e1be408f822122ca208c8a586db0dc23d0474b83e9150a0c2c0bf8d1286170cbc9a18ba7061634c24ddc03d224e44c2110c3db1e8208844bbcbef0dc22fb2110c3db04423d042eb87631d1a1b845ed4851888e4b02110c3db07c2088442849738b22456c74784470b5d21462ed8bb9201e2eec3738bbe84430f6c1f482210bb6291c8078a490dce2932213d00f195d08862ed897307b6176c37c811f04420c34213884f10a2209446a834d06a21c843b286711792403c453cf3517ed08863bc915b07b6176c2c885af0df2047c3bb88a70842213c42887f5104a23540d6834d06a2022c39082250eca0b643388bc90b2211d49138e8f04424f2a4b9c3db12e6403c4bb48a787da16443bc85af22b60f6c37c811f0eee1fec453894d835a022c3ac88db82620f941ed8777273a2df474789b705b1229e3fb90b111aa0d341a887210eca19c491346f99e820f941ed86f9160a175c58185db15fe403c58086e7160d1be67a083e50df21e965a586e116911be674b83e50df21e9445385db1639229e8078b270dce2d0a3d2ce9707ca1be47a088da8df31e941f283e1023e1dcc37c47fb828216443b08f2d088e1ce467e8e8e8df305fc87387f30ff61fe485c914b114e21542eb894d162226ec30e93cb15e21d6437c878e937717ac32685db0a062c324a6c17f0842109c1f683f307e226ec30e85db0bd6193404085030a5e03a438d894d232526ae2c8915b10a6227423a8f2d1d1e2b6c10e90e88f4b3d041f283e9145a) (ReplayFast.packedGroup 6 0x107e20f828f061a3882605c60b0b9a2c343ac8c6496db2ef45b68c4c977b1b8405ecc7b18ae2ef40628bbb017a31e2604c3ef1b3502f63cb862f0c161b649d28c7709da1b248698601017a1ccc82b93af1ec52eee5b68c4a83d33fdc63640c5a2de03145ba8c15177607a24eec9dd18f12eee5dd87950e7e41545df8c0916463b5c5314c098e7e1e545df90550dc2307c59041e983d22f1637089dd8dd22ad20f4d3a518f103168b781e916ea2f144ee869b1812302c35480c50d524522605cc6918f2302c59081f3183f3b5c5304c0ba74a0e941908235183d30265e486a917952f165e289db16ea07a45e286e12292031630889b30b9a031463242ef8eb60bba5e2c1e916ea2f244d88c7b18f24e941f08bc516420cbc6048b7911c71d6c20388e298132c843a590e503e63d6a5e2c74310da2ef62eb8c6c83d307a48b7433181520b720f4c1e906622ef436d8c80977b07a45dcc6e1066331e436c8c7683d32dd41988bb916ea0cc45e286e1190a302c0f480051dfe1bfc445912d0bae31c20f4c6e1190a1ba455a8587077a2dec5de8c7d1dfe1bfc91984e7053a0ac4591832f229226cc04f90e5024a07a45314bbd8dc21ba455a858715662c8c3a183e510da4522559c32f19e10ef6641874b18fa1d9437f923311a60a3c800433198120cc463a86ff185d0e661298e54866331a45e4833116f231e463d867907821af46178c7b0e8e4e941cc8ff70b9a2ef21cccbc918d20fb43c0841707762c847568a61033a05fc1cc8fb487770cbc1dd8764866331e463d83310e960fbc3728ab307761d9461786ff00090eee46988dd106e215c1de83bb083e05fc147830d1c422982641c7470cb60cc477b4c53a21a0b6a617cc7b1fee1734636912d18c10e563ad8394983f223c0b8828c982b2f145e44c05a0ce3bfa5f8c73318ce17dc8c04beb8dc231325e2c6e117952efe1d5912a977b31848198c6c977731a45dcc6e118d52dd65b68c4d0dc2312a5b6c6e30dce31e25b5c6e114c5291e1ed8a4696830a8c9358110965f2cbc1e49390965f13b43c486d2964f434c7c38737163f182c27680bd275e180258ecc5d258631ea58dc59f26e200ba364c6070c5e1cdc39885fd0d922c02060c4852722065c0604b13881e498a588c7cf0e792c363178917129a2c02582c12f258d2c0e37f9344960318bc9104aff84624acc3338a2895fb104457ac7070f192bce37f8e2c95e31e343988eda95df182c27690d30c0241442d0819895cf18ec2e34ac181064fc40179043155f11dc99b45c58b8a1d7c2544133828a04ca340c65d0d012a1652d836095071d049874a5f866a1f8a30dc61b0ef5296e39d8f5e94a718248d6448b87d2122a528c797253d29361f78420949706e44064a4980ae4a62523c2a322120f4439787390ef61e048034a458e7a0f2c9d846fb87ae100c94686fa947b2b843758cb094734c2439346a582860db47cc873b0b6616c430a83a7210e0ce4352874126d6223c39c87350e76260665788bd8d9e1b5418193b090630c0421a46a5866e3e6234bc831265d0c2e19f830a8ab3141445e406980d23bb2136d2531a7a320c6a2421d810a404a10dc5450d4a222a0b3cd332292335a006c269098a01344c084471472003496484a301b2096410d821d25121562006c4c5147209940268981088e09b412f86950d2e121c00680d301b2033406b854b093e093482186cb20863a3c0b392dd1ebe16c451d91c90409003622384870d2e1a544c084a10b2228f409890d1005e2f1c0438083140a396c16c800d1a6a24aa51ec4871dba121251dd1c5083128e602684c50496111c1298e5f259216749609088946f1cf42fbc5f70a8e319a2dad0430b6928be36c8d3c945b3a3c2d949d393a6191a515c797264528a639e859f8b42167c0174a27976e31141f78c0093a71e5c3c649d18a661c542b249af82ea40aa4cec0f9085e0ca24a9c1d70cb125363cb931b1ec524d64198ffd0b2a0fda480c1110a92401a47ed0451a66342c2e48cea91e719a415086d091b70f6c15182da911f0f944a9487d8a924d0242dc0871f0521562dd8a58878f076c1e3930c90a3032406b857e906b1fec2c887410daa26dc2478e8e8ff7199c3348e8e8fe71d047f947e388060f5c1e647afa58241ea1c3c3870f8d1d9e2cc85c68d872b8c3708aec8d7701dc35e462395ce2bb434e8ae28c431e34985878e8a4f03f42bf439591da101c1ca86228a171cd439c869889c3149c79d852288d71ba43738ac087e708948ae43f1854219a45b943778eb618bc7b1437380e60a0a0d5c3e903550bae20a9322848f05ec2b1419f867e46d20acc2a102af19a4111411f8f5e0fa408f8157152e047c3d783e902ae1b8454741579e82047c74b87af05d60f6c0ab8bf10ef20564310811d10a1056676b8d1482af3a5c3d7811f02ae347408f8e970f5e1b0c0abc15702fe1ebc08f83db17f21b84600415785d6055c0928373023e3a5c3d783db0ee6202c3fb87f30ff242c443e90b922962154861842107da056486a861d033e13845b4419f869e11ac7ff4159a63e2faa0abc11f1d2e1ebc1ed824719a22f740bf83db07d23a5c08f87af07c20dcc5ee8377073e067c0b1836505d63d042dc8773056e158c7a183f307e23b8c10280f301da03ec0ab80dd064639147578fb322363e9c019815886ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33f467f8cbb0ec600143cb8935031110b6821842c99fb01c45028629145633f447686371c7d33f6357803119e301c466dca2b19b5209e0f68826961b181c5864cdb8ebe281434d825309220e7c03b8cd713aa0a24782906899b311d47474cd7867e4c024a6c7971299332e2e68cde9977173466d4c798ba631e2651c6d919b9320e31b857498fb07b42ba4c7b8e161c2406d4bb98e82497c89948358db234021fec3fd07363dfa038c071106a34ac3518d26906b1d8c0388005106a2ee463ac6d9197501c641a80711a562ee42ed8c78977331ac5dc8cae80e31abc0188835073e1244129875f140a1a6c24a807113aa0a2436f831b06463c1406d841725ad01c624a849104a61d7c038807515b60e2c1c784151ce531c60fe80da863308e418c48358ec61a6c41a8399000931b663686af1a552f2e3728acc977b1b945624ad59a561b9456a4bb9a01e2f1241acbbd177220d43b1869b07322f2c0c4483597721d045de875b140a1a6c1cc8bcb106a164c8e391dd113a1fec23a92e4906b2f144a49067106931ae2eb8cde98d33954626cf9127d52f2e8078bc50d46174467f4bc9a31e340a5e2c5d11a052ef634d8bbc97732ee43b1869b19be1a8c66d82531caa1f725dcc69b1772175c5decd2b0d460e646934bb98ec61f745bdc5d71a552de61ed932a96eb0e949758335214e08c411c874316db136409792b496d7166c95a46f3823a1bca590c3ff19812ace8618b508f3f183c3cf4309861202a44054a61874a223a381c12521c9055630881548e031c0438180da94931c042a28ef093b7222c77840bd9c6217b2018c031017908361d68fda806300c45e283e1041926c69e0878c817b02f463c49ab8eae1bea1dec1fd147102f601880bd0e822dd49d283bb8c2a426a106c0310f3202f43f98b74806326ac75a820d077a2c8c6428c7900620eec00286e9156a2c0c5de43bb8dd22ad41ed8bbd05462c0c93c8c7d16f61d1c1dd880e877b1b841de482783fe036a1dec20d18f600c45dc93a505460f6c5819279000a31d462687470777089485b830d1e7d08360188827017900c64d58eb5077a276c1de8031041a02f45b589b10dc22f2c1dd8c6b1367182474a43bb936602f40bf86f907762dea4d8c6e114910ef6018820d017a2f245308c7b18da174463083bd16f21be40bd817f271631a21dec9b1017a0eee1dd861516e90eee3a0831386260882106c0bd0e821e5c30787ff19020eec5e58c79190a027c6328c6b0b162f145de8b6d101a05545918c71065e2ef43b283bd1566234c5bd820d18f90eee37083ba929b25343c543bb817a32043ff8031179226c45308c7b18d205fc6418b2116ea2ee49d283bb18e300143148c7087770cbc05e87ff18c2162c3a489b10c1e1e5c3b290e50776234c08e83ed07de22342d88b790bd21ccc728861d1299320e26b80bc9903164c8e38df3271d31c637f8c7098ef0c6c19180da98e33d142504c4d98f62c844078b789897032c8354c2f8eae1bfc3c94c1f8e82426a18ec18b0639305632180da9017185c8e385b10b2e07923f2c7e5101614142808ee4901740742868ee68fcb3ba48118509203d18963ac86430c490e561f188e28613185c8e385b10b6e165c2ca92f9101507a63c7928b0f1900c60f480bd06121e540184309817a43140f483dd072a0c2463887e519090c2605e81e907ba0e5486286e10611298e9238a5f844a13d21cac617264907a652f81e90f2a0e5405e4a5f83d21e5463c80bd07224e92515c4151455292663887e58ba231920f4c0bd0c2e07a43f2480b949212121d7c4ed1dfd07a609e902f238e4a442cb83af017a16542cb813d0c2e121402981e903c91f960fa80bd18f631b42e8926e89eb496c24543af978a0fa405481e486630fa41984309861231ea1c1c73707050e561c88bc483d30fa45e240c581ae1c3205ec0bd018a100c8bb81e9075e3e52184cc6d0ba231820f4c0bd018a07a416385ca85ef4a843c642af880645dc1eb83a7055e1d6439342c78eb20eb437d42af880645dc1eb8335072a297c7b583a7214e485c37b92eb058e0c2410982f703d607f40978455005e0abc27a87e48fef0c9c8d541e9840203168b789ab018a1e5439f80bd03d2307c3fb8c7914c62c8c0928bc5177a2db41ed90bf05462c0c635927918fa161c9288b7a8fef1b840f48c1f182a03143ca80bd18da29845908f5b185e1fdc40581ad274a1b640bd808b07b631dc46d927b061a445c5bc4c2fa162430c2e48b790746318260fcbbf018930561d980c483d303143ca873f017a39345b681e89777199c94e41e98e7e02f43ca8e4d177503160f489db018a452437081e9818a07a25f5c33507524822062cb75018a18cc89687590c222fac37089b312992fae3088bea98171f3c8034beb936225325b6c6e717d503165b680c4977b1b6c3708c8096db277437085cd1909295631790d293bb1b8463240c598f6173463040bda2de03145ba860b017a295482789dd018a02f45ba8a550c16413c9d24a5596ea02f43ca873f018a2db45de8c0b18e2182c3bd8a550b923192605c6e116da31b45de80c516ea182c05e87950e7e1dec52a85c918c12ef65ba80bd0f2a1cfc82a89dd017a1e5439f8b7520aa4e925b6cb75017a031430587531619233e4678600817b02f44ed8bbd16da031462d8c0b2291) (ReplayFast.packedGroup 6 0x166423d4041897a01021b4c54706d13b0694693689c7b45ac71e4cc1a51a3302340c74d0d012e2e76086e1171529b61ed8a8294d729b42eb85d114d5404e36f83e50752223c09f890b19ce127436f83a907ca08d49c48caf0e8621b47feccbb0dc241127fbc0a11f593e1e24e92de856b0b7c16e831b05693d0e39d8f43271d059e3b181669e5b190c1de4e4f8472015c1b14d4182924acc1b14411866e05241bc92de86e3104c20883709a5f104c978853a99cf0ea496f8d4099470e941ef873b0b2e16549634c75a0863d7a636cf730c864c22620c40313612f165fd869f17ed088e1268222975b018c1444b8b8db22eb2187cb8b18da109c6738bc5061d2e2e5c58f87061e1aa463686a30ec6125c9c94b8b988231b45c58ca3092e3e1a62cc61307ce20325c5cc75061f339c636830f195e16ae9548f87092e34ba187c5ab061e339c63680710d3601dc1d48e4f0d4a2e2c06580f918b1393e6738d2f9a5e175c9fd4d41a6fa00a496343bd8eb20ef2673cc41194731b4502869b075232bc36f856f2412223c509813f25c531060fa830e976b0b449074b87987a1a7c6204b059a061a7c6834a918f3221fe3f98cae906b1d5c3148f2c8dbb0ea41ec8b0525d516ae63685ab061d0db611c813f06d916ae1d48a050dbe48244478337067204fc248802e861f0c3c5a845a795221a8c9e8430f98da0c3c34d8bb5142611e46574223853e088a187c83518ea2e1c6368835176a1a6c5098ca30b4e0c3c54845a7906a4fea187c459024a4cf4414887f0b56161c2d38611061e1a7c36d8d40861f0c3c7e545a7a45a169c7278ca10dba348a651c83520012e962e68a76906b2e943548c6d092e328c2e68834974b31b424b8fcb0db6339c2e68d0897231d5c5864b8798da2e1c7fb8ffd195d2e1e5d28ff6970b2e145c88b86970b175c2e88b849a5f34ac34f8d2e9fef2ed46368ff7195e11e4636869b14252a46548869f151940060388baf0d3e2eca59cc5d70b9a2ce27fdcba70bae2e325d2c6a90db22e927cac5410a8628ea5dacbb51f2a31b25dacffb195e2ed46368ffda01e2f1635486d91a5217446804bb580e231b48078b51178a20cc36d866b0ce2160c4f18bb4978b2f146954ffb98da32bc2b787dd8ec61f747fbcfa70db63fce67385d71a613f6e819902922593f2e66f85cd1a053f265a58b358bae2cd27dac7490e962e4a7d9c7490e962e5a65ac8330b2a36b22d3c5a7196a17343518fb199321b746844fa798d634aa7ccc32d16cd3e562b78cae9f0f41143548cba9f070b9475d4f7f88fa01542db489b8b62226c7474f6b9ed63dec0c5936501b53de60ef878e9edb1d2c3a38baa9ebb45749238b629eb340fc16b4b918b9a2e427a7c01f045e4cb265dd24519752e9666e85d71a512e563a38b9497170ea47a743c7974a175c5c54145878e076c099d1fd06b902e605c8239046204ca05cc3e701720d8c0a292de82670f9c09992df06b93d3e03b814302f2074c1024b2187ae2c827a3c4950c8d10961d68424972b1d243a58b949d63181c7584e979d2e0b5a758c7311d61332e07682da98db00c466586ad0d5e31b42e987ff1a053d0e31783c71ec531b635685db18d93d062c88615155e3cee747915a9e5b4c443934f278ba617646614ccb80621ab43578cca9e231e6410681fd0c4a4c22783c46119613bde7a5869899af056c66b825f02f13ac639b862f1d622c02646c2fd051501ce19180730519057e20b815e8b4f323437185a69dcb209c31a894c9c730a341bd8286996b32d471c8d409da318ec7684eaf8dd62caa65ac6d90dc632d2649cd2f0bae338a610c0cb01b215f20b3c5db02cd305e07d857c97af01dc1cf828c97ab175c2e68c9294eb2f542e88bd68023004461085cd182d29b653a8a6c9d5b05e40398fae9d2f48fc16d4e73819a035c1024e4d8eb6105c31b878e9c8b2b143758c8a8b0b161499a4cd9a38e33648ee4e3f8dd63252719c47525b938c604582da98df4d5c3694c6398c631ba708c7370bf934d63a085930e79334e23e8cd3099d345640b802e99b71d0482192e699a701242d94cbba572334a206c41501b50e3e1c5838f081a39ca632c817237505260a48cba98af18545dc85b10b5e11dc7474bb98c2a16548218e8f08fe16da49acc610b9a315a40bd19d0b610e0e197822521c506262c98bb880e31d8c1c18189000a01c4502881680e3062403883830ec6001434f86a90ec624d4671900f1a2924d6354869f0bae34ba1c1c0710d520e0c34f8763000a34d46328ce30ec61e5c49a8d1498cb0e0c03886a90d3e173468343839c2234d403886a90d5a0e0c66d8c64870701c435486ad1a6a094c3af8a050d360e7c66b8cdb0b9a316c1c18f5f240205047a5844724fd38461008d349a77160c7af4d3580e21aa434f81891a5e17446834d158dce32e267ec8ed0a9e3df2678c54f05fa036a0c4c0710d5a06240184c798b9a2cd2285c6e9144906263af8253073e335c50284910d3601dc1448f0507321b7a038c763140a01c40c48c790312094c34d8163073e4a541c4850b0f12225a665c5d919bd31e6002881783fe124c40b4af58c6625320c4c1891a06332c0c480710eb61d8c63c80050f2e28143078935129a429431a86dd104e34ec20a8af4997704dc0174c7980e208040c48d0319e231e20c4c0710d46)) (q (ReplayFast.packedGroup 6 0x44bc1d383df0e861044975835d0e761cd439c92df093a416472791d10a4a2602208c171026d0d5e09b83df0c0904de0f9813686a73c1c66f4137840204da19ccae30d562bb209bc3a5074e384c09b41499c362daa09bce4d026e05241a9833923a20e941ef8e7b046a08c411c86bd22f202ec60c433982920d4c20883a5074e0f7c24e835706c60d7419c92b28823021c041891326ea27f21abc3a706ae0d4e09b8149074a0f7c61d855506a60d8c1ae916d0672393c292844f25650d4e0a481371876155420883528aab006c041808922f214921a9d1d1063e0c849398353047245e42928851236510461d3849f0a4e0e9c24f875d026e0e941ef8743063e0c9c190803101b649cc208835b0aaa09cc7374411874e2dd40a48031093a1d741d283df0e861cec39c8e4f2762149473786871296182c31e88c286a70e9473d831f142904de0a483a51c2a04da0a4c149074a0ccc1d387610e8606041a9936d07be0ac411884111cbe4b042ce8cef1c5110461d3825305e505261d281491c260e9a0a4c57708220c7c331814916da08e41398e71006105262088e1507be0e946a082310472052422382730aee3ba26a0c66308220c7c5b6c3a5142b1af47078289066e0962331ce15082215dc1d283a707be12743318a1509023eaa50ac3df074e385413983631c1e04fc7c346638cc6285419c83371a8110462bb83a50d4a2db401884810d7a10427d5ce6f006139ee1d286bd05192db670a83a5074e0f7c5b6836306ba08e47c34b6d9c2a0e9c1abc7431cf601541ab823116d939ee1d2828d0d1a0a0a727ce4f25c539c68f78e6f9ce212fc25984b91cdd2dae330912516d600ba738ce71096a12b473d4e719ce212ec81c4f6b8056121a639c53f0afd313e6428c4f0ab631ca7a5d0430b650e9e35283a682934b7c0a44ee9882200c276cc6150a513a3604484eb19cd399e2bf80d30a863d146734e63a86e43d406f8ee899ab13c43674ca386060ab262dc6d10da602243e7460582e20d8a277c4ef0c0931567e18ec7057e3f6261dc53f0a4d306614587c708711f263e484388823306420884bd095e398a208ce690962408209bc61507be328c99b85b108ee04dc20892c6900f08244038c548cc71ce43318665029305241ae43a784020e9c2e545578aae32fa1d3c3a7225530ce17e870c983340ac73384b7203d059e8a4816718b52c363ad8b0c915722ac3b24bf597ea30624d2c56f1349309635c8f289837268460c8af517eb17346114b0793e22b9e6668af50b9a33b2559c75b16012a2e546817f1a352a1690f8f4b25cd2936183878c934b284c35c880d9e52148a09dc13b171508ee92b8b8882771b7c4d28a4d02760c3c6cd83ef17e904ee5f589a516a20cb409d8caf0e960c3c872823b15160494824423b8e960c3c3b288d316a20cb4872811d101e18540a8915b04763d7c2c188c5006219b42e98d0084772d4467b830f101e1854196874b21ca04743b288d30cda40b446242338c0e20320f8c5990eb22b9a09dc9a50e960c3c1f48a850eca234c46e8825106e215c09d8caf0c3202a453181c116a205ec75584f51b3608cc11d83ed17ea07c430c83e901520704942818f1ed614fc76c4a95952a175c8024a95998a174466a413b823a04ec5594a8583ea269454290c51836175c6194a85934a30942e881f51865293661d89a58dbe32bc542811f149a1d0c4d2886d152a175c7d44a4d9d1a32bc3a58fb9061e1d944698825150a29345838611152a415c5a84e8d9d1a2fac583cb070e960c3c3b288d3104a3eac99e8b509d1b2fac6578a85061e3a34308811f10da40cc0678af49d1b1d2c3b288d3104a2a542c886150b6241b48078e6b8bb600c2583ccaf1f7239f4187874b0eca237442b88d3104a298c5a84a4d8ec6293436d8c091d1929363a5876511ba215c46988250b2218542d8811d21861b6c5268b06826739ac09949a58c2a269259cc591266d1c0e1968702950b2ce46578a8519131b6c36c8fca950b32240a186db0dbe3d7c2cb873b0e664ee40a8874307ca2a1401882330896174c4f34c899e4e050c0a89072990f32242e88c86a117040c3de4f278db241125d2c58b249d2ce6187908b174a1b6c59d8b318b9a2cca596cb39165a17445984ba58e961d9446988250db632ec0fa8a95267a2e9249acf271269422e36d8b510e960c3c3b288d3104a430c08e86d9195e340c842c15120e10a7e09e83db25e60a7c74750738db633de8388cf70bb63182838c5d300613d0e7a1873c853f0d0414f83d3213e116a422c79708f221143f9506d823a430c84c506b8e663d8a76cced9178e4b6a82bd3d9218541463098af4a09f2bd40698fda982b191460a50499fa23372116c7fd045940d681f828285f30be412c48458ade48043b98fb721e22112816c5830b6140a636d931296cb037c5b244118e76104236ec3350db92dd650c8b7495eb1d6457a49d181d22742811c5eb2591024e06f80929f37151ca1a4041895601027a1c7351e8533664b18cd8855f3e6c1574b4187b62d02726c79905dd267617d899c852f1d6414b44e98c1613a2418c7971c990e161e2883082270e140894b0f8b2a2c3a403c2e5100d0fd61fa86d088db00dc2364e9d81063a7280eca19271933d606a8cf496cb00fc5b247eb83921faa31cc5990c711a16305868488f7) (q (ReplayFast.packedGroup 6 0x23cc33087570e8601841aa804f1451018637f923307ca0d841c0873b01364d643208c2f1c5a018417cc7710bfd086e77f86ff0d72276c24e906704364dec31d8771185e01842ff42858302012c158813b12160f9411a87630e860c547fb886d07520d6c4478337027e339c7468981050a0b2418c82f900ee399c727852486331af423984c70a490a161d4876306321aec1424333805e136408485c6862b060411a83a9181a0c52142c181056208d4142903f1b2d0c660c082b1046a40d46cb4315862a06041f2823507520d6c39c888f00960ac409d890b063204fc6738a0118ee19140b088968633060402582b1046a0f941d4888f062a0c8c22082dd051e0c34808831902862e14008916109f90c660c0831507ca08d41d4835b0e72223c02582b10276242c09f8ce7140207b463b43158752060415883e5046a0b7c1b18d96831b19040c643018e0a1b3a179cdeb009e0e5a11ccd2b0dce32a208acc5b010e1f3c08a802e84630dcc06d418186020ea40c083330632050c86f835f0ef208c42db85b10e6e165c24d8bc7010e21420c0c301075208e480982530e860ccc3b190e90ebe0e6435c8181094218a42e542af8eb61054127838a84731b7c180833307521d0c15783d9202208c411c875b081e0e4c0c08ec0855f0c0419983a90ec6012c3a18e2706320ddc1798231062a0d64097845717764b1c15784de88af0ea418083190ec60ddc1798231062a04bc1ac83330e86115c30182af855e155222bc75b08ad0c563ad83330e86335c22b80870112316c36a84630e6e0c543c4908885e70c643ad83330e86455c097848d062a0bcc0b1824b1f22115c62d80890f1241ec36a448d8eb6118c3e784570e7a00b483f4463891a180a22bc7cf005e115c23143778632389c3ad833300961d0c1bb84a70b96230c2ae823115fe167c097815b1d5a46d22aec07706320ccc025874322ae04bc3e78a29005a092c141855d0bcf033425444e18e921d1c67f44d792c6277a1f3c7010da10196032852286ef0f9c1bb88310c5e2acc30384151fae233a253c31906661d0c3478bbb1332339a1f3c75b06661d0c418862f1566245c3648607119e28a47b3823116e50c061808a3d0aa90c06253874318b2012c09d84a70602135c0a1808701124d4c7af4301809604ec25383010f2e155452a86111e922e541f38c1b160e24d47e5856f03fe196427088930c3a13442f38cab0b0e330a1f3c04b094e1e5c7a486e10dd22b1c2e68ace86031d5c37f8661239a2944626912d0c6e1a6420c86b911160c048f542b387ce18644e582b2894f129c55c4ad5975e1a8c5d54ab9954a2b542eb8ac5155b1b9466f4aa58dc2186c37485d7158d29d653a86e10dd22a9a50aceab142a410253acaa50dca2fda27eca750b9a175c5ef43c78e8e1d2c1e341f18c761d6474a81f10ee23de427e4aab970e1aa43518c38894f155430a83a9028605444fe84a694c338ec5e24a3d809604ec3a183d910da28f23e1c7570dfe3bc46a687c294ab18bc3648a55163e41aa52dc757030128f61d48743066a286436e8bbb210e3ff251dc27704ba3952498ca3b0dca24c251dcaad0dc22aaa50ac28f02f61a4a4efc7cf1a690f4e1e986ab08b5263623c937692631ba461e441d883a350a48dc6e10dd21a7c572490395ba1b9469b48bd80ae013c10748b78276310a3e1c6610da23e4434c46ab879a076c1e946a58dd22b1a348c3e505bd198e57186e51a7d18f656a861b8dd21b8456c455da5da0ca2285c6e10a1512364df848c86a71a441a940b98112113c05c42b38172199c15986d689e3240c5c18d3889df391437386e9157111866f082d6888b11142308ce086c73bb481a42af855e0e9474689bf06c6339c118866708c5138e9fd8cea855f050c15743a584721f0a17cc28d05f20a221b1c36306b604fc39d87350e720e92246c91b1c2d118e36a8ca30d9d1186230846519651116231846519210a46498829113190f7e2ae8c4e874b1d0c74688bc86db18f41aec6e30dc232ca136c6c704d90bbe37386e117010abe52d835c82670354064832881af1a24368404b8f320bbc10081f3055e0db41ef8e1519ce012c0fe8445074a123411a80ab01ae11cc09987350eae0d7427180d90cc5138e3cc930908720c7c27841338e4e28e4204840b1f2a138c29240d780961a94157879907be07f41b68ce7091a00b41d287430c36167c35587570eb222dc06b813309dd22de3cc81fd00ee305c984843904e622da355c3df0e4e28e40a284ee891b0f7c02583a5214e1cd42468a3889df18fc277466381ae138c33144f18f324c2406d8c3303ae1e42222ce1507be0e944ef836d055e07f46738a150e6a48248538445005a13c2222c79903fa28543ab843903d60c7c22280db1e521c143554a158cce28e4500c70519a913c63c29079261213c435549df9c2a0f7c1d289de93d71d6438292b093bf1d64393840b08121bec79683bd0e0a28ea4c0c7390dae4b7a4a5cca90bae323a331c4730cc5230e30189df140217244f548518daa1b7a36bc4eb0da91b0e80785548d57199c36b4663a3ee4474292463d997e1b9c69f460588ce33aa2aac5550dca1b8c3708abc8aab28f437386e9157d104636183a78dca0d5e3748d3e826f34fc36d8d44809708041d281f3009604dc0b88a60809704dc1ab804b1226) (ReplayFast.packedGroup 6 0x474602859113d645c40cf906306fa17ac2238cd311412ab6370883d0dce2ab419a8aa70eab1d540e14aad85621b84373883d0ed22a9e11c85d119312a8e657883d146e0ac43708a2900e2027c3b288d311a2209419a88939126459251bc2f30aa9224e8ae811d0cda34ec99a483d809620f44498cae92030cec0ed48938dce0ac451b862d867615540edc3971bd644248018f3f112600740ed819b279e240431684f31c2128de03886e114d228a46478bd1013e04948a047a1a006438479f4703824a0d4433a90da8ce31d042c98eb11e8511ae33092e687031ae41cc421b9606086a158c2b100960a0c09d87630dce0e043548ca918222e0459585d7191e0cb4235867105e61eac1f78bd287031b9c158828302760e04177874b0eca237442b86e10aaa20f4179842107de2f421c0c28307023042158c7030dce0ac4354828302761f243d08c8e8f93173451e8c9885631c0c15887a18f421552158c04b0dce0ac23d0c28302760bcc1b947038ec61b9c852804b0e0628dc3b288d3146e1d8c85286e105de1de470f832d1df2196c08e8d3b11891c0e3b186e7214a012c158c6e105de1de404f8a690e06323a141caa30f921d5c1418799009608042aa8caf0f423bfc1908f3f0dfe2bcc3a0806126f23eec15847c98f922a8e73285548f9315543cc81fd075a1f22141c2830402155419084250062176c47c42838ec615547328282950f0ddc6574283875a2a1c35e807705052a660388ad485070c841d6828307c23d62543c3e1064248d2514c7791451296e03b93e094a31c549af4a4d8dd21b9c54c4a3d8dfe44b250cc07714311f2619083e1206e3d3c77687c8946f1ffc5ca4a2996a628963718b28943303dc2bd47cb864e0c7c4ac80da8ccb19a43e542238cca088a12ac66504a928063a0928893bf1cdc7cd46d78cce1b5a4e5c595155d0ef61d683bc93330eb47964981a50a479a184c3e90611252e02591329217013c56042238682088a467c6011635225e5978b2688db12dc236489381de3a72447c73325a522063718cac89d30a8c0708f8087cb1bfc52842f3854637ac27482f3003a008452988510e720f9488448518222240427b483d8dce1b844a547a194f631ac37185d719151e7e3a0879e863b0a8c5a0903b16f2152418e47798dce3a8a300c085011218023b4c609136618ec768926d13d246fa31bc63717f91d7e67c8c628e7b164451647278c1e088236ec24b0f951b267d886e30db2325a35dc617003a051c0f24255867a0952352c63b11d91a46203875b0e4d18de36c86368d1f0aac96e46378dc62f3a2e5c5cb1d5e2a7a302c63b1a21180e0928881267917c6563933d1449172e37186e51531167e8728ef9065e2d9a2cccb4b0bb62c8a2aec17f16890fd61ed82a307e913f66728f1c89d337ac029839689b32b642ed8ab4854b0a9459044a78c0e17fa048cc9101222b22233c46715990ace1598acc8937073464e448d8dce2aea1c5c38b15461b8c553447385420fd2231c4110c7a2a9423185d71559118e208863d154a175c56244578ef21dcc9db44458eb6035420b89b08833411c20ad1430b8d051671e847302891026050851907561b4a1f2d09f03350eae383870501b50ea60288bb4874b1d5c71684970f1a078c7a3438b8dd61b945e843898f32102499143818dc61b8460743778f321d5c37f8eff15e61e342a3840b0c8d0186030909a86e7086c09d436189da182c9c886010e6e1dfc76d435fa2e62e5a19ac6e70dc22f42159c6e91c7d04fe5438a730b9229f2030c5f12389012e0258061066a28643a18a5b0db90186025836100c20dcc1af8c4300960f94159813f1c361274673437380c20ea444784108567012c159836187561daa159c04b0752018415983e5074a0db46218e8d1dfd0ace0308aeb0f86012a10dc7970dfe48cc5798a51053a086a158c7570cc22bcc51b8efe85371b84352404b977e012a142d2bf20f908d615183d2832b1664914414594323dec71e8195053647dc64f404b80962fac1af404b809639f40308aeb009639f40a2804b07520aca0afc75b02bd012e1d4814500c2012c1af82b107ca4824447832b023a242c11a83a519ce13a414286e11a8633ac5db8d2506c2196c3a7883c86c718444df8af486c32a5c6008a27176e1da4692435f80c210421adcbef186a0fbc5d3435997de30d49778ba684bf097c1c44355888a2c7211ac3e5046a4e2219bcd0519c2172469643198c0a32fa0a4c5490f1505160a4912b02890c56150846085f309643e38a4c850b2a3c61f8bb11a3a1e845fc421b8c6e10620c0c419136105261d5814580c20db205cc6d10da6199c27b409b833a076c0ee878e80c3012c0c082b1046a0f9409d890b050a1bfc030835b111e026c7a2813f25bd026e0c083e5046a01841ad873b00960ac409d82851dfe1bfc581890b013639545248c05017248d419191a10c8230bc716814505f1026e0c0806100960ac409d82851dfe1bfc58186b913b6419c05c81f080c3060402582b102760a1437f88f30cc21d5c48583e5046a1d0c0308f450136395413182df014e0e0496c802e813701840c0804b056204ec14286ff11e6242c1f282350e861ae413e89db05be029c7c3814880c3060402582b102760a1477f86ff2466242c11a821b1caa2924602844f00c2098c34840618dfe)))) (q (q (ReplayFast.packedGroup 6 0x1aa480086e916062a8216cca5523ea0eea141c28305b21d2c04f86ad00621aa434d8297046604ec1a093eb18d2395424b828f06e608fc1ac835b208227b4997435b97c617445f74359984e174461a43418d3e1aa43b18aab0b4e2fec1a08d2102fe141c08e812502a2138a1a0ca5523ea17ca16cc09f0d5a00c4354869b046604ec8008c69092e0dcc35b4283813e1aa434d823302760a5c5188af90e962d5c58b8b090506395441c823f0d2d027e3708297046604ec16c835b013e203c11283150e961d9446988251df6047437485f102a21854018915b0ba62b3a16cc6e1013e1d2c3b288d306be0d6c77d8125101e0cb4119829705b21bbc08e835918123b4c5f4861506810d666168c1d0b1618548ad8c2685b3027c3a5876511a60d6c4078efb06be08cc14b813b0dea29543058837044a0494196874b0cda23142c190d327224c14320863f02f60d6416c8c090ba22f8a16cc9311782307463b8fff0d0a0a3c20482d886bf027c11986e110023024527435b813e1d2c119876511ba0a5c09d835b120a1b843748951162e2a7c15183150dae108c1a18f0486b708cc04f813b052e24143a5876511a620dc3708283962e2c2450a855d1d55027e4668283013d0c561ed82a3072e029c05086d701064a1c66086ab06e20eac27386d2850708cc374862d052e04ec3708b7115420f6c5818bb32462234c46e882510f6215c3818665171a047430a8a83174e456c338409f919a0c54370896d046604ec14b86f917420a0c3a3809f1f662ecc5d386ff0bae23cc7a08b8c85072d9c520817f050608cc14b876521ca234c468811d024a209441b888d0d824cec30a889322b60d7c1ad46f994aa1bd435bcba70ce317445cb4665869a0d4419582250f4118b63708a408bd30e5c3d080a7250d08ce119830f0d5a0a5c2f483e1006208043cc87f30be61bfc3308edb074917ce34f86a9192517a614b82330f3208042f987410c2a38bc2f445f3852e0c3c35680310f320eec48d83a58dfe0e922f4c69b061e31a448d43bb861e1aa437a90448467012c36d82330e8217a41dd8296846717a42f982330402167e3708ff284670f843cc862d04021b84119874b1ff508ce1f087990dc21d942cf88d31da6209441b915d044a0c84106823305ad18b620184e88be708043708fc88bd317a423d86df0dd20a5c3cc87410c2a38bc370828315421d2c4078ef90eca19b408e88d3118a20940a8915b21ba1f0c96445e984022a9223dc6e108af1ba454f4425875a01dc19083e105ae109481a437d89da04445a08737112d0d062c5915b17c50c5637486e115410a5e02583150dce1d8c14b86a90d5a32e465480310ba2125c64c43158dce048c3b18297061e1aa43568201197200c43e48c8f0c1e3dfc18a821b04790c5610993ea852f28a40918225101e0bba141c32f1f3108e63cc89eb077908b63a08591091e3dbc3ae8217113a00ba091c04b195e048c11c822d194a0df4091823916520a0c1168ca50bae322c3b48c9b0b222ca453389bd0aaa0bcc5e69317023a45c48ad93cb0ee217cc2238297180a067c251847d11410a0e1a0812304720a0c1168ca50276175c6458763062a0df62e88c94862b155418a84568683048c11c8283181e08b46528b7f0e9604ec2eb8c8b101e366c85b83ef179a0bcc1628abc845b012c1168caf024608e43cb89bd03fe0df2116c12304720a0c5338b2916fe04ec1168c950b9a322c51b823902460a0c6078a67165204ec5bf822d192a173464583410ec6320422bcc0521490d06541874b0f2e1d9477d88d3023a20dc7af91c70e6e2fc436a855519620a3c1ed90411e6908b63b1822d147a429477d422d823a04945048c8a84131ecc035417d86821992091c04b02fa08240918caf047215541798cba824708e40be86e3024608240388a29151a08b43a4876511a620944468fcb17ee459408e8a7b22e6471c0e1423387da4dca116c2391a05082609182090c5a32ba104c2390dc6048c5fb817d195e01c411c82090f2e2a0c3ad809f141a340c338876506fa2a2c68d88d30b1622342f4861d08ad082611c8fca8247012c41e828302761bac0be8209045a28dc11c8e9f046611ec2b181230ba229ea2b1cb930ba22e8a23dcb3b0ba22d22119cbed0ba22f82116c209050620f409d86e3146e08e45d78f3719022a2c37c4209847205f43718fca82fb012c657883d145208e40be85910dc61bac104876114d21da42aa82f3141a2fdc0e18a8b0eaa4c5c2b18771023a0fb4728809b22e21bfc0cf902308fa111c45042098b7208e4534855505e62ebc0918bf682fb32bc371817d0465076e19d87a082fb05f403886e3047229a4514855519be24040928f37065e027c872417d907a1b8c37581db0465048e7a98123065a1d2c1f786f9130a1adc3d5817d25d2082411687de846708e47d341db847229a4551811f1452337c5d781251ea62fdc0ed847b0e5e08ca551c23915c129a611c8a8c88f7076c6f587390042214218ac2f3023e164430491c723ba11ec40b8131062a2f1a41ec28304723c322f5c79706f9103608f83ea87331e5c3ad8ee501960df6418875b07561e2c7288635081908e60258caf107a28dc11c42b18dfe0e6435c89da847332bc37086e7154620f41588a2914d22ab43b886090eb6026c19a823926fe070c2e893171932) (ReplayFast.packedGroup 6 0x3f1476380fb1fce1434063867f1fba03cc7298a3112f6227e07587390e6a1cec0658db9056e0aec44f44db88aa178c2fd84db1fc9227e5228fd890e3394c019807b1462037487a40eb90e227447f1889f018e033407580cb0cfe3f740798e53146203ec7f38e3712f61ec43dd82b705860aec42c88791f863f648758ff11fda1afc3668e871fc9274644f80c7019a03ac065867f1fba03cc7298905946225ec15b82c305763f0c7ec8059114122962978fe4913f03ec2878fe690fb131401841958a662412075c0fb1fce3fa432580ea81df13fc286887d08923f8a075c0fb1fce3fa4298889f114a3f942278a2b1d8e03ac0778e531fba0ba417181951fda3f6443a887d22a214644e84a2b9fd2227c51588a51fca03ec7f38531146e28c40ca88751483454471b48a581f63f9c29888a510ea27a68a889e8946f03e47ee49e9946203b47638e371455274667d8fe2914b28c407d8fe701ba157c28285011d8e3f8c0778fdd05d228da44fc7d110e303b47634195946203ec7f380dd0abe13fc8338a3101f63f9c6dc89d1275a3fb47f5868713d2065479447d181f63f9c7f485311462037403d8a411eae017c0e688a50fa221c444f855f09fe14147f290670bc616ec3134a4181f63f9c7f485311462037406680cb018e03cca168e531fba00cc0338e990f76143443c8fe313a228de9d68fed05da3faa518c0fb1fce12ec515c0f31ca5286e4508fd893bf25ec01e82b705763f0c4f98fd8889736243bd41918152388c0c884ed1db623cc36987370e721cac398829d2722277c22582de83cf426c4a181f703ce1cac1d58eda942b070414792068327064c52349ed89160c3486745a187de091a0c8c1910b424e421ddc3e905be0b5c05183ba9177122c45d8e2093c7406c5af4417882e2b6c8ca49df8c324b6c8de85fc93bb161c0928e7493b718542da441f87d202747d64247848e04748b28823104a452c427841f23ad091e30c80a907d2091c0e049bd968203847e749b78f6a39ba338c9470ce22d243088af5136e2cec3cf8b308ce317442eb85db167619c459949b7928e184457a8797167617342e98b3300621d048188158930b3c8c54e496d8bf64de2498c6b716a9246e03f91f8920b1c442b047eb87361a42118c7f7046117962f287ea90930f5c19d933111c50bd617a85391092392a467c759238921ee467844c8e0721ec41287029203277463048cf8b2e1cdc9dc847f06b106e631488311456036a0acc60f0e821e5c23c88330ade21140a8877b041e1cec32c8953117a3edc0dc83eb01da0b54167904313be090c0ac413f94d604fa466c2d902752286109804b04790c761ed879908060c74274489ba2121ce408845c191164ef496485228a4f047c29382de8b7b17042de821690e7224c43984da912f1a1c26a48938a5e1404460483d853a0b72416c6ff13b5200600e8f6a8b6f18542db47f9a28e0d423e4c6e117b11da6091836c85230a4450d442f87c210bc3aacccb1d2d118610b84608df31d8437c412d825a0812384cf391b59035e3308f9101ad1a461f08690869f05fc5a341ad8e120d3c11282df05ae022c14781ad2012475a384c8231052452c3fc91d7035a0a3c71846f9867e4c0a377ccfd0c8e23b21f8c33d07e11b76190841082af0cf41258217136e055a2dbc9cb25ba11fc0a385b68d83113424285b28d6f2d7c34e8b588d5b0cec80146ab911631fc294469f8cce1eba2abcea10b5d0f7e1ef8d330aae3212230c9b708c11a5e19d840f20050fc611783f080cb18540328ed88d0b18fc06d4671a01e00c2335cbd5190d199602a823c8c5b315c09145f389ce31ba2f8c61115e904e64a4812d0272123c01744dd867a137223ec33b0db90eee15083ba88e7183c22b4221a01e185411041e58c2e04f41f4927525ea40bc23e84750e6e165c82181e508e501be05186ba80b701bc02d408d8ec2058c825808c8b5700cc75d455d8036009c243930680b7029c0a0847f00b513ae26a8f4489cb38cc7304457a086226a211d19123110046008840983ea027a200c66908e50f1e11e821323c50d86275802e8023027c02580110d5a00c435485aa802313fc16c813b013e0d840548401002204f495483088023027c16c813b078e1d9420486f500210f1e3b1874b078e2e1424b8b4c88130b6404f876511a6234446e882510ae1b847e48ffb248e298c3368c2d178230742c3933488030adc46d839704de09cc13883e48023237442b88d3104a00445968a6317090d8604f8aa5218a4aa401885d30bb61ba456543418c320f741b0924306810f9673484fd1dd50d860c983608777183420088ce86e7164c1b8c63f09c9052610c814886b718fc3848e2c863b0c7446d43599e8a1b44155802e868313b496641e590a2079416686d50da2152463342d983e6027a14bc3e10642259411c42838756317a11ace250da1027e025809e8467116433b409f813e1ab401882330d520a0c34f8a0502760a5c16c834106b20d6c1ed82a316060c5436b8d21044a3c141a1823502a219ac671858713c50d6e1ac8341052e08cc09d809f05061ab401882d90d52281434d891b27d6395424b82ab149208fc1ad8acf0b9a2b1c1afc6151772226a1add249104620b459283ed185e0f9483b4359846604ec04f82830d522d5c5818456868308cc09d809f0506)) (q (ReplayFast.packedGroup 6 0x12ec71b87bb10f21ecc3df80df007e19242af85330a5e3fb47f2808913be03747ee4145825a1e9c7f383851ca6039c25d842302890e1609687a71fce13141c243ff888e015c096803f0c9202fc014802307fe3b1c22087a71fce117c62b8486828b04b43d38fe7017e110401f864901ce12ec0a2445f8956131472980e70c4d0ffe0848f5702163e4c0e2807d00be008c22380bf1b720ffc25584c50982394c7f380df1c6e1ec488d885514b23fa42dc81d70a96114c06d8fed05c23fd21ffc1091eae042c7c981c5021e043407f8db90ab2054c84a87b702e2394c71b84bb097e06be7f38feb0a7e424a0cac12d007e19242868cfb232223020a2c4ff0a3222942af40939fb2024c7ee40eb81d63f9a096c03f0c2636e452540bb8ca23fa201fc905095604b40d78fe3017605140d1819509fe1454763803f0d420a9671b80df08bd065609685490175051605d812d017e051428a8440828b24140a280771ca50516482812d098e3b1c09680bb0a7a02fc0a28029003a2eb4025857d120a12ac27f88e112f505160ca8bad00963d8205dc169025a24142638fe5035e3f8c48284ab1fd602ec027804900aa3b1c7298fc30ce63b3205dcfeb140a3d5c0d7812d120a065405d85b90b763fa426481451e5e3cc402583890e11051672982a51fc902ee0b88feb140a3d5c7f281af1fc604b448284ab032a02fc72980390a7e0a9403587b1223629647c98fbf03a211546f98faf203a0ffc2be8145017501ae0358e52854b06bc7f181a316ca06dc76341af825a1304482412d89b63f8c7f3890502d23d5c096852f1fca130c262808901ba0a2a096c5a31fd2075c26d8fe300ae241405f81af0b72111c261854b07ee3fac3ab8a0501b631ec1c4812d1ded06be2d18fe903ae136c7f180571fce241405f8447098613142a58feb1ca6281407380db05c220547c9810b035e37cc7d782a5005d189e27f85191fca14bc78c45a39fce14c4325890502d23d5c31387ed0956168a3e8c4c31fd5189e2dd81cd2236225442a86271f26178c22a45a381ce168a26dcfe709b63fa4298864b02d23d5c2dd87d1039a3e4c22a85e30c4e05c444c8e5322a233ea3e8c4db1fd23f9c0b48f5710aa42543db8cfb0fd9136e0b880bf032a05a47ab8fe71ca627a467d854b0f62446c42c84db1f2629642dc912b0096230c79c87d107ed143605f84ff0a1a110476349e9834606dc7ce8ec68ceb19d47e14905920a3f8c4f48e53143712d401849e993d241647f349e9920a3f8c4e8c4ad0061241602b819522f121c602593ee8ab316e42dd84a10a963fa2156ccfb0f7621e43db88870bba224c2dc8558832b0ab47f38195070b00c425d87ec832b0ab47f38195070a21c47f191dd11bf132c7298cfb0f7621e444f88931fca3ca4833868709fe3fb429988c0913f192c7f4854b20ed21c626181948b7b05a47ab4385855a065480784ab1fce169405f84cb0986394c7f191dd15be00e467d906708821ecc7f287e510c20e120cac4ab055a3f9c2d280bf1fd6281409e8195201e1104763848f1d1e16f444387b71c6e1fb60b88e528b7b16e46dc85dd0bbe192c09185bd1fd106561568a13027a3fac25582ad1fce02fc23c84751eee13147638e5301c638dc3dd88790fda3ca4a188fe51fda14140ca47ed9ca600cc50280bf092a1f447f485310c961c5c9d047d183ae036c1c482048ab3222c7f243a999f6140421e8eb70f650ab6156857707523f8c2ac8fe5087a0ab42d280bf095604f42208ec7007e142423488670f7638dc350c4c91ca515661568549817e14f42be43a9855a02fc6094385887a11a2156c13d09fe16944e582ad1fc62ce499b91dd202e12ac26481691ca600e47ab89cf0fd211547f48f930b7629643ef87e710c22224238809f0bbd0ab623c80bf18e508561818fd882270ea414440f38f360a2a077c2fd0a9246e2075c4bb1ca5037629985311fda4c2c7f440c9856e0aec50d40c78a1a1a8205fc0c71fd203ac06680c901963f1407c8ec71fba03bc78d89e90fda02fc15b82bb113e3f647c981c9043e0ab40d28103233102fe4f487c10192032c0668fc51d8e03cc7298033017e03ec7f380dd11be156404b8fe31fca13fc72b40ef817e031c7f484551f26072407580ef042a032406580cd1f8a3b1c03d80f31ca600cc07c8fdd01f63f9c0638fe90a6228c471b8e630f660b9c17482e30f7e3f847f68fd9070a0f1415686cd056e15647f240ef8192032c0668fc51d8e01ec0798e53006603e47ee80fb1fce031c7f48531146203747e18e371cc60b0c3d982e905c61efc7f68fd90ab2025c0778fe4817f178c07d8fe7018e3fa432580ed1d8e031c08980bf0fa1044e07d8fe71462031c7f4853101da3b1c0798e5301f23f744e880eb0c4e16e44828f5702263f84173887093a3290444c4905818e16ec7f440c793a23f8c06380cd019619fc7ee80c91f8a3b1c0798e5301d61cd439d8a3101f63f9c6dc8e370f62455448284ff0a0a3f94224896d252e3e4c35f8a37117e069478d810d00ae00bc5be821f1f8648647ec4a3781d6032c06382b705860aec7e18fd9042a016494382ac945701644a549d1818e0334065867f1fba03247e28ec701e6394c07587350e7628c407d8fe71b7214344e88f931f3a25ec0d282b705863c6c7e180551295274606480cb019a) (q (ReplayFast.packedGroup 6 0x13e404981551fc5022e01f8f1b017e36e422781c71fc616a404584c920b6417c064816d0b723d5c0878f931e1647b452c410fa152198404481d12242043c1f382a925f1022e0e38545011600fc78d80bf1b723f9c00581a3034a3e4c0e8816d043a3d5c08981191fd2390416585fb06d6083c8468afd11ed046607185310b7606ba089c44f0a8a222c84b810f07861d9c0cd410f889e151484b91d111160224014801d0232045c2e38b6b059503be8378fe8819300fc78d80bf275214447f185a9089e151484b888b09a203247f4876702da03ae72980df002903262f1803f1e36170c2fd8f571f2607145cf40958a2a1f5426384c91ca603940898fdc8077113c1fb8089017e31ea00acfe5011200fc78d8e53006a02fc00a8fe70976192c29880670f621edc3dd911b10d2221c43c935d0abe3d5c27f819500763f8c2d485dd0b7248b41568f290d7e133c33c868703a63fb406d82e10df900ee00a8fe70c96394c25d8531007e3c6c01a80670f7621e42af84ff1cae471c2408e531fce12ec01f8f1b006a019c3d8911b26ba3d5c0e987bb10f2192c29880bb0fa1005672980bf0a7a00542be853d007e3c6c01a80bf1b7213fc28a85130a223b1c7f184b500ce0a943d881a3034a20fc88d8f9326ba08747d78f5705c2106c2188ec91fc20ed40e783f8802b394c00a856f0a22286c7f140158c9214f430e8089007e3c6c7298035017e460c3d887b72236221c9ae8f57002a3f8c25a85a90bba17842dc922d20ce113c8ac8f291fd619840389217021e07b43804015817e13044fc400b80163f7410f8e53002a05c402c80eb019222fa005c21f1ca605c47f3800b097a09cc7f5400b843e076415b8e53002a05c402c803f1e3602540818f93010a04047ab800b01fe3f9c071803b017e0a9471b84ff0a0a45447f28449178e25b41098fe91fb214c4077899d1fda3f840e7891a851301dc7f584b9006105c60b8821f807e3c6c04a8101042b05b47ab417182e207664098e5282e305c4729803f1e3602540808f5702063e4c0ec8fe701c600ec04580bf18aa468c8c187b30f7e041c0cac5451fc9025600a8fe7007e3c6c01d809502aa08540ca8e52842b005404a81c782aa21f2063c4491e4a419a04ac0151fce038c01f8f1b00763f9428280950f821f143eb88790252031c72981c7097217547f5907504fe0bb47ee87151fd9071e00a803f1e3600ec7f38fe50a0a031c729804d0b4a038c04a87c510f214bc045855f0c963fa422384c52582120c3b5891f14c9031e25d82a4802b3f9c7f184ad1fce3f8c01f8f1b1f461f043eb80e30b52231c00a80c68127022401f8f1b007638dc15284ff20ce25b42f180931f25065628782a482e3394c7e192cb1fb905562558449007e222c0b88ec502aa456c0e38e5282e312ac4458449007e087c0b881950a2e085210fc4ab0892222c05f821f20ce17d414489f91fcd0a262a884ab007e03ac8ad804d0905087e255888b089200fc288851701d608568ad81c7809a121a0d7c07b007e3c6c05f8101039a207c170821c832b394c0aa84ab02e214440754171a0ce3d4424041558956222c05f84bb1fce417428885fb25ee15e2096c5c31115024e01f8f1b034a040c3d887b323861efc0c3803f1e36069405f81c9038e3fa47f085471c4a1e6c049410fa5ee129c25491590e661a62086c4ff0a0a120c0298ec680d7111c03584a10a5a222c7f28fe71ca6039c01f8f1b006a192405f84bb00ce1eec43c855f09fe14140fa8f771d8d01ae7f38e5301ce00fc78d80350c9202fc25584c300ce3fac3d887bb140a446c43c806b017614b429980db191a3fb205dca05017e15949d687111fba154c7f6406b807e3c6c0eb8fe926ba074c7ab406399f6464444940499fc63f9c256803f1e3616a43248e5319f60ab43dd84cf10f2224c6128fe4807f16f40318fe3007e01240858f93021a05c47298039021e3f9c03587b12236215405d410f82e2394c024810b1f26018c7f18db9032a33ec29987b11fda446c22985b914b10436087810d0056018c7f18db9095612b425981ae8093018c7f1812d007e055425684b509663f9c7298feb0092012c0a5860f1dfa16bc2ca915882ab018c7f1812d007e02fc6dc82151fd2194c0eb86510c9e3f9c28681711ca60e140ca8ec70a6649dc2208fed02aa0b5442d93f30aae242a10ac2151f2600fc32485bb10aa1f9c84a88890f6e17742d287ed00c63f8c096803f017e33ec71b8fe71d8e195c93b844102aa4fc210ac05f00c63f8c10f8fe90b7607340b88e53042a3f9c2988194842b04b46f9806308aa47740b88e53007e0ed42f180bf1b7214fc10e821502960f64832421585c200fc324804f00aa3b1c7e1807b1c6e037c3d892ab22aa14e478f82151fd9087e09681dd0786116c7f285e300c63f8c01f86490ca205c47f388731ca505162d2848880c71fb40a28ec707fe111c02b812d1b72018c2118fe7274e418c3ae88710b5a117c27f84fd056e252c1448c552122021c10f802e88bf130429f80bf0af5108e0a28ec70066018c1ff844700ae00fc32484bb1c6e1eec43c838509fe14147f280890a8a2f1c833922d08464e8422f8fed0e223fac261901888bf111c32480bf05da3fac9d68fdd05fa036c0f78fd31e0a0a22211c0bf0a6214cc7f48fed0c5618c438084a8870b) (ReplayFast.packedGroup 6 0x5e0218e53017e3fac00b8fe700a23d5c02e8ec7097e00fc78d81011fd628140218e531c6e1ec488d8153103a07347f08fe923620a2a02ec51f09a5014629f8feb140a111c01f8f1b0086394c01a80151fca020405f81d30a4246e47f482e10a6a01447f081cf00ba046c7ee80e52309017684b879280a314fc7f58a05008603ca00bcfeb007e3c6c0218e53006a00547f2852f01ce12f403387bb10f2005c7ab81d30a4202ec3258fe8802f010c7298feb097a00fc78d803501ce019c3d8911b22a2154450280bf25d229640e68f931fd2152c00b821c808701447f382890086131422380bf02da3d5c2ac803f1e36040400a8fe500a23f9c297808105da09e413f8fed1f863f7417480e90e2a207c09381cd03963f647f48fe10a963892021c0511fce00547f2803f1e363f8c021843d095a14042d484691cf2217c43285e310b2221c74386bf00ba132c7f5830f0bc2177c32485b9113d017601f8f1b1fc6010c00a8fe5087a01447f385010b5212b423488650fb2217c88d8e790bc602fc02e8c47135a05b47db85251eae04049ae88c71fd2068c0eb854b00d2191c4cc820480bb3f8c00a8fe500a23f9c256803f1e36010c2d48e790bc614048b893b91a1e227c6244051899214fc01f8051274e01348bc8edd14122392028c21500a200fc78d8fe30b52132429f80151b72017413c8fc300be3b1c776912f00964ee446b82cf07c20f6c2068f31202e225c7f486d71c3216ec662405f807e3c6c080805f002a3f9421e80430102018c3d187df00c1018e00a8fe5087a142401f8f1b0b52010c045846f0202089c09580630fa5022e01f808b1e350176028803f1e363f8c2d480151fca10f402184c90a7e02fc7f5876d09660174763850908d2022e42f8063a23601869ae80ee80bb3bb402593b918ba01c404f8f5a80a30054264853f017e36e40fa90150c3214a40dd88d6809300547f2803f1e3600d4073806300ce3f8c3dd88790abe13fc2828c511d8d011e0818f928077281405f871d0e223f746788fec802f03547f38e5301ce017405f80f31fc2072c14580dd2346506c7ec4015807e022c7638015008e005c7f18519098a031a00bc0490346113c2a280171f2600ec7f481c9007e3c6c081808b1d8e010c2d488c70fa61f6c8e188671112061c2f184f7215213fc28a8fe7095a192c2ee84710bc216e400882b11e5101260458ec7002a011c01d8fe9007e3c6c05f80ad0a2a14647f38fe3095a192c2d480490bba16ec10a4049807e3c6c441911b26ba085200ac03b1fd2022c76384d1002a024c04a403b807e022c76380bf1b72023c28a85190a363f9c7f18051015202bc10c81d702f204b42e184cf101a00ec02488df0d16018462540af811e022c76385191fc614547f384ad00ee00c2028c03f1e36022c763808f0a323f8c2d480430a2a3f9c25693b909fe005c7c98103017e014405581a3118e1f6c3ec88670f6e11c467d8e53015e09e43378fea815f00fc0458ec7011e14649dc8fe3017e3c6c00b8f93020613fc28a8fe700a202ac0d188c7008612b42d487db10ce19d42384051807e3c6c2d48043095a008402380511ca63f0c67d87b310c243fc2388f7104522ac40bc8a5b22d1023e2a3803f1e36005c7c9810301163b1c05f808f1fc602cc05880af25fe068c0108e53118e13e427b87d3016e178c7fc40b3807e3c6c0478fe30086022c76380bf056e02cc010804700a24a5c7298fc30d7e12d410c82e1053a3f6410582951022454467d8067012b02547f340b3811e3f8c2a3803f1e36005c7c9810301163b1c05f80ad0346231c3e991c3037a02cc27d85e3030e02dc0e286c51eae05b472940b38d7e0fa40d18f93017e36e43bd8219053a3f647f787831fc1023e2fb808b1d8e00fc02984491d8a16c4244401781163b1c04480bf011e3f9c0598fe90a8e17ec0ee80db1cb20b847f184ad002e068c1e1819d003a00ac08b80ad015627d480184ff056e3f7c17d8fed1fba14cc5284017811e3f9c0458ec701663fa42a385fb1cb23f8c256803f1e3616a402181dd017e022406d80bd1eae040446387d30fb645544339067059613fc2348017019206c447b40c98d7e0b841da82a905323f6205ec0b31fd2022c76381b126a902d61d58c0a8167022c76381b10166022c76384d1011e3f9c049803f1e363bb428c8fe3277216a4256807714b902ce0458ec709a2023c7f38093008e192c2988089007e3c6c05f81a31dda13fc28c8fe3008616a425680b30abe21d488f8863110a4d7423484710bc23d5c21d809f0a8a3b242e28adb071d02ce0478fe701163b1c0d184d101263bb428c8fe3095a00fc78d804309fe44bc325853102f602d405980e91fba05b4164916d1eae3f647e185bb0416126c2c080bc8127394c0738014811f022c76384d1017e36e428a80931fd203242fa808f03463bb47b48e53002a03947ee843305a641947d7408f83a203242fa803f238e02fc0458ec701263fa428a853d09a23c6c0758eed015a3da43d3923f1ca6005400e8fe3024603940cc85a914e63f741ed808f131d03ae04581b11d8d03260458ec703624d42049c515011217ec0ee896d048200ac010866721de02bc1d590068117134404580eb1fd2394c01f80931f26032400581a326aa05e2064c5fb0ca242740bc4093889e037c01f8f1b034a))))) (q (q (q (ReplayFast.packedGroup 6 0x3419e833f003a008c044844f005d008e0068739067a0cfc00e86d5010e00bc223801d001a0cf419f87390daa021c01786cf0162123c24e8499279625cc3c4802302c60e7c0668c3704c219544db80308047003439c86d5010e007419e833f005e123c3a080b30746008c862849d1dfa1b3c0588123006215dc178800507be26bc4db40cd84ea097a058c0b10daa021c7a040b181120d8200ec02300ae01540278d1f003a403c30a8ed90a56139c293401d8046015c00e802300aa051c3b44023a38e003419d8023019a1ce42c8837920ce1b3c8b8805905da048c058836c825f1b447aa86d4819b006c08f80a30d76497c20f883d0c71008e0068739235e003419e8f4b1e5600360068e2b02c62524073400d9c5619a4333800d0046047c066802f076209bc12d90e8819b164402b8055028e4cdc00e87688047047c4b28e8e801b04d40068029004600ac39e401d90a61dc41d1400d8052008c0158e8f10020cfc94a849300460cfc006929303d61014638400d82ca008c0148497001a096c3b084c3074213142ce84930b8e00740158e8f025e042c08e833f27021f8412e830b049e0adc08f84ff07da078c7e283e500e201240898351104a310c4279109035a10845e1400d873e003200ec39f044a003619f816522ea1be4015801d16c200a401187610666152c9b0800d03c6036c07c828c802f03343ac93bb002e1c1c60a41539b021dea0a6c1d72101051637186e7175d042608487af25b1041e083939e825b1e6c310411b9d26174c08d812d242a2114657412d825a17340a28fd10db6051609685cd19123372096cc89204d046e08d8f271529046e025830f0236047409e812d029a2d4481385d10e920514872822506560cbc09189771a52272c8fa829f15ad053636d86d91a0617447d441458ba21d243fc87a4825b41cc3af411b825a329c0a8811a825b176c2e8890102a21b2208dc75f0db6046a093c04b017d046e9348030823345944bb4117a0021aa454c411395262a3a087c4e327fe0532086d15d12ed041e014802318ae2002066c0cd01a61c1400b40f385c6082c0c240ef8e4203ae0388764806700cc15240e381c6041a037c3e900dd039e330869e81bf19a423e40dd8c160dca06ac60b06e103261cf84dc817f01845af40bd810e1a3a05dc7ff06c502de092858702fe3c0c9a6940481671dc418940b1a34e456a057c759280502b67dd8bba812b2e44586809503fe18bc90582010f2e1e447b18733271e074448b83ab116d025648b862f0f2e181c98d912d16021ccc303862f1e5217f2049c84905b1023e3a889dc81170aa41f5406b8ef61cbc1e6406993963452031c20303de0e2431480da80c3018c59e806118f1018e5a980631696254437385f11655018e59a806196a61de4031806907220182031cb51011e018c4e5808a80c725445a9809f00c62d2c035847925a1023e0318b4b011e22f40a8408f96a6027c4a88063169601ac968408b96a6027c4a88063169601ac04592d100d618542b7880c811725445a9809f00c62d2c03586150cc2336c724882d0ade148c273882680d71d0477e8d1f0b22403c23b846b0e4d01a63cb8b4b00c61e5c7e440638c9217442cc900f1679018623d8b5280bb017436c86e100c2018c66e89d9197618441cc40638dc2017403086d91976173430889e707323402030cb890b9a2e4a02ec04b0dc20d94030813b00ba2fd449a8cbb0c2226fc2b781ed03fe1e5c33883ab0cb20cb403186351f8a0a7436985191349018e2b7861120fa139c27680db053a1b4439587312062274c1f6843f251e1eaa030c6e100bf080465d405d8dca1b8456289290bae173431e85f11599014e30c83e90152285419840518e8e22ac341404994f224c2023c0e5243200dc89d40438c1a064a01fc6110c26048a01dcf331c6d005e63688ce802b032c17e88c8801700fc78d80151fca010c7298035001612ac00b8fe30982111c7f380e700ce1ecc87f803b09fe14147638c510346014c5ce8f9302060514094403b8086394c00584ab007e3c6c01a80171fc613047f380e700ce1eec43c80151fca14bc2618feb0abe15843258fe903ae00ea00bc00b095600fc78d80431ca600d4104803f1e3616a40218e53002a3f9421e800b006a12ac1d48fe7098e3fac2368fc3017e218487f846909fe1424763923f034606c402388c6801700c40058fe3008612d4729400b807e3c6c0218e53006a00547f280bf088e005c2dc93a72592128493e8fe701a60364296854b1fda039c7f484bb0c96019c02493a10f76068c38a871103e621e40058fdd1fd6157c763832904e60434029830904464b7200bc06300be01740288fe7002a3f9400b82ed1fda14dc22380431ca612ec0308fe90c96312402490c502190186021805f007e0182031c05f0086394c0288fe701ce00547f2801705da3fb429b803f1e3600d427f84bb00ce1eec43c855f0c963fa4030c5c302f1017e0288fe70086394c25d890080bb014400b804300d60bb48964051817e14fc2bd8db9017e017476393a70a7e00547f2801705da3fb429b803f1e3613fc28e80511eae14842df8fe90bfa15fc324906500be3e4c0d9914280bf040c0d285e480a302fc02e8ec70a7e00547f2801705da3fb429b80ef0086394c06f803f1e3600d40e681af25d23e4c3ef81a506e9) (ReplayFast.packedGroup 6 0x5940b686e9122a071c040807d111a3f5449088370fea057403d8f85204a24341a088e683271b9c0c981d98dd6249a0e9c15d02aa048c4f7804303a3012c0da41938326012c4a2419393ae020403e888d1faa20dc3fa815d00f60d1c81289ef036a010c47f41658dd224620aec15d0db6285c370815da456281a049c093044a0572049c09302aa064c50582d90096253c03e807f209a21244c4415d812605540c98a0b05b2012c4a7875b0f32057403c807d073639941ca86fb125a026c1148f88812705540c9809302ca03ac16c80790eca1a8c3578a0300620eb403b86e5124e08044fd85d10bae27944eb822d084905960aa81930e961d1c5018165039a012c9ed8b50839b012c499416582aa1d1c50187490e96064c0e6816512be25542018f730dfe1b644b54165839a05543a38a0303260ff40c9816502aa1d1c9ed8a02839b3e1441d8891039a1b8438f815d032601f404089ef11da18742f741cd9f0a20ec44881550e961c7c0ae819980fa02042f6896082bb05740c9860502aa064c0cc82d913ca174410089fa82bb05540c9819905b2012c4a281550326066416c8095130627ec0ae85d7023a471c4eb419982aa01c4049819303324f6c3b2874714050666352811a8127064c46988370332024a0e4c8370fea01f403d8f85039106f64b39247128906d67c68944824f223441b807d010206940938f850369049e446883712f23e140d2409382aa1d8c505809313123e1409341b59faa25fa0d2c07d010206920ccc8d3106e064c0aa819905b206f436c879900960f8403c8a07128a3e144c18403063a0a8c274903b036a01aa0e4d02511d506f60aa82d90dca249a0d2c93d1faa25020ccc1930dc2234c41b804b128a3e1442489828327269c0e6804b034a07244b8819911de05540c98071127206f40ae8839024a23544c8876500461d244ca41c98d2e064a0ccc1c911a620dc0c989a7009606f434b8198839305540c9807100f21d943a4899520a2008c4cd85d71321064e0c989a703920736372890e83930d1c4cf815512ae1d2c09d89a700fa020404f86a90eca234c41b888d037a010c4cb8fd50bda26442c580ad1329071e0258906837b24e47c28970836706cc4ad41bb809624f20d9c6e712cd055675a8154835f06bc48a86e3125906be37286eb138106b628a91ca834f3f146b241a5934e066636c89a2832b4424151834307a2104c05a4193809624e20c3c6e70dc227020c2ceab126505b60b6892682f31b940b8c6e9141505b63728a0a828f051c48341658db2261a0aed13d1f09055650786e1143d051e372894e8213007401885db0211046639b85970b261654016885100de00ba08bc0111552175c37380110dc2323a00ec6e7013e2334008801d0dd21b8455f89c303c90076373801c82230eec14e809d0c821a1200ec01d002219aa084c01111f100763738011021200743b18497214a0b64008804b0dc2323c60882ef0ef20cb43a586e10022027c1f4880f0eca089433688d311ba20dc462885724762f442c383b919410426008855481cf069c85e90c8819b361c6bf87151b15031e08c87a4815b43143a08591023e1d6408b81470222031c4d98155019a008c056801d02ba04240734155842e1002073c0ad00960d140aa80e72451057606687410046045c08880ad003a164436040c7828e03343a08023022e04440568759003a1bfc72d8ef10cc223cc01792d91e82031a0a3c0230222045c3a080ad028e1bfc72d88f30e79051e011801d022e04443a080ad028e280406687590096047c2c88b3922e211840848344828f1984334873d057a1eba066c01f00363d044c980cd06d902b602580ac8167045c3a080b32135044608b87ff0eb200742c887410222185418a821713fa3d02088d0c50e821d642c8811705e6085c0888609271631947684111822e0a8c00e811f0b2202e43b885b10b5e0f4c93387390892044205cc2a30eb2047c4f584e90172104c3c4841920ce226a08bc9930046310c09d811f1521033611b8122815f0d3c58540a7944a02fa00ec427015e4774807801d005b00b4053401d815e214c00e88e9091e1cf200ec0af1dfa047c00e80af23ba403c2c8848f014e28b2057c591113a43148078023023e11d421380cd028e183c30480a702aa125c057861d02ba31447398c4b0cfe0b6c46d82df0986012c736828f044a0db404f8f6d155228a47ae8823105220ac8a588a311ba19343b28717022e29848208c3c82bb051c30780cd023e00720aac15d228600bc5e3889b0579029e33480a6828f456c0988741023e109c3bd80cd08ea164444e90c5201e008c0a387fb1e760a84479812f0f0238f40f841478046021404380891136316c15e877f015d033660f8427016723a400bc1fd002d02c6043812e814f0a84097405598ee0b7a011c02300aa029c2c887410d964a52053d3cb0a961d0475284a280ab00342134023801a0cec19e80230162047c2c880a706f2015415a40b1801a32ba011c11f0e82008c90180b30162047c01187f3067600341c88c4b1ce64f2c21a867f0ea902ce3f580b1823e008c3f980b101a6007460b8027001a02cc242808901060e6c3f2937e8167034c0688f7d092e1c32058c11f1352008e01186532795008e08f802315b6259421b801c80471dc419e802712e5007697d84de801b)) (q (ReplayFast.packedGroup 6 0xb6468d4135838604d4018804b168a346c5f489f7028e0044197807102ba333c0b28a7f0bae1734689905119e505962eb81251e11057602589f7015a056467985d11a2504d60a381c31a36004434b8134828f2b4c3748d1a826b1b6c69140cb8182032c09a803102ba1b840b2814713e2012c308815915cd05964f8879707b6051c30887f315cd05763708d0d02ba02b42e88cec82bb34342eb8ccc828f1b8c64d4135810208040188e6507c21e640a3813502ab08942124147861e1aa435183a51a2d04d640786e113e2238c5cd412788061e64106410b84ae048a077c6d91a31014620180511379032e03f80ca80a7014c86b84f481971b8468e40c18dc2024e3728ad08103012c3708b4280ff4a9c018407d80fa0afc1618dc680fb369415d8da680f71e641c4835b01b501e604a8d2c80a3100c1f18799063a0a8c7c08b79013a0f440ee83aa80874fac20e402d823a014a006c17902aa0034469802d01d61d1c501874902ba010c48e8a3d1246176c24b89108087055400688d3005a03ac3a38a0302ba0ac40aa800d11a600b407587471406057451e8043009f125c018404382aa00b400688d30bb617640758749198e008c4f0402d80a2013c0aa802d001a234c3a587650d46280c354804302ba2c0c49340518dca013e0aa800d11a6013c50192311415013e021815d160605c44964043808626240aa804312aa0034469874b0eca1aa44c14043801a234c417815d02aa024c016874b265e1d9411f869b0086012c72a894f0d46280a021c07f02aa024c016807d209a089400688d30e961d9434d9161061a20bc997823f02ba1d8c72a93d5000900b60cb81b2801b012c065815d001a1a5c0ae8051044a032c00683970102013c0aa876300f201ec0918043014603bc016876516060014272810e80f70c540ae400d906e024c03e800d00f6061449b407b801a01441128081019620dc412815d02aa01e47c2897912aa430c08e81b50022027c08c92bc801b014411280810196013c41b815501d61d240068f8512f202b44be400d82ba24f4006893e80a3014403d80c1104a055404f81bc80a301ec060882503ea0142077c88d02aa1c7c3a581988183032c34b815c80f7013c0aa807b106e2094049807d018101ee03d80ea810303bc040807d111a3f54065883702ba055409181d30dce24ec4dc8f85008625d2077c5a50196057418a81ef024d032e06581650dce0762065c04b009e20dc0ae8155019603bc483892d124e3e143549231121a1d94501874b0e921984484926d123903be372894f0452282a065c179009e20940aa8907248e0d2c0778908818303047558f850399030649b924712a901ee41b882500fa01fc39083bf069624da028c155021206f2027c04b00a2013c0a3405180a2013c0c98155009629b43d280ad0ba224fa028c04b106e074402781c702a9013e0278347106e06d402788371f0a1b844c4404f809e061c0d7404f830e05541a38193104a057403d807f009e0894923805108fe11e41e388a1032e27fc0388ed504ee3b3a028c193104a013c1128351023a0d2c392818714a60302027c1930c2a05740c3882500a211fc86e804f09da0306446807d01020302027c615104a11fc86e888d00fa020476c804f14a603060d286e90bda2482028c193139601e40c981550c2a061c41b8f85111a22a40ae86bf00fa020403d816d0e461c9419680510556410c06585b5032e116423c80710182042c00183490cee3afc753892713de1b341e486e50bde3b0c17a8ebc8217185403c815d00a20aac2da807d0102390c28c8f1306923e2a065c05100f205741558e8e80a30cb4391807902fa04d40658d65021600bc0288196826b057403c807d010201fc7d086d502161f3a065c15d00f2139c0cb8051005e04d408580ab21e6032c0d34197837605520bec32d0e4618540aa807902fa065c28c85b500a206ee0088966832f020403f8fc706923c820bec07b00fe3ae41a4800280a30554038815d00f200a40be866904aa0d6411f8a030dda01420b6c1870326057403c81972086037c0aa801102d9065e0c98825069a047422641878126237442b882502ba01e415181870dae17a40ae8093044a0d2c195900d2005061e0ae8825032605541ed8079030e010c9998123044a497c1a5832b2212065c26b877d1815061e04981550326237442b882502ba061c11287a102461cec1958739069a0fd43794187904a22341a58725030e069603e80810bda27ba0c9c83702ba064c0b281a5136a06ec4bc837d0392275a0ddcf85037507260d28193136a059446e8857139a06ec446882500fa02040ed822523f60d2a0d2c19302ca237442b888d0fea05740aa807d010201ec03f8fd503e2080c0e489ef0096069409390250546004447d80710152388476a827d1d9d072611281c9009607aa0e4c15d06fa13b441b8825115205541a3834b039206d4008872325aa01c41194203810201f44468fd5106e1fd40ae807b1372012c49d8f85204a25d402188f483e3020403e888d1faa20dc0ae815503e2048c4dc804312ea3e14025893a83e3020403e888d1faa07bc4f781db009606920edc15d02aa024c1a3812703b600420f7c83702ba0554040807b09da0df402581b503d6072400880a9091601c4779827d1dcd07ae0aa8945038f1b84030416582da) (q (ReplayFast.packedGroup 6 0x23c045869b140a043c00285a714f212ac03f8587016e180c530845915fa0f6c2748a13082615d2045c09f00961d8c06a80bf0dc62ca405d808a81ab027c4078225024602ec05cc05d1f95023e04f809500961e5c0c1803f15ee2e245cd8a3f0b9a02dc5c98b63017602e201fc03f011e012c514408f807e05c43a9804b0241022e02e80be807f0354047808b007e1d6c3ab87590022042c5c981f514ee049477d805d1609042e04585cd007d023e045803f0eb21734047810b0dd21232085c5cd0565023e045803f0b9a005c04780d50f2e1d6c3ac8729021605e404f8a7717ea2e4c5f081251ea5022e09380d50ea6023c39887290096022c1b6412784020352047c7530eb6060c3ab841d024e035404a875916ee00fc3a28729026a06140cb886d035604940478e752051023e5d88d05011e34720cbc7530eb6060c57541858306012c5ae41358eb604d40c1c017027500fe3a9803f19c206140c18ce8830b1d4c3ab803f083a035404a8cd10eb62e3c3ac8cc900962cdc670865b174a208c925418380961d4c3ac80d5012a00fc5bb8745166e1d6c5c7832d19a233843ab841d0cb622cc41c87970e52042c5ee817914e605fc75582010b1905e63099052807f00fc0b880d50f2e1d6c04f86130e52414c277403f82e21d6c06a87970e52012c5c48b3302f2203c11284ef007e414c09141798eae1d4c0874171802e1d6c09d80d50e621ca4025808b937e21b40f681ff050607d41d580db0da20a74045415580960182085c7310e6a042a09ac7531979049e32d865d1a79042e8018785200d03563ac875311fa0354370833681ab1d643ad81171975032e1538c5a816702fc60093dd152d018e3c7854f0f19005e0f980cb0ec6018c06a801727b602cc1008e650736118c4768407044220cc37781e1030502ce00b808d11a602cc0258123044a03b6412805f01af28a48ae833480bf048c112882514524574453401780be155400b87990196018c10080d70fe620cc214873303d1035e00b805f04020b6431e805d18d5005e06a805f1226005a02fc2d901aa035c3cc83e10fe60a5c02f40d78f3202cc06a820105b2012c106829707da10bc1478123044a04d42e88bc881ab035403186df061e012c5a88b8b02aa203a06ac0d701aa02cc06587990eb6101c22289b10dde03440c240d7995e0354308904f0235035606a840b0f32046c3128389263231c206ac79901aa075c29d40d58dbe0f843ab87990f1a14ec1c480b301960c844ac8c7b01da3cbc629810a81670b1c08d80b3080645dc065804b075a1bdc37d8327063e1cd43988fc101b61f8c7cb82830556066c45a81228167100c1eb80cb0f3213a4059875919ea3104059849700c502ce3cc83d7080613a408d406381aa018c7be82d9024e02cc06b41278ec624d489684f081af24d43cf8cf680c7018c06a83e109aa153472e802707790356100879900c6035416c8763009613c467b87590b2205e40919023266d035610080d519fa44fa06accfd00c6012c06a80d70042113c83092550a49035e0318cfd09450356091806d0945018e98c80630196035c06a812706ee386c78841278f320b641f0876310fe13c206ac1270806035463486de824f1e643ab878d0dfe083436f40d7819623b4203909d1095035609380d504024c640cb8199075a26ac1c487990dbe2bcc37f85f30f8605c406b86450461066616c8f1119ed065e10080cb01aa15547888a86824f03542038f7d073a4f6c3448c37023503563b186bc8197032c02580d5010a0094043801b128608f409186930dbd035606a863f032e03542aa81270dbd065e1d6879907c208340fe87871471049e31f86410f3207f498483ab15e1032e06a863b023618341f180d50c8218fc0fb80cb0f32250c85683ab26121e32065c0d50aaa18341f186410c7e18ec04a879901961dec3838e47255d035606a812703ee065c706879926124eec3c88733031a0eaa0cbc4f3111e1f32093c79901aa049c0cb878f08162bbc2aa8799024e03540cb878f08162bbc0918225012a23b416c804b15e61d8c1f0933314522aa42eb823b021e203a0cbc79911da0b6404a875903320f840cb419981aa1ccc0cc4197a66632ea0a2c14516fd035609386df195e1e64305909b0c021cb439480d50bfe1e3c8e29309064a486c45d8fcc824f049c302811a824f049c1eb8799032e032c2aa419788060f540cb4199a1a615520cbc7051f820eb43fb86f681d703ac2e541938e9a1612086c10d0f4905f623d812f953a1b9403040eba2ba0e2a046c0eb011a04bc270808d0562046a097c08d023603ac3a387490dc20ac4683408d811a1ffc025808d00461644075874502f204bc01885db02fa4314064862c825f023401186c2811b04bc046849702cf1d8c0b384f0811b0234097c193225a18cc81980951062058c05d908920f615342cd8fdb025e07fc2c4419381d61d1c3b193930dc2324a0b3c6e102cd061e2ed8cc6830b33f47be8407073a058c8768691186e4bf40fe8ca310ee090c36a417d92ba24920bcc741042e28ac33285b282e30e2437f84432465003600690f482db00344024165801a453a0aec00d21ed04d63d291cf12ed032e80590be80ff032c09a807f1a4904d609a803113ee070c0ae82011a26175c667900f02a20e7462b89cb0dde0504125841682bb) (ReplayFast.packedGroup 6 0x222c3ba80fd0d561eb4291901700561cb405592d5004e14fc63b872f0592427c2fc82d101d61d040108743029610ec2e08679021a37346c28d9f0d2a040c3de8dbc8157006c00a888b0eea03f435587ad0156148a086c01b0eea005407e86ab0f5a222c6fc872b0e7e1b3c6ff810d04ce32dc6fe826d1b99043600d8775002a03f435587ad0b821cac394869904fa379207ec01b0e82120407e827d1bca006c01880fd1f3e09f42588de881fb1d0400d848101f200c2055c01b002a4e9c01880ab01f312fc25a8dfc8157005400d9017004203f43ba88971f3e30ec35580ab03f603f4394876f06ce1e32075c039006e36aa069c27b04ca09fc013801b002a1cac3948777277a1a6473f88351d0502d625b84af1abd00ee06c8d6104f637b2013c01501a6006c01384a080371ddc0758a050076006c05a83b0803700ec07580870e56022436a87770e5e4bcc041801b004a1d0c11e8dc91ada36a415f892f0db224aa01dc0eb010e1cac04486d50eee1cbc9798a05010612ac39f826304f609f41378dc31ac237446b98db107620a4415f803b12520d9446640ed99760cda075c0f90e561ca43b7873f0e8200b409680eb02920c0462140d984fa09fc6ab40d781761042067cf171b05018e39f8bf907de30fa00ac063093e00549fc87ca813b12bc6f2408b801235e200ac0630ede022c91c8133002a03f48d983672645005603180150d7200c413f827d1bd212ec6ab40158116018c91c813320d21cac39480d90029022e031809d0ede022c06780d703c6077c394872d0b8d035e3128c76813b035c18d80630e521cb4137809d093e31dc0b085c700c6127c33f40d786360c8c031876f0a763054502809d016b09cc6f6408b80c61cbc129929480c71cfc05a808b017609cc04e87290ede03b49eb806301ad03b639f808b01d61af4076810d09261c32086c0b501161dbc139809d13d61e6a076c08b016a03ac139809d0e521dbc3c586430cfd03ae394876f05f60bf43c640b58e8200b4190873f0821022e39f80bb0dba1cfc05d80b50ede022c0028ee30926035e63b8410814f1cfc61f839f1762445c54780d706d9022e39f874101760c343a18ded04de029c0458d3f16aa30fc371839f19662ec488b8a8f01af104439f874316aa16841988bf90546310a053cded04f63584053873f0e8202ec18687430dc233ac05f92c5188a1b9c3748cbf09fa0e7c6b98bb70152445c54b40bb8e8200b205ac72b010e022436a88f0814f36c41378dec8147380c6b080310f6a12c46fe409d8eee0ec491c4053823a014a045c02d19c21e5401f90ca80bb3f44370805d0f2a34c42e4896f1a110176621802d8176022c016805d0d2e2ae2030c0a3017d00b6016809d0116012c05a8017011600b404f809d1eda01740258061047604842eb936719be2ccc85b880f0622089418a8ac48147261458a4061809600b404e809f0ec6029c0918225013e1d8c051880f0289017600b802d013a022c025805d00c202d604f87a5198e2e8c6958a811a4e04943518efa80c31d8c03080a38bae043a030c061013e3db43b288d311ba209441b88571eba489c11280a31976103411d8ab924764d9a030c09f0bae2cca02ec02d009601740918225011a03b4469405d802e00b404e804b01ae1634030810d011a234c3fa802d0dc2333453780b517b2439c0188edf00b9018627f808d11ba215c46988250fea2344038806119c6337c5388bdb0e8e196c210915d216e4cd417389bb0b0606a40bd817f2722333a06bc08d11a62094016808b0ec6012c06a85d700621e940638125023a252409f409d811602740b340b98096071a05ac08b01a9028e7658a34813b022c05180b901160272051c381011600b404f809d892e32ea016c0d7005a022c55c8183010b0a8c1ee809d05ba236c1918237010a226c0448194810b0a8c1ee809d05ba08dc46d8323010a02d204ec3dd010602740518195016b063c0c580b481af03ac045802d022e005c0258763047632ec27893670e96125c090876511a623744128857026a175c06b8cdf17b2049c64541358f4a298c55441218ec64e4c08786a316f503ae0458ab8805b02ec0458763005a1a5c231402d81d6005c04688dd10ae234c025802d0b1a048409a87c9024f20943708127166504d604688dd10ae234c412806117b6049e52f915c8243048456386e919bd04863708bbc805b00b4045804b0bae1e92086c6f500b900b6075808d11a620dc412808b0096043411285d70c7a25dc01680c6822303040a3410d811a234c41285d7021903ae075808b0bae2aa2085c3e905ae044416f40eb81ae323c3708c8a81af1b9c3718cde81ab17640c340bb81161f7205cc6db0b3d022e0fa808a811f0894075408b817602e404688d3011e012c045805d02fa3f2c28586e90e062b1a05dc0bb011d02e60478611137e2bd4047809f0171023e2aa808b811e022c025808d11a61a5c06a81210216048c1128825138a035c7e541218116023c4df810b83fe17aa06ac3630116023c34b812300960234469882514520894025915d06a23cd4769408f8116023446988250096023c08d8363024608945a8915d0c6d0286314879705d620c404a81b9257e02847ba8284811f022c3cb8095007e0f6c207833b19ea1e3492693c08117025402580170ec61e5c0c1821b007e)))) (q (q (ReplayFast.packedGroup 6 0xb5a015c02b1c021d043a18f3903462d949f98d72804f000c255800f098200e400384c7002a377c07280670f661ff43d8911b22aa19e400685b90eea1ddc3b78009089636c400a8ddf07da38e41468287207e1f1c0b58dd1040e366415c82e305262964a02822a800f000c2638d608007003400780150e7e017435e8679000635546a780271ab614fc343868d1ac635446ba88071006351c43580f10faa15ec6ae84ff000e38946a940279a9e00546aa87750eee1d04240851f09fe157416f8d4700c600f42b585730f8207b48a980db1aea0c146a84003801e00c429f8003096a36ac8c580990b72015c04540038e7e017400a86bd0cf21a3429f8027231602643d685b900ae00240018d7e804f00c439f805d0d7a19e434684b5004e36f46ba910f0f624f7a02ec05d1ac1020e6b0806b84d6355a013c0151aaa12d46eb40039af6201c001400d804e003c00687290ede1a1c3c6406380621d0406a8ab6801b005439f87411ac20174255865f092e018c461828704a21a54797800c80c736c401b80151bbe039425580670f6e221c3d987bf0eea1ddc3b786490ade018c035844b0b52178409181a3238213e46b981b11b4501ae32881691c0e16ec6cc40638eea1ddc3b78009089611446d880151bbe1ddc3a082df1ae60b0c01e84671585017629f87750eee1dbc01880f9231602642dc80570012112a013c7290ede009c3c7400d802a35846ef8db11bee381c70480e5006e0b9c0e78539001901166a380471ad1009e39587290ede009c043808901a21b544d840278a82003c00a8027007201146fe8d611bbe36c407280fb20de3cbc328857d095613fc03387b30f7e218401e8d731c16380421e8469002a1dd43bb876f0b52112c0db8c4b02e610e2022c73f098e1af201cc0eb1ab601146a740278e7e009c26686bc804f003c00a8d611bbe36c4072803720de3cbc32884ab1842019c27f851f0f6635cc3df803c801f02740074013875a0e7c031400f8e8200b4013839f075a003c1f680130eea1cbc3bb876f0e7e1d0401c810f0b1a2e3c1f78bdd1a5e02ac035403980261a6c29f8027073e0eb4041800f07da00e408e87750e5e1ddc3b7873f00ba024420e806300d60f3c0c580ab8e521dbc9e3878c80c71cfc513869d00c62ec2048c72b0e521a643ba87770e16260202ec091140a1a6c39587290e7e1d04089836f0d3228ec38588270db60172048ca050d361cac394873f0e821d0c0d1812506de278c35b869914761c2c41386d900b9020e12e8026801f009c12e802702de003a03dc5b90011003e01c8013001e281434d8dbd1b76036439587290105003e01c8013140a1a6c395872900f6364c041800f1b2501ee01c8013140a1a6c05584ab002a01ec6ea8d591be23a2c3d8911b221e024406cc5a90cf5024639587290cf21a647808dcb06064d7407d814d1be901ee0098a050d361cac394807b0107210c34c407b8072004c007c67b140a1cac39f853f01f6003c71286d1061e107433e85a91bfd00e60098a05015612ac013801504ba03ec0b9816f1a9235fc6bd8d770a7e03947458f170f62360c887800f1c4a362c1fd8d7c802702ac01387750eee1dbc263801302e6112a009c0ab098e358400a8ddf01ca197c01c84ab004e08943ba872b0e521cfc3a087430b52002403385b90f621ecc88790ff00f601b412e8dad1b861a6433c82e51e02020c1228dd1040e004c4f98f8f0d8a04ac6b98529101e024203dc0ab0956131c6b0865f007200546ef80e500ce1edc44387b310c21efc00485b90b5214fc013872b056e01ec6d68f29087638042348eef09fe35cc07882cd0afa1b54324811b0bc101ee3bb801512ca131c00485b90cbe35846ef80e50922036436281a302de36642dd80fb1c0e3cc40eb807b0fd103663bb801512ca03fc78240ab804e09dc01880ab01f23582055c0ab01a712cc01840ab804e09dc01880f91ab5009e0138de5013b016404c409b8f763a2a04cc741098245e2041c2e522024d2a01dc7290ede0be2013c027002a1dd43bb876f0e7e1d043a18dd31aae37bc174803900760a2c6f682110e2612dc75d82b71f1e19946b68153057614fc6e482ff0b52043c66f8ceb13aa260404f403b9aae131c50d4027802a1dd43bb876f0e86006c14586950422009c6b68dd31aae37b477a867b0f661efc2d481530cca0adc16d8eef1ece379a013c2110e863e3c07880831d021cac166822f01321b542f58e0a80371cfc26382f0802b006c00a80ab004e00c401d80d90a9a462c2598d5a804f005406c801b24fa10ec010802b0a9a462c26a8679111603f417e80270eea1ca439787770ede1d043a1827104f603d404e80d31d06286496a86ab02960b2484f8095013637940058dc91b5236740a980452115027613d8de90036005406c827b0a9a462c01d809d006103f605580fc807702ac01d40fd84ca098c6ab40d981b2006c39f800501fa09ec13f8dec81fb1cac07e81030d9e005400d888a820702ac1878d5704fa358207ec0d9003600543ba85c10205036605580d90e561ca407e8698820702ac00d873f0e82040a07ec72b002a006c44586cf01561dd439f874104ca096c6b18d611a9e0c3c07e86ab020712041aa8d5a81fb0c3c05580150036222c6ae873f0f5a32dc6ad8d530ce61b1c69e40ab803600c425a801b002a) (q (ReplayFast.packedGroup 6 0x300c25d84ab0e82120400180071b8200343ba84470f5a49647de8d711b5e19e4403400d800e000c00a873f0e82376c6aa8db7138e47cc3d8910f001a12ac25884bd1bae377c73b82ed0d7a369c6c6939a801b005400681731ba5003600180151bb635540038db7138e003c0138d7f003200340154027802a35ac8f987b30f7e45443ba87770e82068c0e088131f3a00cc07182b71bae13fc6ec8449236e0da43f08ddd00fa14c40b692111ba900663a0802d0031003e00a8d7f0e7e1d043a180bb001e009a015c73f0e861d04013c9e300431b8439f874106de3382007c0bb000600546ed8d55138e07d4007873f16b600546e981a3006a47cc3d990ff02de363c08081290b920022007c73f1a7e34b42ad8cb301521042006c5cd0011001e0038003002a1cfc3a1800d1bb6008470180490176009c007802b04520ae469f8dcf062240fc1cd8c3e805700540018007001a0084701802704ba1ddc015803905ad009e001800d1bd100861358de8801b0034009c2b70e7e035a006c02104d6004c00a8003001a271c00387770ede009c20d839b207e0b5c0158ddf1b62374401b82e308ba206c8a8806719f612ac8118dfc804f0084003802700730e7c81f4027804209ac0098015000600344e380070eee0b5c0158ddf1b62374401384ab01464744704814f1c01009e010826b002a001c3bb801305ae00ac6ef8dd105c600346d880370006271c394876f0fde011c3d886bf1d76455438a80271c12093c71c93c080571cfc05d8622804f0054394876f1bbe36c46e89219004e03cc35f8e09076a0c1c0628180804300540098007001a000c4e3828d01761cfc35e8da9002a374c2558021002a1c6c6e940218fde1eec43c80370e7e1d0c05f8d3f04523aec06186e70ac1004e00680070006005412e80131ba609741308ded017601041088015138e1c7401c82b7004200ac1668de31ada0b9c2d540398e7e34fc3ba87410e864e047c78de50a560c62015c28f0e861cfc024822507da103c8e78c00804309741308ded0e3a1cfc05d841d0cf61d0c024824f042208946e482e300420fb41c38d910e7e34fc32d83650eea1ddc93c8c0122ba4534411817b038a041485c81931a1605947b2852f0a62210403f40219b921cac394872f0eee1dbc39f83cd0726378c60083b71b3a26c43c781a10bf61b52009c211000e00ea006c00d04ba355a006c00700d6358405d873f002a35540018d5f0e3a34fc50e8743009203a43bb828d1a9e0084962822905be0b5c437903f1aba38e41bf852f1ab2352c17381cb02b9001e00680070006004c34686951c0638240158db104ba37b2015c71505d21d0401384ab096237f424087ad09fe26ec6b94027806e1c5417482c51d75004e0038082801b001c00a868d1bbd001e0068015000e09746e9400d801a00540038d550006376c25e86791b4e3a143dc8253115e009a006c015000e000c38b8dda800f000c00387130e3a1a5470240078cf2001c001800d04a612ac00980278d6a1ac43a0809f03ea045a009c8b10135003e6d7825d1bd100363a08031016a12f46fd91790d2a12043d680591c0a13fc6b8800d1b5d001e00187411abe1c740038031016a356c24087ad22f21a5427f8d4700b2358c6a7800d85d226ea003c0031abe1c7450280030eea1dbc39f8741092e125447e895303fe094406d4003802a1cfc3a0800f00061a6c013802b002635540108287000e1a5424b8d630e263f2c69f4007801e0054001869b004e00ac0098d5500420a1c29f84ab140a1cfc05d8d3f0e26358c183800d0f12320c003401380061a6c013802b001e005439f87430026369c6eb8673051a0a1c01c80490cf602ec1d680a68073281439f8741092e094463e80ec8027000c34d800f002a0a1c01384ab001e00ac01c80e50006019c3dc88af0e7e1d0400986790d2a125c01e87131b6637fc33986b301da15bc0fa8122807b125c33c84ab140a1cac3a0872d0d6a1ac4822825104a60c3c008809f0aea1b3c21590668027009c255800f005600e4001873f0176004c38982e9074e3aea009c00301761a6c013802b001e0054022803d0e7e34fc00a872b0eee1d043a182d715da4b140098dab1b660c6474085150da9011638c8002807b2f5c81f402b8982009e001869b001e0054395873f00620014143802b096600f4288851f004e1a54367403d897e356a015c0030d36003c00a873f050e0014018872b0ede14fc34a857b01e2009c367844f26f6222a013c0150eee0b7c39f830f0b1e004c19c40219a9e19cc6ad4013802a01f46b58d67057235a2006c3070a86000c34d800f002a1cac39487770ede1cfc3a0870d051a1afc016878f06f640fc12c82d70daa007c31181ad00fa35ac0228d66800f0c1c001869b001e0054395872f0eee1cfc3a0870d051a2f5c016903f083a0b5c1e686d50c46004c705807d1add000e003872b0a7a000c2a186cf0ad232ba003c021000e000c255800d001e005426384c11bbe36c401c80e500ce1ec43d9910f0f7e35d46e1802b1ba2011c35f8e81004e38243638e00805703ec7124027802a131c6ef922d273213fc01e8d728043001c00184ab001a003c00a87750eee1dbc33c84c70982197c6ef803901ca019c3d98861004e3ca42548e01004210ec015844b0b5211a427f85091ae603c48e581d50b12) (ReplayFast.packedGroup 6 0x1fc411a4019a692310a007c479201e01d42b888b90bcd002600484090211002601680310012003c3ff85d31725003e00480310bb62e8a004c017001200b400190c519ed002600b81f50005001675a80051d22003c002c019028e012c00c8b45000a30b43878d1b0012006c046869711a62fa4412832f0696089400a86e71941006e38780191a3600440e140198dc200640258005001230ac5a1801b17ce030400a81be80370024042809280331c3c00c86af00fd006611280810e1e203c3708b9b011a234c412915d17ce1a5c049401580a627b2009c39f0c221d6c41881ff18ae253419e8635055e036a004c0090e1e0ecc0094009805a012c0098009013e023403888d3002a048c11292b7104a22a4770834b023a1c8c1198d0e802b0024370801513ee315a00ac0250026002436d80071a450026088800913e2004c00a808d11b222b40118ced00fe001c68d8d1901421a0468b401599361b8c0e140098012000c04f8b9a8027004c00a8eb51a4a175c66781471a36027c0118cf30b9e01fa00ac0130dc201fc2ed8eb51a39004e1248d12801f1b84077400d8046046a005c001108d00263ce8005802e1c3a001c00506ca027c0018f14800b0d9404f8003000a308c00485d1186100261b28003013e001461185cd0b1a268409d800798ae19a4014801f03da07fc14183ab0196036a002c365013e000c52b8c3d0e9600142c6804b162a0cb409290e50bb21a8c01884971871001661e8615201e00c4357800b00962c52001c365013e1d2c3b18003009600b40028615000e1d9446e8857001202b4030800ba7b23bea004c74b06ca027c0018005000e1d94469802d009600244a38b3b0016054408e802d009620948fa89cb10661cec0be829f02b21744063400b813e41c459d400986ca027c09d8003000a001c40782250012340c6048be1062a2f2a004c0050006001c0168efb023a4212003c02d0cf21a6c3538007006100160168555015a048c11283650096000c04f8005101e28a2002c679140a1a8c1e08b05046e08bc2e884731a55000e001869b06ca04ec0028e550dfe1d5c0168661140a4fac77f824d001202b4500859118d20d0c1e583c527161e34833877100d1002677f8e55049a222c0168cd918ae419a002c365013e00b434d87631a6e00144408007a01e11e403b8cb480070d9404f813b0006203c1128123000e30245f983151205001e1b2813b101e08940918efb023a1d2c04f876511a6223441b802d27d60ebc77f8615051e1344820800717ce456c53a8be1043640f44bb40078dfe386c43d400386ca012c04f8b4f00061e942e885db009e2cea001c13b043604ba000c00100ee003400180010e561ca439f80070012003c0024009801a0004005817500061dd439587290eee1dbc22580090b72003c9de400b801a000c000872b0e52001c005800f84d21a62003c007001b00346f480030e521dbc837878a801b00c4256800d1bc9002e0068031000600543ba873f0e8200148e88e091bbe380c6fe85230e2a0d4a003c2810001000e00181770001000e00580070002003c6f68013000637a2009c0f71011003e0038031000200346f284af20b237a2006c0010e822a22003c0010e82001c6f4800b006200342578a891bc90036005873f05e237b2005c0770001001e00080070ade150c50c4007803600040038de5009a0262003c0d31bd9000e00082ed099627446f240018e521cfc3a0872d0016003c0b7800d0002171c00c4001801e05bc0b9800b00060004003801300f6002c00687410e7e006637080ec801b1d04016800c802700544e38d7b019a35dc3c480ce801b000c0fa800f001a002c0b9871b0042361a007c003001a002c38d8de88017002c00a80030002271c0078031001a001c00982870d72006401580671f063aec3dd8dc101860ba417188790ac237146da8f670a0636fa015c035006e05cc6bc401981760062009c01300560adc00180071b82002c13b80150002271c00780310e7e1d043a18173231235ec26787bb00124e1c43c85b909fe23f432485668057002c13b80070026000c6e080150002271c0078031001a1d040b991891af6133c3dd803500b2111c43c8ebb0912030c8f24013802a000c00089c7001e00341728013062e467c40d40198e7e0d5a005c73f002a000c00089c7001e0034003874100160b948c487b90f520c5c0168356800300046a481731aad000600c80011ab61cfc3a085a9004f00b46754019801a000c38d8d5e8003000c6af800d00021c740158d608003003400c8059004e351c01980071aa20b940018d5f01d2003c3a08317104221e401c822f000213fc2828e1d26d63572000c777002a009c00780031abe003407480191a8e016401980071aa20b9418b88190f7e208443c803905b64d7c04b8e890a5e00046b18d5d0cf23d9a01cc73f0e861d049c38ac715da13fc2eb856680670adc15d88a11aa5009e00c8f0f004e000c6af886f1aba14bc00c800d000e3544172800f0e821c749af84ff088e1f82015cd950031009e437801900b21d0c15b83c71b2a000c6af800d0e7e358438e830f026d0066003800f006200542618286801f003400380150e7e12ac0078d510032356c01382871a9e1af433c88070f5a351a013c4ab0e82003c00c8d5b088e496200cc003001e12b46af400f8006))) (q (ReplayFast.packedGroup 6 0x44025800d00360024001808d00be234a001c011002e006c001802a8013003400880170006007400a8008803b4a0c4b4401580460a8c1ed8017005a00440568003001a1dc493c8b0309d200547da8a9907da07e2004c009005a006c0088123046e08bc22b40098036002400e8cae8047006c65740098012023446988250022006c02580251451006e016801f0046006c117802d001e00c400685d313ce315a00dc01b005a272c00f800f004600c400685d3023633dc4f383f10859006e02d802c8023004400d803500661b7a00dc00d002200b495d801b1cd500ce019801b0eb60022019c1f5005a006c0198591001a33da019c011005a006c004803b00660fa497d85b6806b0fa40104033805a006c004803b002216dc00689290dca2832008c02d003600243ad8caf011a234c412804b0aaa00741f4801125f63a6c9cf803300de00dc1958a29069a04741844033803600b4657855500223a6c9cf83e925f600241f88617007a06340198da10c7e1dfc63b8115046e042a019c9ff09e64dac02a401b805a003c657802d00360fa497d800f03c9006e00d802c805f012c0478122805700340a2402582460fcc00688a6803f003c004401d8d2e002200cc6f1000900462c985950e6e02c408c400d8dce1b84016801d001a183c3cb8019003e0042006c01f001a2f44084800d003a1a5c657401f82aa007c006809f02460e0c046401f803a003401680ad07d200cc553401197a20036016801d00220034012801d046e00441f8801f006201c404688d3017208944e4846508b23b8408e882522ba00ac3708bdb1316276a015c0110d2e0072012c011003a1a5c00b80b9004a00b4008801d0046007c04688d3106e20943b183f1073e016c01a8039023a04c41a6832b1e7a00bc821802b09d500e602d839f07e22c3c0218c75005e410c0cf80390d7a01cc7d740438c2a46bc4fe87371ebd00d68b2811d008646bc4b187370069010e587802f15b6410c0ad819f02f61d6c759933a806b2c3c30a83791ebe27f40178adb033e057c0ce4025805a00741f4833107620a842db401f801e00b200ec0170dd2007c32481f50039007e01686e10aaa003c26c401d803a186c02583eb0042012c373809f0246089404688d3104a007437493851499007600e829b003e027c5748025024600a691180df18ad0096012801f013e1554589801f013e012c036800f04421292012c04b003e027c112808d11a600743748a9b14463b843708042803f007c00e829a803f07d4084813d0dbe0f7481792910b2a49e405e847f0aa900762d2802c8037003c2aa4015813e000c5b7400b819204e2000c36d00021e5c005801f0cc5002e0008095000a1e5c5478015006a002c5fc4015800228440038c428017002c2084001942234b400080250c160054007859301ba00c42e791dd1396205c68281070eb23a5400e84a2802b34b46708d3f0db234f437a922e8003005400080491885000600d80ed1a7e00040228a2e8037005400d8d05015a104200dc01b0062173c6964015800a34b40258b5517f2005454780291dae04746708615001e456c01885cf1a0900565fc800100962d5461f8a110346186420881ab0b42091c0548bb107da1d6c023801502f603b427880a50382058c2478adb02e60e32023c0a9034606ac09e880a800310440008a1100a2310a01ac04b008e2d52000c03500020db201ac04b16aa2fe41f08799000a00d4547836d0fe6011e670803f016d00d63cc801f06d90096012804f0c1a3d9469f8047188500963068a111a0a01e401287730822310c1b681910e0a1c1c0268980804b009401a404f88220db430681e71885013609e85c919c101260428662808f01140bd8c3f00962d541ae8411023e00540428bf8802b02a400a822522ba4134412828f109e496c16d40458dca2b8c02280470dea0d72023ca8f00962d540568ce1024a047c3ac800500520a8c070900307a21cec20a4045951e012c5aa8c3f0dca2b8c0568ce1024a0fb4210835d109e1bd44128005218600a42078bb080872a7c0928ac68083025400240018002232a01ec00120a500ee000815680730004235403780022c4201ac0011d5100ce00082c0805700045424021800221b200fc00120a900760008f4c80330004818400fa54e003c00c801d2552403c010401d8822000430a84790b5e160c0a8811d02860064954801f23ea0014007900f21360074019802b006e00d45b4875117c900de521875114f900d60bf803517322ea430f80e6806b1d442838c28806700143d28a3316322c2c57d8b3f015e0fbc30f8e34805700048fa8005003e4aa400c81510286047430a8479260e0d7c84d900f001e007401485af0b0600ac5b486db1cea2ffc32d82a1008500ae8fa8005003e4aa400c81510286047423c900f001e007401486150b5e160c197834d0dc2208c99a866d144e02ca014ca8f16aa4c5c5fc401988f2480439b8018804b0fa4208401fa552006e007900f003e006c010c017003b00740018562803f000423c815110da083c1ed911c803747d430a84790b5e1cec4e58151053e104200cc845235e001a007d00f0032046c23c9275001d006600c847900364d2430a93070b6e0fc4208401b8032003e30a8479260e0e7c0a887fb0282315c2d789cb001e092c1f88c07139e49dc032898d09ce) (q (ReplayFast.packedGroup 4 0x160068016800700b400180010dd200d4025803f006e009c01580050031000e01a804b00021ba401f8037004e00ac00280170006172400f400580421e5c0208029016e0092001c02b023e002c01a8013004e00bc00086db0022012c01b80030472125c2c3801d006615b432d8823109a0014531801a8017002c017802b023e238a005c04b006a0074015802700021b6c00880370016006c381884f0842006c1f686ad002a3b5c001400b805e002a00cc0170062009a001c003003100e675a803880771b8400f4039815a00aa018c5d5006100de05f80358dc20002002c74f13b9000e31d80048003000c000403380061072017c003246d00b6001836c8057000c2084029800606aa012c0032105008e0018a20803f000c685401d8006311200dc003152d005e0018d32802b000c600401380062eda008c0031f4900362e780308013310c001c009001a004400186df005a00a400f40118006012c0be802d001a007c112808d11a6209430a801100120d4408e80150026456c1cf833b10ba103c3ad815f0ee60bdc3c74013805a003400f80092446004a00ac02d001a007c02580030eb60622006c0030aa90026001802d0012007c2aa4009802e00b4004800f00620044001804b07d6008400185db0c79002604688d3104a000c008802e8007) (ReplayFast.packedGroup 0 0x3ad40008003007200ec000802d0006003c37080050012008c01680070005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37890 : (runProg 6 (evenMask 217) (s37890,get4 s37890 0) p37890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h76 h80 h84 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7650 u28 28),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z803 76) 80),Z4668,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1582,(R Z5584 u120 120),Z1582,Z1582⟩,⟨(R Z2345 u125 125),Z6666,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5036 u114 114),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1759 u114 114),(R Z5702 u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2634 u35 35),Z6887,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4100 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5329,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1925,(R Z5803 u114 114),Z1925,Z1925⟩,⟨Z2863,Z7047,Z2863,Z2863⟩⟩,⟨⟨Z611,Z4396,Z611,Z611⟩,⟨Z1376,(R Z5461 u120 120),Z1376,Z1376⟩,⟨(R Z2082 u120 120),(R Z6130 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3246 127),Z7281,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3551,(R Z7746 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4724 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5618,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6736,Z2403,Z2403⟩⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,⟨Z1056,(R Z5219 u120 120),Z1056,Z1056⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5729 u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2669,Z6911,Z2669,Z2669⟩⟩,⟨⟨Z450,Z4223,Z450,Z450⟩,⟨(R u84 Z1219 84),(R Z5357 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1965,(R Z5829 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2941 57),Z7112,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z651,(R Z4448 u114 114),Z651,Z651⟩,⟨(R u84 Z1429 84),(R Z5485 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R Z4963 u120 120),Z935,Z935⟩,⟨(R u1 Z1677 1),(R Z5644 u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u127 Z2443 127),Z6767,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1086 54),Z5266,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u99 Z1845 99),Z5754,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u54 Z2726 54),Z6957,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u76 Z481 76),Z4283,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),Z5390,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2012 71),(R Z5863 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7177,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z703,(R Z4543 u120 120),Z703,Z703⟩,⟨Z1474,(R Z5518 u120 120),Z1474,Z1474⟩,⟨(R u99 Z2232 99),Z6430,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3375,Z7391,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4996 u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1723,(R Z5674 u114 114),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6838,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5300 u114 114) u120 120),Z1129,Z1129⟩,⟨Z1897,(R Z5777 u114 114),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6991,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4339,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1339,Z5421,Z1339,Z1339⟩,⟨Z2053,Z6022,Z2053,Z2053⟩,⟨(R u121 Z3060 121),Z7230,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4595,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),(R Z5553 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6530,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7675,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4680 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1588 127),(R Z5592 u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2380 126),Z6710,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3732,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5042 u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1763 u114 114),Z5710,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,(R Z6891 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z415 65),Z4195,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5337 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,(R Z5811 u120 120),Z1931,Z1931⟩,⟨(R u127 Z2868 127),Z7054,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z625,(R Z4411 u120 120),Z625,Z625⟩,⟨Z1388,(R Z5467 u114 114),Z1388,Z1388⟩,⟨(R u57 Z2091 57),Z6162,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3257 127),(R Z7310 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7758 u28 28),(R u65 Z31 65)⟩,⟨Z882,Z4941,Z882,Z882⟩,⟨(R u80 Z1635 80),Z5623,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2426 u63 63),Z6743,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z293,Z3776,Z293,Z293⟩,⟨Z1064,Z5237,Z1064,Z1064⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5735 u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2677,Z6919,Z2677,Z2677⟩⟩,⟨⟨(R Z462 u12 12),(R Z4232 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1232 u120 120),(R Z5367 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z1975 u118 118),(R Z5839 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),Z7123,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4464,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5492,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u44 Z2151 44),(R Z6362 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3326,Z7347,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3612,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z4968,Z943,Z943⟩,⟨(R u65 Z1692 65),Z5656,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6773,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z320 71),Z3839,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨(R u99 Z1851 99),Z5759,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2757,Z6965,Z2757,Z2757⟩⟩,⟨⟨Z486,Z4296,Z486,Z486⟩,⟨Z1296,(R Z5397 u114 114),Z1296,Z1296⟩,⟨(R u71 Z2019 71),Z5958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7187,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4555,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5526 u114 114),Z1487,Z1487⟩,⟨(R u44 Z2243 44),(R Z6454 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3384,Z7510,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3661,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5009 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1734,(R Z5681 u114 114),Z1734,Z1734⟩,⟨(R u121 Z2551 121),(R Z6846 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4056,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5307 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1902,Z5784,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6996 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4348 u114 114),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1355,Z5429,Z1355,Z1355⟩,⟨Z2057,Z6054,Z2057,Z2057⟩,⟨(R Z3120 u108 108),Z7237,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4612 u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u126 Z1546 126),(R Z5563 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7594 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,Z7699,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4688 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1594 127),(R Z5605 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),Z6718,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z267,Z3739,Z267,Z267⟩,⟨Z1032,(R Z5048 u120 120),Z1032,Z1032⟩,⟨(R u99 Z1794 99),Z5715,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2655 99),Z6896,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u65 Z424 65),Z4207,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5342,Z1197,Z1197⟩,⟨Z1951,Z5819,Z1951,Z1951⟩,⟨Z2884,Z7060,Z2884,Z2884⟩⟩,⟨⟨Z632,Z4431,Z632,Z632⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨(R u121 Z2112 121),(R Z6194 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7321,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7782,Z35⟩,⟨(R u84 Z892 84),(R Z4949 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u80 Z1642 80),(R Z5632 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2431,Z6752,Z2431,Z2431⟩⟩,⟨⟨Z297,Z3800,Z297,Z297⟩,⟨Z1073,Z5248,Z1073,Z1073⟩,⟨Z1831,(R (R Z5740 u114 114) u120 120),Z1831,Z1831⟩,⟨(R Z2689 u20 20),Z6926,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u76 Z470 76),Z4248,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),Z5375,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1986 7),(R Z5847 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7139,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4492 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u76 Z1439 76),(R Z5497 u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2185 u108 108),Z6394,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3351,(R Z7356 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z4977,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5663,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u80 Z2489 80),Z6807,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 Z325 71),Z3858,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R Z5286 u114 114),Z1114,Z1114⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z6976,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4304 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5404 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z7210,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4561,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1497 u125 125),(R Z5539 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2248 44),Z6486,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,Z7533,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3689,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1008 84),(R Z5018 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1738,(R Z5690 u120 120),Z1738,Z1738⟩,⟨(R u54 Z2573 54),Z6861,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z364 71),Z4072,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5314,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1909,Z5792,Z1909,Z1909⟩,⟨Z2828,Z7022,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4371,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1362 u28 28),(R Z5440 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2069,Z6082,Z2069,Z2069⟩,⟨(R u126 Z3202 126),Z7246,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4628 u114 114),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1555,Z5570,Z1555,Z1555⟩,⟨Z2323,Z6570,Z2323,Z2323⟩,⟨Z3447,Z7618,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7722,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4712 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,(R Z5611 u114 114),Z1600,Z1600⟩,⟨(R u126 Z2394 126),Z6726,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z272,Z3753,Z272,Z272⟩,⟨Z1049,Z5197,Z1049,Z1049⟩,⟨(R u99 Z1802 99),(R Z5722 u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2661,Z6901,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z431 65),Z4215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5350,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1957,(R Z5824 u114 114),Z1957,Z1957⟩,⟨(R u54 Z2891 54),Z7089,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z646,Z4440,Z646,Z646⟩,⟨(R u76 Z1423 76),Z5479,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2121 121),Z6226,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7327,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,Z7810,(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z4955,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1654,(R Z5638 u114 114),Z1654,Z1654⟩,⟨Z2438,Z6759,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z305 7),Z3822,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨(R u44 Z1835 44),Z5745,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2702 84),Z6947,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z477 76),Z4263,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),Z5383,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),(R Z5855 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7162,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z690 80),Z4523,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1464,Z5509,Z1464,Z1464⟩,⟨Z2189,(R Z6410 u28 28),Z2189,Z2189⟩,⟨Z3357,Z7376,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u67 67),(R Z4988 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1712,Z5668,Z1712,Z1712⟩,⟨(R Z2501 u108 108),Z6823,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3862,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R Z5295 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1885,Z5772,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6984,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z519,Z4320,Z519,Z519⟩,⟨Z1331,Z5410,Z1331,Z1331⟩,⟨Z2042,Z5994,Z2042,Z2042⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7221,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4568 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),(R Z5545 u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2256 44),Z6510,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3417,(R Z7568 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z194,Z3696,Z194,Z194⟩,⟨(R u84 Z1012 84),Z5025,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1749,(R (R Z5695 u114 114) u120 120),Z1749,Z1749⟩,⟨Z2613,Z6873,Z2613,Z2613⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4084,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1161 71),(R Z5324 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1920,Z5798,Z1920,Z1920⟩,⟨(R Z2849 u63 63),Z7040,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4383,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1369,(R Z5448 u114 114),Z1369,Z1369⟩,⟨Z2078,Z6114,Z2078,Z2078⟩,⟨(R u126 Z3209 126),Z7266,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4644,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1577 u63 63),(R Z5575 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2334,Z6606,Z2334,Z2334⟩,⟨Z3456,Z7637,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7654,(R u1 Z4 1)⟩,⟨(R u80 Z804 80),(R Z4675 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u127 Z1583 127),Z5588,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2346 u125 125),Z6682,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5037,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,Z5703,Z1760,Z1760⟩,⟨Z2635,Z6888,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),Z4104,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5330,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1927 54),(R (R Z5804 u114 114) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2864,Z7048,Z2864,Z2864⟩⟩,⟨⟨Z615,(R Z4399 u114 114),Z615,Z615⟩,⟨Z1378,Z5462,Z1378,Z1378⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R u127 Z3247 127),Z7282,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5619 u114 114),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2412,Z6737,Z2412,Z2412⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨Z1058,Z5224,Z1058,Z1058⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5730,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2671,Z6912,Z2671,Z2671⟩⟩,⟨⟨Z457,Z4227,Z457,Z457⟩,⟨(R u84 Z1220 84),(R Z5360 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1971 u118 118),(R Z5832 u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2946 57),Z7113,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z652,Z4455,Z652,Z652⟩,⟨(R u76 Z1430 76),(R Z5488 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2131,Z6286,Z2131,Z2131⟩,⟨Z3319,Z7338,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z4964,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1678 1),(R Z5647 u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u127 Z2444 127),Z6768,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5268,Z1088,Z1088⟩,⟨(R u99 Z1847 99),(R Z5755 u114 114),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u54 Z2729 54),Z6958,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u76 Z482 76),Z4284,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),(R Z5391 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2013 71),(R Z5866 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z705,(R Z4544 u120 120),Z705,Z705⟩,⟨Z1475,Z5519,Z1475,Z1475⟩,⟨(R u99 Z2233 99),Z6442,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R u84 Z1001 84),(R Z4999 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1724,Z5676,Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z6840 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5301 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1898,(R Z5780 u120 120),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6992 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4340,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1340,(R Z5425 u114 114),Z1340,Z1340⟩,⟨Z2054,Z6026,Z2054,Z2054⟩,⟨Z3071,Z7232,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z751 71),Z4596,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1542 126),(R Z5556 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,(R Z6534 u28 28),Z2295,Z2295⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7676,(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R (R Z4683 u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1589 127),(R Z5595 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2382 126),Z6713,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u84 Z1021 84),(R Z5043 u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1764 u114 114),(R Z5711 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u99 Z2647 99),Z6892,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u65 Z418 65),Z4196,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z5338,Z1177,Z1177⟩,⟨(R u54 Z1934 54),(R Z5814 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2869 127),Z7055,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z628,(R Z4412 u120 120),Z628,Z628⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨(R u57 Z2095 57),Z6166,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7314,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7761 u28 28),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z4942,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1637,(R Z5626 u114 114),Z1637,Z1637⟩,⟨Z2428,Z6747,Z2428,Z2428⟩⟩,⟨⟨Z294,Z3784,Z294,Z294⟩,⟨Z1067,(R Z5241 u114 114),Z1067,Z1067⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2678,Z6920,Z2678,Z2678⟩⟩,⟨⟨(R Z464 u12 12),Z4240,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,(R Z5370 u120 120),Z1235,Z1235⟩,⟨(R Z1976 u118 118),(R (R Z5840 u114 114) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2951 121),Z7127,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4473,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z5494 u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6370,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,Z7348,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z4972,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1694 65),(R Z5657 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u44 Z2459 44),Z6774,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 Z321 71),Z3840,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,Z5278,Z1107,Z1107⟩,⟨(R u99 Z1854 99),Z5761,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2758,Z6966,Z2758,Z2758⟩⟩,⟨⟨Z491,Z4300,Z491,Z491⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5400 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5962,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3022 57),Z7203,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4556,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,(R Z5529 u120 120),Z1490,Z1490⟩,⟨(R u44 Z2244 44),Z6458,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3385,Z7520,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3663,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1005 84),Z5012,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1735,(R Z5684 u120 120),Z1735,Z1735⟩,⟨(R u54 Z2561 54),Z6850,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z361 71),Z4067,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5308,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1903,(R Z5786 u120 120),Z1903,Z1903⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6999 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4355,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2058,Z6058,Z2058,Z2058⟩,⟨(R Z3121 u108 108),Z7240,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4616,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1547,Z5564,Z1547,Z1547⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6558 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R Z7595 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,Z7706,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4699 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1595 127),Z5608,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),Z6719,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z268,Z3741,Z268,Z268⟩,⟨Z1044,Z5049,Z1044,Z1044⟩,⟨(R u99 Z1796 99),Z5718,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2656 99),Z6898,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u65 Z427 65),Z4208,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1198,Z5345,Z1198,Z1198⟩,⟨Z1952,(R Z5820 u120 120),Z1952,Z1952⟩,⟨Z2885,Z7062,Z2885,Z2885⟩⟩,⟨⟨Z635,Z4432,Z635,Z635⟩,⟨Z1393,(R Z5475 u114 114),Z1393,Z1393⟩,⟨(R u121 Z2115 121),Z6198,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7322 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7784,(R u1 Z36 1)⟩,⟨Z895,Z4950,Z895,Z895⟩,⟨(R u80 Z1646 80),Z5634,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u127 Z2433 127),Z6753,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3818,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1074,(R Z5252 u114 114),Z1074,Z1074⟩,⟨(R u44 Z1832 44),(R Z5741 u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2690 u20 20),Z6927,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z472,Z4255,Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5376 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1987 7),(R Z5850 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7146,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z681 80),(R Z4504 u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5500 u120 120),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2186 u108 108),Z6398,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3352,(R Z7357 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z4979,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5664,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2490 80),(R Z6808 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,(R Z5289 u120 120),Z1116,Z1116⟩,⟨Z1873,(R Z5768 u114 114),Z1873,Z1873⟩,⟨(R (R Z2769 u118 118) u125 125),Z6977,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4308,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1316,(R (R Z5405 u114 114) u120 120),Z1316,Z1316⟩,⟨Z2033,Z5982,Z2033,Z2033⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7215,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4563,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1498 u125 125),Z5540,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2250 44),(R Z6494 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3412,Z7540,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3690,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1009 84),Z5019,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1739,Z5691,Z1739,Z1739⟩,⟨Z2576,Z6869,Z2576,Z2576⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4076,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1148 7),Z5317,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1911,(R Z5793 u120 120),Z1911,Z1911⟩,⟨Z2831,Z7025,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4376,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1363 u28 28),Z5444,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,Z6094,Z2071,Z2071⟩,⟨(R u126 Z3203 126),Z7247,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4632,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1556,(R Z5572 u114 114),Z1556,Z1556⟩,⟨Z2325,Z6578,Z2325,Z2325⟩,⟨Z3451,Z7620,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7735 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4716,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨Z2396,Z6730,Z2396,Z2396⟩⟩,⟨⟨Z285,Z3754,Z285,Z285⟩,⟨Z1051,Z5198,Z1051,Z1051⟩,⟨(R u99 Z1803 99),(R Z5726 u114 114),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2666,Z6904,Z2666,Z2666⟩⟩,⟨⟨Z436,Z4216,Z436,Z436⟩,⟨(R u84 Z1209 84),Z5353,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1959,(R (R Z5825 u114 114) u120 120),Z1959,Z1959⟩,⟨(R u54 Z2894 54),(R Z7097 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z647,Z4443,Z647,Z647⟩,⟨(R u84 Z1425 84),(R Z5482 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2123 121),Z6230,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3302 126),Z7331,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z7836,(R u1 Z40 1)⟩,⟨Z907,Z4956,Z907,Z907⟩,⟨Z1659,(R Z5639 u114 114),Z1659,Z1659⟩,⟨(R u127 Z2439 127),Z6763,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5259,Z1079,Z1079⟩,⟨(R u44 Z1836 44),(R Z5747 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2712 84),Z6948,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u76 Z478 76),Z4271,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5384 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1998 u35 35),(R (R Z5857 u114 114) u120 120),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u121 Z2963 121),Z7166,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z692 80),Z4524,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5510,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2196 44),Z6414,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3627,Z87,Z87⟩,⟨(R u84 Z997 84),Z4989,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1713,(R Z5669 u120 120),Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z6824,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3863,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1126 u118 118),Z5296,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1893,(R Z5774 u114 114),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6986,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u76 Z522 76),Z4327,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1336,(R Z5412 u120 120),Z1336,Z1336⟩,⟨Z2044,Z5998,Z2044,Z2044⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7222,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4572,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),(R Z5548 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2259 44),Z6514,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3420,Z7572,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5026 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1751,(R Z5696 u114 114),Z1751,Z1751⟩,⟨Z2617,Z6876,Z2617,Z2617⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4091,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1163 71),Z5325,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1921,(R Z5799 u120 120),Z1921,Z1921⟩,⟨(R Z2850 u63 63),Z7041,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z599,Z4384,Z599,Z599⟩,⟨Z1372,(R Z5451 u120 120),Z1372,Z1372⟩,⟨(R Z2079 u120 120),Z6118,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7267,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4651 u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1579 u63 63),(R Z5578 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,Z6610,Z2336,Z2336⟩,⟨Z3458,Z7641,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z7661,(R u1 Z5 1)⟩,⟨(R u80 Z808 80),(R Z4676 u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1584,Z5590,Z1584,Z1584⟩,⟨(R Z2347 u125 125),Z6686,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3727,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5039 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1761 u114 114),(R Z5705 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u99 Z2642 99),Z6889,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5333,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1928,(R Z5805 u114 114),Z1928,Z1928⟩,⟨(R u127 Z2865 127),Z7051,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z620,(R Z4400 u114 114),Z620,Z620⟩,⟨Z1379,Z5464,Z1379,Z1379⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3255 127),Z7286,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7756 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R Z4934 u120 120),Z864,Z864⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5621,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2422 u63 63),Z6740,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z291,Z3763,Z291,Z291⟩,⟨Z1060,(R Z5229 u114 114),Z1060,Z1060⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5732 u114 114),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2672,Z6916,Z2672,Z2672⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨Z1222,Z5361,Z1222,Z1222⟩,⟨(R Z1973 u118 118),(R Z5835 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z7117,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4456,Z657,Z657⟩,⟨(R u84 Z1431 84),Z5489,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨Z3321,Z7342,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z4966,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1680 u35 35),(R Z5650 u120 120),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u127 Z2446 127),(R Z6769 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1089 54),(R Z5271 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u99 Z1848 99),Z5757,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2732,Z6960,Z2732,Z2732⟩⟩,⟨⟨Z483,(R Z4291 u114 114),Z483,Z483⟩,⟨Z1282,(R Z5394 u120 120),Z1282,Z1282⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5869 u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3018,Z7182,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),Z4548,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5522,Z1484,Z1484⟩,⟨(R u99 Z2235 99),Z6446,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3380,Z7495,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3637,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),Z5000,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1726,(R Z5677 u120 120),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6842 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3881,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5304 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6993 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z535,Z4344,Z535,Z535⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨Z2055,Z6030,Z2055,Z2055⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7233,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4599 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u126 Z1544 126),Z5557,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2310,(R Z6538 u28 28),Z2310,Z2310⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,Z7677,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R Z4684 u114 114) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1590,Z5596,Z1590,Z1590⟩,⟨(R u126 Z2384 126),Z6714,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z263,Z3735,Z263,Z263⟩,⟨(R u84 Z1022 84),(R (R Z5044 u114 114) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1792 99),Z5713,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2649 99),Z6893,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u65 Z421 65),Z4199,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5340,Z1182,Z1182⟩,⟨Z1937,(R Z5817 u114 114),Z1937,Z1937⟩,⟨(R Z2874 u120 120),Z7056,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z629,Z4416,Z629,Z629⟩,⟨Z1390,(R Z5470 u120 120),Z1390,Z1390⟩,⟨(R u57 Z2100 57),Z6178,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7319,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R Z7768 u28 28),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4945,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u80 Z1638 80),(R Z5629 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2429,Z6748,Z2429,Z2429⟩⟩,⟨⟨Z295,Z3789,Z295,Z295⟩,⟨Z1070,(R Z5244 u120 120),Z1070,Z1070⟩,⟨(R u44 Z1829 44),(R Z5738 u114 114),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2680,Z6921,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z467 76),(R Z4243 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),Z5373,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,(R Z5841 u114 114),Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7128 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4476,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5495 u114 114),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2171,Z6378,Z2171,Z2171⟩,⟨Z3339,Z7352,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z4973 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1695 65),(R Z5660 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6778,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3841,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5279 u114 114),Z1108,Z1108⟩,⟨Z1856,(R Z5762 u114 114),Z1856,Z1856⟩,⟨Z2761,Z6971,Z2761,Z2761⟩⟩,⟨⟨Z493,(R Z4301 u120 120),Z493,Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5401,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5966,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3032 57),Z7204,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4559,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),(R Z5536 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2245 44),Z6462,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3386,(R Z7522 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3665,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1006 84),Z5014,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1736,(R Z5687 u114 114),Z1736,Z1736⟩,⟨(R u54 Z2567 54),Z6857,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4068,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1143 7),(R Z5310 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1905,(R Z5790 u114 114),Z1905,Z1905⟩,⟨Z2825,Z7003,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4360 u120 120),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2061,(R Z6062 u28 28),Z2061,Z2061⟩,⟨(R Z3123 u108 108),Z7242,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4624,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1553,(R Z5566 u114 114),Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6562 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,Z7718,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4700 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1597 127),Z5609,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z269,Z3750,Z269,Z269⟩,⟨Z1046,(R Z5051 u120 120),Z1046,Z1046⟩,⟨(R u99 Z1797 99),(R Z5719 u114 114),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2658 99),Z6899,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z428 65),Z4211,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5346 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨Z2888,Z7063,Z2888,Z2888⟩⟩,⟨⟨Z641,Z4435,Z641,Z641⟩,⟨Z1421,Z5476,Z1421,Z1421⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7324,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7785,(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z4952,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u80 Z1649 80),(R Z5635 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u127 Z2435 127),Z6756,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z303 7),Z3820,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1075,(R Z5255 u120 120),Z1075,Z1075⟩,⟨(R u44 Z1833 44),Z5743,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2691 u20 20),Z6930,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z473,Z4256,Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5379 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),(R Z5853 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7158,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z687,Z4515,Z687,Z687⟩,⟨Z1447,(R Z5503 u120 120),Z1447,Z1447⟩,⟨Z2187,Z6402,Z2187,Z2187⟩,⟨Z3353,(R Z7360 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z4984,Z958,Z958⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),Z6812,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 Z330 71),Z3860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R Z5292 u114 114),Z1119,Z1119⟩,⟨Z1876,Z5770,Z1876,Z1876⟩,⟨(R (R Z2770 u118 118) u125 125),Z6980,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z4315,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1317,(R Z5406 u114 114),Z1317,Z1317⟩,⟨Z2036,Z5986,Z2036,Z2036⟩,⟨(R u121 Z3047 121),Z7216,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4564,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1499 u125 125),Z5542,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2253 44),Z6498,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3413,Z7552,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3691,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1010 84),Z5022,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1740,(R Z5693 u114 114),Z1740,Z1740⟩,⟨(R u54 Z2579 54),Z6871,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5320,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1914,Z5794,Z1914,Z1914⟩,⟨(R Z2847 u63 63),Z7026,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z586 76),Z4379,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1364 u28 28),Z5446,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2074,Z6098,Z2074,Z2074⟩,⟨(R u126 Z3205 126),(R Z7251 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4636,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1558,(R Z5573 u114 114),Z1558,Z1558⟩,⟨Z2330,Z6590,Z2330,Z2330⟩,⟨Z3452,Z7621,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4721 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5614 u120 120),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2401,Z6731,Z2401,Z2401⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1053,(R Z5202 u114 114),Z1053,Z1053⟩,⟨(R u99 Z1805 99),Z5727,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2667,Z6905,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4219,Z440,Z440⟩,⟨Z1210,Z5355,Z1210,Z1210⟩,⟨Z1961,(R Z5826 u114 114),Z1961,Z1961⟩,⟨Z2897,Z7101,Z2897,Z2897⟩⟩,⟨⟨Z649,Z4444,Z649,Z649⟩,⟨(R u76 Z1426 76),Z5483,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2125 121),(R Z6254 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3303 126),Z7332,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u114 114),Z4959,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1666 1),(R (R Z5640 u114 114) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z6765,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z308 7),Z3824,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u54 Z1080 54),(R Z5262 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1837,Z5748,Z1837,Z1837⟩,⟨(R (R Z2713 u114 114) u120 120),Z6950,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u76 Z479 76),Z4275,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R Z5387 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2007 71),(R Z5858 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7175,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4532 u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5511,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2226 99),Z6418,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3372,Z7387,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3629,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z4992,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1715,Z5670,Z1715,Z1715⟩,⟨(R u57 Z2518 57),Z6833,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨(R Z1127 u118 118),(R Z5298 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1894,(R Z5775 u114 114),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6987,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4332,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1337,Z5413,Z1337,Z1337⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨(R u121 Z3058 121),Z7226,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4580 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),Z5549,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6522,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3710,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1014 84),Z5027,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1753,(R Z5699 u120 120),Z1753,Z1753⟩,⟨Z2620,Z6884,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),Z4096,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5327,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1923,Z5800,Z1923,Z1923⟩,⟨(R Z2851 u63 63),Z7042,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z602,Z4387,Z602,Z602⟩,⟨Z1373,Z5452,Z1373,Z1373⟩,⟨(R Z2080 u120 120),Z6122,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z3242 127),Z7271,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4652 u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1580,(R Z5581 u120 120),Z1580,Z1580⟩,⟨(R Z2342 u125 125),Z6622,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3489,(R Z7643 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,Z7673,(R u1 Z6 1)⟩,⟨Z811,(R Z4679 u114 114),Z811,Z811⟩,⟨(R u127 Z1586 127),Z5591,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2377 126),Z6702,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3729,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1019 84),Z5040,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1762 u114 114),Z5708,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u99 Z2645 99),Z6890,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u1 Z405 1),Z4191,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),(R Z5334 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1930 54),(R Z5808 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2866 127),Z7052,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z621,Z4407,Z621,Z621⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3256 127),Z7309,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7757 u28 28),(R u65 Z30 65)⟩,⟨Z873,Z4940,Z873,Z873⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5622 u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6742,Z2423,Z2423⟩⟩,⟨⟨Z292,Z3764,Z292,Z292⟩,⟨Z1062,(R Z5232 u120 120),Z1062,Z1062⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5734,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2674,Z6918,Z2674,Z2674⟩⟩,⟨⟨(R Z461 u12 12),(R Z4231 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),Z5365,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1974 u118 118),(R Z5838 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7122,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4459 u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u76 Z1432 76),(R Z5491 u120 120),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u44 Z2140 44),Z6358,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3325,(R Z7343 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z4967,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5653,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2449,Z6771,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5274 u120 120),Z1103,Z1103⟩,⟨(R u99 Z1850 99),(R Z5758 u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2735,(R Z6961 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z484,(R Z4292 u114 114),Z484,Z484⟩,⟨Z1288,Z5395,Z1288,Z1288⟩,⟨(R u71 Z2018 71),Z5954,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7183,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4553,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5525,Z1485,Z1485⟩,⟨(R Z2238 u108 108),Z6450,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3641,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1003 84),(R Z5006 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1729,Z5678,Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R Z6843 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z5305,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1900,(R Z5783 u120 120),Z1900,Z1900⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6995 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4347 u114 114),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1352,(R Z5428 u120 120),Z1352,Z1352⟩,⟨Z2056,Z6046,Z2056,Z2056⟩,⟨(R Z3118 u108 108),Z7236,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4600 u114 114),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u126 Z1545 126),(R Z5560 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R Z7691 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z4687 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 Z1592 127),(R Z5602 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),Z6715,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z266,Z3737,Z266,Z266⟩,⟨Z1023,(R Z5045 u114 114),Z1023,Z1023⟩,⟨(R u99 Z1793 99),(R Z5714 u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2651 99),Z6895,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u65 Z422 65),Z4203,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,Z5341,Z1196,Z1196⟩,⟨(R u54 Z1940 54),Z5818,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u54 Z2882 54),Z7057,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z631,Z4428,Z631,Z631⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨(R u57 Z2102 57),Z6190,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7320,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3574,Z7770,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z891 84),(R Z4946 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u80 Z1640 80),Z5630,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u127 Z2430 127),Z6750,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z296,Z3799,Z296,Z296⟩,⟨Z1072,Z5245,Z1072,Z1072⟩,⟨Z1830,(R Z5739 u114 114),Z1830,Z1830⟩,⟨Z2683,(R Z6922 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u76 Z469 76),(R Z4244 u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),Z5374,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1981 7),(R Z5844 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7131 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 Z679 80),Z4484,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1438 84),(R (R Z5496 u114 114) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2183 u108 108),Z6382,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3341,(R Z7353 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z4976 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5661,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u80 Z2484 80),Z6800,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u71 Z324 71),Z3854,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5282 u120 120),Z1110,Z1110⟩,⟨(R Z1870 u108 108),(R Z5765 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6972 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z505,(R Z4303 u120 120),Z505,Z505⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5403 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7209,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4560,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),Z5538,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2247 44),Z6474,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,(R Z7525 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3684,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1007 84),(R Z5015 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1737,Z5689,Z1737,Z1737⟩,⟨(R u54 Z2572 54),Z6858,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5313,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1908,Z5791,Z1908,Z1908⟩,⟨Z2826,Z7010,Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4364,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1361,(R Z5437 u114 114),Z1361,Z1361⟩,⟨Z2067,Z6066,Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z7243,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4627 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1554,(R Z5569 u120 120),Z1554,Z1554⟩,⟨(R Z2321 u61 61),(R Z6566 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7720,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4711 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1598 127),Z5610,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2393 126),Z6725,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z270,Z3752,Z270,Z270⟩,⟨Z1047,(R Z5054 u120 120),Z1047,Z1047⟩,⟨(R u99 Z1799 99),Z5721,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2659 99),Z6900,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z430 65),Z4212,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5349 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1955,(R Z5823 u114 114),Z1955,Z1955⟩,⟨(R u54 Z2890 54),Z7067,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z644,Z4439,Z644,Z644⟩,⟨(R u84 Z1422 84),(R Z5478 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2119 121),Z6214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7326,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7786,(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z4954,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u80 Z1652 80),Z5636,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u127 Z2437 127),Z6758,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3821,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨Z1834,(R Z5744 u120 120),Z1834,Z1834⟩,⟨(R u84 Z2701 84),Z6931,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z476,Z4259,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R (R Z5854 u114 114) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7160,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4516,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1461,(R Z5506 u120 120),Z1461,Z1461⟩,⟨(R Z2188 u108 108),Z6406,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3355,Z7364,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R Z4985 u114 114),Z961,Z961⟩,⟨(R u65 Z1704 65),(R Z5666 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2500 80),Z6818,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),Z5294,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1879,(R Z5771 u120 120),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z6981,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4319,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1322,(R Z5409 u120 120),Z1322,Z1322⟩,⟨Z2041,(R Z5990 u28 28),Z2041,Z2041⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7217 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4567 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1530 126),Z5544,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2254 44),Z6502,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3415,Z7555,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3694,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1011 84),(R Z5023 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1743,(R Z5694 u114 114),Z1743,Z1743⟩,⟨(R Z2584 u58 58),Z6872,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5321 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1919,(R Z5796 u114 114),Z1919,Z1919⟩,⟨Z2848,Z7039,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4380,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1365 u28 28),Z5447,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2077 u120 120),Z6102,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),Z7259,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4640 u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1565,(R (R Z5574 u114 114) u120 120),Z1565,Z1565⟩,⟨Z2332,Z6594,Z2332,Z2332⟩,⟨Z3454,Z7622,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7743 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4723 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6732,Z2402,Z2402⟩⟩,⟨⟨Z288,Z3757,Z288,Z288⟩,⟨Z1054,(R Z5205 u120 120),Z1054,Z1054⟩,⟨(R u99 Z1808 99),Z5728,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2668,Z6906,Z2668,Z2668⟩⟩,⟨⟨Z446,Z4220,Z446,Z446⟩,⟨(R u84 Z1213 84),Z5356,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1963,Z5828,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z7107,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z650,(R Z4447 u114 114),Z650,Z650⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5484,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2126 121),Z6262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7335,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3606,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z4960 u114 114),Z917,Z917⟩,⟨(R u1 Z1668 1),(R Z5641 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 Z2441 127),Z6766,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5265 u120 120),Z1082,Z1082⟩,⟨(R u44 Z1838 44),(R Z5750 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2719,Z6953,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z480 76),Z4279,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),Z5388,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5860 u114 114) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7176,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z696,Z4540,Z696,Z696⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5515 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u99 Z2230 99),Z6426,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3373,Z7390,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z4995,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1717,Z5673,Z1717,Z1717⟩,⟨(R u57 Z2521 57),Z6834,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u118 118),(R Z5299 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1895,(R (R Z5776 u114 114) u120 120),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6990,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4335,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1338,(R Z5415 u120 120),Z1338,Z1338⟩,⟨Z2052,Z6010,Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z7227,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4584,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),Z5552,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6526,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3424,Z7582,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5033 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1756,Z5700,Z1756,Z1756⟩,⟨Z2626,Z6885,Z2626,Z2626⟩⟩,⟨⟨Z387,(R Z4099 u114 114),Z387,Z387⟩,⟨(R u71 Z1167 71),Z5328,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1924,(R Z5802 u114 114),Z1924,Z1924⟩,⟨(R u127 Z2862 127),Z7045,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z609,Z4391,Z609,Z609⟩,⟨Z1375,(R Z5458 u114 114),Z1375,Z1375⟩,⟨(R Z2081 u120 120),Z6126,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3245 127),Z7278,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z4664 u120 120),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1581,Z5582,Z1581,Z1581⟩,⟨(R Z2344 u125 125),Z6626,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3491,(R Z7646 u28 28),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37890 ok37890)
