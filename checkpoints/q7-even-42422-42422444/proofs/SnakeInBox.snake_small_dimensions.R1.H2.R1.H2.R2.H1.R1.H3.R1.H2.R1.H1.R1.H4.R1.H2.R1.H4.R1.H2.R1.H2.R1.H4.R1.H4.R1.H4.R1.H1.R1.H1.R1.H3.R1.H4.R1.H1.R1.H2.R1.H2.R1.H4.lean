import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s28208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 810742496564248620) (lf 12148056197) (lf 12148056197)) (node (lf 5973286981) (lf 1080981565829988436) (lf 5973286981) (lf 5973286981)) (node (lf 1062978719843958954) (lf 855785095410728998) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 1116992771199516683) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 900818887158333492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1974417) (lf 8855491123045232099428) (lf 1974417) (lf 1974417)) (lf 8121147447)) (node (node (lf 46732801187861) (lf 1026906483658555416) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 9150548930943806783542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 1103489672657010736) (lf 136903762043081) (lf 136903762043081)) (lf 3326217)) (node (node (lf 2214846491) (lf 8486276978811053899804) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1026926274868314176) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 7453376393276635529224) (lf 15369789635) (lf 15369789635)) (lf 3211583))) (node (node (node (lf 1204363) (lf 5637341195) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 7896107278036934131756) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 1117018059967332436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503521126143398363182) (lf 972881985465417790) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647199) (lf 109956800512007) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 8634040095779488186420) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1103500665089097736) (lf 14698569875) (lf 14698569875)) (lf 1153058410315284696)) (node (node (lf 14362591378) (lf 1116991671687872536) (lf 14362591378) (lf 14362591378)) (node (lf 12819292339) (lf 9150639002936354357302) (lf 12819292339) (lf 12819292339)) (node (lf 999919527894007962) (lf 1103500669518282826) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326229)) (node (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 7969660049559096819724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 1035913685531148316) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 9150566939844758159404) (lf 101166882275464) (lf 101166882275464)) (node (lf 1941701) (lf 8634103164865969160278) (lf 1941701) (lf 1941701)) (lf 8855513644349823500462)) (node (node (lf 2214731789) (lf 126450682986507) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 9150611980239078457396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577667287) (lf 1103486372243030036) (lf 16577667287) (lf 16577667287)) (lf 140753999085790)) (node (node (lf 87421711769747) (lf 1035937872303685656) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629402) (lf 125351037141050) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 828747002958528520) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 864779649745649808) (lf 8633977032190565351452) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490495683) (lf 1117002666804412488) (lf 13490495683) (lf 13490495683)) (node (lf 1071983720075411622) (lf 828747003763834900) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178841))) (node (node (node (lf 1122313) (lf 98961684070411) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8486322028001467220020) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 9150621008329054142554) (lf 14966972619) (lf 14966972619)) (lf 2007267)) (node (node (lf 1812111379) (lf 1035953267949748324) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8043681236124437119030) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 1103490771363348516) (lf 66526426882073) (lf 66526426882073)) (lf 3195139)) (node (node (lf 88521223397525) (lf 1035947767908483096) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575607) (lf 1117018059967332410) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018337) (lf 6494019600652427411464) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 12013887651) (lf 8412697168098940895260) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 8855446071655795523656) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621361843396968520) (lf 828752501724708890) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3391851)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 7379517379178834346028) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1035947767908483156) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 972878685722574886) (lf 1941739) (lf 1941739))) (node (node (lf 9887580933094851559428) (lf 5637619723) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 8412616116499787612212) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 9150639029324633423974) (lf 16175079569) (lf 16175079569)) (lf 2040055)) (node (node (lf 99516339626117) (lf 900814488306286616) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 8855419040162426601526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354476007638) (lf 134703329247300) (lf 136354476007638) (lf 136354476007638)) (lf 3260685)) (node (node (lf 6375596059) (lf 8043591149838238384156) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 1116998268757901376) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 8191264170624869285896) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 1597587) (lf 131948911722507) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 8486403088396713525292) (lf 11208532105) (lf 11208532105)) (node (lf 13893198019) (lf 1080992560946430036) (lf 13893198019) (lf 13893198019)) (node (lf 132507192090831) (lf 1071965575314260038) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302673) (lf 1026930672914726923) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8486484157588052852788) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 1103475376589717516) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410180837560)) (node (node (lf 18143619751945) (lf 1080963973643681816) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 1008911876090232890) (lf 12416639157) (lf 12416639157)) (node (lf 794709) (lf 6051162634893771505672) (lf 794709) (lf 794709)) (lf 3244315)) (node (node (lf 53330676293661) (lf 1008892084880883740) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 9150611986836148224064) (lf 14161600707) (lf 14161600707)) (node (lf 7449927719) (lf 6272586616372495335436) (lf 7449927719) (lf 7449927719)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 8855446056262632734764) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 9150621006130030886998) (lf 1695823) (lf 1695823)) (lf 141303419363505)) (node (node (lf 3288604689) (lf 136348770959444) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 8855491096656953032756) (lf 16174686383) (lf 16174686383)) (node (lf 16577650887) (lf 1103512760522489876) (lf 16577650887) (lf 16577650887)) (lf 135255903944894)) (node (node (lf 711654513434574986) (lf 119852807913496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559213) (lf 1026938369496236090) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162911) (lf 6272613635771236352008) (lf 123710025162911) (lf 123710025162911)) (lf 3162411)) (node (node (lf 1008911880453079184) (lf 981870486714220572) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495621) (lf 8486466154184659615816) (lf 13490495621) (lf 13490495621)) (node (lf 7584145509) (lf 7969714097152671875092) (lf 7584145509) (lf 7584145509)) (lf 3162463))) (node (node (node (lf 9740205143286557491204) (lf 1026919680415924276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 98961684119604) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8634103170363527299168) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 14161191059) (lf 1053968763756265483) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 1103512761596231716) (lf 66526426865737) (lf 66526426865737)) (lf 3285391)) (node (node (lf 103914386186389) (lf 1080987063388209176) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292319) (lf 1117024657037197370) (lf 12819292319) (lf 12819292319)) (node (lf 15101321377) (lf 8191120055436793167880) (lf 15101321377) (lf 15101321377)) (lf 3473717)) (node (node (lf 55528894275619) (lf 8412724189696705167388) (lf 55528894275619) (lf 55528894275619)) (node (lf 963883583378350274) (lf 8855464086054305038408) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 61030076604459) (lf 828753601639006240) (lf 61030076604459) (lf 61030076604459)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 900814488306401324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 1026943867054456916) (lf 13490512009) (lf 13490512009)) (node (lf 16175177901) (lf 7969786166841337839658) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537246853) (lf 126453166161978) (lf 10537246853) (lf 10537246853)) (node (lf 7449485359) (lf 9150485879449511854132) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1103463281693196296) (lf 6107603027) (lf 6107603027)) (lf 2023655)) (node (node (lf 98966046916740) (lf 1116987273641295896) (lf 98966046916740) (lf 98966046916740)) (node (lf 1396180759832092722) (lf 8634085132875273601078) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 6107521051) (lf 134706147819630) (lf 6107521051) (lf 6107521051)) (lf 3244303)) (node (node (lf 12819112095) (lf 8855247889082935050268) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 8412697187890150195264) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 6124985642184786214924) (lf 1876069) (lf 1876069)) (lf 3473729))) (node (node (node (lf 872488965) (lf 810733698323546123) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 1008900880974118956) (lf 12416589989) (lf 12416589989)) (node (lf 15772246211) (lf 8412697199984778100822) (lf 15772246211) (lf 15772246211)) (lf 16175194287)) (node (node (lf 1433739) (lf 1117002668079775816) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 8412724202890844700724) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1103492968776024076) (lf 52232775721031) (lf 52232775721031)) (lf 2007277)) (node (node (lf 1261056276323049492) (lf 131948912001048) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 16711622839) (lf 981894675969933370) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001999) (lf 8190984947447971807240) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 87046200935750735069642768) (lf 8486367050803601473564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 9150666030031676768320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 7453223273088327909388) (lf 131407143526567) (lf 131407143526567)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 1080958476085461003) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 9150611975841031946284) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837104)) (node (node (lf 1187981) (lf 1026940568519524363) (lf 1187981) (lf 1187981)) (node (lf 16174686381) (lf 981884780365168694) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603593) (lf 1103489671583268896) (lf 48934106603593) (lf 48934106603593)) (lf 2105537)) (node (node (lf 1286173) (lf 131948912214040) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1080983764853276730) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 6493992579054663139336) (lf 14967070935) (lf 14967070935)) (lf 3375405)) (node (node (lf 2885984291) (lf 1053928081825890332) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 7584145481) (lf 7969759133148945661972) (lf 7584145481) (lf 7584145481)) (lf 3514795))) (node (node (node (lf 109960827576452) (lf 1080962874132037643) (lf 109960827576452) (lf 109960827576452)) (node (lf 1351106279510409228) (lf 1080962874132086836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101190345) (lf 8855473106447699329120) (lf 15101190345) (lf 15101190345)) (lf 1728691)) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1026920777310175286) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 1103500667102363686) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 103914654638221) (lf 1117018059967332376) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909216) (lf 882806691161735176) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424567)) (node (node (lf 11611185315) (lf 9150593952646429409308) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575865442498) (lf 9150620998433449492552) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1630361895557480490) (lf 828753601907441700) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 85763786211339) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 864785692092792876) (lf 15503515811) (lf 15503515811)) (node (lf 119310502109321) (lf 1117015860944044116) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 8781532978078582079530) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 136348770959418) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 1035926877187506228) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 134702523547656) (lf 14698602707) (lf 14698602707)) (lf 16577781943)) (node (node (lf 14429708435) (lf 1026919677798285336) (lf 14429708435) (lf 14429708435)) (node (lf 105015777091751) (lf 8855464076158700388406) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244874) (lf 1103500669115629636) (lf 122060489244874) (lf 122060489244874)) (lf 3178773)) (node (node (lf 14966579355) (lf 8043600157037493141532) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8412724209487914467392) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7010429357724455305228) (lf 125909316706469) (lf 125909316706469)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 85771235786780) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1080958476085788716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663173) (lf 8412724221582542372950) (lf 1663173) (lf 1663173)) (lf 16040943823)) (node (node (lf 1695919) (lf 123154631229524) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 9150593965840568942644) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384979) (lf 1103472078591655956) (lf 14564384979) (lf 14564384979)) (lf 17248936159)) (node (node (lf 85231410240267290920763402) (lf 963880277192015896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1080973869248479290) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 6051225685288554807304) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 106113677893777) (lf 8043681221830785957916) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 1026930672914825288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 7305676342096147333132) (lf 131407143297191) (lf 131407143297191)) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 819754091852234763) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 9150666019036560490540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695943) (lf 8486529214475047567450) (lf 1695943) (lf 1695943)) (lf 811059)) (node (node (lf 11879587985) (lf 1117012562409111563) (lf 11879587985) (lf 11879587985)) (node (lf 16174817457) (lf 8043645207327418089526) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1103478676735262756) (lf 66526963769431) (lf 66526963769431)) (lf 17248952545)) (node (node (lf 15944730714125) (lf 1035945568885194776) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1080987063388209210) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038159) (lf 6494001586253917896712) (lf 14967038159) (lf 14967038159)) (lf 3178801)) (node (node (lf 11476967587) (lf 8265105201110486532124) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9150566955237920948296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121000009) (lf 7969849205141493235732) (lf 8121000009) (lf 8121000009)) (lf 3178857))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8265006135112823734324) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974473) (lf 9150666047623862812768) (lf 1974473) (lf 1974473)) (lf 2007221)) (node (node (lf 29139004497941) (lf 1117024658312331376) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856916) (lf 1116992771199762486) (lf 169328347856916) (lf 169328347856916)) (node (lf 103971162662587912732344344) (lf 1103489672254357546) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211529)) (node (node (lf 846764701413228684) (lf 1117024657037197336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421873) (lf 8855337980866691924032) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 999900281473581064) (lf 7181492323) (lf 7181492323)) (lf 3391803)) (node (node (lf 125906229436579) (lf 8855473069064303984668) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 981902372551442516) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7453277329477995986980) (lf 129207851638955) (lf 129207851638955)) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 8264952087519248678956) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 1117010363385823316) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 882806693175001126) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 1116992772475125814) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 7896107282434980642868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16175079625) (lf 9150639028225121796196) (lf 16175079625) (lf 16175079625)) (lf 7986798679)) (node (node (lf 46732801122309) (lf 1035913683047514136) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759956) (lf 8265123229802647207990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 1103490772168654896) (lf 136904298930377) (lf 136904298930377)) (lf 3178765)) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 1035933474257272896) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603)) (lf 3244351))) (node (node (node (lf 1335435) (lf 119856096296984) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 8043681230626878980140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 1053968763756265556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503516619794991923246) (lf 891820490707484740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 109960491597896) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 8855401024664405458996) (lf 12819243183) (lf 12819243183)) (node (lf 5704933397) (lf 1103512759717183496) (lf 5704933397) (lf 5704933397)) (lf 1153058410315284664)) (node (node (lf 14362787986) (lf 900819985864507416) (lf 14362787986) (lf 14362787986)) (node (lf 12819292327) (lf 9150666024534118629430) (lf 12819292327) (lf 12819292327)) (node (lf 794715) (lf 1103512765085892696) (lf 794715) (lf 794715)) (lf 3408153)) (node (node (lf 18143888220177) (lf 900805692213379100) (lf 18143888220177) (lf 18143888220177)) (node (lf 14161584323) (lf 8486529200181396406336) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 8191020978444014092300) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 1080949681804935196) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 8412724198492798189612) (lf 101166882259080) (lf 101166882259080)) (node (lf 1613965) (lf 8855464093750886432854) (lf 1613965) (lf 1613965)) (lf 1974385)) (node (node (lf 3288473613) (lf 128649974677515) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 8634112153373526245428) (lf 11879702701) (lf 11879702701)) (node (lf 14967038163) (lf 1103489670777962516) (lf 14967038163) (lf 14967038163)) (lf 140753999085758)) (node (node (lf 120407194837147) (lf 1080973869248479256) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814563866) (lf 126450682986554) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 7305604282303086018568) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 1008894837821505680) (lf 8855337961075482624028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 8043744296414825070664) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 7969687075554907602964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277145))) (node (node (node (lf 9739988966106397196292) (lf 981883680853491723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8633895980591412068404) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 9150639022727563657306) (lf 16040714443) (lf 16040714443)) (lf 2007251)) (node (node (lf 1220755) (lf 1080989262411497483) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 8265042165009354391606) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1103492970386636836) (lf 53332287332425) (lf 53332287332425)) (lf 3219847)) (node (node (lf 88521223397517) (lf 1117012562409111576) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1080990361923141690) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 828755799051681800) (lf 15101321433) (lf 15101321433)) (lf 3375413)) (node (node (lf 15235113123) (lf 8486484144393913319452) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 9150593976835685220424) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068073544) (lf 828753601236353050) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3441003)))) (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 819749695819005996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 1053962166686400596) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726061) (lf 999900283486847014) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 119852807700491) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 8486403092794760036404) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069697294480) (lf 9150666050922397696102) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16712130791)) (node (node (lf 810733704834072708) (lf 94563637493784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 134703463465030) (lf 136354006221000) (lf 136354006221000)) (lf 3293453)) (node (node (lf 6375858207) (lf 8264952078723155656732) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 8043744292016778559552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442819) (lf 5682263784414951669772) (lf 15772442819) (lf 15772442819)) (lf 3375425))) (node (node (node (lf 1597603) (lf 136347495104523) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 8855337969871575646252) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 1117021358502264916) (lf 14698537163) (lf 14698537163)) (node (lf 132507192090799) (lf 972888582535184458) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433745) (lf 1026930675532202056) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8634058110177997701172) (lf 16040452267) (lf 16040452267)) (node (lf 5704818709) (lf 1103478675124649996) (lf 5704818709) (lf 5704818709)) (lf 2105589)) (node (node (lf 48930482233365) (lf 1116992771199516696) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297269) (lf 1026926274868150330) (lf 136901614297269) (lf 136901614297269)) (node (lf 794653) (lf 6272523563778688778248) (lf 794653) (lf 794653)) (lf 3277083)) (node (node (lf 35736342700049) (lf 864776895999770652) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235342531) (lf 8855473088855513284672) (lf 15235342531) (lf 15235342531)) (node (lf 6912794663) (lf 828747003226963980) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 94561892663307) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150639020528540401750) (lf 5302214727) (lf 5302214727)) (lf 16175194289)) (node (node (lf 9731940489) (lf 981902375839809622) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 9150639001836842729524) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571270) (lf 134702523695130) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 981871590655615114) (lf 123151745450008) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559197) (lf 1080981565829988410) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 7010483398720960593928) (lf 15101321423) (lf 15101321423)) (lf 3195179)) (node (node (lf 1008911880453062800) (lf 1008892084881096732) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 8634040106774604464200) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016421) (lf 828753600833699860) (lf 8121016421) (lf 8121016421)) (lf 3211615))) (node (node (node (lf 9740205143287027277830) (lf 1035926879670681652) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351106279510458404) (lf 1008905279020417076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695945) (lf 8855464099248444571744) (lf 1695945) (lf 1695945)) (lf 2023603)) (node (node (lf 1269907) (lf 1053968765970890854) (lf 1269907) (lf 1269907)) (node (lf 12148170915) (lf 9150485880549023481910) (lf 12148170915) (lf 12148170915)) (node (lf 48933972287513) (lf 134702523793446) (lf 48933972287513) (lf 48933972287513)) (lf 3318163)) (node (node (lf 103914386186381) (lf 1117015860944044056) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144030826654) (lf 900825484228100160) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821465) (lf 8781415865796572561416) (lf 17248821465) (lf 17248821465)) (lf 3522869)) (node (node (lf 55528894341157) (lf 8486511165991677591580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278210) (lf 9150611991234194735176) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1630363545429098570) (lf 828755800662294560) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 94563637608492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125705) (lf 1035951066443415636) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941733) (lf 8781442906086034505770) (lf 1941733) (lf 1941733))) (node (node (lf 11610988677) (lf 131948912001035) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 981883680853753908) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1103472077786349576) (lf 6107619411) (lf 6107619411)) (lf 2023639)) (node (node (lf 810733704834072708) (lf 900818886352863256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1396180759362289702) (lf 8855446061760190873654) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909840411) (lf 1103500668712976446) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 14966595743) (lf 9150395794262824747036) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 8486484164185122619456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806309) (lf 6272559594774731063308) (lf 6778806309) (lf 6778806309)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 85765799510027) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 1026915279752036396) (lf 11879620745) (lf 11879620745)) (node (lf 15772377291) (lf 8486484176279750525014) (lf 15772377291) (lf 15772377291)) (lf 16040943847)) (node (node (lf 1695883) (lf 117653516222475) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8486511179185817124916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856315822162) (lf 1103500665357533196) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2007229)) (node (node (lf 1261056276323049480) (lf 105558753935384) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12953526453) (lf 1008916274136809530) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938767) (lf 8781280757807751200776) (lf 52232909938767) (lf 52232909938767)) (lf 3211553)) (node (node (lf 106113677910173) (lf 8855301932278463594524) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 963880277192114248) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 828753600296828940) (lf 127008828350631) (lf 127008828350631)) (lf 3260747))) (node (node (node (lf 11074183301) (lf 1080958477897957420) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 8855473077860397006892) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8634085152666482901082) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 10805715081) (lf 1026940571136852058) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 1008906378532044854) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1103500666699710496) (lf 66526426882133) (lf 66526426882133)) (lf 17249018097)) (node (node (lf 18143888236565) (lf 136347495596056) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044384964764) (lf 1117012562409111610) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122610245099679) (lf 8191093033839028895752) (lf 122610245099679) (lf 122610245099679)) (lf 3440941)) (node (node (lf 2886000675) (lf 1080949679992766492) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 8412697192288196706376) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121016393) (lf 882806691967041556) (lf 8121016393) (lf 8121016393)) (lf 3424613))) (node (node (node (lf 1138699) (lf 1080962875944468532) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 7379562419573154644020) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174932169) (lf 9150621011627589025888) (lf 16174932169) (lf 16174932169)) (lf 1108019663920054450)) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 14161240211) (lf 14161240211)) (node (lf 819754100241744018) (lf 1035927976699134006) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526963769369) (lf 1103512761730449446) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 103914386137229) (lf 1080990361923141656) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 8412616123096857378880) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 891813890416492552) (lf 1859683) (lf 1859683)) (lf 3506487)) (node (node (lf 12148056227) (lf 8486529180390187106332) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 8855491107652069310536) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 6494019616045590200356) (lf 131407411962059) (lf 131407411962059)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 94560952975371) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8265006130714777223212) (lf 12282355879) (lf 12282355879)) (node (lf 14564270217) (lf 1035953265466703956) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 8781541985277836836906) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 105558753935371) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1053941275965423668) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 14429905043) (lf 1035926877187244056) (lf 14429905043) (lf 14429905043)) (node (lf 12819308727) (lf 9150611981338590085174) (lf 12819308727) (lf 12819308727)) (node (lf 122060489244826) (lf 1103512763743715396) (lf 122060489244826) (lf 122060489244826)) (lf 3195157)) (node (node (lf 1564831) (lf 8264961085922410414108) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 8486511185782886891584) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 1116987273641623596) (lf 101166882275492) (lf 101166882275492)) (node (lf 1941707) (lf 8486511197877514797142) (lf 1941707) (lf 1941707)) (lf 16040943791)) (node (node (lf 927837191354318986) (lf 125351037140999) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 62126769446929) (lf 8486529193584326639668) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610110881991) (lf 1103473178103300116) (lf 122610110881991) (lf 122610110881991)) (lf 16577847519)) (node (node (lf 85232590831888008332066826) (lf 981894675969933336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120780468) (lf 1117002666804314170) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12913153249393488019486) (lf 6125012661583527231496) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227941)) (node (node (lf 123705863938193) (lf 8265042150715703230492) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115941660810297348) (lf 1035937872303784008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 8781415867995595816972) (lf 135805189808295) (lf 135805189808295)) (lf 3359063))) (node (node (node (lf 73735) (lf 864790088797028363) (lf 73735) (lf 73735)) (node (lf 1053937981860438154) (lf 7379517383576880857140) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1827023) (lf 8855464095949909688410) (lf 1827023) (lf 1827023)) (lf 679987)) (node (node (lf 1319057) (lf 1117012563684425818) (lf 1319057) (lf 1319057)) (node (lf 16174686353) (lf 8265006136212335362102) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 134702523777060) (lf 53332287348761) (lf 53332287348761)) (lf 17248952513)) (node (node (lf 1946378261) (lf 1080981565829988376) (lf 1946378261) (lf 1946378261)) (node (lf 11732412989545260630046) (lf 1117015860944044090) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967038111) (lf 828753600028393480) (lf 14967038111) (lf 14967038111)) (lf 3211569)) (node (node (lf 12013838499) (lf 8412679153700431380508) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8412724213885960978504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098313) (lf 7969885233938512265236) (lf 8121098313) (lf 8121098313)) (lf 3309929))) (node (node (node (lf 614411) (lf 100061195714571) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8412580087702768582708) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646737) (lf 8634112179761805312100) (lf 1646737) (lf 1646737)) (lf 2023543)) (node (node (lf 46731190542357) (lf 900805692213133336) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 8043744286519220420662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103972048106303450790821912) (lf 1103490771766001706) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227913)) (node (node (lf 846763051944411276) (lf 774704903452196892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421857) (lf 9150485886046581620800) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459523) (lf 1071957875511640072) (lf 7181459523) (lf 7181459523)) (lf 3440955)) (node (node (lf 12148121765) (lf 9150620974244193681436) (lf 12148121765) (lf 12148121765)) (node (lf 5973286983) (lf 1008923970718318676) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458690250) (lf 828755801064947750) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 4899512329) (lf 1008926169741606996) (lf 4899512329) (lf 4899512329)) (node (lf 16175177963) (lf 891813892429758502) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 105557411708939) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8043681235024925491252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101141137) (lf 9150666049822886068324) (lf 15101141137) (lf 15101141137)) (lf 7986798647)) (node (node (lf 83418980732527781374738436) (lf 1080949679992307736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 8412697182392592056374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 1103492971191943216) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195149)) (node (node (lf 6375612447) (lf 7379508363183486566428) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1053947873035190336) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619)) (lf 3277119))) (node (node (node (lf 1597579) (lf 125351036649483) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 8265042159511796252716) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519692063694858) (lf 1080990361923141716) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192090855) (lf 972885284000301124) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 963880280748900424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8265123228703135580212) (lf 16040468655) (lf 16040468655)) (node (lf 5973385285) (lf 1103463281961631756) (lf 5973385285) (lf 5973385285)) (lf 9445854497302812229816)) (node (node (lf 14362787998) (lf 100061195714584) (lf 14362787998) (lf 14362787998)) (node (lf 9076653869361651925158) (lf 900825483422728250) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745557) (lf 5460866824533992112136) (lf 745557) (lf 745557)) (lf 3490073)) (node (node (lf 35736342732825) (lf 85767544586268) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235326147) (lf 8634103152771341254720) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8781316788803793485836) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 1116978477548142603) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8486511174787770613804) (lf 1400875) (lf 1400875)) (node (lf 1941645) (lf 9150611998930776129622) (lf 1941645) (lf 1941645)) (lf 7584210993)) (node (node (lf 2214731785) (lf 131950724382804) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8855473082258443518004) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 1103490770289606676) (lf 14430134471) (lf 14430134471)) (lf 140753998954686)) (node (node (lf 120407060603027) (lf 1117002666804314136) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 131948912214074) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195679) (lf 7453178234893030866952) (lf 123710025195679) (lf 123710025195679)) (lf 3309863)) (node (node (lf 1008911880453079196) (lf 9150485866255372320796) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369543875) (lf 8265105225299742343240) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720617126) (lf 6272613642368306118676) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473755))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020367883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 8855256909476329340980) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 9150666044325327929434) (lf 14966972615) (lf 14966972615)) (lf 2007219)) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8412616117599299239990) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 103914654638235) (lf 1026943867054456856) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575583) (lf 1117019159478976570) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 7305676339897124077576) (lf 123710025179297) (lf 123710025179297)) (lf 3391797)) (node (node (lf 8338730055520019054755) (lf 8855419025868775440412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8486529204579442917448) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361844068057160) (lf 828755800259641370) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1080983764853276756) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 1071957877524906022) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 125351036928011) (lf 10537279629) (lf 10537279629)) (node (lf 3288719399) (lf 8633977045384704884788) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 9150666053121420951658) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 85771907383428) (lf 1008900880973791256) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396149973036711974) (lf 8412724203990356328502) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 136354476007624) (lf 134703731900490) (lf 136354476007624) (lf 136354476007624)) (lf 3162383)) (node (node (lf 10805829787) (lf 8412526031313100505116) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 8265105220901695832128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772442787) (lf 5903624713299868942348) (lf 15772442787) (lf 15772442787)) (lf 3408193))) (node (node (node (lf 873787397950750852) (lf 136348770959384) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879637129) (lf 9150485875051465343020) (lf 11879637129) (lf 11879637129)) (node (lf 15772278987) (lf 1117024657037197396) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 7969885260326791331908) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695889) (lf 1035937874786959432) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8855419039062914973748) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 134702523580428) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2105581)) (node (node (lf 48929945329673) (lf 5637619736) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526455) (lf 109956800512058) (lf 12953526455) (lf 12953526455)) (node (lf 696349) (lf 6493884492663606050824) (lf 696349) (lf 696349)) (lf 3293467)) (node (node (lf 53330676293657) (lf 8043645193033766928412) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 9150620994035402981440) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 6272613637970259607564) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 94563637493771) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8486529189186280128556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 9150666042126304673878) (lf 6375989323) (lf 6375989323)) (lf 16175177905)) (node (node (lf 10805715085) (lf 1035945568885194763) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 9150666023434607001652) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 1103489671180615706) (lf 1777753) (lf 1777753)) (lf 2105585)) (node (node (lf 981870491076804746) (lf 125351037141016) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058221) (lf 1008926169741606970) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 7969714090555602108424) (lf 15101321375) (lf 15101321375)) (lf 3244331)) (node (node (lf 1335331) (lf 1026906483659014172) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 8855401035659521736776) (lf 15369543813) (lf 15369543813)) (node (lf 6913040457) (lf 7969741118750436147220) (lf 6913040457) (lf 6913040457)) (lf 3277151))) (node (node (node (lf 13490004101) (lf 1053941275965161479) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510458380) (lf 1026919677798334516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1843407) (lf 9150612004428334268512) (lf 1843407) (lf 1843407)) (lf 1859795)) (node (node (lf 1466515) (lf 1080990363735162982) (lf 1466515) (lf 1466515)) (node (lf 12148170899) (lf 981884780365381686) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 1103489671985922086) (lf 66526426865689) (lf 66526426865689)) (lf 3449251)) (node (node (lf 88521223348365) (lf 1035953265466703896) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 7896107289032050409536) (lf 1581121) (lf 1581121)) (node (lf 15101272225) (lf 8191147077034557440008) (lf 15101272225) (lf 15101272225)) (lf 3359031)) (node (node (lf 55528894275589) (lf 8634085118581622439964) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575462789314) (lf 8634112164368642523208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1630363545429098538) (lf 7305676353091263610912) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 1008900880973905964) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 1053965465221333076) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 891813892698193962) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611119757) (lf 131950724382778) (lf 11611119757) (lf 11611119757)) (node (lf 4228243499) (lf 1008905279020630068) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 1103475376321282056) (lf 5839151171) (lf 5839151171)) (lf 2023607)) (node (node (lf 98966516703364) (lf 98961684070424) (lf 98966516703364) (lf 98966516703364)) (node (lf 1396180759832092710) (lf 9150593966940080570422) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12765570287405265141786) (lf 1103490773510832196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293455)) (node (node (lf 1302683) (lf 7379517370382741323804) (lf 1302683) (lf 1302683)) (node (lf 9445602263833815416992) (lf 8855419045659984740416) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778560549) (lf 6493920523659648335884) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 900805696709787676) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 1035922479140995116) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 8855419057754612645974) (lf 129207314768067) (lf 129207314768067)) (lf 131407411994831)) (node (node (lf 1433759) (lf 117657073008724) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8634085131775761973300) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1103512759985618956) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1941693)) (node (node (lf 1269787) (lf 981890277923356696) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 1026930672914726970) (lf 136902151184565) (lf 136902151184565)) (node (lf 105784551419033653416149022) (lf 828743704423596040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321)) (node (node (lf 123705863954589) (lf 900805693018800156) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 981894675970031688) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 7453232280287582666764) (lf 135805726941383) (lf 135805726941383)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1116987273641295883) (lf 13221666949) (lf 13221666949)) (node (lf 129204361715875) (lf 9150620983040286703660) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449862223) (lf 8855446081551400173658) (lf 7449862223) (lf 7449862223)) (lf 974899)) (node (node (lf 11879456905) (lf 1035947767908483083) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 1116992771199549494) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 1103473179177041956) (lf 48934106603545) (lf 48934106603545)) (lf 17249018081)) (node (node (lf 18143888236557) (lf 1008923970718318616) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1026943867054456890) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 8781388844198808289288) (lf 14967070927) (lf 14967070927)) (lf 3457325)) (node (node (lf 6644129827) (lf 1116978477548601372) (lf 6644129827) (lf 6644129827)) (node (lf 98530627489893313900199942) (lf 8486484168583169130568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098341) (lf 891813891221798932) (lf 8121098341) (lf 8121098341)) (lf 3457381))) (node (node (node (lf 106507) (lf 1116991671687872523) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 864790090139303988) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079631) (lf 8855491120846208843872) (lf 16175079631) (lf 16175079631)) (lf 2040053)) (node (node (lf 1220629) (lf 1117021358502264843) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1053942375477051446) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 1103478677137915946) (lf 66526426767385) (lf 66526426767385)) (lf 3383707)) (node (node (lf 720662262378037388) (lf 1117019159478976536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 8486403099391829803072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 909828288926007304) (lf 6913040483) (lf 6913040483)) (lf 3522871)) (node (node (lf 15369281699) (lf 8855464061865049227292) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 9150639012831959007304) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 828755800930730020) (lf 131407411962027) (lf 131407411962027)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3892510731) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 8412580083304722071596) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 1053967664244621396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503521126143666995246) (lf 8781559999676346351658) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 647185) (lf 1026926274868150283) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 1080962874132299828) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1103490769484300296) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 14429905055) (lf 1053941275965161496) (lf 14429905055) (lf 14429905055)) (node (lf 12416639143) (lf 8855473083357955145782) (lf 12416639143) (lf 12416639143)) (node (lf 122060489179290) (lf 1103500669249847366) (lf 122060489179290) (lf 122060489179290)) (lf 3227925)) (node (node (lf 1826975) (lf 8486322014807327686684) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 8634085138372831739968) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 7305577262904345001996) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 1008892087766876188) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 8412679162496524402732) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663117) (lf 8855446079352376918102) (lf 1663117) (lf 1663117)) (lf 16040911055)) (node (node (lf 1187857) (lf 125351037141003) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8634103146174271488052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054551) (lf 1103478675661520916) (lf 14967054551) (lf 14967054551)) (lf 16577847487)) (node (node (lf 85232590957989897477251082) (lf 1008916274136809496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 119852807913530) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 6272586614173472079880) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407)) (node (node (lf 123708011454621) (lf 8412616103305648078876) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 1053952271081701448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846534) (lf 7453376395475658784780) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408215))) (node (node (node (lf 319495) (lf 900818886352863243) (lf 319495) (lf 319495)) (node (lf 1053936882281627786) (lf 819754093865517108) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1958095) (lf 9150612001129799385178) (lf 1958095) (lf 1958095)) (lf 1666396739890462770)) (node (node (lf 1450129) (lf 1035951066443415563) (lf 1450129) (lf 1450129)) (node (lf 132504104607889) (lf 900819986669961270) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 1103486373316771876) (lf 66526426882121) (lf 66526426882121)) (lf 17248821441)) (node (node (lf 18143888187405) (lf 1117010363385823256) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 1035953265466703930) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265145767599913156766) (lf 7453232278088559411208) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244337)) (node (node (lf 15235063971) (lf 8855401011470265925660) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 8486511190180933402696) (lf 113812943986883) (lf 113812943986883)) (node (lf 1621361844068073572) (lf 6272613645666841002010) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3342697))) (node (node (node (lf 1155211) (lf 1026920777309929483) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 8633941016587685855284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974497) (lf 8855473108646722584676) (lf 1974497) (lf 1974497)) (lf 8121147495)) (node (node (lf 29138736029701) (lf 85767544340504) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 8486466144289054965814) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622509769) (lf 1103500667370799146) (lf 123709622509769) (lf 123709622509769)) (lf 3260681)) (node (node (lf 846764701413179532) (lf 8043555121041219354652) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389089) (lf 981890277923520576) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 7305766411889671651336) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 11611185285) (lf 9150666010240467468316) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1026938369496236116) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458690218) (lf 8781415882289246978086) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286921) (lf 1026940568519524436) (lf 5973286921) (lf 5973286921)) (node (lf 15906726117) (lf 909828290939273254) (lf 15906726117) (lf 15906726117))) (node (node (lf 80999653353768227677749252) (lf 109960491499578) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 8265042163909842763828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174882961) (lf 8855491124144743727206) (lf 16174882961) (lf 16174882961)) (lf 7986667575)) (node (node (lf 99516339626131) (lf 1116978477548142616) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 8486484158687564480566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 1103500667773452336) (lf 123159866687688) (lf 123159866687688)) (lf 3244301)) (node (node (lf 4228112411) (lf 810733700471226396) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1080969471202066496) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363)) (lf 3309887))) (node (node (node (lf 1335443) (lf 128649974185995) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 8412616112101741101100) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 1117019159478976596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 972886383511928902) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187979) (lf 981894679258415176) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8412697181293080428596) (lf 11745452199) (lf 11745452199)) (node (lf 5973385237) (lf 1103472078054785036) (lf 5973385237) (lf 5973385237)) (lf 1121531563521802424)) (node (node (lf 117659959279762) (lf 1035927976698888216) (lf 117659959279762) (lf 117659959279762)) (node (lf 106115288719541) (lf 105558753935418) (lf 106115288719541) (lf 106115288719541)) (node (lf 745501) (lf 5682227753418909384712) (lf 745501) (lf 745501)) (lf 3195163)) (node (node (lf 53328528777233) (lf 981870486714007580) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 8855464081656258527296) (lf 13624729795) (lf 13624729795)) (node (lf 7449927751) (lf 6125012663782550487052) (lf 7449927751) (lf 7449927751)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 1116978478823964700) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 8634085127377715462188) (lf 58827831877675) (lf 58827831877675)) (node (lf 129755929673868) (lf 8855473100950141190230) (lf 129755929673868) (lf 129755929673868)) (lf 202317723713584)) (node (node (lf 3288473609) (lf 136347495596043) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 9150620987438333214772) (lf 12953460911) (lf 12953460911)) (node (lf 14967038151) (lf 1103500665894404116) (lf 14967038151) (lf 14967038151)) (lf 140753462083774)) (node (node (lf 120407194820755) (lf 117653516222488) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559221) (lf 136347495596090) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 6125039683181291503624) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 8265006124671624773776) (lf 963856087936303132) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369576645) (lf 8412679177889687191624) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 828750302298767380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798285323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 9150404814656219037748) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 8486529217773582450784) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8486403093894271664182) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1103503965503078436) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 86322065875085) (lf 1035951066443415576) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 1117021358502264890) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 7453250292487068925960) (lf 17248821471) (lf 17248821471)) (lf 3424565)) (node (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8634103157169387765832) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 972878684917268506) (lf 1925227) (lf 1925227)) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 9150404810258172526636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564270279) (lf 1117012562409111636) (lf 14564270279) (lf 14564270279)) (node (lf 1974509) (lf 828759099868315690) (lf 1974509) (lf 1974509))) (node (node (lf 11611021453) (lf 126450682773515) (lf 11611021453) (lf 11611021453)) (node (lf 4228259887) (lf 8855337974269622157364) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1103458883646619656) (lf 5839167571) (lf 5839167571)) (lf 16712130743)) (node (node (lf 98966516703378) (lf 1080958476085461016) (lf 98966516703378) (lf 98966516703378)) (node (lf 11437512784544503578662) (lf 8486511180285328752694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 134704671424600) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 1319071) (lf 8486313007608072929308) (lf 1319071) (lf 1319071)) (node (lf 9445602264933595545760) (lf 8265123235300205346880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8634112179769926238370) (lf 6051198665889813790732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961))) (node (node (node (lf 1089541) (lf 774704900767711243) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 981879282807242796) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 8265123247394833252438) (lf 14698504387) (lf 14698504387)) (lf 16175194319)) (node (node (lf 1302667) (lf 1080973871060746312) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 9150566944242804670516) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1103490769752735756) (lf 1761367) (lf 1761367)) (lf 2105533)) (node (node (lf 48930482233353) (lf 125351036928024) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184567) (lf 963880277192015930) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 7453115184498247565320) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 87045020344130017658339344) (lf 8265006121918684200988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 9150639008433912496192) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 828750301761896460) (lf 131407143526599) (lf 131407143526599)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 1035922481624170540) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8855464070661142249516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (lf 17248952497)) (node (node (lf 11879456909) (lf 1080981567642140758) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 100061195747382) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 134702523744288) (lf 53332287348821) (lf 53332287348821)) (lf 2105569)) (node (node (lf 981871590588432522) (lf 126450682986520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685058205) (lf 1026940568519524410) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 6272631650169745866760) (lf 122610245099727) (lf 122610245099727)) (lf 3309867)) (node (node (lf 2617548835) (lf 1035913683047972892) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 9150548940839411433544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098343) (lf 828755799856988180) (lf 8121098343) (lf 8121098343)) (lf 3318163))) (node (node (node (lf 13490069641) (lf 1053941278180196404) (lf 13490069641) (lf 13490069641)) (node (lf 1351104630041640972) (lf 1053941275965210676) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1974479) (lf 8634112177562782056544) (lf 1974479) (lf 1974479)) (lf 1859763)) (node (node (lf 1728659) (lf 1117019159478976523) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 1008906378532257846) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1103490771497566246) (lf 66526963769417) (lf 66526963769417)) (lf 3482023)) (node (node (lf 103914654638229) (lf 1080989262411497496) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 8043681241621995257920) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821409) (lf 8781442887394336833544) (lf 17248821409) (lf 17248821409)) (lf 3408183)) (node (node (lf 10773348923200854310916) (lf 8855446047466539712540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575865450695) (lf 8855473093253559795784) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1630363545428901930) (lf 7969885240535582031904) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235328007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 7379562415175108132908) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 1080987063388209236) (lf 13490495625) (lf 13490495625)) (node (lf 1941677) (lf 972878685991010346) (lf 1941677) (lf 1941677))) (node (node (lf 6346382602072256233604) (lf 136347495383051) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1026919677798547508) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1103478674856214536) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 12282224787) (lf 981883680853491736) (lf 12282224787) (lf 12282224787)) (node (lf 12416639155) (lf 8486529194683838267446) (lf 12416639155) (lf 12416639155)) (node (lf 122610245001371) (lf 1103492972534120516) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 12819095707) (lf 819740899725983772) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 828743704692031500) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 85767544340491) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 1053936877918912556) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 9150566962934502342742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411994799)) (node (node (lf 1695903) (lf 119852807913483) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 8855446060660679245876) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110882003) (lf 1103469879568367636) (lf 122610110882003) (lf 122610110882003)) (lf 140753864851644)) (node (node (lf 50031738724379) (lf 109956800512024) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1035937872303685690) (lf 16711622837) (lf 16711622837)) (node (lf 12913153249393756520478) (lf 5903651732698609958920) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3277089)) (node (node (lf 123708011454623) (lf 7896107269240841109532) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953868501719538221060) (lf 1008916274136907848) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 828755799320117260) (lf 135805726941351) (lf 135805726941351)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 9150638997438796218412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 9150593986731289870426) (lf 1695947) (lf 1695947)) (lf 811091)) (node (node (lf 1187977) (lf 1080983766665396314) (lf 1187977) (lf 1187977)) (node (lf 12953460881) (lf 864791189650931766) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 1103475378200330276) (lf 53332287348809) (lf 53332287348809)) (lf 17249018049)) (node (node (lf 2214830107) (lf 1026938369496236056) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244535) (lf 1035951066443415610) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 6272640657369000624136) (lf 14967070879) (lf 14967070879)) (lf 3522861)) (node (node (lf 11208532131) (lf 8043744272225569259548) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8855419050058031251528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129097) (lf 972878684514615316) (lf 7584129097) (lf 7584129097)) (lf 3539301))) (node (node (node (lf 221195) (lf 1116991672963498036) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 8043645206227906461748) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843401) (lf 9150639026026098540640) (lf 1843401) (lf 1843401)) (lf 2007269)) (node (node (lf 29138736029715) (lf 1117021359777448042) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 1080963973643927606) (lf 169328347856932) (lf 169328347856932)) (node (lf 103972048137830297584173128) (lf 134702523826218) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3178761)) (node (node (lf 846764701413228692) (lf 1117021358502264856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 8633977051981774651456) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 972878683709308936) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 9150666034429723279432) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 7453250307880231714852) (lf 131407411765419) (lf 131407411765419)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 105557411430411) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 900814489111822380) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1080989262411497556) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 8781623050071129653290) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385031) (lf 1116998270033264704) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 1116991671688134708) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1103492968507588616) (lf 14698569923) (lf 14698569923)) (lf 206716307161176)) (node (node (lf 12215107730) (lf 1080962874132037656) (lf 12215107730) (lf 12215107730)) (node (lf 16577405111) (lf 9150620988537844842550) (lf 16577405111) (lf 16577405111)) (node (lf 120410617757850) (lf 1103512763877933126) (lf 120410617757850) (lf 120410617757850)) (lf 3277077)) (node (node (lf 14966841503) (lf 8855256896282189807644) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 8855446067257749012544) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 7453151215494289850380) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1026906486276390940) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 8265123224305089069100) (lf 101166211170440) (lf 101166211170440)) (node (lf 13624713357) (lf 9150593984532266614870) (lf 13624713357) (lf 13624713357)) (lf 16040911023)) (node (node (lf 1140957193) (lf 125353654517844) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 8855464075059188760628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384967) (lf 134702523645972) (lf 14564384967) (lf 14564384967)) (lf 16040845503)) (node (node (lf 85232590957989897410068490) (lf 1026930672914726936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 123151745450042) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 6493947543058389352456) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)) (node (node (lf 123708011454609) (lf 8486403079600620503068) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565910847266820) (lf 1080973869248577608) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1108016365720846502) (lf 6272586620770541846548) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490135))) (node (node (node (lf 581639) (lf 900818890849321012) (lf 581639) (lf 581639)) (node (lf 1053937981793255562) (lf 8264961099116549947444) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 8855473103149164445786) (lf 13893198023) (lf 13893198023)) (lf 2023669)) (node (node (lf 1204243) (lf 1117015862219309152) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 7896107283534492270646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106505241) (lf 1103489671851704356) (lf 48934106505241) (lf 48934106505241)) (lf 3187075)) (node (node (lf 1946329101) (lf 1026940568519524376) (lf 1946329101) (lf 1946329101)) (node (lf 106115691372703) (lf 1080989262411497530) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8191102041038283653128) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 11476983971) (lf 8265123215508996046876) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 8634085142770878251080) (lf 118210990497987) (lf 118210990497987)) (node (lf 1621357445350457416) (lf 828750302701420570) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3359083))) (node (node (node (lf 1269899) (lf 1080963973643681803) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 8855301945472603127860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843345) (lf 9150621013826612281444) (lf 1843345) (lf 1843345)) (lf 8121147479)) (node (node (lf 46732801155093) (lf 981870486713761816) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 8855401025763917086774) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 134702523875376) (lf 136904298930391) (lf 136904298930391)) (lf 3293449)) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1008911876090396736) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 7969876220142187741192) (lf 15772459235) (lf 15772459235)) (lf 3522875)) (node (node (lf 15369347237) (lf 7379508371979579588652) (lf 15369347237) (lf 15369347237)) (node (lf 4899528713) (lf 1035945568885194836) (lf 4899528713) (lf 4899528713)) (node (lf 1071986469458493610) (lf 828759099599880230) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p28208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c8279ec1811e793a360408e8c8577020415d4e8b8cea3a2a354c6750d511a9e33a86a684ef020413b4e6b8cea39aa727c0d71c9d397e06d8e5e8b3b19dc2ce43058cf20c12183c679060d097e040825e84af020412b42598102096212dc08104b5390e0408e4284bb020412e409780fa025a2cdc6770b35168e33b85a28b3f19dc2cf45a18cee1682181c67906050c2633c8308860319e418046a38cea1a8a352c6750d49052603f8148829b01fc0a64e73874e39ca732c04b1cc93d1e36786b69e8b0ac477a47498e9209327a1c6130d6d3d0609781b09e7f063c75e4f3d80ee03840a981389e77162c0164f3984de3cde3b487558fee1d5279ac4451cb53c0e0c7811e9d9f111435b4eb1851e03241b782bc8e973b3c3a54e418dba0d2472047858052044a3c1c56d038914ce299878506b50e4e0c9856503850d6614c805d030e0d641c98eb08e8b3c0c3a247418532061c19e8eb106b60e4e3a088010f050e2e1c986af07151ed63c487b49d073ac41238e829e67063c05d4f31873e0f3a371c6e3049d39160408e449ca7012c7294713960e2c242e48b048423017410840a58e2602924c0c0c113013cbe06e845901753cb606e8f2b88b602ea794c2c701753c9e16480ba8e3f1fb438f4f2586de06ba791c7a10ded3c461ce8f109d933b240524f2185263ac278fc0dd1e353c763d187af90221eba78dc081053e02ea386c05b014a1c3440786f700ce00144094437810610da78cc2a101753c5e37d874c9e2b031c22586e48e2f1c5c0524f13814a1c3440786f700cd3c462f484268dcb0ffc02d86e49d6b1c3405248139d6a08423c2c78501491fee40987fb0cb93c3602d8f0c86b30cf41ac4f0f8df61d72035c05b00d53c3601a80629e17016c7624f0980b600dc20280649e0f0dbc1604ec99d92084a3c2c7130fda1e123a7c7cf0e9d3c160ce84bd02411e6e400879a8f571e243d547878f0e3c0e3e7872c8f4b1e94052470f8e1e0292374c33d014a1ba409c4f019dfa0dda77fc6fb0e0d092e19e824a9db701e4125477990261de2385c74f0f9e1c2a067c07d019e09ec76d4efd8f1e201e40488068e2b1c5405247b790261eda740c2e505f11d263a48e8105791dde1b886f58dea1dda77dc22506493a9e75382f69df306f41c84ef785ca0bda38dc71b10221be277ac45d01751cf6065873c9de7066c18d811e9dd30b947744ef1849a1b8e05286e30e953bbe40787489ddb067c05d4eeb90021d0237dc8010df53ba617b8ee79d2e0d02772c8150eed3b8e06d856d03913b8603a826901153b7e3a58ecf057d3b760238e748e0b20443824eaf9d5e0afa76dc04f012d3b66408874a9d933b243a04ed5837a0e52763c05d1da926060c08155014a02243d2c70d101e1c0a39ec07d008a025a375c981131e07ac4f946df8e7a1d1436f86eb0dee1ea476347118e220292372c0a50e1a1c4436f86e50dee1e94763cec700cd3b5e40087a49dab074c1084ed382da0702768c087057a1c14767c8110eb53b360418ecb88ae02ea764c8010e211d8637587609d8f001c1eb4ec580c61fd605287f50ded1cae3f6872a9d073a0c15e4ebb9d761cf2761c80f0e791c9e40887268f43203c3d04ec1814a1ba639386e390221c3a005c13b0e4e1cac37186e90e1e1ecc052800b08413afe39881b0829701fc0a54ebd81c6047a75dc80f0ded3ae6408871a9c7f0b9471f8803102a1fe2759c0811d65118604184609d6f1bac3a247e190261f8275ac745014a1bac38a4eb38552096a0a7c07f029d3ac60e9820e829f03ac0a74eaf814a1d643fac80f0e191bbe37787f49d5b080c7434e9b80fe053a3bac6cd0c5a1b0a379c6f30ee93a5e74d877694873a5c5214e959d2a1dda755c2e51d531a7c17c8ea7900a1d9640987649d4719e47514ea5869e1ada751c2e906053a8634786750dae0cbc3524e9f8cea1b4c351478b83b600b237ac6f50f153a760d683728edb1e2c3b3c8150ed91bb63b383730dda1e3a74dc8150ec53a6617182f89d2f14a451947fd8ffa1972392c6890d851bc637887249d2b205440146a18cea1a823ddc8150f750b76404876685970b7416580ba9d27009c014858e9d231a1c26d84b29d1f198472342bb8552095a0d5c2bb03560dda746c2a704b13a2e36586a284ef076413b82569d13020c22f83a7086d3a1e33c8333068e0c02085c0e302151aa636a86a89d0b0afc741c73d1d03203c3ac4e7f88ca0674263855c9cfb1b4473dc3490d6d39e605680b7038539de1f5869707d139d6069807083bb02cc01641db83b607743394e7388be0fa2230c461086d39c606d8e6f883601c2736c469017539ae36b86a88d4f1a2c3534e6981a6399e0c781c29ccb034c20c80708f93203c3e441cb81c604320e2c1cb01520712731c5030d51398633a86890d49397e2b48e5d88b6122a72dc56f0d6d159e2b386b69cb319e410185a29caf1164204839f07d5393e22c8e4e9cab116420883ea9ca7035c20b80709ca3116420883e89c9f104424541f9841207e40164e4d8c2e198c725c3510d6d39263318e4786961ada722c2ab04b5390e0ef82569c83185c35b4e3f8aee197271ec471090a02ea71dc67f09c21a7a71cce39182e134c61e4e3989b213946004e378d021a7a71ac69f0caa0bda719c2e706ae0cfa718c1df054e088a717c2b904d5) (q (ReplayFast.packedGroup 6 0x994043870b1db540c64088066a05f1cac3848088a03313fc80c502d9dfe021a815c6130b353d660208f58a053020415480baa04f3a24812c6090bf9408e25484f88e37100c254871b00c94086151836a8e371c6c082501f81560daa80ec0570059406e36786c0a0331b54350474b8b0e1a6433942bd85160af43a58eda849b0a2c0e882630499405e22985a707ad40560ca80eb024d404e25d846507dd3fee22f8ffaa0230ba41a78302a01f065c154836aa01b0b743c7500b812a05f2804cf830729401e19c8e6aa00b07ec18050038dae1ada800c4990a3504560728148821f045400d810e9fff19d43698f8084ef0aac13b4ffd8c0a1ada7fdc3a707d53fe636986b69fef1dac17b4ff58cde16827f9c6db05b219427f8c34704060c2236cc6d90d6d3fbe1a386b69fdb0ba41824feb868e0c0a7f4c4330a3d3f9e3bd82dd1d013f862bf85fa9fb306f41c748dd8866146246ac5830059230636d82d907291f1e402869e8f8b19dc7a145158a2a0be22f7c5830b0200b228ac6550d3d0d0e1a186cf1fb223721a1cfd911ba17bc46a854311820d0c7ec88dd0bde23542a185150f8e1dfc03b80790f8a3f8436348c19fb223742f788d50a8601cc4604fd18cd214623e2c5150f8a1f947e845158a2a3f6423e88dc9fc718c43178489891202ea77ec631017523a677e8372837706ec0da80ba8a2b3f6446e851500e60d0c2f788c111a9233615c826c918310cc28e8fe30a31223e3aa877c8a2b01dc03d852f0a86151c46a88cd092614521a1c88f068619a428c88d50bdf1494460434391d201dc03d80790d8a1b041aa86190bde1f9c3bf8342911f23a444786c50d82118c477c2b10c81223e33d86930d12233447788c109a61a7c40287790fc2223a7f2c75704dd3f8e33486c5032e1b0415886391fab11fc05d488f80f601e42f886591faa223a7f0c35506870d0c4474fdf85ca0d127eec1d904b13f6e03d80791fa53f6629488c09faf0b341c64fd580ee01e41a24fd180f601e430c86271fa13f4e2bb85f09fa317bc4744fcf88c619027e6c6930d913f2e02e87a91dae3adc388800d04213f261cf840b07d10d6e19e835a9f8f1c143d14fc5873a0ffc7e1c3d71f833c8c0334f2b8326036c7954fbf82ba021a7dec037018e10140334fbb8b0a17ea045c0c301153ee601b83f907ae3c8c0324fb7854a192c22e86408a9f153c7dac4990a313ece0ca80eb02913ec630b84469f5f126429f85189f5b05840a44fab873e3da62638f68811700f40454f6d8c0e3db2079c149029603cc28c4edf84c6074476f4fa9831e0dfc0e4431f897e103c091831f1ec53cee04a81788b6b163479d45af8b5e16d4339431f862e0c7c1d5c3ab075219ca374c079052a1ba27d3c34f06011b8e03c8295067a1b8a75dcebb04210e267ae833e870b0e241c286b69f4b11641f54fa3881e0fba7d0c62f0d813e7e17483009f3b11941f84f9b873e12fc7b14f99833602ea7cbc56903913e5634986cf0a8e1b127c9c19d023d192615282df0c1e192435b4f918c1218027c7c76d06e13e362bf859a9f171814327c6270bfd1936327864d0d6d3e260cf836a9f0f1b3435b4f85867a061c09c4f838546067c7964f818c1e1ada7bfc19f1cd91cee0e8824d0e7607ba7bec10d022a039c1804f7b8b0a18027bcc39907a93dde31480ba9e8b066c7a24f75824200a41f44f7383621cce04487050e653dc618582129cdb0ac47364f6f88ca131c1f74f6d8afe18027b5c71d0e0d3da623283e89ecf0b9419f4f659dee3a5c19f4dbd8b5636f27b1c45907d13d8617b87651ebf1e341b84e85851a16a43228e8504213afe3d68ebe9ebb1dfc32e4f5b820e07cc0164f59895204127a4cf4906d53d5e25e81249eab18042bf858d04153d4e2b1855c9ea3034404b4f4f83b6082a7a6c6790cea0cea7a5c36b0d263d2615886c09e2f11dc0384f1588b20fc2788c19b1d793c1e158828188ce02ea13ec2810d6a09f276fc28b1dbe0932768c6090d6d3b26158836a9d6b1bcc32e474980f2098c0e887489d073c5c0334e63874a0e8c339481586d60ac43a6c6cf0d26151c360473b8e761d32400c0c3007609a4400480f901e0482409c0530221204637c87050111203e34d832490130174741400b80f6002a3a4c28b0e911e1600f8784900301d476847ff80ba204a3fec05d1d911fe603d8f148dbf017c36f474180ba1d02125c07904951fde1478f068fe301ec78847ef88aa14f23f6c6751cc5019e02d806680c7016c031406980b601a2032c05b00c904e603b8138841f0174107408b80ea022a126c079049904ee03b813a827f01dc09f43d980be0f621ebc05f07ad021e03a8086884701ec21143d580be0f521edc05f07b504f603b813c84270174109442180f61082212c07b0849022603a8088849f01e4127442780f6109a3e9c8090ff91dc640487708fa320243e9473b90021cea38ec8010e391eb64078eb48f2b203c3d647938f2a1e4a3bfc7950efd1dae3ca876a8eaf1e543ab47bf8fa21efa3f2c7f70fc91f563fb87d48dcf205437347df902a1f7a3c4c7890fe11f763c487dc8f3f1e243cf47cf8f9e1fba3edc7cf0fb51f363f687cc8f871fb43e147378fda1cda370c8110dc11e6640887988e73204439c465d8ffe1972373c7f90cb9005e37380168dc31b8400b4f2180ba) (ReplayFast.packedGroup 6 0x3147a0435b852a0d6a88bc67f222d032e03e80ca9f5303647d450e981c243a2770c03b1dc143be02e90ee9c5b0ffc71642778d6a09da856c189215940e62e59038a08f0a8c82350558d9e41527dfc0391f7d092e14a824a8fef03243fb47f188961fc23f7c18b0fdd43b601c90eca26b063c09050b381d642ca7f8c3331fe11fb636a87eca2571b448954fe18c0e3f82103c34d040d1a9636a86a4a14b1b3485247258d961c92721c2a71c85013e027820aa26716b436f513180ee01e47ef512f88d20aac05d4fe588ca12ec7e44ef986aa3be2433c6a30d4216fc2de846509763f24113859e90cb3f6c0f58fe50fcd2176432885d0c1e21c430985d710cd219623b88650a522182896c8630a4a2182895c361002144a61aa8010a24f006c01483cea24b15fc303859c902b0df440a512387320f62890c2631d613f0e23182ab0bee190236fcfc30dbd447e34984990aa2132a88ec5512001446e36786c4a23317542e78b5ca22f134c24784b4a22b252429388fca06f175c2e885db18fd25064a285cf128139b62e485d70baa2fc25f2cbeb206e2f92065c0cb1cd9444e20d8edaa223011c0e5411583320452887c6731cc644362c4802ca2170e7c7b151098bee413a746c1df1d193b4e0c780cd1da5441e0758ef2a20b18242c584310bf5440e1748110a203075c11150ff89aa136c2708c18a1fb070c84f81c09f4316b47d050fb8ada19d428650f98a3610da87bc73f042141260a890488ad715ac35b50f585720dda879c705010d43c62028d14a1db057487650ef80f2074c37050ed81820222875c60f0b3943a601c81590209439e38e87289ed700e40608f6a9d9f15ac76750e58c1a4262871c30b0ff943863db84ac9c47091c7194d738f721dac17e4d719ae235cc2018e229ae30ff41fa8d70a1bf19fc34f4e2d880a101c7164ec783a61ffa6c1c2931d8d1d6e39c875a9aff35fc6c150dd86920a1a6bfc3f71afd436e40287651d3143663738802a1af15f42ce498180ee26022e2c76505f917062e286670b81193632682409ed705747b550d58a2e10fc0ba50d3886617ea868c1cf2169433e1ce84209ed702247b58104a19b1bb474050cb86623a2a7e1c015000a3f0a864c60d0b35431e1dc87990df143167e38088a1071b5c19c9082a1871a3c197907ea183185435b4f6185c63d827dcc3991f713c3e78782bea17b1a2485e50bf8f320eda85ec6cb0d4140be817813aa17707241a581c2a0170d4480550b98eca0be27facff5060142de2be85c29d171a2474550b5851a1ffa36fc6df04211db63b68372a167065425f8120a1630e641fa83d4a15f073c7d0c29b04213b6e02280cb00e11d3e23383ea8e5b161430141398d9a3e82008c6950d85000e19e82650e5a04e400180111db51cb6396872b0e9e1c241258005010d42b6289813e9db70a2c76d50a9875e19ca623c2a104ea077c12c4c3582ce04522a7c42b0a9d2bfe0bc817d01ca3a6a467c8cf0e9a3e5433e868115fe233c6d68faf119e1d342318f95056211fc7cc4aff85622bfc2928af7118a42a46124aff85622c2462f88d72151233e367867d0cfe1a0433d8aff119e311c8568c350a861b143608367215142b633f8525180142ae3ef8762a15318f44c6c3691fa924064c690a9120203fc4e650a981f204044a6498d9232263407d8a96a14f048401080baa14b18b4851c6910d81428634d8672a13f1b7473d4f159e2a1072832c69506c2419277cc6b50d5a3be284ec33920fd09de2bf8f6d04ee17ea84dc433088d42662be859aa12f1a6c26550958c3615e42f5509386a2185c04a828287970f0c1e5802c9ef7020c0408f7aa123356c70183f91c093fde345907e8faf3fdc3eb508f85ba0bda103c07d010218541038284a11b07ec1844ebb9d76019a845c8df0a5223223bac6910ee942261aa86c2a10f0d1c1804db784d236da842c08300fe1472841c6890d45420634586a2a0ff1b5c35146a589fe1a92327c6050c9d3d0e3688f42a0fb080c2ce4dc19b8e37040aa8d96a0f718142ff507989da03fc754507783fe09f216ac34900fa020416a9060a0eb01f403f817aa0db0d2c03e807f20d941ce36886b6a0e3113c31087cf0e2941be16e8ef69b8b091c6d44dad810601fc2a1851c9b5302046d48dad02aa05646e24dad9b5201f40408d9302a636b2836c1bd02f141ae3438310a0d302bc010811ea0cf09f442b50658da21b1282dc34d20b5418e36586a4a0bb0d2403e808120b9418630882829bbb091c1a285ed1b7f1f943be4da980fa020403f8da91bba05746df505f80623f162258fc48c9f020c040864ea0bb0b34141505b83f60a12379c6810de541663bc876e8de70c4434f86f310193fbe33c8feea0a7020c03f90529d4b19e4752505780fa01fc0bc46a58d1a1a9282ac5470ae1414e24c85510a4141460f081e30ce5413e8008436a09b01ec22687aca0970a640c58710a093065c0a4504781b241160c880baa08703640c980baa083119c1f74273853e09cc81fc1d904ad40f60c882a306fe0daa71ac78d0f1e1d944038e34a077012403848e991d230aa81cc5d90baa2fba81bc5cf0ba6172c5f4503598c2149461350198a4a31925e9c52517a520560c888150391165e2bb859691d31494631465591d238da18ac68d20310c361868655062940ce28984209db7))) (q (q (ReplayFast.packedGroup 6 0x2e242718ba0a277478c27484e516e1135e89d84d6a517050c28f52898a4a2d4a073c0e701d219ca943c0ad016e0722942c2f1064945162bf860b22891b8e0e986e2a507128428d4ab9953e14a455c528183fe0a1284fc60b213d49fe79785c2928b13844a844d1928a134427584d5179d49f6616897909aa313293dc52517ad49e627484f5128d496e010925aa4ef49dc27484d3178549de5fc84dd176949d621d86b6a4e71a5c2df49459806254c26f8bc089a32514268895c9f273e4c26552718b961754562526f94aa07ac563526d873e0fb2548cacd0bae2a42935c5770bd549a6120903b0475499e2e68c8a91830ccc46052658a4a2a6a931c525155949869238300a4bf151c852525d8a4a2aba92dc019022241d292cca5903d62b3292bc57124ab11dc28552538d16494636a85030d41493e28190bc9fc71b3c7f186c0a49b12442498c02a49711fc23680baa49313cc4a6520789b22ff2886c6970ce6161c88645898b12481a604c5291811467636d919c8faf1f5c2cb51ef85c647ba923c1f3040200b2922c699043e161c1f085c2a4870f8c2e1524189361d2a91fcc6d0a52308291ec6cd0c5a42947c18650a4771e5438152398ab21b028d3c681234d255627684d312a9473631882cb239a02ea3dec2f90f7a12ca637cff718dd48de05287cd0a6948d662a8525182d28fe51f8525146148ce048817ca46314a460e522f85c603fc17c4ff786723fda8fdc2b923f528be2918529145d47be0f591eea45b15dc2f642fd83d60bf4137522b98b6149460f51eb8a5247aa912c5292449474629491d0a45314a454d52278aaa10ac28e52258a46301a8b6c46b22d9488e19b8e8aa4430eac1f844db82ee05e4026811089af135c5d984db126d484e9098bc509aa24f2605cc0b182913c62788bc090cf15f4433521f893607e290ec0ef0245486e34886c287bf126c1ef83b0a433080c2cf5217893619ca90aceb90f45484e26884eb12a9135e26b84f1128d48460848209060d39863518e610d1a141a907c52f06aa45ca906c3cb0b35482e11385c2a41312648e452078432170a902c2290839480e2be859ea4030f948bf51ff8a5e1b128fec60d0b4547ee0d68376a3f31cac00b51f7809608f28fac2050b4547a68f491daa3e7139427484ed127947c62778c12a3df3ce417b51b58a4a14a45814c5798ae46d28f6c3c70b3547ae2918bb4a3d3139c2758be2a3cf2c542718aeaa3cb0b8c340830ea3c72dfc2778b6aa3c32bbc2748ae2a3bf14a42928b8ea3b725ac4a284e312a52a9605380b309152a5654a8aa50a462a4a8e8c523181944f68ed913d23a2254c87f8c02a3b747848ef91daa3c32fec60c84dd176d477e26984e9178947761f485c0952b2a9454a51db97c6134461f496392c614944a951d98af2186c2f651d78bb62a2a8eacac90bb62a328e9ca870bb62ada8e8c4f309b213bc49c5057814e02bc0e49056819b05dc0bd80cd0391473e35686c29f0f19dc3068f86a39b06e41c851cb8d32087c2be85bea393170c2df915f88ce0fa24f6c61322bd0bf617e875293a327b4294852b13a127b660a852d13d9471e8e38c0b8a52148c60551c798a630523dec7650f79462e365918a990332042ea85db17cd320664085d917e5471615c81eb1ec1470e30c8650a3831a642c48672844319b43348220a37f0b8c75442218442171a8dec58303ea16728ddc2190b120792887c699221d46e62938a92a36f0ce416c823a980b2bb42918aee93973014291852713953016602852b1391463e15a918ea2df45bc5be51b5981e148c60c51b3980e148c60851b18a4a2e5a8d7c491235b123c61b49df8a5a277a8d5c7cf0f51314e292852918a5277e292852913bd46a602b83cea34f0b8c3fd87c698af14a42928c56954b14942948aa4a34b197c33085bca3471f6c3d4499b8a52266a8d0c2e30d0a1b9a8cfc52b183123562d1859d079a23528cec2d90719466e2958a94a33315f434c858ea32f14a45d051958a5231da47dc0ff11f527c629489f0a32707ac753cea71c6d26be29489ae931714a44c551918da646328c7c1a106ed3c9e16d8f26a31b1a3c19886a2a3171a2436051899476461e0f590a985c60bda1d6c3ad2151461626984e51871460e30c8ff28b1f087c2e143af875e163a8c0cc6d099e31128bfc6970b793a9e1718ea6a29f0d248a745c58b8a1a7a8bec5d50bb22a3a8bdc5d50bb2270a8bcc5d50bae2fd28bbc349200545d61ab8654a2e71b2c89f45f18af217c27efc779026a3f7a8b8c029003e04428b7c52316fd45b623d80baa2d719d436a86b6a2d3126c0164f019e021a7a8b3c6cf2145459636886c0a2531864894516389ca13a45ef51618cda199c265515f878e42628aec1950295456e06d848a85fb0b7417e513b89ce44ea2e2c5c51009456624e8672a01b40341bb51578a4a313a7fcc6751ff1455632f86b6a00719d48015153816a07228a8cfdf1d2e3bda7aec5791eb917c63e987e30be1453e1668286a1b7436c71b514d8fa61f8a8a5c18d017545262e98c66a28f07fc2d1514583fe16728a1c1df054e097a8a0c40f0b8144fe34486c4a27b138c27284cf179d44ee27184cf127144e626c8946881b103411e5137859e0a1a001c28f00053d6e1008f5a8dd3061c37446e3830e1b8a884c4632211412e02e904a9e83) (ReplayFast.packedGroup 6 0x275407f8992a72f4e4c2ea85cb272d4e7627284ed12d14e6e6108c2d0b92309a9ccc6770cea4e2c07f89790b9225c29cbc4ed12e5132e330865f0cc60f942de85c30996087c157819d20d245b29cac2c90c6219429c9c6772726173c2ea8c1aa72719dc9c8cc1f0b9630929c7c9fb0b9227f245ac675116a129c60148b5894e19dc3588bfd116a17542e58c01247a2ffa9c6c4ed12ad4e2e33a867912ea03fc56352fd80824bf29c4c2e5048e0d129c3c60b0b0a17f26efc6050c4e377a9c2c60d1bbf1b2c6ef8650a7070ccc8ce536f9fee1b2c8c686910b0a18cc9ba936f0d8608747c4538181ce00b29bfc21f26fb18cc2c286910b7d3f5e368834906c23f5a08ac51f022a1462844c619211145fe1f2863322fd4dee31985bca6f318cc89550dd83fe185486e537783fe18542ce48678d96219c8c55293a52600b2821c46920854dd6319918aa6e71a4c2ad86c4a6e30cec11d536f8d2218cc2df536d8d6a05e29b2c5d513e5377e8c58f830e4936ae9b28ddf1b554dae30985a29f3f0ca47cf53698c4a3eea9b3c08105564b329b2c15d1b55369e0ae81531b4d4d8e624897509aa309a9b0c42f0761478e33491e2a6bf17dc12c513388a644ca863c0370736431c9aec0bf00cd4d6e32084690d894d66155825ea6af11641f753559c660d5c3bb53538da2458c3624daf81b615c26d5cdaf02a636aa6efc1591bbd4d46473885703d621da9a7c34b02f14d368288256a697065c0794d798a2635e26c2cd850a2636029a4c40922154d1e1ce844b07ad4d16018806486830b9c1a05343833205229a0c19d02490af60e88263057943be14990ee8e9336546c787491b254cfe015802905e6398a4d8c9eb120606b44d852a581a6063c0e440cda54a0332956c0eb25594cf60238110a677034c0e4533988be0e9c1f853378b5242bc3a387dd0bbd4cd67e583d72667003c998c0150ffd46ae8d5861ea65f18347f952fb8c0e4bea996c4550c4543de02e8312a1df43bc87b532b8a86146a994c0e302454c9e0cd8124a17303fc85c4f0f818e3c3c0335325855e4402991c05704154c862c383e70b852436990890d09ca242a525ca3b1496139c488532189e613b4518531f8a6a04ec39387caa63b1824801531b8b0a16fa314c4570c5217ea776c4811dd94c4e1a39312a6330d1c1019312a62f16e420e5315864e3a8a989c3271f3d4c4602b92a0a61f15447da4db1848a099c6d8530d8a26378a985cb99261314a45c053079e5611642654ecb831a01fc06d8eca802f0e6c02180169e27016c7895305806603840a980c502764afc032530388a242c2980c44b073a0f5297fc4091f553d0607081810275078e12d825703c617ea38dc561030a3d021c1c0330e350dee1c1837b0d6d4bf61cc83f509520eda97dc57f0bf94be63138650a5ef4bbc3c652f58c4e17f28ffc35523fd4bce105823ca5e3031c03352ef8ef24baa976c1011d314bae1728340a5d3179c32052e78db63e028f6c57f0c0e47b2972c2e50dcd4b8e3668010861f0b9c1ab830ea423414412f435b830e0d6a7d8c0951f6123061a388c093bf0d3c90849cb93be272a065c19f01953b860618ee0a137182484d4fbf81823efa89fc6cb227d07de30a81f6a5c3038c89a507180f641c2404c2491011219e3458866a01b403474042d385a60b1405d52df8b0e0fa289fc6890d820ac489f52dd808e01c2802c34d20094b6e348863f0d854b663678570a5af3edc36352d58c1a48f691e8774a5a7166c8de83caa5a30d3435b52cf85da0c0a3e3c67f0f8d4b3606d8ef4a59706447a452c9837e458a963c2e501f23aa277ec62f1df94b162158518a0870a94821516386ca0d8c05d507d8afa41f260ad163177a13bc60a52c380a201540ba52c180fa020c2234e2d80fe020c28f4d7f9c5a35fa949d1db2525160e30683cd23e9085e34c821f2391000e061800283cb160c0fa821703c94afe39386f88b6f16dc33952bd869606f40be51e18d32170a89dd1e1227507de2c181f70b39454e0559152a57705f40bc80e510254ae602a8110a56f0bc474d5217832205d27c2c69b242d08261048f849c1f0d3c0be8179020e383a135c24704d54ad629f9000a4e7098c1b851598d2e4562707c07f005937e672192729bef14a45254df58d5e05f26d8cdb11bf209946fb4db79c1e36dc6fa52a181064a82959c6af0ca1286e53a852514ed286650c8529143548263349208a4e717049398e72a507051494150a1893242828eed27323b9425e2869096a5630a7c12b52af848e0cfa956c19502414aae0ec825ca5530654075811ea54f065c74d52a1874200b294bd297166613a459f529789ca4a5a94ec3252533066c09051e1a3c213bc94e521f8cee4a8433b9293243d1bb637682f69f0b0d3c94c478781c23e143c3835a82830504952c18f02ed4a8e174880ea5430ba485051ada49a46b4607529f8286146a94ecadd15c61394575529983f2479c94c529b854216fa94cc1070605465e8cb8b888fbf1f7c2f6529789de2cb294ac0ef0ce54a4e34d9158a52318043158256a51f167433785810b060c1c946c107005947a651284e5143d479e17582ed0059476e17782f1005924f649e893709e62eda49ec4ed09ca24f2278d1e923b613c460c449d8d3612741788672a3c719c4192513ba3ce2be2271d13b16f6)) (q (ReplayFast.packedGroup 6 0x34f4194806111ce080c121847d1a91239e3ef88f111ce172423e88f89aa300c4791935c9a7b0ca474547df85aa488c3ef472d8106020439648778cd619bc2de47df8a02018416a906911320ca4174821f200a17048f08241047e215c30c85730b0a0ad40f388f70eaf09ac12387df0ea10b566c290691a7a227c19682d50d320d8447942d58a02361416a885710ee41a469e889f11320b9419680610032008c4788d5105b2090c0f3820b277e4cbc47b86190af2091c1b08ddd0bda46743f187e706960b743ab884705f605641374d518a02361447882d510ae020444c80b30162020c03e88f90b92174447388b1277e23dc320861b048e38746dd90c7078e386216ad0690a02361469e889f065a018403e82cd05aa437412088f911ce087c2e488f09a7b34f423e8d4f9b0a422a2f2c0310bca4d743ee87009a9715e403e808104da36e43a885a70fbd34f61b690690a02361403080b30162029c04088f91a7a215c16f82b91a9623c42e488e7277e23dc320861b1aa2384a6a5c01900461a6410f90b725e534f66c288f906da41a469e88e70b9223c410f8d4b23c134f630a81ff1a7a435c6a44d47848e4d526a2c07d010241826a1c34b24b534de08881749a5b124c8d0482d8c2634b2280d0690a0220b48c691910d5a1b54696caa51a530f1c960482d8a02351c69e8d43277e020447b88f110ae20b444c82471a5a353c3068d45046a394c2d1482d8a02351c69e8857277e23dc44c82471a6e34a4113882c9a6f01f4040822f1a6d353e6a188f10a024efc47b80b30162020432088f90c36353c70d4d479a8641a428093bf016602c40408d4721860b6416688f711e2226432088f910ae091c30d8d6b1c3608b46a7c5ab1bf9351e6a7850120d2351c6a18d4905a2215c47893bf11ee020411282331a5a354612388989a9f14048348d471a863524306859d1a9719b471688da9a93351c47880b1014e0b7c47c861503fe17442d183c71161351e05880a700fa02048c691910d5a1abc94082de9a8b37ec2d58e149a8741a48cc85009a5b35942d58d568b3f19bc2cf4d2b8c261672694c07d010234ac6a18d2904c634b26a1c26504ce35426a0c61321ad34fe11785c29a7b01f404090768a0314048344d3b816202bc1b54d3984c63652698cd8f0b2a366a280cd310a0134ce36d8fee9a63432c6988d3311f21dd447088f09a6f08a46db4d339a62432c44c88e70d2a01f404085c911e222b447988f7046e08d4194832d04fa4d4444f8857048e0ae46f94d31a196020c03f88e111e2087c2e091e10d7e19b429088db91b614944644501a0d2140469890cb11c134c686588f09a4f149445147cb9a4e1f2a697c1550361349e3d78420905b02046b145018d2214046c2882d20d223ce10f85c30cde0c92416c0b3016202bc053808100fe1fcc44f90690616087c41690a71f2a237c0e481ad1a9234dc6a587411a8d1fce19690688a0322b42808e8b11ee020c0408d631aea1fcc2f48d7a8fe714040418d7500fe350474586bf210a35e446d45018a021fcc197906890a7214c479824711291fce05880af06620daa280c8ad0b4a1404041807d00e6020403f88e711ee15dc69986190d7e18b447c85d71a4e35146978d670bd636243f0818908a21fcc6988d5d0526074c3ff80c30c8d34c6041807d0102089c1158db120cd349e45688f71a661afc84288db0b4a01f4225839d07ae1e8c3d487051d6e34f46c18d270a2634c46af82270456354c7708d6c9a4f01f403f8d3b1a4e089c1158d391dc234fa69ec083010201fc69e8d690a26361a699c07d01021704113822b04fa215c6a18d330bd234ae6958d4f04d23582699cd331ade09a46aa4d43810601f40408d2f1b62359a456c6910b0a4dea280c5011b0a22b43488d810d7e35f2456c07f1a86020c4564d878a3a236a6bec07f1a8602046b28d7d067a22626c0c0811aca020c6c08d870b7a17a42c288f68a0314044708d859d1602bc0108331023d238647385cd0b9222c423c88f8915b14746c288da8a0323c485e88e1015e008428088ad0bae23b48c8811e8a0302bc01085010241235630988d49ff318447fc49a9a78e26a429489a4a78f14ac2968b3ea68700a424f851f268614629e2cb7f0a5626aa4f8c9f113a94f0e295852913994f069e085270a4a26929e0c9a70a8314b459e442b8856150428c42c5858a492a9dfc08101063db29dec34d03f609fa39ec2750e794eee20f926aa773034c81d52718cea142a2c7c6610cbe0f942c74abba4e22aec2e78abe9e333c642df53b78f421f029dac06927673c8c98053b19f2a1d3482a93af85624eb60c792cca75306f42b853998d620ecc22350c5a18a4c02265c5590271129e26593a92732129c49e53ab8a5a26fa253c4cb08fa129a9ccc67709d24e629d4c4a70cea11f427853a580963cc29c5c6771e61129e9c584a7116b19dc33a88b4a71719dc253938b0bb2176c60f539989ea17644a6538b8cee2ee42ea8bbe916b308461685d71781132e26688b50cee19d433c84cb272e11e49d1939927154e8e33b8675273515262a481b51c79152635585710a9238f29cbc677274613b49d28483272e25b49d3c5cf12dd4e9627684e5273e172c4b253a38cee4e4c24193a10b96492460853a1982613cc4a75399a7322b042e48acca73f139427689669327) (ReplayFast.packedGroup 6 0x41346cf818f1b1a0dbc8908eb11b56364c1308da503be4d7a707c6f71bfa36ea6d5c2911b5537f66dc80b7018e3ef40358d9b080e0ffc6d08d9d097e3f2269bcd371b3137ce6d0812f1bdb063c6c64da99b8236a26efc4bf0a15370622a8db1833a368a6d4cda91b220a6c0bf818f1b1a031409780011b8236826d4c05b02fe36a40cd8d99032a063c6c58d8d00ee03143d68d970eb236c26e0c3f307fe10146ce8f9b1b3536ee1c98d249b7336546dbc22b1b2d36c61158d9506de36ae32282c09b530a746c4c19b1b31117e0e380bb20520ab41518d931b22365403c81d31b12031c22f90b49a97119c1f84d39855e119c32045dd9b360e646a5435986b20e4e1178d9686b3034c6c885dd06b2368473283931b3a104c6d58e752076364c00f802f1b1e34c40e98d3887270d646d083931b4639946cd85dd1b22071c2d583f7073211441eb87a91d6e360c6c982ab27590d662ee81c701a611741ac8da91b250d666c88db11b3a16ac2ee8e531b3610040e380d31b6e02d41588d991b061d1c3d59123095e12c409292ad1b460c2c6c58f9706da0d626d8c4111b6136de22e8f328eb7074c1498d9b1b1e34c40218263057e1d6c0f74db19b2217746d58d9303a6394c069903b00e2363c698801f005e34e63a785a51b061cfc39c8d9703de08dc69c45dd9ca636446d28d9b1b6e17746d084011a9236c22eecda51b6e36442d48db91b1e34c46d890af07e61d1c3ee856d0bba1a742864db9809239c26dbc6451aad36c66c78d31266d36ae23380d3010236a61558f329b13071c2d585a91b3a3c1c6d24d87867a04fa6c0cd811b0b035c6924d8183a2079c2dc8d9d0b4a02f401a83ff00ce3f1437c8d9f01ba1ce46ca826303de10e46984d7d81da4a526bcc407018e1bdc035812f1add35d61f980bd01b6035c2078d8d1a4a3684097806a9adf036c6c64d6d9b2e089c6c74d6b8bce097a6b4cd491b1d359e30e8d9e9acb035405d4d6380f20a543884d61851a0a4c6ca8f1f1b25357e1d38e508acb398c80e439381a6064c2b2839326760d2c20d8e5d1ffe14326aec19d0241355e6ca8d55846e365a6a9c5ab04210afe13182be9a9f0c746cb4d4b8b4e366c69883f7202e468c2ef47b1873a1fc43d88ed7202e0fdc1ff8d9b1ca6349269bc3191b2d22fe02e87170ffe1ed400a84268f1301e4763461f8b5a114c76b8eeb07ae00547d0461d8872366a22fc0990b52360c3a387890c3a179c2f48d9f08be3a2230ec6450b520a3430e400d8c8a16a414688bf00f200346c98e8504220aa4130874704b61e242f3861e917f0a3402e87ff1d5e07340e982610576364a000c5a9000222fa22fc17f08be036c6c68181030a34da22fc45f0b5240a46c981d31b063a1476182630dee363c21c8d9b1f7a34946a4c2351b2d350e0c581871a6f368c28b8d8a800300040068eba9a53131c9564815844e365a1bec17f1a52363478180eb024a362c0c38d9906fa407c40a4d298302060c6c591071b31349e7d08d9c89e313c449ec93d23e613d4277894a9a3f13b42798c1099e7184416893bc99df36ac6e04a4b8a4a23fa486d1010485240e0c6851a91f3243452548ed899219ca475c49911b9239e366937291bf0cf412748d78732405a462c54b027122fe14d870c917322e42d485ab1a3d22e667985a719dd0146028938a914f189498d489f9206273c07f898e912b035c96e43f589520fd449b48918b2a2ee2435c2e52171217e7f7834b021d214e8f58bb690872eec2928bd49083149441ed1eb17a11f7e3278dde840f087c12041c7840e214c41e81c7112a176c2e7888713da2242103c207107a1f7c42f45e5848e0b5615c9354840f0b5442985e5040e071c41e93bf1086173c420884f8c2641f2420c07d00fe05d442088eb1b8a213a16ac5e505a9214e41e88ec908701f403f81751086214c6d4483d8bca20f2434ce371d2a38ca41fc07d0102416a3efc5e500fa008400c807f05ea1f7c69b8834907b01f403f82d502ea20d641a852d0a5611f445c4835907214a423e883c8fbf0bd42f281c70fbe176c2e7883f106a01f4010801900fe34da41ac8350a5a14ac4518477117120d641a89ed108120fe0e387df0baa0bd42f2807d0042006403f8111117e05d4296883e8fbf179417a807d0042006403f8111118a05d429688428bcb17943ef88e70fbe17940e385d50bb621a444f88d690d321a469388a690d3184c694485f838e21cc2ea85db0b9e21a442f89ed10d5235e0e388d70baa234a3efc7df015e029c23e81c91a86070a3efc0af014e1f7c0e4847d0bca071c46f80af014e1f7c0e0834f039219e4470c6131e8d1f7e83482e911c2183c3ef88ed8bca071c46fc8df0baa239e46b85251189238683480af0fbe0c9c33c85e5038e00847f7837b0db6203c10f88df0b96175447648df91a6227e29288be8fbf4c6483445e5815e0084829812085ab01f401280210032008c0868e0f0221071e6a781c70166009416a831507d2494c1f845018c2e392a16acdad11b5071e16a90691a7a071c16a90690fbe23c444f931911c1071e16a90690fbe34f447888e10a020b543ef906906da34f447388df11320ca4174900510ae23c403080af014e02042c893bf040623dc1218fa7048e0ad46a48847038e352c32181a90bca0ffc6f648e785aa14043ef906906da)))) (q (q (q (ReplayFast.packedGroup 6 0x119c23484630e2e36746d18d9f0f6a144c856839d067a069c21344618ebe1cac04e853901d6362c0c385bb1b2201dc07780ed0b6e009c65284610b4a16bc6ce85111b26097c26485e70bee368c6cf84510a2622fa288c1870b6e037c01481d3067a1e246c1813f08961cfc2878d9f1db210dc2f3824e8993097c2fa87ea88c3008405180bb0ebe1cac04e853901d6362c0c385bb1b2203bc07680df0052009c3d984c90a22367c3f8825f08c2364c2878d868a2300a404e84c90a7203ac6c581870b76364407680ef0042028c05d87b30ebe1cac06f80270d76097c6c9833d0a2204fa35dc05d194a179c35d86730bea1b8a264c09d0a7203ac6c580770b6e061c2dd8d9100ba00a407680ef0042028c05d87b30e2e1ed43af872b01be009c6528da30ffe367c28990ad067a364c12f85f50bce19cc213839d1b3a13246a547ff9b1643e43f8c05d0bce17dc371c6e31b251ece65287b31b4611442268d9d1b3e1d6e6a5875b11d91ece65287b11b3a1ecc2258d9e8f6712043f847b1898e352a3afc02901da03bc04e86fd01d6362c0c380770b6e16ec6c8805d0a72029401080a3089202ec3d98da30ebe1d0c0138ca501b63cb46c68d9506de0b0432187b11b3a112c6cf87f10b4a360c6dd8d928fe319042f987eb8d7619ca3d8cca50f611ece65284511b3a1ec62d78d750e9d14e601080a3017a3bd204ec0eb1b16061c2dd8d910b6e037c0108027014636943d880bd0176116422d84571b3a368c6cf85ad0a2602743f587b3265a1fc40d3c5e704be364a04ec45b1b46115c6cf8513013a1cac3e6813b0a7205442af81a71cf236323d8cda501d6362c0c385bb1b22017403b85b70ffe22a43888ed70f6212bc69b8d9d0b5a4cc41ed4d3780520084051916d1f491ec60758d8b00ee16dc0c385bb1b22017445487150f9e34dc6d185a90b6e4cb42f387b09a6f22a40148f9d1b3a4d042dd8d910b5a03ac6c580770b6e061c87148a988aa114c2278da31b3a367c26393388fff1a443ff47b181d6362c0c385bb1b2216dc01387b08fff16946d280eb1b16061c2dd8d9101de03b42db8027194a19cc2c287b184be364c3c486e580520084051845508a6368c6ce916d1ed116ee6a780ef01da009c65282230dca36742d985bb0ce51b9665280ef01da009c11185b11b4a16940758d8b0dca0e4c6928453004e115c22d8d9f1b460e7428983ff07ae1ec43d18d930f5e35ac21346e58042028c05d8d850042028c05d80bd194a03bc0768027044616c46d284530b4a03ac6c580770b6e1b9401080a3017606046b745b7851216dc4548da5004e1ffc69b8633044534de3ff8db71b2a0a3c69b48a991521ffa698c6091f7516de3ff85b71b4a22a61488db88b6f11743ff82890042009c05180bb04be364c1458d950b6e36046b645b785b619022d8c5b10b6d1ffe6c8829b1b4a028c22e8d608eb7118c2f9904e8e73062c1be831b1b3108861778221238117e61528ef483df0314097806483bf18641e885c0839b007c03840a3839a36540518d551a4907360518d2506b236340ef8d9102fe0a3406481ef07e610446ce85ab039a4cd20f7c0b701521d6c0ef8d91051a028c69280b51ca601c481d8d3126d6007400f802f1b1e073c3ff82110e7e1ce40f7826104c6364c12c8609088e17dc2fc8da523ba191463e47ff8b4a16ac6c4475b814634941ac8d8d0192077c6c8828d00ba05fc05486431a92363c3ad81cf1ca601c469891fd003e22a449f87ff0eba1d6477587ad042207342d28d899caa36723ffcd8d0192077c6c8828d0fee0b046cc81a5032e05d44de475b8c86028c6928e531a62077c6c88d8f039e028c69283591b1a032414680a91b361d6c02183f71b263674038801d003e39542d282110e7e3bac39c875d03de1fdc13082bb1b31028e05180c51bd90efe325848a8147028c0ef8d9102fe0efc6ce85ab07fe4cd414c8d88877f329470783bf1b5237cc6d284bf22be00a418f8d96877f0efc6cf807b03be36440ce8da3014605fc6d88f091e1a018c6cd8d8f000a395c2d287ff216a0a4c6ca82731b2536c603d81df1b623642707c3bf1b3e01ec0ef8d91033a368c05183f3081e37cc0358db18df6412c6c443bf83be3644051817f1b620fcc20784091be6366c03580370df21bfc3cc87db1b8236947078293051a364c6ca85f7077e3eda707cdf303be364402e817f1d8a01dc0ca8d8a9b830a6c00043bf87ca16942048d9b081e36841f9847713da37040ec8d310bc246141df4dc1816a097a6d8c3a703be364405b80b5194a3fec7398e770b4a10e46cd8037080a019c37b8ec31b06364c46f8e890932484246fc5850bee16fa051c19d1b4611346cf80a3080a1872051cdc11b4a02740ce8da308a2367405186f7089a367c03380370c3907362288db081473b0c05181df1b22237c2d28d830422364c0e680b5033a368c2268d9f1b7717dc12f48df9dde066c6cc8db10146077c6c880b70a5e11346cf83a7267206546c5904f2212179c6c981d311bd077e6f68dbb03be05fc6d48df3018a36946cb819b032a0674113822b1b32362c6d18d8f1b2a0a3c03b80351c1e36741ff84511e25383e2dc840f097e4d5a0efcdb903be37f606480c71b1a0d6469241df9c1e05fc05a8d97045e089c6928d8f00b637f40ce86ff1b461d840cd8d99051e) (ReplayFast.packedGroup 6 0x1ac6c8828d1bfa02b2003c0991a4a028c766800707f21872003c05d00d6364414680991a4a37f48998da5055616ac6c98d830e8e3b0c3d586f707b2001c978406b85360a9c6c982af1b4a01746fe80991a4a191440a8d8f1dbe0a042f4875d1b3e1bec21c806a8537028c7668d9f057a0a6c6ce42bd8146116415e429b81460a6c6d1845b057b071c05d429b80ba026469280a3038e02ec22e8da50b4e0a443fc87391b2d0a0614582be80bb01746ca424f9c82122a02ec05d049e071c05185a90b5636946ce82a50501093e02e82bd1b4a071c04c8d2501460a6c1608f1b0176364c16582a31b0636643a187cd049e3674229835885830a6c0e380991a4a028c05c844905820d647978d9c86b30ffc36f42c18132349400680a305821ea475b8f71023d0af60e380a3027d077e14887108133355c6a481df1b4a071c06b80a3084a116405d8d8f013219141448dfd06b236342d481cf04223a1477582630eba364c3fb82a91b31077e0e380d70146109422c80bb1bfa0ad41ac8d8d001a0abc15582b11b22364c6cc836f1a92363c3a482bd03be2022212c0d7038e0d646c680a31b3a109421b8da508ba02ec15782ab056236446c98d991b063bac3ae91211ad110de6ce86451a92394c2ee442581ae071c05185ab0b4e36446d282af1de90fc60c28d8c872700d405e8066800b0a3400680a30df63bac0ef800486fb15fc2d042cb9a4a37f46ca82a505420a7c6d28d911b2616a46c187470f560b2c6ce8213073a0e646b342cb9bfa36541508d91054a36942d4829f1b26360c3a187cd05463664127c00d0146048408f84af098e0c2c6d187ef0e82143c12742c1814602f40e38dfd1b2a17e46d28f2f0176367422b8213073a367a127ce9b1b15084e1ff9016841f061482641df8616047a0d3c0a30347071c8b6413f81ba17e2077c5f726b102b62d58fcb26660f6a04ec45b1ea502661c98d9080d73ef46cd4005a5e20014107405d9b6e3642006c5b701be00a465280eb01da03bc6c58077013a02640068da5054a0ac415582af1b2a36646c98d911bfa0cf402e80ad00d636743d88da30eb6367c856844d1d8101ae04e800d1b4a0abc6c882ab1b26074c2db8d53013a00346d282af1b2201740758d8b056236641558d93067a074c1528d951bfa026405c80770b6e037c014873f1dd63b643938711049e04fc22585e700d502b604e800d1b4a0abc6c882ab1b26074c1528d951bfa0ac46cc80b901d6362c07780ed0b6e32942d285af1b3a14443a28210801b02740068d95053e0a846c98d91015a1cfc0d185a51b05068e056873f013a00346ca82a11b220a7c6c981d31a4e02740068d950546186405c802907e2131c7e640ad81d6362c04e800d1b2a0a8c6cc829f1b260cf41508d9103a6026405c85b701be00a476c8727049e04fc2f385e900d7143c21b8d9e801b077c6ce800d1b2202b4692805b01d6362c04e82ad1b320a9c6c98dfd013202e405580770b6e037c01480a3043a22a41f883eb0e2a1c4437484bf07e61d8437d81511b4201ac0d1812f06da069a0efc00d1b2202b4692805b01d6362c04e82ad1b320a9c6c98dfd013202ac03b85b701be028c22987150dd21d840a881a306da0dbc0d3c1c11b19068e6fe8daa815b03ac6c5809d001a36441568d99054e364c19e8d9906b236341b78dfd057a08a46c7400d9bfa02640758d8b00ee00346d18455015a34942d48dfd21a235a2056c09900ba03ac6c580770b6e1c4476b87151d6e028c0568d9d0b5a3e843fe801506160f6c2578124815b026404e80b9014637041f98f75097e101c6d0400d8b6e028c0068453089e22a46ce8d9f0b4a131c97f8d5f1b3634947de86f71d86084c1858124801b01746fe809901d6362c03b85b70e2a1d840068d99015a34941ac8d8d0c8a1fda056c09900ba03ac6c580770b6e1c4404e80b90052028c0568d9d0b5a187c3fe83fd06163d5c6d040ad898e0fc41f485a507e61c32006cdfd0019026604e80b9015603ac6c585b70042026405081890302061c6d18d8d1b323dfc1ac82ad1b4a34946c880a51b3a0ffc89940a58146117a04ec021014602b405d8d6f013a369437280eb1b1606040d1809d1b4a008405180ad017602f42dd8d9100ba01dc2db80270149068e04e8da50b7616a46c840a58e2a1e243e78d931ad6188a04ec021014602b405d80bd013a36642dd8d9100ba03ac6c5807701de03b42db8029004e329435e86bf0ce6368c0c481a31b3e11348268513014a1c5438b87590f9a3adc3da853d095e069c12f8d930f123c842d2830b0c820dac321836d05960b046ca41a78bce16142138d4b073a36720d1c5f321f102b60d181a71b261124056809d1b3216ec6c880eb1b1616dc01084591e8a116c6ce8da51b4616b40c48788834702746cc85bb1b2203ac6c580ef014614e46d2845908b6115c6ce8da30a42367c2d685130346349406380c51b2a36341bf8ee31b420ff40ef8bd508e23ea20d1cd8b08ae367c22d8da30a2611646d2835902ea17041ac8d8d1b2211646ce85ad13c6068c4b041a7813a36640d38d9706360df20d3c45701d6362c2dd8d91004e097c6cf844900ee16dc02e87170f6a179c0d385131b4611946ce839d0845069e2248424813b16ec6c8805d01d6362c03b85b701be009c0c3809d0a721d7c39584610892)) (q (ReplayFast.packedGroup 6 0xacc55084fd23a90ace4aa84cd1c6e200c3dd82b3222e2a6a159c95512ba11f456484cd1c6e200c3b383d112960d5435e85d505660c3455e820d216d19561ab834102a619524aac47d129615c46d7886f12aa25848c58aca92c321bc6d7857112aa2576851847d0565255622e8098929745cc37a82b31595246e7ca80990e9923b61b3801091d7150c9328aaa91bf150c8c543bf88ba0efa407c80f023d1ae621986ad0c0217fc33686b90a3103ce079851c9197232c05d855726a5232e2aa863922c9154e2a9929e917f1a5494e48a9a6b209f208ac433022a12840868055009a426a44fc6dd1fdd205640a84dd24f1205640a84e109da2eca40ac93709a624e226bc4d724262edc4a584df17f5202603c8ef0900301541e747ff81c63e4a17dc2e505f51ff66fd833d1c011fe6156822283a7074c87744c386c2130a3fbc7490d891fc6174921e8fdf14ac4bd437d8c0e0df23f5c2e70ff51fa62a888ea8f9f069c3368fe88f9b48b483787e289b3136486f47c9897a4ab23d9c2d707291ec65a3852916b51eae616852918f11e260958f588ebf04a49824683897a4d0232ec5750d0619723aed16311ce3bf23adc6910a961d6631e86c08eaf0f1c9b547498da20e3c1c690430d8505360a4814d033214623a3c34f22d51d1602a9171079d0fa61d583e88e870074013810c8e730ab47c4472b804e00ac46a83ce8e2f227c38b80fb0202246a38bc94f01f22a62386c4510ac212c41ea93b709f11bd634886c48dcb3d243624535889a158429a438381c20e0a371c44d20651b7e7e093008d77091c8ec462381d245a2310c5ed1b7e0cfa30fc3ab07d9187634986cd0d850dd61ab8e330dea0dd2003c007206e17d42ec85d318f917d681b85f5190915162a2929e8bf3182486945f58b2240dc93345dd8056095c12e82ab220916ee2198f8a8b6f00f40608155205d16be30786d88b5b189c361459f8d9a4e5229ed2d3237a17bc1e591f48a7718ac7bb4539869a479c18344378b3e3ab21f8c3f10cfa314421b86811606472c627867f185e14dc2ec8bd082b737940ad8dce87e310dc3a6867f0cfa30cc3408afb239630c433d86cf0d861b042a688cb0a960d9c05d85d91786121c2ea83f08a6f0f94290c21f0b81144630b828c89930d340fd8f9e89870d1c1749313064e3bec1c6446186c23e5222fc52d135910de33f867d0d02071c21b83f10c5a18c43178b0718a230cc7ca8369091110de33f867d0d0219ec2ea85db086e117c5e88c2f1606313c1f2821f216d117e33d845f0a9a066c88d445f8c7a18fc0e38fd488ab2ed4227c52d137110de0e38b0718a230cc5ea8f95056210961b48e3c87e3233c62a43db87b603ec07f899087b7274c07c8a9c87b30e4c4e480f915250e4e07d80ff13110c5e87f831709da13cc5fd436fa73e4e821acc6ad0d6a0e3218bd0ff187e43fc2738c0285830b044b58953099e2572165c34b02f90b06160895512950b062729138857f1b741a58fd8857b0a4440042b39586173c564429b9e6e0bda146c67925a1077e17190b9100a38ea0d3c4331f2102f64f8852d233d02b63568f51088d029633786670649028e30d85790ead028630a81ff21ad0266158904480d703240ef405d86960e4200ac197242d003e152864b05bd00361a39314800f2f9481c8e6d17ed000600080dd000e000404c8d251b2a00346ce84bf1b4235e43e48007001a36742638da3097e36846ca805d1b220a3404c8d25095e000405e80ab00b6036c6c681850ac2083c6cf853b0a6e11540d3850f1b4a3fec3198e88801b365402e8d91051a001c257800d0dee1e84761800f0b56084400a83d8801f003437b8d9500ba36441468007095e026469283fd1b4216ac25e800f1b45003600680a3023e02646928d9500ba364400384af000202f4053800d194a1a6c0358da3098612f46d083fd0726019c6c780370536076c2b28d9a80d70a34000845100d606146b7406b800202f4056405d801a028c6a7811e801f11443d08001017a0264692805b07b6003c06d83f10f59001e00680a3024100161cf83e8800302840038d9d00ba01ac6c8828d013234946fe805b0146116400081c701760aac6c98079000a1c443c486fb0b4a3ef472b8d9a800b00040038d9d08b2028c0e380bb056236640c581871b4634a46c54001800a00046cf8da5000e367422c80a100ba01ac6c8828d013234946fe805b014619142d4845f20e236640c581831b4636347b787751cbd00166d280a100ba01ac6c8828d013234941f980050fd219142d486208003369405080071b3a01740358d91051a02646928dfd014a366415993391ff60fcc00084c70316368a159c06b0146001c6ce8ecd00ba0ad46d280a5056636640508d91013234946fe800d057a0fcc1f281271b821a646a188df1d110af603580071b3a01746d280a51b3202846c8828d013234946fe8e73097e131c6d08da30316101c000429b801a028c08f83171b2d02960038d9d08b2028404c80a51a4902860038d9d0132349402e806b1b2200340518ca5023e048418584c5097e131c6d08da308aa11346d28d9f038e0e9c76684070556364c7908ec30dee4bc47de802f1b36476c8878e56800f0034051829b0142001c2578120853701ac6c885ab0132349402e828d1bfa0d62003c29b0896001c6cf429b80ba) (ReplayFast.packedGroup 6 0x24ec2808357245e288c76ac76505723d7a763c3571ec13b163048986889f14942274ec18ed21f94916486d86c221b2732c333068e0b340fd8e649b472cd42ea8b388fa70b9c19f86210ef618643e9874d1b45130e34a84c29d6f3adc5df8bb90baa2f0275dc617012a0a1275bcbd30a4a2f5c2ea8bd89d5f14945984e959ad63a1634a80111f061b02736cff717750c9e34a83269ccb36141218edd0729398e3488633239e261a72ac50721793946219934b0a3917ce2a1866d0cce14642f98e389c97244c0f5893e8ce716d43394e418a8636b46c68e398a86406a6b5c6051ad538762858e1ba552400242fc6b510bd386631990a29c2b10cc30488dd0a3a392425081489c27150c96c4e0f8d121b2c385d29f0dc9196634886f50d820d5430c833f0cb217b2125c5850c6617f435690a2807700ec13381d1010e1c2c1254dfd82124a326f9c0e3024135f66be8120913f182444f4ded8c123fba6f2c6dd06963b526e7c0ff1d5537063078d328f7b0b8c3de4dbb83ce44926dcc5430dc936de10191249b630d5c9398e329b5f0d4404a8617050d36ae37786469b531b3c90d428d8c220a326d2c5f90cda23726d1c687179d36868b187f69b3f17ec30082ab269936761e3902a91cf079c3ab475d86d2239a30ec75d22c618726cdc0291ad23d6c7cf4c8d8d621aac3284c819902320c8bc8c8c98a301fc8a547819a820f3a393d16506d51c36628852518250c5e7c2929285830c5c16043bb8f461e641dd435b89521c3209ec18706b60cf43c08727027936466c8855c9b3312a402083ba9b2f1b3c96d4d958ce6364e250849f0059364636786c29b1f43cc3d14d8d8d9e446c9d78570899f38e463c8c4d099e30b26c5c52d1859362655e92bf00c51636305858d04a617f26c3c067159600cc0004d85869a42324a2c4d312893606040912e9aa7073c6a94d79815202dc2454d75808e4e026b7ca5514b217245284d6d8d86410c36240638066031409480628e9303742454327a0ca0d8419387489ad71b3497c4d69865240426afc3511abe359e23e80bc9abf0d444fe8d67138a357c2eb89f69abf0d446b389c513fa17446af4d6786a211dc05e4d618d2a150c88d4d5f814227ea1f4c3e90b8d286e09a892091531abc35a82d103fe44944548650935b149c55348a98d6a07fc8a381f71151269e74c8e971aa9261e3198fba92434bdc1b9427d84fa24841a889ca84fb0d24357827d099a261c4c949a583fe0b448fe865103ee4494454c4431151264e34985470d8a4b2c82a498784fa13341a883490d5e151c08e8514929314944f3493386a21acc35a80d321f9117e292845e925b149c5be49178a8e3d2a47ec0770a26113491b483983e207f401643d987b2252408089168a2b36bc0e0857084fb0d44357834904fa151c6d78571038206449b9427d926613f427f892106a20d3413e88390a5a14541aa8f948a2b14544a48953125a24dc09b854725d61dec16e8e810ba61c5c2ed90a512a114560d280f90a2a201e2938c0e8a2b0dcc3c6878f0eca201c28a48398a5a2a0454f85470bb6174c54e90a5153109f64908351069a09f41c9c9890a4a261a13ec34d09fe0d4427e893312421abc1c989a513aa26d441c86930a8e1b0436282e505620d544c988fd0d3e201440687650ef21e4c17b833f06e2079c12282b50de609f422e899701a20da405d48fd91fa19f438b90a50bb60f6a4c9ceab0cfa273c85285db119d0e4e2af852513ce23fc4d383f107263aaa499c92106a20d341a489930d5e286c2968b7d12662c9c07c86930a8e1b1417281371d020d547734993935a14944d5492186a2350a483c907132603ec07c8a9e920f254c48381011241355e5a285cf168535561ab8340952345f4548498b8a5a262a6a7d19b130d263e559852b131d26be9e2852d135d352e33782f12419352663c84e71859350e7d9911c852b0a6414a8dfa9a733ecc80046658cd6199433892109a6f45ec4fa49558302255221bc203086d1d7e0c0875e9a5f10bc9a14d2983263e5a314c6050c51258633689608007061c0014d278896433a30fc6610c3d0efe06e83be9a4b1b749d444b58c2e12d22d6c6cd0b5932962dc8d38801f03740074c2f831e3b8a5f2c32d1fad2c0e9c993a295f702fc9a24acb80624d72564c69726412b0e2589302957b054c7a04ab58c0a4bd23adc6cf0eb52aae20d88949543181c7c644cb8d26132a54dc60526d12a360ca814e94fb1b6c8e64a6f869e4a3a531c2f1252927c630292908f0f061c3c34961893e482240ac0c71f89134640a84d092bb0bbc8e0490d921a09023c5c0530f1525560608d2e8703437c17290d886f30de41c086b692970aac2fb8fdc91af0fdc46b461f8cce19bc30f491da14a1ce43ba45318a623c4a475c3570ee521be1aa906a90db0cb43fbc6d10fed04e62aa813890131a2c86b8227216d1efe1a88ff883ab07549148ab48ee70b9c83546bd8dba0d2c80482be83ab23ac36781d4896b0f1c8a343d38d161a82159c677218107564aa84cd08fa2b24436886f05662b2c2819173227e13fc546891d15360d54550848f249605fc1b4836514c629f4537868705ce0c443b787730ee21de43fd87bf0f1e38cc0ea84b503560dc414583d305722022159c2b314c61a5436286c105620da423e886f1c7a4752159c47d12aa))) (q (q (ReplayFast.packedGroup 6 0x269c2948bdf144a2a1c12381eb19fa4aac6724545802a1514385c47d10d515161938887002a1b3430786291d4a11f42dd89a70a8a245c38545458d9a12643498551261e4a7c8528ffb0a89245e89e8529178a2f7c5438917091e19fc71f4917a1be2f122ddc60f0c4e10cc2dd85f903c6199c15485ac8c9f0d2c36686270c0a193c7fe865f0cc204e42d691650bf6458c28b81b9087a4d3a3c7cfd11c71151684b86e486eb1a5488d83691fc5093e24c8f950a8a245a00ac887064e00541278bb906ea1e3c5db8b251d5e287c5df8ee7177a091c2f98a8105ca07ac84787e323b239b22f9c3351d150dd61278bb9002a221c1938375176e17cc59248a3964a2eda2f9cbbf16d61b2c33a8501143e0ae42f98bbd11463b7c54048a38d9619d42808a1f048e2dac5df82b91a7917ce2198609130e17245dd4375849e2efc5b580150d96221c19386890a86446c1aa89370be626d40d288a3177a237c5408511143e0ae412383751db1237e0d280f92199228e2a18e508be7005434483270a86446c46f913f049e2efc5b586cb110e228c33a8501143e0ae42f98bbd048e4d5476c45f38be618e44c64909826a4472127c0152106093a3c7cdad1421093e127878f10d714b429489ba8f1f0c9c00a824f0f1e3a2c2948bc5093215441988e0e8f1f005412784af1ca90cae219851c849f005474580150d120c9c2a1911b06aa390427f86cb110e093c4a18bcd0a5a270c1958a8f05ca42e43b7918d0ee62ba2127c015064e1a247208887049e150c88d835509fe1b2c29685c90f1e26dc4df848f26ea46344e089950aee0b9c3b986871d691e3e3448e410a86446c1aa84ff11be186436586750a020cac49f878f121203fc4358e811daa2882484c909231a0ae47258ec7124524fe50b8a7316ea0b949ba8b770aee22c6123862090d71a242a1911b06aa44fc6d6878f05ca42e43b7878d0ee60dc492582b906d228223c7c6cb13fe2a2c15c9375231a07546a38a5a8a9f0c6c993432b8a861a2488d86cb1d4a0cac372819708761472127c6890a86446c1aa8e4109fe1b2c33a8be916e62f1c49f852d137a140451382b91d160dc43c6878f0ee21dcc572832b10d62a2200ac887064e005459a8bc10a9e093c2a1870a849f2f04127870a8fa7185c73e424fa0ca2bac17386d1116211fc5e988ab17e215d4236916326a6093c3638669145a186499588dd026a37745fa454f9782153c385c52917c5153e5e0854f0a5a27122a7c543178222c42a78b7b15d60b9c1ab870b145a17cc5fa8577048e1f4c310848f0c321d345e745f38a8610cc2f988dd0a3a069c334900f22351f4e2bb82470fa51c2e36785430a02393432f870a966b0c9c59a8bbf17d62cec59a8bbf002a221c1938be720ca2ba417386d1115e11fc5e988ab17de15d4236935322c6093c33486c714564cac46e8619026a37745f94b3b966a2efc1938b3b17d7150c5f34b3b910e2cd45df8327002a2cec5f3c52917c12de61b88245056a424a59dcb3b099a134c720869317992cee5bc88af16762ba434a8e3922360ac46d14b3b919e38dc40287791aaa38cc09a824526561f3c2468bf30aee1faa59ac5d5002921b634a886c964b14ac4da49a386ae38cc1b88245056a0ae48498a24802b0c9c5dc8015134e2ee42a190650a5a26f470e8d2491571a443ad9352802b2ee44d3888713462a241938bb91156150c29689bd0a9e1b3c2a182e517d62b9434080070d221bd472086e5099a065c754851d01ea10f400a49a39772268c4d3c52917b5268e33c8b73064e2fa45dc88ab110e150c3678511144e0ae429689bd069e3b445f3824726aa2b942a7c6951c72390488d850b05620da42a78fd4910f221c596847d134d221e59a8b2d110e0c9c4d189a71423150c89f917306ca492a4d1cb39166a2cb419389a7164a19d4365854311be45cc30c83550a5a268c2808a1105722cea6d1c36924952cee592879186e236ac3c84b35966a0c9c6d18b3b165a269c2a190a50b962cda6d1cda316752f4e32f86630a8610ac23f91632235269e2948b32864f2f4c344909d064d0e261a58ffe864f2f4c1938389176a2cb45dc8b6b1dda26d49118a811dde04dc4d380f9126d3bb630786750d9a3a942808a81143e3bb4777d19115b93bb68c387631dca38cc12387df17793ade94b8b3a9a8b19ac33782eb0b5a0aec55a4bd3864e183c1c48bb91782214e45185cb247a2eea420c9b50a4e2ed21c4c389108118a636685010cbe0b446d7909303b218a43a3c25f26b20aa4361462986a21b3428082d11a8a424c330865f0c4e16b431482511dda1b02146c6cd05190e2623e83279d6e1d1c5e98b2d17720c9c5408bb51d5e287c42983890a4e26d21c4c1eb05ca0d2c8b58ee7177a091c84787530ef609ac7b382b51df10c9e4518bb50d120cd41a383270fee2b741aa8eaf143e214c17386a5263a2ecc5de849307112f4e5e9927a9dcf0d2c98e4bd58a5a270a5e9ceb70e8e2f4c29285c91fee2f521c4c6870aee091c1c44eaf8c2e45da3a3ceb70d9619d47578bb5165a2efc5dc8b6b0e8e2a0429389b50a02287c15c8edf83d63b1c76cd18d15b91d1e5b586cb165a2ed42888a1f0572287c2918527176e26d43a38609177a091c69ed3551a7a2b72757ceb71d5e49ec91186750d963a2c2928b6f150a14b419889b915c2) (ReplayFast.packedGroup 6 0x1ef42768c008f7b17544ad85211546233c60080ff0d3e171475488050b2a196c8704207819e17540e387bd1a6e26cc4828e3b101a1e4c4988991065220e41aa8371056a350c10349318baa241427086538ca6274a3dec13306be033c290869d08ee2a421afc133019e17542ec835f128613843298bbe86bf17544a2835e8b271d941728ef70b261fea329c48f01fe19fc86f88050f6e194a1afc67f0baa437c40288030eca24c434c81c70f7a0d7c5a28c0d092629ea498d0df100a1edc3b288030cfe17542478a7b0ca603fc49846538ca6171253dcef70b264b9251eca3d18e104ce06785cb0baa04cc52dca5b18e129b68328469225523ce1b0906522560e2c4798469054a02ea52dc5d50b9628f62948c24943b148c62f4a058baa17645f549f38a5a2a72099c133019e1754295852d182d276e6008aa312b62dc45a549ad92c22a72329c595095904ce06781330baa27bc29489d28267071c4e0869d019e175426785210ca6254460b8c01153a2e1c71d8805168a1d9477b81e70265194e32989618a522ada329c529187a2d644b4867f16e106ae5c38529173d033e06781ab0d3a194c003895789fa1a6c0e389168ca7194c4ab89610ca62fa40d58521157e307c274896f01fe233c7558b5e922f151c48b4961819e06ac405c3e509fa3e542a3916106464782067c0cf1016255e4fa852d183d033e2e780cf101627cc2e7852d183524660df88f3865a0b5c1c540cf8bb600540d5880b12c2033c48c89da819f06ac40585db002a258434c821f0eb628140e3895711e626b41748329064a22fc6a192ad01c6081c11f80cf208e33ba479c67f11e64b1c2938b4e940b278429289cc92c31ef434c81c706bd255e27088f2925f1384269894c9233149c61848f38a4e257a447c52d0a4a2782405c1ab0d3a071c4058007111e23cc91549178d9e296a479c69511e5223e40585cf03561a74003891718b2173c44749178d2a071c479c54322360d9c1af488f8a4a306a405c6531886087c2908abf245606ac3de8699038e150c720835f223613344b0835516be437c9958805026a4bba378cb7116bd194e2ed81ab0a6f11dc00a45318a9a38f2212c525169d0d7e2a1842522350d761a581bd065a1b741c7835f06ba38f20d5c1c7035631ac5ed85cf18ce14c429b863f023a45b2298c1ab182206ac69e8c6b0b9e319c2908ab1187219fc4b28b7116a9148634c834f05d2071c6b48d9b06523e7c10f8f5b064a2b2494c41ab835614a460f41ab9a7a06ac1a785cf0bb6071c6b48f9f1eb613649228014835706ac69e834b038e21b20d5c1ab0b9e13662948c1a8357365c29093091a7a365c0d583778a522a5a0d5c5db002a4dfc0d582b78a6e18fc08e81a2835706ac44782b70267136440586f10cfe087c0d68f01056a08f40308132856f14a44a641ab8bb6079c11881ab12ae2d2462081ad1dee1da43b587650fca20343c6869f06ee43d43298645147a245c2f641ab8cfe13642e288051006202c40687650f761bc43c982f71dee196c446892f035a06ac74e80fd1e0212cc09982b7031614c2447c52917f914862ed80150a424dfc10f81c71a8620e4103823f06aa0da41b39047056a09cc0f380bb059e23cc4478b2a91e723cc53681d5140a24641238d8c91e738d41b84839843e1a64192928511e6071c92283e523b6048403680b50152081c11f883905bd223e53d8a1d174a091c135888f1ecd365e27292489b1b06b46f54d438a42491410f869900da01bc8ed832506ce3e62290c3e30c7a1482006c00d01c6350a531ca6325392f6e5ed85db18d5350e923931297eb2fd460d4d3da78627a64f4852d182134969e1852d13d12fd629689f297df2f845f5c529177d126e24d910c97c72a042928a8497bf06fc3d94bd781ca0432451c86b1145271631b89c497a718947f94bb9868e4e0a5bdcadd0a522b8a21ac4350bf52dde1a88f3a96e313b46e74b3b8c1e3a92420c6dd037a017235ec1bd20da1af4692444f889e210259acadd0a4a2b8231bc52d178116be2d789b48c6b18d431b80ba9667414412e48b186ae22c2592c60f24792b96123922c95131b447324a73a6b61b0a46fc35711bd296e6c686c0945b0b0c16780ba944f02ac1578a2580e208f250bc18f024915662ac80ba86ff1b441bf8d6c94230d8483491629413153432086c693ff4a9c74d854d22351d6634985590eb127061a5886c93773a6c9a749a393462f824d3c1e701ea1e4c49147bd86ce365a3b9c6870f791db61ab81ad0eda1dca4d1c52317ad26362198ec4927f20343c988050ef22ccc5f08b7113462b8a491d00b231e36ba48bc2452125244e1a88eba91f708fc429823a910f08fc11d804b10a7035403847dfa55203321f4c66d0ce20fa23dfc197032211149b6474381f623ea385c743060d187616b8f288b5f271426989b68a8b184491e41018cf216ba07dc10101f6244a193c54311b9005630e83271a8600542a2847d1ca9187600a85450d12221c30e8bb9213a3bb45b5461d8a8a420c00a8545110e11f44d3847d0a521efc5b88a250fbe2f7c123919124462b8c5438e331d2e461a2a2c545177200545e0860f10a5151600a870b0a8a005430783270d9a0d2c72486b71c5a197c09c89170902187248bc327002a1b342a2860f06961adc32786291a6611f4443913d0a0a)) (q (ReplayFast.packedGroup 6 0x181c9bf89e9224a2a849bb91bd03ce080c102832305e236541e3831d03e90c8e303857f0cee0e8a052c00d014a080c19482e91f4e259c35a83051cb201540e5431b8ba6173c51541178a8638e46c98fcf0a3102960528477014a1a5418b869d0a1639045a58489118a045c0f381f5958a1a7426885c50d3e20143b28ef71aae268c07f85db1281045e0068757022d068e1a882b2822f029424486cf125e2d2c18b81c7022e0d9c92541178d9e1a5488d86c314e60a94513801b1ab903f61a88f46814b07d418d81f506d20d9c0d181f5001a02940ff8eb31696045c18b869d0582142470b83690d2a19dc2c8830b158a127419181211afa382407185990c3e3c846eb8e251c4e1cfc07f80fd07321e641de449d8d3a253c2e9862e83eb02940fa8235062e1a742848b4b001a071c309849d078e14f40148f14893b1a54052800d040a071c0fa82270bde2d2c08b8ac5093a02ac05c848a8c5f25044a1449d862e4ab40068b4b093a07fc34e82c10a121a541858fdd14e61abc0668b711bb237446e687411b8507d600680a503ea0c5c34e850916961a540e38613255a18bc6a583c70a7a0c9401482291e2918be00680a50c5e045c5a581ff062e1a7416085090616221c0a88e211bae379c95587871c2d045e0068117014917be33b88130bde039a317c0e31025045e31881f5040a28fc08b87f0893b1a540e3832d0da20d84832849d14e60b64795838a893b270419680ab016a070c47940a596e600342d180a50eae1272052c00d0c26029218ec67f0cfa2562052ca5b0d5e0294196800d0b46210c31783170d3a0b042848b4b0eae2b14936831d255a03340e28b711bb637246e685ab03522c945d54a5b8c5e00342d18b4b0d2a29cc36180ab04360a9411e82070eae01c2052c00d0b3a210c31783170d3a0b042848b4b0d2a0294956821b14e61abc36880cd0eae221e5628b711bad210e0068613001a16742d1866d257203943178b4b001a1d5c42184390a3d18be00681c70c1a296c3178be906d23bf479380d7110d2fa636686950d8a18c40ce8a3f838e056a517ca1f0ba628d2467ca2f147d231618b88cf0cfe19f42ed8bc889131b3c4978695038e18c44628488974b0f148154b4b801a1a5410f8317174a27b45a54ba5801a15f48154b5181ce04325a5c57d216e0e7c8e44a5b8d9a071c74286509317262c6a7446f86de173c2794317801a11bc18b488784860c6411e446f838e046c5a54317801a1a5433b81c716a20c5c7ca811b08de07d41908564893b0c6c1918886862f2d44006849d0cee1a740e38a5b0a1a2fa410281f50b320c5c8ed839f17492fa6237800c974b447c421446f8236184c2374b5196a22dce309800c96e30bd438b85d30b9e1d0c5df4b51801a168c2cd8581038e046c5954b258b9e176c5ba463186ce18c4971449d801a19dc2be849d043e2b243098b24958b2b142e791d6958b2a3c2e98ac4969b04d49c44b4b8c2614f25a4c6dd1c8d259e1018f9e929f253c294896692d325a4294895093472d142928b5089e74e7460b84f312a10e8e59593110746367a421c9a30b9e176c42149a39346174c51e4b2b840a07d40164b25838e435c8de8205005917be07185ee8db30d3c36c4ab39bfa35a24d8c3ff1a9906a64d881a50352259a54cc4e923e11fc60e3802d0bde0f1486441f983f216043f8446f838e168c1e288d482b7120423780ba801b003423e815a93bb2ff42928c3092b32ffc2928c32925f1a541b4854d0d89164e497938d17f913862928b9089b313645ff84e1129d136627684d312b10e065d185d316e5056e2c984d9154600544ee800d13d21a740ad8c6718d2304433e8579164a30e454c9185091e2d541c08ab082b7164c26c8aa3002a277434e85cb18262c9461d8a990cfe2d5c0ad8ab2964b296c0064aa38bb2452254cc695038e19e419482e9069e366c7cf850924c222fc0f985650756481226cc00d08f21362548c523181113662c980150bb2174c26c4a7b8c324b8a4f4c6cd038e29ea4eec9dd13d227749e14a7b8c4e3a5252dc60f0b3e071c3ae84cb090202ea502c96509ca25324e7c52b139d27be5598529153127762e5859313ba27ac2968c1293bb172c2c9852b0a52273a4edcb9b0a522e0a4e9cc070a4e27324d9c4d918cd154e24c855292af1b6c1ac865083c7078c2ff448788e6121c05d4931a40e3042482c367017520e635a92b2901717042df846525bd1ef629285291699194e6fe817c8b2700341bbc1c71649081e02b91f6819f0ddc558400d8d3a0034103800712ae033c10385cb0baa296a103c00d019e1764103880b00290d762ea835d0a43305c29589d286bf14b44c8435d8baa0ade294852d13dd081e06785d50bb2081c5f08a05019d081e15b800c826714b4612400d8d3a003400384770265056e24784d321be164c402400d840e003410f8699019e17544f9867905d20ca42648325255a066c0908d7d004e038c2c282bb02b614b45a2415b82b614b451c82471851081e06785d50266233c17a835f13b5003609980cf0baa176434e81c7040e1ef4329835d1a6e2644922800c86bb071c290835d15211ef64ee835d1799194e103832d0266033c2ea8653099a138435e89048ca7081c06785d502661ef432989048f7b033c2ec81c706ba0052103c133019e175410389dd12b6) (ReplayFast.packedGroup 6 0x128e127820103e6077a24ecb110a522bd21c0c5532506047a191c47901f9093e1a78fa7061204248f341df869e37f48f383028353093c24e413385d61c2a07ec1df035203f434e800704060c5c0d4813303be0c8a099c1df035203f434e8007040604cc18bc1c70c264dac1e68a6e8267176c0d485d303be27e42ed85d3026506a607e81a9062e0d3c29f431788fa0c5a1bbc66d26550c5e45181a981fa077c18b81a9069e174c2ec800d0c1e3e1c58b8d33070213bc23e8aa2862f00341a6861119e607ec1688e31050e3b6c11e41f58cfe1a0457e41a98ba6176407e81df0d3a183c23e8d33135e07d472c8e5709e214340e281a91bde394c4d841f59a4a306a07ec1df03ea03f41bb80150de219dc30a852d062e0d4425185cf1e8e2f9a251c1df002a1854296831706a219dc7a384a286ef03f40fa837706a214fe7c38014894714a45ee437788fa0dda1dec61113490dde45180fd83ea077c2ec85db0ba60ddc63e8c250cee185451e852d01fa27e21bbc47d03ea077c1bb83bd0ba617642518c1a89c707fc6d743bd877a128e33b86cd0a010ef60ef858086ef07d430881df06ee22a4168914703fe110c14343238b5e1bc218dc9cf182507d619184e303ea077c34e847d0de213b43174317937e173c4e141f58646077c29f84e30646077c38b85450de2077c2b9868103ea0c5c1de91bf0946173c8d3857917e50c5e0ef85730d0206f41a587870b9e0c6c18b8bf28f0f2fb418b8a288e2f138c0ef85450de2077c2d7d3ab0b9e2f520fac1f50b9e2cda2b9c00d15ce173c574454588fa0c8a1decbed14522cdc1de8b7489c70c8c0ef85db0ba6138c274847d1849138e271832303be14fe23e8ac489c7174c2ed832303be138c29f868108fa07d45298c87077a2eac0de834b062d0e062e985d903be293463d8b5d077a0e0229fc5d30bb6077c006847d16390c8e34e84f1064614fc5408529150d14fe191853f0a8a00540ef90db1d4e079c2d786130b3a15cc8d384a30de32eec2e78bbe8b5f3a9c0f3801521d61b342b991a70de216bc50f8b2d177a0ef45b545af8946436a2a2c00d16f514fe451832383be174c54c85d303be14fc2d789ef0ba6176c0ef8a3d001a077c36685d30bde436c75381e721d615cc37883230a891bc6875860d1d1d17be5798529161d16be2e985d9183616062948aa28a7f174c0ef898f09c7077c2e9800d0a7e138a2a2c1df18462e0c51783bd168514fe38b90da89c72bcc296899c86ef174c2ec8bf4862f3aac34f80f5100a05dc3bc8b4c83bf077c05081df109e0ddc18b84e3177e287c5de800d15ba2a042c081e721521da43aa853f16d60ae41358b2c8a7f138c18b8a81001a2b742c081e721521d8c7728ea703be071c29f8741143e1a745db913d0de224248f5453f936a228c293853e89c7077c427831706ee176c0068af703be071c54e84e30b02079c75384cd09ba300434b891689c7305c2778544889f19dc470435f93fe050c6dc4317862e077c1018580862f0c5c1bb85ef06be00340e38525089e138c29fc4cd0d22245c720927689c71a7489d8c1509c647a415c8d471d6d113e2768942862f077c1bb835f062e15f40e3844f0a522f8c3c391d2889f077c1bb85ef06be0c5c0068529089e15142be800d038e1e1c59a444f95c624fc71b43178d3a003418b886b0a5a113c2d7853f1a710c5e18b852d0a8a26521afc5ef06ee077c00685db06be1ecc00681df06ee176c1af857d038e14a42928ab70f0e2ab23d9c4e90bb60ddc0ef800d0a52149430f85450afa071c58487878c262e942a190d725062caa30fcc75173e2c4c52483bd16b115163c38ea686bf0d7c27485448bdf077c36885ef0c3e0d2c3e2461f89d2210a2f7c88706ee077c33b87b30bde187a3d9c8870f66077c33b800d0bde35040f38ea716f5221e3d98843838e21ac227854308fe22aa3d9c7b306961b443e281de907314a458947b38bb60ddc0ef800d0f651fc67ca847f22c51ece1af85458a8a1e1e0f38d408e8319dc2f746f18d3a30549c48eb68c3f14a48e945ef8c262d222c0cd4103bd1516753852d133d1276577852b132d122615a861910710dde0ef81c725a9093e296899a83bf003434e824f002a17642ed849d06ee320460f8b1903be2e9c2c084890c2e2afc33c834d1e8e15122c0ca4f077a2d7a0efc0150bb6176400683771632307c1278c430d3a320424e85811512077a2c0c5db0bb22d7c2c08a4e83bf25bc0ef8abe8b031b442ed85d9001a2c6434382470a52160463545998fee368496487b28b031a7c40285250ef21f8462d85430cb112762ec84dd09d22ff21dec24710d1093e00a85d90bb6093c27484ef183e497c608424f802a176c2ec800d049e0ef460f849d0b021b3c28845818bb6176460f85458a522f6a24ecb190d022afc378896e89130b8c3408e370a5a3a9c754880d134e27d21dec1c70a89093e00a85db0bb2003434e81c7077a0ddc6408c1f091214b4294852513ea31ac62d86cf049d122652786970da20d1c19987590fee2d7c6d08eb3048e0b5c70b8395259214321dec0150bb61764006837712de307c55f8b1901fe436a1d1c68105c641e2191c4a3234d0c7660f852918d50c5e296898485e31494582420581c635720facb630ba62ce2052c5811749003618b8695001a19dc0e380a50afe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c1a386790d52273c199824301b6080c10081f303f623cc26b801491e70f3c1d08609220a162c2ff860089af135c1a389cf06661b741ca856d11e64d5c6b883f889af23cc9ab850709ae35fa479c0db113e0d1c19988f2939f0ccc06d8347058e273c989813313a6088c11f49d3858e0b5c16c89d2939f0b6410189cf000e0b1c16b82d901b6274e44f8d79077e3b3469849cf8666036c36b889f1cc127164e285a90b5638a24e2ce050b4e3832460d2a11f211aa636d8ffc8bff0aac12b44758bfa17fc04185b481b723043548bb90322036c0e184751421230646086a8866b0cd473546a9807e1aa24e1c029003e04324dfc0ab016a070a4d8c613078a3fd20e5c2e903951d2622c874892d7254c294896a935700cc0188000934f09043fc838c934b1b745ef46a9934a269c26684d1066a1aa24d3c5f3138a0ccc4d285f30dba0d1c4d38545098641a24d3c50b068e001c1018ff11efa007c02a804707da0fe61fc8e24934b0ccc05e85071cd525261238a3a900f201c2968948900f201c4ea48f38da223cc180c74922b60e520e5c3010606014c0e549a3854a19024cfce290b5638321fccd7707f2389a4cecc750a5230a219bc68b066e1a8a4cdc6951c810e4e1c9852d2371265e34a8e38925b24b44d5488f911e274a4cac79508410a7e6d78913053e48424c8d30f223a10bc0a2802c931f0abc3614985941614a4506497f9dee2b424b0ca470a5228da4adc52d12fd255e8ef916e8aa71a4c2a949318afa24c22d0c66f05da0bac2d083c5079a00b24a7d1b3244a455a26ecc0109ba2efa4a2c0e103a525062958bfa927f28042948a02925f29a42948a6a9253029c05882de924f150c8b349258a5229d248fc8e7215124762868f92922f19a488d43c387862bda470cadb0a522b5a3a1c6cd1675156e7ca86cf0a8e1c2c05b8f4a8ab3156c2ac40fb81f61d0c4c246d98cf21b620a0c1230282049239fc0b90e7d23561a78d9a8a93008c2a448bb814a2352454c6d10985217e06d8d2890171b3c49747b3869629f239fc0b3260d1cae0c4931e8a9300743954535830a14d21c1c12d070513f6357885e89b313f42a4424f89b24d8a00bc07b002d0826104824e8dcf4ca43ef4285973a14a45c2408f8c2e023c89b425f850e097c14246e1922636bc12fc2c304bd18f60dd81768b0f18f46d0457b8c5a1a44852891d0906202a02cc09100b114f692a88a88a430ba433c811b2482491a276c4ed0a5a14944cc44ed95da149c4cb43c395de249456b91fb14150c8e467832318a6091c3de43239816091c189cb3d0a462cfa0fad1b5180903f60de92bd01ca4d3a07bcb630b962d7a01fc0fd0786173c07b803f001a071c19185210f660c4c5798a61124e03fc2768525160e1d5c30981e70a7a17144a081f48a4303f448b80f686470f0c2e7803f001a17bc189c8e101ed073e586852915e103de07e8477001a0f0c2ea803f06462c34294867c807f247c1e185d5007e14fc48f83c30baa253c01fc93f0a421ecc48f86810786173c2ea800d0d3e200c18988bd152e30444a688bb183a0b8c75390db244a00fc07b81cf12522ff2189c52915620e8c4b241cf8ece41ac18981cf0532084439f86e10af612543734521923e0f0c2ea893f0a7e24fc4a2891f0786175407e81c70a42161c608894d244a0f842518333170206b48ba8b408b0f175407e800d038e14942948c4f1c6e200c3b383e109460ccc5cc8587125230e22c3c8eb16a90f862c383e10782127c9b0494f81fa071c2428592928b247c1e185cf0baa306c49f852918cd24c63488d94923f03f44f6893101fa0c8c1e185cf127e11bc3ab81e71d4e27ba30fcb130a522bda206c219081a16221e1c7b306460f0c49f84f3123e19f460f8c1723a2187c54e90db1d4e464c07a81e7147236bc1a880951226402c166829f059e1af60bd928718a1187e006892909e638dc401876718021af4199861e8d7b00340e386bc923f1ecc49f891f06460034294852518aa24a62a88380923f24fc191800d123e20e44b483a312c1247e49f800d064620e4191893f0f6613cc00681c7123e38dc4018767064614a461e8b9f11d62d6248fc3330d7b128c01481228c3f2e1c4758b448b330ccc35e454586660f2e36e859887870f2c191893f09e61ecc07e800d07861d5c0f3854512523a9c48f4545864600342948b1307462ada1e5c323127e13cc07e800d15ee24c454e88e71d4d0f0e19180fd001a071c1e183cb13be151430a85290c3d25060a292b4927f11dc07e43cb8cde0bac17683cb24310f0e7f88ead086e04241e1493181fa245e101875692132e9c2e58baa8b331a443ad859887870f0c8f348f388b6117485148ef93e62642435c86b0b9e4d92470c9ed01f923164a28c0109da256a454c6911c81221e63585cb18e121ae4fc85cb13e91ece07e84770a430c8c07e87b3056e27b42904843801a2c642e58b1c8f670adc3c3c5cf06370c6c294852d13d51c9e96b83908e2f116c22e87268a43175469e42b7856e1482385cf9511de1d32242c4851f2a3d143a6467f983e134c62144e5956e139454e467d801a2bdc2ea8af08c5f144c6c446118af23772178c2f115e1154e2a985510dc916be8c289308b0319f40fa4545838e080c537436f86de172c29fcd1f140913be16c82430482440415782ad12ad) (ReplayFast.packedGroup 6 0x265c1b38fcf01e5055e1ae803f0cf2055c1a7868c82af0d7435c806f007e0d7412586ad02ad092e34886330b0a092c2df415780de0d7401f838b111e4f04276834706ae38dc8ba8805101a1de43c98d5506e2055c29f82b90b9627e21aec1ad007e0fac1ae42bb80de1a4431985850e5a092c25185c700560e9c1ee82bb1cc50fae1a7806f20ae0faa125c5850c661a44721824b0bfa1ce48e746e18fd2272a2eecd550bba38ca2c3c9090baa173c5d140f7a23203da2a2c6910c66161a0d6c545007e06b43a185bb1395151623e81ad865201bc2a281ac8d731b3c01f86091d4a0e2c44746ad899a1b3c34e89930baa13ba2a2c6cf007e182475286ad099a264c2a246ad807e0e2c9e084ed068e0d5c17386f28a7f25ec292897c8717150c1938e51122d06b60378329007e18241ae8ea5035a14fc4a7930b039e1ae4122838b10d20f0e2948b54835b06b42ea84f2835b01bc194803f0c120d7475285d50c3e25a43408e37100a20343c98603078621a48ba8245035a1ae491a460396b214a45a243c38ef218243568b7f0786148c1738b7d08661ae44c3824517060d142ba81350c061fea356c6090a52149456d8b8f0fd210cc5c68987091e2e6c2ba87ea8d2f2ca42948b2686bb0d7469e468d8c123d1a329ca910e1918d68e892348c0712347f445f392e22c6c5b0876d1889177612281350f9d16ce2968af888df11bc34f406d949214a451c405980da01622c3c585204a390c2df45458b26175446244ef918a49f20e5c60b277904367fd81cb0056043226bc04b00e1051e0a3851a89872d841238a508757037416f41dd875607749104473985625245a3445f83f61b821d2c02b074a0f0418181fb077e36ba1f5c4a307cf162c2ee83e6821b162c086438b96822e044348af0868f117c4964333a72230b2181c6091f2217fc2fd42eb8b9225e20f1c1e309ad08262f48c8083c7176c2ec896e83bf141c286868d1d3d072e1f5874f1ff602e40f1410d8c0a27c42fd40db816a02a416f406f8da2130c023833320d201bc06d82bf06c60d9471e40db80de011c199834720d215144d2847301b6080c100810d248e479c18180e901ca4cac91181df11e6072c2e4820883bf00fc44f806e81b70ccc1a3906900de2694743866b0fee36841b183650e2d01be2c39069008e0d1c19980db03e608042d9866b0d220c0c175802d03be039403784ef07160b1c16b8603244e272a175c34706661b448348047021a17cc1754473a33a11cc8b1410d80520ccc2d983470cd60c0c06d82010219180e36891630176268c1c781930d8d17ce1b1836522d916ce199834720d21fdc1b2836322da011a2c3c6d11bd901be368806f0466273c8b1838c85d70e3c1c682c705d5126e3498639247110de31a85c0885344542968a4a87cf10c47c843dd8b16180a1d8cc5d0a4a30821cac52516150c266a48978860327ec2968c2685d706cc8b6420993f6149c63041cb93fa149c63241b7a03230b206dc67906660d1c18490870cd619bc175931320d2036c6ba804700de19c46d083dd078210a41d840db8666090c16b82c70666421c335931320d2011c1a389d51b42161c1f18876815b00fc05e4049822a272a023c333015a011c1198049068e39d42f94047815a0d1c1848edd0be602b41a38309008e214a056c8a9015a036c19982bf0cf22d243df80ad0666036c6f282bf05460406836924a81b741a4056833301b608241a382031361036e6e083470666036c18181011e7e17ca06dc2eb05da19ac3389069015a0ccc06d8347086e247422c83010916456c1f380d10ca5040616c9069020202b41a383330606042408380db0cf2128c24d8437000d0406176866b0666036c83f866b0ce21d2448e40ad815a0ccc1a381ca815b0d1c0568101015a1b7419983470b660e540db89be8b6741a434b80db066602b41a383030b660bb492382251592227c3854697815a0ccc8348697068e269423691628d2f0d1c05683330dba3cfc1c745b3815a0ccc2d9834706121b7479f83948b670b1c056834720d215142d9462394a2175c52c45b386662752056c33301b602b421bc68d20fd0cd67bd8436815b22a46e086230d2e0cd405643019ff6116472b830109161ab40688446815b3fec199834713a6080c0fd81f304023cc405689a6866b2a94311833301b60d1c1f3833506120c0c1769246866b036c3118697066619e4121805305fe07cc19a85b304811a5e3a486239b8241a431186971d5a001a34bc0db05da19ac338891c8c47036c34b8333068e27ac0f982010c46277c18146238d2e188c28687fe93d7036c34b8333210e277e33882ed12392756843823f05d6088a4e9c3330485273e73c85f2937f3cfc967811e91e727dc2938c5c8e171d3422e870a886f161419ad159093600b206dc333066a036c1a3843702123b7403882d70be71b441ca443786660cd406d8347061208cc9dc83951db637d219ac5f30a160cd421b80db08821b4475245998a4a2be221bc43701b6166436e913d1b821ab44798e7308b2111c046848a921b2be42948b148b33036c2cc84d11b820d1c199830108b223ce6bf80148e4f458c393438b8482269c48687f90dba0e2a26bc9790bae25c21c5c9bf0715036e199834709ae0c2406d8679210e19bc023866b16a11aa67f489ca89af036c06b903a81b7)) (q (ReplayFast.packedGroup 6 0x23e550803e80df1b4405a80b706ca2822024c08f022e023c08486790266029c024849912ba414c04782e90cf24904559806e8093023c09982e90cf2042419492410092045446d84a280df023c174867900de0ca4920811b0992148493086b5043e08e41ee923d0755029e037808f021204cc1748329023a1324024867920223a8c7f686b503e608042908335014e211c42b889911ee07046e24133821204cc2a883810a2904ce099804918ad04ce08486cf00de023c3a6863324be012428882e08213023c08481178d960cda084c14b02120ba4047821f0d220c940cd80490406048401088d50179042604786910452080c0a5806f0cf2045c1a79057094600ac014801f093e04240fd81ad053d0426024806f011e052c08b82030576139c0998109026e15dc29481ca835b18cc30581ac8453012462b82038452023c101869905d2052c10f867914c64ab41bb4229811e080c34c82e90296087c024929d004223544034203811e14f404786cf0a221514037857b00920b820eec6cf0c664e1c70c8da904a211ba0a5c06f0652045c1a7814b0dcd072e58a8c3f16b62e8434382ec8297045c1948743011e0d3c024806f0cf23d1c34686170a7a0b8208bc049022e02f2099cb6712ee2ebc6258b210eda31da08bc08f0a7a0452084c84f011d041e18d861b13a1023e911808e81e70f3c960408f8092041c04780f30e860d3c33c810905d2259c7cf81f306ba1c2c62b410980de023c08380f30e86156c0248c570aa2386a083c0f3011e0d3c02486790d1a1fa462b408f81e60d3c024806f0cf21d0c0478107099207ec22f8617107e00747a3814b14de14e2083c08f01e61d0c1a7804900de04cc4b38f9f03ce072c33c80f3026635a4083869505d204241a78f9f03e6023c4b3832907f208a41ee874303ba071c0038565022e142420e41cba73646c40db852518c22d4c5208c630572028a099c049011e03cc3a1806f0266080c0e582d505c2094c2948c73187e2d6c5d08b150aea1a14176c8eb091e0b9c75a42e185aa0b848d842538d9e150c129925685c30b540db92890a4a2c2c52085e518c50b565a38af9171228ec616847305a9080e0798203062d072e5d485f31b7e130a099c0f3069e41d40e58743009201bc09985390295072e10186130b420c1a099c06f0092023c079834f20ea19e42278f4703960c1c0f982010266364c2a18519250610bc92341338b0e0d3409981a1088a05f2099c1330a4a2c2c1738b52839703cc1a7844f0d9e0124047806f05c219ac17681cb06be161c1a68177034204ce8d881330a4a2c2c1ab8b52826746bc1b985250f26318432e8c36811f03cc1a786790d1a023c1d783290d71023e037834f20ae07ec04781328d7301bc079834f0cf21a343a18049029636dc29c447ba13611ec40044e79712139c4a940f38092359c07945878b0e2e221a6cba916c231fc6108b1b0be6320c8d7868505ce3d72079c0f30cf20d3208ac049100d03ce35c85150092201c08a80f30179145602480bd009201bc28a434d869a185c7a3804901791ae60378329009202f428ac8070a861454356c4771c391aa6729823c8a2b1b3c72085431c2619a448185148c4b44fc32045fd814e01c22d6c11d1c791376366862709ba16b2261cc83190a31fc8ec84c3190517ce58d8c8316c2388c52845c78c0217ec31d903e8b1b1a0c37244e795f2300c5a3876d1831094e2a186cf02c2139c129458795f2303c6018c2718422d1c2c3924d05ce1dfc32e458795f230ac51d8e23168d072e2a192830ce219ac0e5458184461fe44c74539826e17245b28bad18e6312458f876d12e9139e334932a890330842738c6c88df15341b543a59c8a3acc361428d86d629ca129c6e503221b1209bc1371751072e367835f2655052e5b4897917622c8c626876d18f104de2f98c6c821b153c074d3410d89024e0a5819703321b12024c679021a13240fd834d007e182c41f80490c6616144c3923d012636140478f47085a122c90093288127043401f80490c6616342c286910c1620fc1a681fb0cf244149be822b050e024c9c085388093043409b834d01d2361433c803f0c163d1c02440e9839604dc07441cb851a043209bc679021a01bc01f860b069a3d1c0fd808f107e04ce04a8daf12260b0c12981331bfa441421883a51f6104ce35e817c81d319e4086803f0c160d347a386e10cf20434264803f0c160d347a3869d090220fc0fd81330a1204dc11b81cb08de270c78a83c9005a2f5c07486a888df0d3418382ed0245072e34e8006826f19e4086806f099200fc305834d1e8e160423788050ef207ec240883f039609142e3834d007e182c1438093060e14e41708d2f10d603dc2c38345026e38cc38945c7809200fa29fc557253d13767c486c0821b0434240c20302af449401f410d82ae043401f86250c0a1cb491e44758d32087c453443590163bf21fcc695117e3a4c53141ad88ea02042da8435005904360d68157007e1374313860504021a74882847908fa12041e78015021a40ec27881df07f113760ab803f035a35147d3803f0b7611f44e543eb89ba134c2748bcc87bb1a541b3821b064908e68888238875f0d3c33c868d07d50d7685083af261d0c168298990822b0ba408a8433060a07cc181866d1f663fa20abc00d02ad03ce6b0880b0a86) (ReplayFast.packedGroup 6 0x22bc5f78271099a4ec41f5427188ea2fdc0068015007e44940f38ae90d021a7c4028765215209c223ac47504e1132684c8fe5101111d65df90cb15d20b8c34486cb217a13344a18529245e03fc5f08763062a1d9c086906b091e47fc3b94375865e1322138c049151d043623a810d16da16645e38271179a0dd45e7932f0c4e00fa1bac10d21062db2138c10d16da09c48418bce84e309c42e78bc8821b04342b98a20821b13f40868bb3114a14a42928bc51786150c1ba410d821a2f2c2cc8bc709fa09c45e48579114a2b7c01f82e3179e4e1430c88b1165d13f62b98a21021a2f2c597824709f915ce0868b2f0b4216645e386cb231a068c56f89b711be24e2086c573179a09c45e4810d0b9e2f3a2b9c6270b1904363658689231a043435144fd979a0ae459784fd26aa15cc8658bce8ae709c42b9458d8b322f1c97d857f0d9a4ddc2cc8bc703b30764892447580922a0a138c015042e11d42c885a50bc20284510858d179a11d45e78ff716da2b7c2be85a51a561f7438087d91d860ae40248a8303ce42a43b487551d1638bc1388235044e08c46c18acb1ab111d623a8633007d163631684758b6216cc5e68a9b08ea10e487244758b1a2f3c5e3834d0b662f3423a85b08b6716345e785b30baa2f1a2d9c5b125f616142d98df91fc116ce05080148b6316342d0c03f179d16662c880148b1b219c00a458b803217f22c3c9ab00c9160e52f852914b909ce13986508aab017c03d844b0e2103960be817901ca4cf2288c4bf02450fa634486cb0d0615548b942f9801a0d320ecc1d904ae09cc955862b0c0a19420a5c5991616052c1f48b150a860f620a5c14b163616cc4d0890d0d9e150c17c449988663ec4288414b8c1216cc4d0890d0cee2d242a1814a87d314a457c414b95aa2be444180490d9e154c53381a316020b94507848f02962c8412383e90dca066c36243e98cd219ec3488519163e107c2f8414b9b4a0fa424c814a85f3160c56a82f90b0e2c8a17ccaf90c1e1b64533892b05ca03fc17c876b0aa642945808b1f091e19722c3c5d708ee2baa2c1c6dd07b215ee1f48e148ab702ac054836a8aab066c2c6453d8e4a1ce48c544fd95be4d5459744e3a50e456a146c6cb0d120a3405b854d0a6d094e34a836104a64192166c2cd09c510d6196843521860cb411484c90582142427e8dd7001a241a24dc669093514e6013801b0415114670284511c1514de312918a8a4319d4365850081e71a540798e408a2b181c5a445118c2615fc1be84330b8d13b62f6835514f5139e30691bd0b06029401644c9869608a210bc57d014a085a262c57f0bf1130e4ab82b9119d12de0f380a2878b0f141e691da826f1a6409b44a3a32a30aa215c42b12b628c21fcc52518c10d9e1e4809121350c0e1f3834b086600740488303213619b41fc83671cbe237224dc66d0ce2298a24cc0ab2495124e56685c9158d1246739910b088d10d611486b304731b74230912b06c229b44058919086a08e405d447b80a6082a215c5290fdd04de071929c81e7202c34a8136804b006401280f2875738b421580ba869b0eac1a64367879e2004919434d86ce0d32237c20b03b23d52218c6690dc90d362ea84f306ee0d3404a85910d3a0f7c01f80490bb200542e5833b0862143c219909b082a10247138e2b1a4e3c749a34431807e10c42c285910bb200548bf837707be0d341a886e68863172c2ea8591143a221a1a6c5d509e600fc02485910a8a0d32216ceff15950f7e02480fc878310c41e0858b07bd03f607e803f038e0ddc2c8846f012a18248a7834b085a4aea237c46f007e17642e58479066e24f45148ae723262a2a237c5d509e617544d685d50b2211bc41c867c88df17548c990db147203fc487445f8aaa4b12217c61720ba0d2c3688e8f1c9a0254805934f01ca117c217839088bf4a9c2fc86bf11b90ebe84983af1b5d10be8aa86c50d8606641528f2c885b06e40d98617012a0b348a7909304a202ec2168fb108d64b3488291a887f3183c36d8e8e8597023423d82ca87d310cc0a1851c87bb038c26d4327942a14a450940fd86ee0c9c1ec854301f90f6683681bd0dba0d2c23f88ab08da1c9a193c6dd069618247688e490cbe0c9c1ec80fd8a96153418b88411422023407e43d9a0da11fc2369352858b06f404a934f033241b4162909310820aa492543af83b21d1a1d5c5d90b220e0623c801486ef0d9c2c885d50bb2005423c82b686cf16442ec853686bf1b7424d87f086bb1be403440118d9e00421a7c27d06a50046405869502661b04008854b12090d362e585d51576210c8c98a52866f18145e9423986c21a548328335225618ec11c8d7c866b0cb410f8252865318cc3a6431785ae0b1c83480ba860f01249b842ed854a289a170c0491e9d0b560c488fc857706042db429f81ca4a9a149c6331b5109de158839084b70f6447f42218d323a3412e825b1c8a2ccc05c8221098a0fa2129d2851ab903f60de80fd137508e619686670cde0d841ee8a7284530d8434a87f682371d6408d42038c4e4bea100c3551ecd07ee149873a83e73a6427641cb8d861b1425b85b0835b18cc97d414ba77e04ca09bc56324960d9c88d41338c7618e405d411b8ab24d4a08bc6d106c64b6a084c109138e124c4e44115a3023082084c491091e275a053c43304ed))) (q (q (ReplayFast.packedGroup 6 0x128428f841f212a1f8c05e82dd123d039e15b80590352041c2e4806c80b3432c2d282b7014e0acc1938049127e0b94083806d1432143c4c2835701ce290c18d814703d201640c9841f086625842bb80bd0286186493586210fc61f9c12482dd0ee21e4c3bf8e9906e6355455e87291dd608441864143a17a462c392853d0b82155c8108413047902f688e8e5480b30acc15b8a19020e01b44c280a7009224fc19382e506ae039c18d813506821dec16e8e9901ea050c05e8059039502f605382b30d9602f20e5c07f014e0acc0a282b714320c9c4c28357009224fc09a83410ef21e341b882b5020e01b417280e706361a2c1f0802d0432162411e84132179050e15b8a19014e0acc193898506ae012449f813506821de43c68371056a051403f810700da0b94073831b0d1619d499f81430f0210340164143856e286405382b3064e26141ab8049127e04d41a087790f1a0dc415a877b05ba3a6407a89210342050c0a2868b0cea0074048820707920bcc6fa821d0d420dac0e5850683270acc15b8a19020e14741a481931dc642f21a4c51f0942127c0538049127e0c9c172835701ce0d2496183cf02224b0c345817502ee01f4357802d0d42102c2c443498a3e128424f851d00da029c024893f064e0b941ab80e706361a2c1a487631d3203d40ba817700fa024404686af005a1a8472e840f0b110d2628f84a10ce2029c19380491dca38cc12291bb09b61ad422392c10122364a0a3c049127e029c193835705ca42a47b086ed1dd21da43b181a1026a1f543f28ee50bba38cc4b082450b2e15dc1d981c70c8a17ac0a3841f0ce212848dd84db1b261ad404884468637290c024893f064e0d5c34581e721523d8477487690ec604d43f28ee50bba4aac2eb8645217a3a2c00a8147044e19b420785c281cf1a2c33a8613105a435c052857d2132079c0a284a12506039c376851f03424352189c14509423fa215bc521014d0ace0538521119d041e33a86d3020e3e020f6c7bd062506a652285291469051e46787cf0a3e4eec4b04107814e0d4446786d3232203c623c80bda17a154c28340ad83ce055a053c147056e272c05380ad1a7a19dc30986b70d9602f401f84c50c661e1a056c0a7077a06a4024898b05c6051c15b8377017a19d43658ed10d6e274430b842b03d602b44d78ff7211e0c6c3f186bb135102b6024898b077a0ddc05e8675014e1b2c35b8617085607ac0d48147056e0ae476389a8814f01240538d3d06ee02f4344909d135e0d3c15980f10e4a18641a48107135e262c1a981ed0159041e08389a886930ddc05e85770aea27449b7831a815b0ef40d486871396123432b8495092e3fa428f89d1083e17ac3f187e705ba1dc43c9877f015907b64d483bd035204d46aa877b0ee223aa078c04913160ef41bb80bd0d1242740d4834f05661a1c07890bd0a0e1afc39c9141028e0adc2e4831a820f0ef40d486870fd61dbc47540f1877a0ddc05e86890d5e06a417189cb0d8a462c30c86e5032e147428d841f086612344e88577229a49aa056c3bd03520b8c4e5850f069226bc4d483572152355474c913121ee0dcc0f681e923f22af2053c147105a272c05284a1077a06a4024898b05c61abc056842b0d6a46f40a3882d014a139c00d8147105a1acc15b89cb026a03c44d48931020e029c892410786362744083861089cf272c0a386b50092262c15b8fe90a3e274420f84e703ce167c3b487e5212a0c6c2be84390b35167e1de90a90351139e15b875721ae228c2e8831a814b029459588ba828f272c30788350b9a34f4273859f0942056c2ab81468be311e472a45cd8c1e20d491e831b0b9a11e445143bda196003405e42b3856614a429689d8856725044e3428d80920d4a13ec0fb126e26d407c8a8083ef185433b80a1077a07fc25a81f7224a4ddc9b58667079a39ec15980ad04fa4634146858101560b0c512427da24a09f21fcc4d309d2043213ec03f0602357c1fc85d11b1502b60ff84b5056609f49bb866704be449428386a1015917b633b87d28bcb123428f91ac8b6f40a46c08d9087f318dc6af425fa28a02541a8861503fe07dc12f430196ca0fe418085b7175a179458f83570092137456345e5860217c41aa83f900922b1c2db8bad09bb137407a8e810ec61d94772878d16f23d9a26ec09506a2402c0bd81a114350fe60248ac70b6e2eb452a83f918fe49bc77b87650f1a137464582b91d8e0dc458f83550be113760248ac707f231fc9378ef70ec63b9452a86cd09ba17b464482470bca44a47b345ed93d213760248ac707f231fc9378ef70ec63b9452a85b7175a2c7c7198e23048a322455a86050cce167c26e43f98bda01242db83f919163e1c1a9903511e2150c94184e687f316dc5d683f914a917ce2db8bad07f30ae41fc835506ae2c7c2f8cc270a5214946398d6118c10fe60248ac70b6e2eb41b8878d0ef23d9c12282471912309c2bf81a707f116de18085b70bd9145633b85148bdb31cc2948c268bcb29541238ac724de1f322dbc47706961b743e28bf108fa17d22d9c0c51d7d16c6480834d120d168602481d48b230e6c371923b0111124e2498ac08b1b249453c45738d3a00341ef833a89fb0f4427e822d138913f62d38d7a88eb144c395402188c2012421a8021015e04821f5c34b0cee3d0a138c47517ee) (ReplayFast.packedGroup 6 0xd54392861902864c2c7609186828701b404a80a3007e03f48cb82e700b2041c1238139067e0d548b980a5271204d4365868912ae184c35086a3017a13243ab814303ce1aec85590a88273016405180fd020e091c0368095014a1dec3be82dd0fca461c77b91d92616079c6a0814281fb029402c82610146025401f82b906ae3b1c9aa8371238a079c12383230f1a04e43ab84a30ef2355409a80bc814b0294061c0490185029604a80a300b20ae49aa82470b41028e02c82610c12029c0528433014615fc2e38499078e3db426285490bfd028e052898d012a01b402c80fd0396028c0a185c92615072e07e80a5131a07c42e481a881fb016413080a7014a16ec3048095061601b430181ab063a17741a6877b0f560b7436591871d4a26b2052c609012a0c2c0368059014e255c0f68357014a253c1a68c570d963a9454a81eb238a3b1c31a82b51ad5029604a806d12ae07b41ab805904c20294101863509860dc43c680490eca2a546dd8ef6814b07b40368957012a0164130824526aa0ae431a86cd03b1028e15c83570eee177204ac0a301fa028c0f481f5014e0254486803f069a0c4c0e7882d0149025602c81e5014607a430f82b9014e07d404a806d0d96154c0fe81cb131a42f424e850713da073c0f5814a83fb01b405180a703ea1b2c2a98059012a07940f4861f057217240e7882d217a029428383130eae12dc24e41e98146029c02c826103ea01b42dd86cd007e154c2f8890c83cb028c03688e08397028c2f7414380da276a083c06d0509028e00680a30d9a041c8c68c56820f028c30781c7247a1b34006918d014e1d0c02c8ab90f620c040838ef703ce07ac0a1923e814700340e3806d00b2098405381cb03ca432c8cb87ab0f620c0415c85c9247e184c05291bd00360c4c0a2825d060a128c91382470146186c28482c103ce387c3ab82ed0c81079600681e4839700340e581e5a196315a0e5c1c700b209844c681cb0cee184c4f6857d0442166c1e683c503ca24c20e5c00d03fa07a40e541fda1961eaa0f4c1e900b207ac006806d2196465c3d884a30572052a0f4c00d03d1041e3b18ee50ed21f9462b87b100b209842dd84a30af2091c08341e9a196064a0e5d0cb247d041e2768f6681871634036c0a700da01641308107007e030a083c6d107d60f9c3048433020e15ec7478e490bf618049458d8081fb01242c140c38186064c19c90c301fa41a405383891dce030c02481d5135a160c17381cb01fa0164123833f0efa1f9406191d91fee27ba0e5c6d7014e0d2c1aa838f071a1a241bf40fd828e030e05383eb05ea029c1a580c3247e496c19c80a700b206a47738139048e0d2c34480fd04021fda09cd23118d103f60538059069606a41c4831d05ea496c1ba81cf1dce1dec3be82dd0fca03f42948c1d048e47647fb8c1a81fb304491789648187029c1a580c30da21adc053834b00da030c801805904c21ec409c84a3048e03f40e583550cbe1aac1d286c50aa20b042848cfc8273029c036805904c2030c1f38313020e04e40e385b5005a069c12a81e90cbe232a0f4c0a703730d2c839413986ce0c0a083c1b9059503f6053834b0186400c3d882e500da029c1a5900300b21ec407e83550c9e128c2bb82472306188207ec06d014e0d2c36d8e491c5a455436d81390d8614fc3d940c3818601640f586090c1e07f41728107048e03f41aa8f6481fb016412381e9056a0d6407e87690fca48b430c8724820f26742e4810683fb180c2e48ff703e32d0c2948b5683d30b9402c81eb053609aa061c05903d618243d884a30186052e135906f0ea5030e02c860f014e01b43d886090946072c1aa824705ca07ac0a882b506b20cb44b58ef70fae45440a587690ec604d43aa87e50f7609bc7e9922d223a030c01e841f0c8a31342c885e51d2231e20e5c577048e0b940f58f670c421dec3be82dd0fa21d5417d859704d612ac3228c2c820f041c2948c6e820f3fdc61140fd80b207ac1978ef7230e0256567852915a501b603686090c1e184c31a894f007e315c7fb85c90ca501b6053834b00da400c62b406d809201b44a7800d01f901b61f580a680b3041c03680a700b202540e58617085e1f4c82e81b90366198409985f8812b0164053806d059a025462b83df129d072e036861700b2029c3e986d120ba198c32f845f0a7e0b4c1d741a987862d02036c09500d9041e02c832d00b2029c1a5804924b608a204ad08300b3016404a8106828f01244974095828e465c02480a7012a315c0e3835115721ec40e589130352091407a892302f63f7c3c641cb85ca02541a881e703e207f477b8d930ec614fc22f8ee5145a424c1228345026a05ec1a88f3b223a4b820d4ce810ec63b941728351122636bc12282b5068a403409a81a11e75064e0248ab882b70d5c26e4147814e051c12f930b0baa17641c081aa828f0034053814704be0d344a74147807e029c12f800d0c5201244c680f715760d3426e8357039d041e02c806d919e01b40838a430c26055c01f84330afe171a0a1c63121d619b4716853f02b5041e17c806c81cf183c91e8479004901b66fb8a3a80b30acc15b8a1900b206a4865898500da1a14024893f064e0d5c17285dd0ef61dc4188406d856e012449f8107056601648658985035201b4053896101ce290c41680a5028a)) (q (ReplayFast.packedGroup 6 0x29c1f98411090638140e3839909622b0c3d187a70f321f0c6cc84f7007e172c2ea8437184902be04884771129024604880531b95024607a80131bd239a4053818f21764a94005907502f608a4954400b802637a4057816d02c605c46e580fb012210f422284431c0e380c1cd800b1ab63b6c73883f308223824702844b25fa1e5c06687a1200643fc1ea400b887a381c22280fb002637a405781631bc605b46e580e102a233ac0968e09185e039c078837b070a382c7008dff089a144c14780c7001503ee0098de9015e05c46758f34815f004c6f480a701f6356c07e81c30ada38240968dcb08ee02ba07ec013031e37a207dc0131bd23b6c23b8e6881e312f4129868281cf004c6f480a7031e07240c481871c1638041b08682815f01340b68ed3008e042a04ad047048100b627983088027025495684af2552065403f80131ab6029c006802d2166028c3e48e051c0611441fb8f7908361ea481d92690fb637c409f8595138a1782016c09501d6004c6ad8e09025600b46e540958026356c05380951b9604ac0578e08819f029c057c0af003639ba057c41b1e0a382c6e580a70146380c0208de302a6068481d8edb00e201246d98175003e03042c88e071be23c147018ceb0b2a02bc09081231ce602dc24d8e0521f20fdc1be89bc815f010425784bf1c0a11441cc83f71ef203ec1dd40a38832012c47d823324d10256009806d9ab6014e071802d80924cf2009c129025e372c70480e3005a004c25f8511024204dc05b8fa2802700b403081a1025e382404a81291b96014c0368013010f012408740138092066c0a880b5015e382c0c280e3018a4ae40098123064a1a3c92a8508802701848488e031c02378c2288e0501c6016c67584af097213040678db3009a004c339921080db01840d0812f1c1202542288e050252372c07180c5024212bc02492b91c06424401b8fc11ef101562c88e0680a701840d0812f1c120254228802d1c1606140948dcb01c603140ca880f186a36cc82492ad097212bc95481951c0a038c030803100aa381c02980a32189014e257869b00fe3814675806d03b6014c0fc856505c2380c84882611b1e3de202ad2ad09724aa434d819500fe038c67583ad0f160154036cfa70291015603a92ad095e0654071805b014e4ae40518e031ef23b5c38882891d9900b603081a1025e382404a8e0b030a04a46e580e3018a016c0538ceb0ce219ac337802d1b6601d4018806d06160c8417782e91c024ae470180a301e23814228808700aa378c5468195255a3b347da40558062382c0c280c502aa164402a8e06810f02d41448d7d0e2212bc76b8f7880ab020c09a8e010062382c02d8055010e37ec14a80e6810f01d412b80ef04c23834043829d0f4903c60718ceb097e048495680af1bc605542c88e07074e4ce43c585bf1be203bc01d8dfa8147038c95c8e03006201841f99091097e39cc7b192ad1c0e1e146f181510b2101b60168db300c206840978e09012a04a46e580e3018a01b478892a92652144405780b51bc612bc702845102aa028c02acde31c02382c0678e0300aa044417f91e71be20e5c1d0803b07aa381c6fd87a30a2619943d785e7084d033e1cc8d5107a900b6337866b00c206840978e09012a382c0c281291b96038c062805b19d60134067819b032a378c07893290a222d442288e05095e01dc70080b5009a01f40538ceb02a205cc00981e1005a0e5c07e83d51dae1c44147829d1bfe383413a864904b23b9c15f83c10a19004e7028dfb0dd2358c0098ed707aa03f6221909081e30134071910281cf0cf403b85330279033e02680e3220601b2061c75f1bc502566f480951ab502f63e48de2814f037406b8240814b06140c18e0b0d7e3802051d09100924ae204ac129097a08146e5406d9bd2356c0948ebd1b950166052806d01ce025407e80c300b202f4036824726aa028c0678613056a0b9c05386d30ca2186445885791d4a18b44f740c380da030a067c06d014a028c06780e7809226b2051c0a3007e064a067c0490da6183c07e809500b202f41239355056a388c3be87e500da033c8e1922c817b01b405280a3007e029c4ce81d50946183c3698ea480db029404a830b00da028c01f80a701ce471c4ce80bd0945039e08380f101fa029402c80a3012a00fc711877b05ba461c18e923f01ce3ffc09c89b2820f03c404a80fd014a01b4051803f00b206ac08391972616091c7ff81eb230e1da43aa87e504d6122491640f181fa029404a830b00da028c01f8059014e03c431a81ab0f56267436590bd1c46154c3bd82dd1dee239c28340f180da028c01f814312ae03c48cb41439f0e184c07e8059014602541858143028a03c48e381390ca503c63668095061601b407880a6828b03f404a80a3007e016425181390601050e834923c82730b9c123857926aa122445840fd814a029c0518095061601b401f81ed0c061ec405ec6d301e102960528147014e028c0528095007e1ec40f6864305c603f4416813905ee079c3ab88bb028a02f209cc05900da028c0528697057200fc3d887690eca1bbc3c6837106aa1c9430c864681fb025402c806d0146029434b803f0f6207b40d485c9238a07c41aa81c70bae0054365917325b6155c8b640a5812a01b4051803f00b20b9c05280fd020e465c1238139067e) (ReplayFast.packedGroup 6 0x380c07583d70ac6029406280c91bfe0efc27e40a588b6006c703806b1c0a112c1ce809d097a380c052805f00f6029c05e870f0512067485340bd830202f2075c09d0036381c0358e05073a1e8c052c7990016372c02080a481671e64052c5990771027620a801b1c0e01ac702844b00be01ec00180a71c06116c20d8d5b018a3ee478481c7138a1bdc05287ad0512067405d406b814e12ec2328563081e122c80981230a09006e00d8de9013a01aa00dc0b300d6006c22b856d0836077c8ad401b803602140358d5b017e12fc6ad84af0872380c035800b0006381484885870dee1e847bc84bd08a1006e042843900d6002c053801b01d60fcc739909081d7029c005806b087202146e580eb1bc6056400d8d5b1c06010409b401b9ce2106c00d40eb81d644d2035c06b016710f46d9406b816637a40a28e0b00d6378c28b8a8c80d702cc6f481451c16002c6e5815d033a01ac38e810680d71cd403540b3883e02cc0a48411028d052670281491c12002c6e58003014e01c402583f51c0505267028e090016372c00183f30872380c25481491c1612c456187a30f4e3ae43e190e909f6378c00692a88293217c7358953001a00fc1ef8aa11299051e0c78e090016372c00180a719d63fec038903b009637c402492030d4e380c27884a9122a25340f5843b121624cc72d41458016372c01c8e09000603040c2815d0ac23dca059c0b31c0d030e0058dcb031e06540618de8816738246ad800b1b9600cc001843d087236cc7018403016605440ac8fb31bc5050e0058dcb0066000c22b84591c0e38141fe84b1027b4ecc0324139827204ee7298d5a8273002c6e58039026f000c059412b8ada04ac6f441238da6420204ec439087a048c7018db30e121c1403a80c10e6e04dc6f190b3013904de0058dcb000603844aa85230575027609b81990a2e12f404e41379c0a017c0538e0b08a206143878289032a3b32095c0030abe158c0d881851c15041e0058dcb02a603840018e091eb2041a091c00b1b9610f4085d0ed1b6501ae0538ecd08ae002c6e587291e7a01ac6ff8f1b05461ff2035c00b1b9603840c087290276143c0538ecd0216383400180c901fa06c470082a9024638240358e05074e103c74490270b0a3e92035c18100ee017c229806a8247157c21c8e030016372c070845700063d642b087191c161e842ae8e7f095e381422990b08217000c15282b11bfe03f470041078872380a07ec0c91e4903ee56192151eb103c625792ac81cf012c05380708113104c7ba408788ee0162036c4011c11013601b81ee8017021c0368e03001636cc0b68de902ce378c0c0817300b205442af800319d601346ad8037018a06c439a86fb00ca100c7678e08809b002c6d9804d00b2029c78b406d801600f62218db28017039c6f18169001637a40368d5b007a380c02c8ceb01123824220856a8113054401880bf19d6110404485670e12382c39b871a81cf002c6f4806d1ab600c405f805902a2157c001873312a9002e0368d5b007a380c02c81611bc64b8425792b5017e016c2af80030ad215b421c8e0b1c12381c00582d50a263814144882308b206ea036c03d1ca6380a01ec059007a02fc0608d5b1bd211dc76e403d80da382401e805902a2157c00180e31e0a382c2b68de9030a3dca036c15100da00f40018403016503362b48de881672bec05f881081230a2405d405580aa4e9c4b840558b960baa01dd0bf0df1004e1cd83b680170ff49d98afa8007029c0098de90122356c02a8e09025a063c6e58f3f0006002c0e48ea109e1002e02480131bd201540488d5b1c1204b46e58003014e063c071803b02de33ac0a88fad0ad2382c2b78de3001636cc01880bf2572380c2c892751c0d00ee05981c0800711dc05380131bd2002c6d980911ab601540c78e09025a372c01d8dff1e7e038c0e181c902a205841b68de3019a380495180031bf64d9c7068813057a37c2066c0131bd202446ad80551c1204b46e580a7031e07241b08f3e807711dc0098de90122356c02a8e09025a372c9708f3f0d36038c0c7800b1b6602fc05381c31f5205440b08e0123c64a8c6f1873f1e3637ec01d88131be101560098de9014e15b402a8e668167011c087405582a2004c6f4856d001636cc0488d5b006202fc67580b302c205bc6f180cd1c06193402a83f3206101560058db30122356c01880bf014e39742458e0b08ae0152066c0490ada10543a2850d03be184c80184e28167004c6f4856d19d630bc1a580cd082a02cc973915a81670d2c0098de9031e002c059845b08ae039c7da814f02f5039e0248435024903360098de90122356c0c78c2f001636cc0538e03015e0fcc2078acb0482381437b81c7027e18741cc87a1138a11241eb40af985e0d2c06680eb02f5024600580131bd2029c048841b155639c400dd03b003602bc066c56d03be138c72e848b1af20d2c22b817b1d363ed428340af8ada070c0e28d79236e1432048c0af002637a404885691c1638247298e03019a0fcc20884830fda38141cc8ac30f461e64024810f1b960f6c6cc85d5120d033605780911c12004c6f480a7112a01c46e5801b009209f427a818f02421a9448340af802637a404880a7036a02bc2c5807100364ec409040af9c12394c70180af1b9612a404880131bd206d42b48e0b0abe)))) (q (q (q (ReplayFast.packedGroup 6 0x381c0058dcb008a00ec6d980c121da1c0c382820f009a016c7028d5b08b212fc0ca8088807700e4009803d1c0a00ec8899090807b011402f80388077005c0058dcb0026380c0208009030a006c70380030076155476b86fb00ca4c0401e8d5a80bf006c0538ceb097e3d8c1d4802908b2111402f816b0299017e2b586b709161b4c282404d802e006c7038009089a061403d805f00761c3a022c01b1c0e004c701839b0012002c6e58de30a262af439787b50dc500ee01c80c1018a36cc8898d5a8073006c70380131c0600240058dcb1c1200e46f180450036381c03d80131c0600242268185002e38240268d5b0016372c25485610006018c3e0806b07e600ec27c406b9c12002c6e5801b1c0e00240098e030072378c226839b00d61f2c29a406b832a14bc00d8ceb095e12c480a8e0508b23d8c1f783a90e96146495b40638036381c0098e03001211341cd8994807303840a985130f12439c55e40178072356c00480170076029c257803d1c0a07347b1403d8012002c25880f1019e382201dc411083638142588e088073026c14480131c06006c7038009089a000c01e83f300c638147dc8039007637fc0e3813f1389018e1f980a708b2071c01d80ba807b004c70184050026018401e8017095e026c0058dcb1c06010400180650dfa1cdc283812b02a2012413e403b8036381c0ca930d0185005e04d800b1b96004c70180410036381c00180171ab600ec01e80631c0a424409e4063897e1014086403d9ab6380c0058dcb000638242548403126d00ee0058dcb0026380c020801b1c0e0024226800307e6019437b86fd0f421f0c7bc8e05081e38242b09022802f006c70380131c060e6c004800b1b96000c00b83f30822106c702835b1c11005e004852f0036002c6e5801701be03846f18195151a3ed40904017807237fc1198df1013e026c0098e030012061400d8e070016372c00180a7007637ec14a829703a2380470680171e8a0efc39b807f00fa157c6d381b0807700e46ff82890026380c004800b1b96000c040803b1c1a0a74700819b1e5e381401e80fb1c12444c6d990ed1f8e235a01ec00b1b9605440ae873d1b6500ee00d8e07001211340058dcb027e0efc0ca855f1bc6054c23a4039814e0a3c14582911c0237ec70680811e89004e0098e531ab600e46f1807f032a00f4704803b008b143c546403d818a016c00d8e07001211340c2807b0006029c2b08143012216ca01dc03b1c0a394c6ad800b1b96006c70380630dee1e54693403b897e4d2201ccd5b0016372c00d8e070c5e0022009c00b1b96057401e40098036381c70580090896381400992ff1c05004e035801b1c0e00e4704800b1b9600ec6ad803303de1be43cc84a9002500ee705806b0036381c004844b1c0a00e4704800b1b9610447298e03095206742638f6f1ec61a9c0148bc1001a049a01cce09080e356c72984011c0500260358e090012101c6ad83f3017a01ac704840100130024706803b1c02060c0358e091c16006c703807b0016372c05380451ab600cc06281ef014a1be437e82950e0a1cdc6c08039033236cc6f18153070601b2022c0091c1a00ec700806b1c12382c00d8e070016372c0538097013a011414782951bfe360411981991be2378c07081531ca6380c2ca839b0f1236643cf8720813b01ac705805f1c0a38240058dcb25fe104470184a91141025e0358e090016372c00180c1019236cc6ff84450466110c6f885a31c061654254894c808b382c0048e0d08d200ec700818300d6382400d8e0700f6002c6e580a70e1e1c543d687050ec21cc401c8db300fa011404e815102a6025c6f18261033202ec1528eb11bfd02760c1801b1c0e01ec3d687310e221e6c0018ebf01fa157c6ff83bf082e028c70140398306002c6e5800302ba3efc07e81af04c237fc1b6800e801300ec700818300d6382400d8e0700f6002c6e5829d0012380c04e8db300720304065813b014b016c05240cb8012380c0358e091c160fcc0658d5b07fa3eac70240cb87e6002405ec0e71c0502963fa81ee813b0024036c4431c0500260358e090016372c254809d001201b400d8e070736002c6e5804100060edc3cb879d0f2a1c7c21081050a1e05440a9915d1bc501b6035806c813b01ac70484010036381c03d806b1c1200ec7008183053a01346ad800b1b9612a41d9809d018203246d98dff088a028c3cb87a111ae381420882331be2168c44840a38036381c1cd800b1b9612a402083b6813b006c703807b03060a741cd800b1b9612a402087110f360eda026c05b080603143fa804c807701ac704801b1c0e002c6e5809d1c060104254839b0146356c201803b0099028e0058dcb00d6382404e8e030952382c00180a7014638340658f7f1b6601fc7b580e11bc5028e0058dcb013a380c0208e0b033e029c22d90291bf601ac0d0829701463e0c03f807d1bc605d46778db3102e2602051cdff1bf60a5c00d8e070bd218640058dcb1c12380c25484010c8a028c702841104e241ec5de40a391ae169c8d5409d827601ac70484070016372c2218db302ba04e2035c09d1c1601ac70280a307ee380a051ce0b014e02740358e0501460ffc6ad409d9c16002c6e58003013a02946ad8033018a019437c87050886042a052c0a70146027604e801b1c0e01ac702839d0896) (ReplayFast.packedGroup 6 0x11c99780e5007e003404783370872395c2218343264a01ea072c157008d008e02380af001a0f7c053803f00460394468407580ea01e40744023808e173c1a180a1015e011c01f85cf00460d0a073c0490ef244b4075913101cd03ae3bc8889226244b2073c5251115039629285270c1222f433b81b9106d02be023800d01ca0bd443c804701d62274057877b01cd03ae1a6804681d33ce48544047814e011c074883b0a4a20da074c5270a5a22da073c85b22622212023c04700b2039c00588d881cf039c023c04700b10396024885a808f19d436a8501008e012407280eb10c1039607283150daa03a2072c0e501d71494005886281cb03ac07f852501ca002c44540eb80ea01e440f881b103a44c43be8755119a11f441440e9913622cc44491310ef61dc4475918d10f5011e02c86dd01d2401c281804701d603b4078884d1092206c07f80e5109503c633a850081db016407480ed01d63abc296882e81db016407490070a06011c43080f1104103ae8038503008e03b4430882101d603c641b80f901ca2222075d0070a06011c07688610dba0d2c8b586090f8a230c07588bc81db401c28180470cea14b4076885d169220c2076c52d0dba03b440c834b22d618243e2882701d62092076c52d00ea01e407f82fd01fe03944198741111903a607488450a5a231a074c0e900b203b447a909f0cc6231c29288d9058a2372076c04910ea03b44728fdb0fce1dfc898889681db097c074c85501d223d402c807500f2012443a80ed0ea21d8c13682b51bca0cb44158881245e231a076c0771dca4e2444b40eb80ea01e443240e990aa016403a80790a2a2394024802110ea47bc44040e78a4a231a072cfe7226101ee03d80751b7a36d206fc10f0b620332067c1b300b9033665f86b68197285c9a085708193411c6b640c380aa012401c80ff012d03069c789f6812f025c199939b069a173c60d405580aa25cc4b680bd8baa0c02059c4cb0eba18c405d40af85ba02b485440a780160162052c9ed042d00f601e8acc8147449c460409f9a3e120202fc05f2249027609992fa802f2b9484492ae8017002c493863f002e36b4925401780161b3c2a1819b0de9002e23e800b0a86027429b8dad227e45cc92581970655002e6d680f30016384c6d685431c3a121400b409d8a86115c22e878e8017002c2b6899a813702fc8168d868133244450380ff1475025e006939a802735cc256400b88fa004c2a1800b22e611dc003409180920cea005c0910ab606440488ec903220d54009809701320ab42a180912316012419d82410a86462c024809106761d3471c8669265604d428c93390476002c0f3830100723ba407b4097a07a025a04cce390cd20eaa04bc0d90a861b3c88d86c70cd20a9428c8463012d004e04885430d9e004c28e8519031a10c2009c0910a861b3c00986c71c7219a4995918b00920cec80792fb007e0c043a693391d960ab44e2401388fa36b4231801303760e2c32040979b5a150c6288099122e4caa009c6cf03ee004c334932b00920244227816506a502462368543012236b40df90651236005a048c47f012102562e785d304e10246709846d0a86419450891730d59022601f830081072b946314081843e0d3203fd0bd0a060162036c31500b101ae281900680d3008402c4065942e4c9c1c840638a5a303a02fc60504e64bea02dc54d062d013699380e8808b4ca40a040419db60392011c117004500f654e926300b221cc01e8a7f008203cc532403d807a184c33b8b4911dd010601f8041007a15fc0d3824510d229c2020ca9d09d2139423b8270807b0be455f403b88fa0162011c57d0c0e06b481f859c8033008c04080190106082c3058600805700ac00f820a80732aec2494033818e093401a8e82803723ac82c8e22802f4aa49a0921d0a35004e2a18e390562446a005c0170b52267a004c0ab054a3c62001c0090026000c2048e02800700241f9800b1b96005c6ad803300060d740058dcb0072382425480171ab6006c703839b001200cc1f990be807300242078012801300e40048e03002e10146ad40398016372c00b8d5b0066000c034801b1c0e0024701839b0016372c00b8d5b006602cc37c4009802611640e3839f0016372c00b8d5b006600246f4801b1c0e01ec00180a7031e3eac7998e0b0512113401c8e01031600ec09f8dff018e3c2a01dc0131cee1b2201cc01308b2071c00b8009012a37a200bc013001237a420880170ada077c72740179ca6002c6e58e091c0612a400984110006100449b4013801237a400d8e070016372c00180a71c0a112c009801702a200e47298e030076382425490b1128e1e8c8318eb912a63d6400680df1e0500ee20d9113015d00e67028d5b07fe002c6e580330026006c7038e0500064ed200bc0091bd2005c2b48e0b007200246f4818f0036381c0058dcb0006029c0e08125023e4aa47d780ed1bc63fac289825a807300246f480170ad2029c0c790650381005e0048de9031e029c0e14013895e00246f4818f002604942b680091bd2029c12981c8802712bc0048de9031e004c12981248027381470484b11c16004c0048de9031e029c0e44013819a002600481850036381c0058dcb0006004c7018041002e00e401d83f30836103c6ad8e05018a019437d8554807700e400b80090036)) (q (ReplayFast.packedGroup 6 0x16ac4098d0b097e01ea013c22b05b20a8433b86b30d5619d43588679038e0254111801d004e044404bc0cd012e16c2054c03d008d025e359811f25521f7c05b863c812b0b6c0e380b2809b0134841804d21960134034c3e92179013601e8059178214940058bd8807b0164006803d00d211f400986cf007e01740ee81a30d3a025c026406988fa0034034800b002a0fcc01f805d0bb602541258c5e812f071c03fc485000d01a6006803f08fa017429280690afe092c0544069801a00fc23e805d009201fc17c8af11466307c54b82b90d3a11f404b937d052608341aa80ea80234efc23f8010807b0ddc005888f0d9e1f1402e828d06ee002c057888e8027004c0348059007a002c024868924b900f602486890d220164034801308fa00f400585250b9e2aa2009c06900b2002c34a86910d26004c067847d020203ec056809501fa1f1c3b2852501c9040623b83f8819f0164009800b0d2a1a4c1a689dd00261a5402c800b069a0bc4009806909a61a5402c80cf0cf6002c1a6810121be20343c988030ece20143bc85e71d4e040c21288691b6207ec187410180ba002c27040138202199c6ce80590202033c3448693001646b40348695008e134407f801306fa0ecc25687b90ed648bc1ca401383ce004c1d98aa08203016423e86890d22040400340cf807e033a080c059001601a41f985250029033e02c847d00161a240db86890d220c0402c800b019e174400a40cf8a4a01a602c86890d2211f40348301185a174423b8bc080d30164034847d0d22199c054cd9d0de202542ed8c2480d30164367800b0d12197c03480a90a02201a054c6890d2201a418080590016303c34a8af90d26300c0248a9f184215d46968763231101a634a8693069a164c34a805d069a012454b8af100fe19ec34f8ea721b6201440687790f262d0432a83571b62273426e8a3280bb017436881f7007e0174892805d0afe184c2e384392055017602c806920da0d2c368805d015202dc1b280cf0a9a22ac9a986c71f6e197c346405d80d206f4368810102161b1c2a5805c821741b41b1924a82031b440de834b021a0402034c0690215043615282768217029c1ef888e80bb0d2c02e838f0fe61872081c10321b5041e9438f32820b1a541b4819d0d8903f602c800b12b103de03f808f001a2e22047d0cb00ff023c5c4803b170e01fc2ed8b6a811f01b407b8ad680ff023c5c4807f00b2494407dc6671b39023e047807f80fe2e241a68b8081ef1b2c344830b009903ce34387670f7641ac90784b281e30b8c74c87730ec614bc3b3886f223503b602c874d1f2a0d542a380ed119212145e080f10652189c18085d1185903c63678b8904c230ac23e8c2d05720dc42e8878d06021de43f08b4708e61962076c8c900b20d7c0248a9f00b2118457c82e30e9a18647ca8355168e1b4413088c9185611cc310857906021d643f8402380463c4a03dc07b1a1d03a62a585b68107158c02c4063834a275a00ac063002a00ec6328271249e31542948c0c802b03a400a8479010503a6074808f04e103a623c847d1079020e17c8c5a80c7018c04184b504be02bc5e8852b13710396854897e815f1b3c0fb408380c6020c05780e50baa2d3c5c88c070a5a27840ad800d160902be07285ed17ca0f7c0744083815e021c5ec406380c6020a075cf8f23c9020e05780e5010603b40758a4118ba2d4c5cb81eb05723b1c0a585c91616318c9bf830081db02bc072808301d61754006803f0b9e092c62c40eb8eae079c0478a4116a62e5c15c814b23da318a041c0af01ca2f645118b6f16620ae404181e71d8e00345704083815e2f640ab801480c70394057806308aa0fac00a406381060fac075806313cd03ae04780838106317446980e9138221b44f086b3047214ac62740e992be2c141d18c068107020c1ef8b0b05c6290436891870b921da43b183010fca3b94348854518c6005c5a94083a25618642ea8a4116a607ac77b85c90ed20c043f293790105039e4c4852d1525039602480af155e2a1402485d50b9e2a9c4f68aa8815f01fc3658049150a2ed4057918d15c224ec91785290ec62f443b38315021a23ac59840af8d1242745b7408f878e023a050c0a104ce09a467a40a199ae099466c407b894e32fa03cc6ab0d660e447a6407789b6043a03ac40f097e01d40149271063d01d620784bf22bd00b602a802d06de027c2e4830080e7241c00685b080bf164c6224047814e258a011c047001a011c011807500e61e3403d807706e20d5403c88930d9a189c3ba805f0686172c4464079808e008c03a807b06da17542e7888d06860284125407780f6008c02382b51ad6224c15c85d510964514446407580e61dbc03d8047004601e403a8681061e4d5410682b500ee01246b5937d10e2173c1a1407780f2011c011807500ee45440f380730d024d5415a876f061e08341b6869d060d01d603d804700ee01e4024885922a2079c1a6912510f901ce05380e68047008c039807b0c0a01d491e834280f700fc023407580ea011c01185d30701008e01181e700f5008e011804901c901ee0118047015e01d447183df009221c434a86d1014e01cc03b832d17ca2704428809303d6378203ac02300f601d2072c87100ee01e48a8889280eb01244388047001a055c43f81e703fe01d4428407b815e) (ReplayFast.packedGroup 6 0xae66285ab197500a633b86750cf2015402383e50ae6164a013c6610cbe482a00fc04d00f6009c004804d080a100400f80751941009e004804d1936101c00f80751a31007e33b86610cbe19d400382270b7d002600480030cee1acc35886791932342402b801f03ae4c8c0128d0b07fe013420a80270b4a169c5818d1108ba0abc9928641001a00a421f8fc3050500a66878c99000633fc06386610cea1ac4686860104f232b401886df09aa011a013cd0900ae0094685800319fe031c684843900e6417c68640258cee1024798401f80060902007c65f0d561602004c009000619dc35986ab0d6219e467f8c991a220a4401b824103ae19147de84051e1e1bdc02682610f4211ec46b80cd1a16103c68784a9025a2542004c0030482002422e86770cc21ac433c81d7055e007c0278279087a18040078640803f075c00483b3000619dc35986ab0d6219e49cc801f0416252c23d802f19fe32646568cf7019a00ac132815f0135007e00186b30d6203bc141400f8b4a000c67f8c991a16343401b88148013000c33b86b30d5619d43588679048216e40eb8009195a33fc64c8fbd000e2c0c37c840f0e0a343c25480cd08f60984045400983ae19dc33c804f194a19843588279000b10f43004003801219d4013806100060134042802508ce001404b8c9a8007009c0128009010a457c1cb801f0052119c00290410b4a39cc03b865f0d661aac3588679046608dc00783bf1f62124408982750016024c684800319ee336c66580cd00862512042c077004a002433b86610cbe19d42e1864b000d01de0308076804b01840128077845a08ac64c402580ee0024013935700ee0094004804d0cee19d400388b905a20c042ec8a4c80ef198432f85bf234a1ac43308027001239cc2fd8061045a08946518c93092200fc0308027001239cc64f86770cea01446238c9b192a16542f48c8280c30024026840500c2002401386b11ce612440288f630052198c0428fb104ea053413d807f003e19e4089839726ae169403b8cf9198633342dc80e103a633b2042c0610012009c3588491010a025203bc0610012009c358849100a239cc68b80850cee198433a85fb1a3601dc623809519f20b44104407780c2002401393570cc2197c2df40739a12110c6564061801201340138675080e0ffc2858d1c8057018403d40258012013401386770cc2197c33c8261004a00ac11991a9044a47241f6807a804b09840138073004a01dc9a480951936002402680270cea025e200850b1941025601380772692002402680270cea13442858089880a346203fc037006a337a03bc0250012013403b844300f701ec8788c9c80f70fdc1ff8c9a80ef32bc1ff8c8e804b08b411b800f004a10f465640258cbe19842e180090cee19d435880070c9622e42fd8088801f08dc11680250012009c330865f0d664d5c2df800f07960efa039c073010a098403d8009009a009c33b86610cbe19d403f80771a2a10142008c9d1a3a08b428285c308fa001a03fc009004e1ac4248407b801201341ff8009009a0fec1fb83d1010a009c33b86610cbe1acc33a867901ba01dc64d8cdf1a3208b428292dd0ada170c6768cc302fa33442d5815d0dd501de0048549256101ce0428009009a009c33b86610cbe19d43588073092201dc1ff854900f608b402585c30146001c01f83010c9622e203dcc9504ce324a039c0850012013401386b100e612441fb807799c2099c67d407399be099c67c4025801219dc35880248013071c00440458b5e0452004c3f3004e19dc33a867900fe00241158231046e011403b810f00e632e465d8cb7192200d4062812f00ce331c37b854f1d86330414c8d53081e331203bc07f004e1acc03b92ad02ed01de03f80270d6619e495683dc808b19d4054400980fe19d400480450152326466786b30d561ac433c8129032a03340718076808b009c330865f045a000c2088d0b0b56170c3598675060200340228096801319d403f8027001202c404a80d5045a000c0578301015a01ea057c027015d02c633b867500aa0b24243400980fe19d40138009012a011c057c00d0249002600486610cbe08b49218d64812b333c35986ab0d6232640948df3019901fe06c809500f601fc1f1845d234901fe06c807f012a01ec05c8487004e19dc35986ab0cea1ac406192e1019902b62d585a91a16119c688407b80f602ea04ac65f0d5602dc064407f870e01fc06c9153020d01fe32f86ab08e20322013c07f004e0b1c16b81c70129025e33b86b30d5619d4358867901bd025632f86ab023501fe013807f038e1ac491e407f80fe025401340098cc2197c004409581b624a4330865f01ba04fc94d82de80ff01fc01386ab012a34ec0cd87591459025616182cf004e1aac37a81c70ab101fe03f86ab020901fe01386610cbe01fc05880098172002203fc027043e163c33b86b1004a198432f927e80f7197c35582a3054a1b0a013c027038e19dc33a807f00b1009e0e3809500f6035401386610cea1ac416482371e5e342c00185ab060200fc29d8ecd0bf5025605a807b0cee1acc35586750d6219e416c8237023a014c08c809680f719d401e8301004e0b6416d81c700f6079c11f80b31e9901ee168807b1e9a08c466a85ab0b5233846748467023a3c9a03dc4af0cee19e411f80030a72))) (q (q (ReplayFast.packedGroup 6 0x74286874d0a15007600080050cee198432f8675000e16fc1178d0e801f00040018c8c801b00f418040098b4e0c02000c005001e08d40048005083600f40078005003a0004117801e8003007400780050cc2197c69f8001094e12bc33b8675001a030a00ec00908220012000c009007a003c0028001045e0074208801f99e2198432f86751a3a170c017401d800a106c004400180461ac400186b3003a0a1c0048675000211dc47c401d8cea00f402384cd0cee01f400e801f004632e42ca8c21013e13549d8805e8047014c002401f800a014c661401d9ca60012000c003197232f413480008013007401e800f000a000c35986750cf208d476d8041120e002411786a9003d007601e800f000a000c35986750d6219e406982351dba01c476d801d00960a1c00f809900ae0aac12c85f7088d007e35880030d660a1c33b8675197232f466180010b2a09a4528400f801e016200cc0050cee4e92007c477000a003c7298d08801f19d423e8677000e001406b804d00060fdc68585b924d1001601d8004801b19d4160848309a1002633c810e800b000c33b86750012013c01f800f083a001464b8ca100ea08f4006931707ca328c322867f190900360048003007e013c00780051942325c03a823d07e6071c33b8675007a32143228ca3055e00ac298802c800b013c01f800f0012000c0028d071a02003402c81c7276100360018cd90b2a19dc33a8022800b0024001823d003e00fc1f98009001e006406380670dfe1f6c027841d0cee19d4002931707ca00343228ce91a361654011c477008900362d283f30bc602042ef4005803e00fc1f98009001e006433b86750cf200e4581803d000a19141488c851e1e07ac0124005807a19d433b801f009e00fc007841d038e00240068005054e38c401685ad09dd001633a8677190a000c33086b30d6219e413f8a5924b2015c67480051949003600486751606007c0078023001a00962528cde8047172405e400d8012000c1218b03003e013c01f800f083a0fcc296800d094a346c67c80431949003658186750cee071c1538e31001a0304016802909b21354622401f807e0fcc004800f0032031c03386ff0fb61d84027841d19ca34642ca801f1a42009401180270c8a348c6528fc30bce00cc67e40278cee19d46428281001a38c467e402387e6169498b85df0c8a348a00fc009009e33940078d190b2a00fc1f98019018e019c37c879907360ee2007c03f07e6013c0e3800900061024012800f004633946508d071a3a00d497886f70f4210e4690839d102a009c10985a51e56348c35f801e804f00fc1f9804f004632840018d070012339401a92f10dee1e842048d1d004a0e7440a82130b4a00ac6914023806e0144004803f0812009400783f3038e000c33b867508ee11ac221916d004e05fc0118d0319b200d436f8fc5095e133c2e480448047009c02a8ce1194e112c01880230dbe0a4414784b119d2337435f8ce680ab00d497886f70df21e543828ee1195e2054225839d0b4a169c21192e9196900de028803f07e6002400184390886338c6828037196101460288439193d003e330865f055e16f40074051807e102464e839d089611ac0048c930006325c01283f30886323c77087070e063b5c3ca9017268e108c65185a50bce0abc320403f8012000c33a8677047a001c10f82431e9a01340f1804f0cbe1acc3558663007e16e403d91271f26019201fc6770cea001c026804f0012000c330865f0d661ac42de803f116a0154275828719420144044403f8cc21ac427a803f194217ec21c808880ab01340278009000619dc33a88b50c4613ac6728ca11a0e09a404484431965013e00480030cee19d402a800721f6090c11e821f009a000c33b804f00f601e48938ef280ab002400186b30d620fcc207802501060154015806100e609fa03acc930b2a326a039c8ad228501861f9840f004a020c02a802b00c222b47464061838e015435580830cbe1b149d7867507e6103c012802b115a117430c820d0012000c121821f00c203449a9809080c31aac32f86c5007a19dc35986750cf2198c02b8a571476283c5288a0700c21dbc3b287e125da49ac4c1841f02fa05e428c829e80c31aac32f86c506aa0c3202bc003014232ac6538263195100ae157845d0012000c33b86610cbe1acc35586750d62190412185e7007a1b1418c8e3104fe18046b7843d014232ac0158ca680ab020c32f86ab0d81003e10a821b001d00960048024809f19d46ef40438bce00ca01bc42d1dc100ae64780331951009e00180c7017e32aa012c0030479007e6728ca11a26347466980c7051e060c03380230dfe114c22587611a4634848908fc319f9006603f8c9b0086324a004c6770cc2197c33a86b10cf2002400f8057004a10e411385c3007a0c0445c8027003211bc30082510cea19dc5818037275e013c0cb802a809f19dc33a916d000d00de33b8675000e197c35586c50a620162015cb77006d009e00f8057004a002411386750cbe19842e1803d060222e422e86770c8202d41588007082a00ac2d58d1d004e00b40278cc48057007c00482270cbe198402b80250b8619dc33a8007082a00f418088b908ba190415880b519e2009c016802b009f3e546f9401f810e007a01bc52d0181009e33b8675004e030a017c5ab0601) (ReplayFast.packedGroup 5 0xa2000c01d0dba00041ec8009003a21040cf834b037a008c2a58a108013002416b86dd0eb6284437a8f950066016a004c2c70012003c30480392495003e010906880130024007401d8012002a007c00f0015002619c803d1bca0afc00e8008807b401c27f806b1fee0ce40248041021e00f46e9926d1baa00fc69a80d709ad00f601e93571ba9010600a800b01ea003c22292bc807f0ffc026403d87ee0132008c547002100e601d806e80671a6419a400b80b2002c019401783d63bdc3b487630fca3b941728016805b14940164019807a006201bc03d01d900d601e8472806700f44034031807a2322017c03d180500b601e8a9e805700f457c4029807a28ea013c03d168d009601e8c2c8047002c0468afe803f016401e800b11d100061a58000803b41b415f8de50f7e0a8c9254019814e0ec200ac689217a158c88d84ff0a9e3a2a008c00b0a9a03a2002c00b0009000e005800280030004768400f80022d22004c00106f1001e0008500800b1494001c059001e0134008800700762e5400185d11725000e00186d5000e004449a800515b21a2c1e98049062a133453b808f00122e2a008d0830005003e001806d000a000c02c86d50a06032a004c0ff091e03c2003c003000a0db40344005a196000e01e8059000611f463240038002000c02c86cf0a0229040248aaf008e303c07f8b531d021d943c687690fca00542eb8c5d07d62e5c00282b916160dc4008835518c63e5435d80a50be5001615c83571a8e3b1c8e281e7000e3172001c429002a01241c98003100e001402c855f07e213d49638540800b000c02480590abe26244f383f109ea1a7c40287b7001200144e485c51d52079c32d84ad076a35044f0400993c6000c2e989e68007000c00489e3007617444f24009801e016436a83d2800714b4024810f001203e40078059000603dc0d2831517f2137c6eb8dc90662285a007c05909fe003c00c8009000a133400e81a50212432c4cc82e31d3203cc3b1401d80060d1a00cc00300c62e2a007c0030092043c0048005001e133419880190e4604c200cc0050eca07ca007c7831b8d002602480e6800f055c8928c62800b03e407f89c8800701748418806800319d40028001003a001c20891a50012001c00280010822469400186b10d56194400e867509de093c45c822f1a22191467f4009895e129c0298cc9198a4e5c0044007801e006400080050cee198432f8675000e08bc2df4019809a007400c83fb1a150066026801d00321004684401d8002000c35586b10ca2000400286770cc2197c33a801d003e014c6878cc7045e16fc061401f8836001200ec0010cea)) (q (ReplayFast.packedGroup 2 0x940108013001e00642e48017001a151400f400f8d9e001c014803b004a03dc15c8013001e1b3c0038031095e153423b850b249602ac2a680290076009415c802700621b3c0098011013a007c01a801b1c2200ac15288ec804312bc160847709a1007602c802d0005003e36086c50c320d543c84009806e) (ReplayFast.packedGroup 1 0x2c80150092007400580590d9e00040038005001200ba000c0590002000c29286cf0016001c01380290076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28208 : (runProg 6 (evenMask 217) (s28208,get4 s28208 0) p28208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h75 h76 h84 h93 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5198 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1832 52),(R Z5758 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2770 u125 125),(R Z7588 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4363,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R Z5353 u106 106),Z1125,Z1125⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5857,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z459,(R Z4745 u76 76),Z459,Z459⟩,⟨Z1336,Z5479,Z1336,Z1336⟩,⟨Z2276,Z6502,Z2276,Z2276⟩,Z3359⟩,⟨⟨(R u7 Z707 7),Z4932,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5611 u106 106),Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6863,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4011 u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5249,Z958,Z958⟩,⟨(R Z1893 u38 38),(R Z5777 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2850 u63 63),(R Z7737 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4473 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5386,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6014,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3118 u116 116)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z4797 u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u75 Z1379 75),Z5504,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2347 u125 125),Z6658,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3420⟩,⟨⟨Z758,Z4964,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6897,Z2611,Z2611⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5290,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5803,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z2874⟩,⟨⟨(R u7 Z336 7),(R Z4571 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),Z5406,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u75 Z2225 75),Z6134,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z626,(R Z4844 u76 76),Z626,Z626⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5545 u93 93) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R Z6769 u28 28),Z2429,Z2429⟩,Z3501⟩,⟨⟨(R Z805 u76 76),Z4998,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 Z1739 102),(R Z5670 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2662 u116 116),(R Z7058 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R Z4275 u106 106),Z141,Z141⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5830,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u1 Z392 1),Z4676,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5446,Z1235,Z1235⟩,⟨Z2252,Z6374,Z2252,Z2252⟩,Z3319⟩,⟨⟨Z679,(R Z4878 u76 76),Z679,Z679⟩,⟨(R u127 Z1586 127),(R Z5575 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2461,Z6818,Z2461,Z2461⟩,Z3550⟩,⟨⟨(R u65 Z854 65),Z5030,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5690,Z1794,Z1794⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z7310 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z910,Z5210,Z910,Z910⟩,⟨(R u104 Z1845 104),(R Z5763 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7593 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4383 u93 93) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,Z5357,Z1129,Z1129⟩,⟨(R u104 Z2076 104),Z5864,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z483,(R Z4772 u76 76),Z483,Z483⟩,⟨Z1340,Z5485,Z1340,Z1340⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6538 u28 28),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3376⟩,⟨⟨(R u7 Z720 7),Z4944,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R Z5615 u106 106),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6871,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4039 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5253,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1898 102),(R Z5783 u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2854,(R Z7753 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z320 71),Z4491,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5392,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,(R Z3123 u116 116)⟩,⟨⟨Z557,(R Z4810 u76 76),Z557,Z557⟩,⟨(R u84 Z1422 84),(R Z5514 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6717,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3445⟩,⟨⟨Z774,(R Z4972 u93 93),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2620 52),Z6920,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5295,Z1038,Z1038⟩,⟨Z1977,Z5809,Z1977,Z1977⟩,Z2913⟩,⟨⟨(R u7 Z342 7),(R Z4584 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),Z5412,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u75 Z2235 75),Z6166,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z646 u93 93),(R (R Z4860 u76 76) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1541 126),(R Z5553 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2434,Z6781,Z2434,Z2434⟩,Z3517⟩,⟨⟨(R Z809 u76 76),(R Z5013 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1751 102),Z5675,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2667 52),Z7078,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3750⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4292,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,(R (R Z5330 u93 93) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5839,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z422 65),Z4695,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5451,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,Z6398,Z2256,Z2256⟩,Z3324⟩,⟨⟨Z684,(R Z4886 u76 76),Z684,Z684⟩,⟨(R u127 Z1598 127),(R Z5584 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u104 Z2489 104),Z6826,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3568⟩,⟨⟨Z873,Z5036,Z873,Z873⟩,⟨(R Z1813 u67 67),Z5695,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2735,(R Z7413 u28 28),Z2735,Z2735⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5223 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1851 104),(R Z5768 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2813 126),Z7639,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4404 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1139 7),Z5361,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4782 u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5490,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u46 Z2304 46),(R Z6566 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3385⟩,⟨⟨(R u71 Z739 71),Z4949,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,Z5626,Z1656,Z1656⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z5270 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1903 102),Z5790,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z325 71),Z4508,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5397,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6078,Z2194,Z2194⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4823 u76 76) u93 93),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u84 Z1429 84),(R Z5524 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2406,Z6728,Z2406,Z2406⟩,Z3469⟩,⟨⟨Z780,Z4986,Z780,Z780⟩,⟨Z1706,Z5650,Z1706,Z1706⟩,⟨Z2652,Z6953,Z2652,Z2652⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4243,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,Z5301,Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4627,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1221 84),(R Z5423 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2244,Z6318,Z2244,Z2244⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z652,(R (R Z4865 u76 76) u106 106),Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5563 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2439 127),Z6795,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3527⟩,⟨⟨(R u1 Z817 1),(R Z5017 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨(R u52 Z2672 52),Z7114,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4303,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5337 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2061 104),Z5844,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5467 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z6434,Z2260,Z2260⟩,Z3337⟩,⟨⟨Z692,(R Z4892 u76 76),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),(R Z6840 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3575⟩,⟨⟨(R u84 Z891 84),Z5040,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u67 67),Z5700,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3975 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),(R Z5237 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1859,(R Z5772 u106 106),Z1859,Z1859⟩,⟨Z2825,Z7666,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R Z4416 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5377 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z5990 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u75 Z532 75),(R Z4793 u76 76),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨Z1372,Z5496,Z1372,Z1372⟩,⟨(R (R Z2342 u110 110) u125 125),Z6614,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3412⟩,⟨⟨(R u71 Z746 71),Z4958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5632,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6892,Z2596,Z2596⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4084 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R Z5274 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5796,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z332 71),(R Z4564 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5401,Z1197,Z1197⟩,⟨(R u75 Z2219 75),Z6114,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u127 Z3245 127)⟩,⟨⟨Z620,(R Z4840 u76 76),Z620,Z620⟩,⟨(R u84 Z1438 84),(R Z5529 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2425 u63 63),Z6765,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3489⟩,⟨⟨Z798,Z4994,Z798,Z798⟩,⟨(R Z1735 u38 38),(R Z5666 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,Z6975,Z2658,Z2658⟩,Z3715⟩⟩,⟨⟨⟨Z87,Z4255,Z87,Z87⟩,⟨Z1072,Z5310,Z1072,Z1072⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5823,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),Z4643,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1226 84),Z5435,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2248,Z6358,Z2248,Z2248⟩,(R u126 Z3304 126)⟩,⟨⟨Z657,(R Z4871 u76 76),Z657,Z657⟩,⟨Z1574,(R Z5569 u93 93),Z1574,Z1574⟩,⟨(R u127 Z2444 127),Z6807,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3545⟩,⟨⟨(R u65 Z843 65),Z5022,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5685,Z1789,Z1789⟩,⟨(R u52 Z2680 52),Z7141,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5345,Z1108,Z1108⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5850,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z452,Z4724,Z452,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5471 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2264,Z6462,Z2264,Z2264⟩,Z3352⟩,⟨⟨(R Z702 u110 110),(R Z4901 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1634,Z5595,Z1634,Z1634⟩,⟨(R u57 Z2518 57),(R Z6845 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩,⟨⟨Z899,Z5048,Z899,Z899⟩,⟨Z1822,(R Z5753 u106 106),Z1822,Z1822⟩,⟨Z2764,Z7516,Z2764,Z2764⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z5201,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R Z5759 u106 106),Z1833,Z1833⟩,⟨(R Z2771 u125 125),(R Z7589 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4364,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,Z5354,Z1126,Z1126⟩,⟨(R u104 Z2073 104),Z5858,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u57 Z3032 57)⟩,⟨⟨Z460,(R Z4746 u76 76),Z460,Z460⟩,⟨Z1337,Z5481,Z1337,Z1337⟩,⟨Z2285,Z6506,Z2285,Z2285⟩,Z3372⟩,⟨⟨(R u7 Z713 7),Z4935,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1642,(R Z5612 u106 106),Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4020 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u67 67),Z5250,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1894 u38 38),(R Z5779 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2851 u63 63),(R Z7741 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4476 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5387,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2143 46),Z6026,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R Z3119 u116 116)⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R Z4801 u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u75 Z1384 75),Z5506,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6698,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3433⟩,⟨⟨Z769,(R Z4967 u93 93),Z769,Z769⟩,⟨(R u65 Z1694 65),Z5638,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),Z6898,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5292,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5804,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z2878⟩,⟨⟨(R u7 Z337 7),(R Z4575 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),Z5408,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u75 Z2228 75),Z6138,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z629,(R Z4846 u76 76),Z629,Z629⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5546 u93 93) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),Z6772,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3503⟩,⟨⟨(R Z806 u76 76),Z4999,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1741,Z5672,Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z7064,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4283,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,Z5323,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4683,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u57 Z1239 57),Z5447,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6378,Z2253,Z2253⟩,Z3320⟩,⟨⟨Z680,(R Z4881 u76 76),Z680,Z680⟩,⟨(R u127 Z1588 127),(R Z5578 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u104 Z2485 104),(R Z6819 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3563⟩,⟨⟨(R u65 Z856 65),Z5031,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5691,Z1797,Z1797⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7322 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z915,(R Z5212 u106 106),Z915,Z915⟩,⟨Z1846,(R Z5764 u106 106),Z1846,Z1846⟩,⟨(R u126 Z2807 126),(R Z7594 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4391 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1132 7),Z5358,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2081 104),Z5866,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z4774 u76 76) u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6542 u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3378⟩,⟨⟨(R u7 Z725 7),Z4945,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,Z5617,Z1653,Z1653⟩,⟨(R u121 Z2550 121),Z6885,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4043 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z5255,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1899 102),(R Z5784 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R Z7755 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z321 71),Z4492,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5393,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2154 46),Z6058,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3200 126)⟩,⟨⟨Z559,(R Z4811 u76 76),Z559,Z559⟩,⟨Z1424,(R Z5515 u93 93),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6719,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3446⟩,⟨⟨Z775,(R Z4981 u106 106),Z775,Z775⟩,⟨(R u65 Z1701 65),Z5644,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2623 52),(R Z6922 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4199 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u71 Z361 71),Z4592,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5413,Z1217,Z1217⟩,⟨Z2236,(R Z6254 u28 28),Z2236,Z2236⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z649 u93 93),(R (R Z4861 u76 76) u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5556 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2435 127),Z6784,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3519⟩,⟨⟨(R Z810 u76 76),(R Z5014 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1754,Z5676,Z1754,Z1754⟩,⟨(R u52 Z2668 52),(R Z7097 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3752⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4296,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5333 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5840,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4696,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1270 121),Z5452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2257,(R Z6410 u28 28),Z2257,Z2257⟩,Z3326⟩,⟨⟨Z686,(R Z4887 u76 76),Z686,Z686⟩,⟨(R Z1600 u93 93),(R Z5588 u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2497 104),Z6828,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3570⟩,⟨⟨Z882,Z5037,Z882,Z882⟩,⟨(R Z1814 u67 67),Z5696,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7424 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R (R Z5225 u93 93) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1853,(R Z5769 u106 106),Z1853,Z1853⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7642,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4411 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1141 7),(R Z5374 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z491 u106 106),(R Z4787 u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5491,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2310,Z6586,Z2310,Z2310⟩,Z3386⟩,⟨⟨(R u71 Z740 71),Z4950,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,Z5627,Z1657,Z1657⟩,⟨(R u52 Z2564 52),Z6889,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4067 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5271 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1905 102),Z5791,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z326 71),(R Z4555 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5398,Z1177,Z1177⟩,⟨(R Z2212 u11 11),Z6086,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R (R Z4828 u76 76) u106 106),(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨(R u84 Z1431 84),(R Z5525 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2412,Z6730,Z2412,Z2412⟩,Z3470⟩,⟨⟨Z787,Z4988,Z787,Z787⟩,⟨Z1712,(R Z5663 u106 106),Z1712,Z1712⟩,⟨Z2655,(R Z6961 u28 28),Z2655,Z2655⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4244,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,Z5304,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z5819,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),Z4628,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R Z5424 u93 93),Z1222,Z1222⟩,⟨Z2245,Z6334,Z2245,Z2245⟩,(R u126 Z3301 126)⟩,⟨⟨Z653,(R (R Z4866 u76 76) u106 106),Z653,Z653⟩,⟨(R Z1547 u93 93),(R Z5564 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2440,Z6803,Z2440,Z2440⟩,Z3530⟩,⟨⟨(R u1 Z823 1),(R Z5018 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z5681,Z1770,Z1770⟩,⟨(R u52 Z2674 52),(R Z7129 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3778⟩⟩,⟨⟨⟨Z194,Z4304,Z194,Z194⟩,⟨Z1103,Z5340,Z1103,Z1103⟩,⟨(R u104 Z2062 104),Z5845,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z431 65),Z4712,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u93 93),(R Z5468 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2261,Z6446,Z2261,Z2261⟩,Z3339⟩,⟨⟨Z695,(R Z4895 u76 76),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5592,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6841 u28 28),Z2507,Z2507⟩,Z3578⟩,⟨⟨(R u84 Z892 84),Z5042,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨Z2757,Z7501,Z2757,Z2757⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),Z5240,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1862 104),(R Z5774 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2826,Z7672,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R Z4431 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5378 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u75 Z535 75),(R Z4794 u76 76),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1373 75),Z5497,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6626,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3413⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4959,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u1 Z1666 1),Z5633,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z6893,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5275 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5797,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4565 u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z2220,Z6118,Z2220,Z2220⟩,(R u127 Z3254 127)⟩,⟨⟨Z621,(R Z4841 u76 76),Z621,Z621⟩,⟨(R Z1443 u76 76),(R Z5530 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2426 u63 63),Z6766,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3491⟩,⟨⟨Z799,Z4995,Z799,Z799⟩,⟨Z1736,(R Z5667 u106 106),Z1736,Z1736⟩,⟨Z2659,Z6981,Z2659,Z2659⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4263,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u93 93),Z5315,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5825,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4644,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1227 84),Z5436,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2249,(R Z6362 u28 28),Z2249,Z2249⟩,(R u126 Z3305 126)⟩,⟨⟨(R u46 Z659 46),(R Z4873 u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1579 u63 63),(R Z5570 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2446 127),(R Z6808 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3546⟩,⟨⟨(R u65 Z845 65),Z5023,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5687,Z1791,Z1791⟩,⟨(R u52 Z2683 52),Z7154,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4331 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5346,Z1114,Z1114⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5853,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,Z3018⟩,⟨⟨Z453,(R Z4739 u76 76),Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),Z5473,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2266,Z6466,Z2266,Z2266⟩,Z3353⟩,⟨⟨(R Z703 u110 110),(R Z4927 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1635,Z5596,Z1635,Z1635⟩,⟨(R u57 Z2524 57),(R Z6847 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3593⟩,⟨⟨(R u84 Z901 84),Z5049,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1826 52),(R Z5754 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2766 u125 125),(R Z7568 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1834 52),(R Z5761 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2800 126),(R Z7590 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,(R Z4371 u93 93),Z247,Z247⟩,⟨Z1127,Z5355,Z1127,Z1127⟩,⟨(R u104 Z2074 104),Z5860,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u57 Z3033 57)⟩,⟨⟨Z462,(R Z4748 u76 76),Z462,Z462⟩,⟨Z1338,Z5482,Z1338,Z1338⟩,⟨(R Z2289 u106 106),Z6510,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3373⟩,⟨⟨(R u7 Z714 7),Z4940,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5613 u106 106),Z1646,Z1646⟩,⟨(R u121 Z2544 121),Z6866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4027 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z5251,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1895 u38 38),(R Z5780 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2852,(R Z7744 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),Z4480,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5390,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2147 46),Z6030,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3120⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R Z4803 u76 76) u106 106),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨Z1389,(R Z5509 u93 93),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6713,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3437⟩,⟨⟨Z770,(R (R Z4969 u93 93) u106 106),Z770,Z770⟩,⟨(R u65 Z1695 65),Z5639,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6900,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5293,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5805,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u7 Z339 7),(R Z4580 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5409,Z1210,Z1210⟩,⟨(R u75 Z2230 75),Z6142,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z632,(R Z4847 u76 76),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5548 u93 93) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2431,Z6773,Z2431,Z2431⟩,Z3505⟩,⟨⟨(R Z807 u76 76),Z5000,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1744 102),Z5673,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2664 u116 116),Z7070,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨Z163,Z4287,Z163,Z163⟩,⟨Z1079,Z5324,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z5835,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5448,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,Z3322⟩,⟨⟨Z681,(R Z4883 u76 76),Z681,Z681⟩,⟨(R u127 Z1589 127),(R Z5579 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2487,Z6822,Z2487,Z2487⟩,Z3564⟩,⟨⟨Z859,Z5033,Z859,Z859⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7333 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5215,Z917,Z917⟩,⟨Z1848,(R Z5765 u106 106),Z1848,Z1848⟩,⟨(R u126 Z2809 126),(R Z7596 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4399 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1135 7),Z5359,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4777 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5488,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6546 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3382⟩,⟨⟨(R u71 Z733 71),Z4946,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,Z5618,Z1654,Z1654⟩,⟨(R u121 Z2551 121),Z6886,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4044 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1002 84),Z5256,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1900 102),(R Z5786 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2856 127),Z7799,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4496,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),(R Z6062 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3201 126)⟩,⟨⟨Z561,(R (R (R Z4816 u76 76) u93 93) u106 106),Z561,Z561⟩,⟨(R u84 Z1425 84),(R (R Z5522 u93 93) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6720,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3447⟩,⟨⟨Z777,Z4983,Z777,Z777⟩,⟨(R u65 Z1703 65),Z5645,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6934,Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4215 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5298,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5814,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u104 Z2920 104)⟩,⟨⟨(R u71 Z362 71),Z4603,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),Z5415,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z650 u93 93),(R (R Z4862 u76 76) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1544 126),(R Z5559 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2437 127),Z6789,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3521⟩,⟨⟨Z811,(R Z5015 u106 106),Z811,Z811⟩,⟨(R u102 Z1757 102),Z5677,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2669 52),Z7103,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4297,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5334 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5841,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4700,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1271 121),(R Z5465 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z6418,Z2258,Z2258⟩,Z3333⟩,⟨⟨Z689,(R Z4889 u76 76),Z689,Z689⟩,⟨Z1606,Z5589,Z1606,Z1606⟩,⟨(R u104 Z2498 104),Z6836,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3572⟩,⟨⟨Z884,Z5038,Z884,Z884⟩,⟨(R Z1815 u67 67),Z5698,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7427,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z944 84),(R Z5228 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1855 104),(R Z5770 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2816 126),(R Z7645 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4412 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1143 7),(R Z5375 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z5982,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z4789 u76 76) u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5492,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R Z2321 u61 61),Z6602,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3388⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4954,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1658,Z5629,Z1658,Z1658⟩,⟨(R u52 Z2576 52),Z6890,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R Z5272 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,Z5793,Z1914,Z1914⟩,Z2863⟩,⟨⟨(R u71 Z330 71),(R Z4556 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5399,Z1182,Z1182⟩,⟨(R Z2213 u11 11),Z6098,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u126 Z3208 126)⟩,⟨⟨Z599,(R Z4830 u76 76),Z599,Z599⟩,⟨Z1433,(R Z5526 u93 93),Z1433,Z1433⟩,⟨Z2423,(R Z6738 u28 28),Z2423,Z2423⟩,Z3471⟩,⟨⟨Z788,(R Z4992 u106 106),Z788,Z788⟩,⟨Z1726,(R Z5664 u106 106),Z1726,Z1726⟩,⟨Z2656,Z6965,Z2656,Z2656⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4247,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1062,Z5305,Z1062,Z1062⟩,⟨(R u7 Z1997 7),Z5820,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z366 71),Z4631,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R Z5429 u93 93),Z1223,Z1223⟩,⟨Z2246,Z6350,Z2246,Z2246⟩,(R u126 Z3302 126)⟩,⟨⟨Z654,(R Z4869 u76 76),Z654,Z654⟩,⟨Z1553,(R Z5566 u93 93),Z1553,Z1553⟩,⟨(R u127 Z2441 127),Z6805,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3531⟩,⟨⟨(R u1 Z830 1),(R Z5019 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1787,Z5682,Z1787,Z1787⟩,⟨(R u52 Z2677 52),(R Z7130 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4307,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5342 u106 106),Z1105,Z1105⟩,⟨(R u104 Z2064 104),Z5847,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z440,Z4715,Z440,Z440⟩,⟨Z1288,(R Z5469 u106 106),Z1288,Z1288⟩,⟨Z2262,Z6450,Z2262,Z2262⟩,Z3341⟩,⟨⟨(R Z700 u110 110),(R Z4896 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5593,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6842 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩,⟨⟨(R u84 Z894 84),Z5044,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,Z5703,Z1820,Z1820⟩,⟨Z2758,(R Z7502 u28 28),Z2758,Z2758⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3995 u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),Z5241,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1868 u116 116),(R Z5775 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2847 u63 63),Z7677,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4447,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5379 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3071⟩,⟨⟨(R u75 Z538 75),(R Z4795 u76 76),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u75 Z1375 75),Z5500,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6638,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3415⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4961,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u1 Z1672 1),Z5634,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z6894,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5279,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5799,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z2868 127)⟩,⟨⟨Z334,(R Z4567 u106 106),Z334,Z334⟩,⟨(R Z1203 u20 20),Z5404,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u75 Z2222 75),Z6126,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u127 Z3255 127)⟩,⟨⟨Z623,(R Z4842 u76 76),Z623,Z623⟩,⟨Z1461,(R (R Z5543 u93 93) u106 106),Z1461,Z1461⟩,⟨(R Z2427 u63 63),Z6767,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3498⟩,⟨⟨Z800,Z4996,Z800,Z800⟩,⟨(R Z1737 u38 38),(R Z5668 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2660 u116 116),Z7016,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4267,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5317 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5826,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4655,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1228,(R Z5444 u106 106),Z1228,Z1228⟩,⟨Z2250,Z6366,Z2250,Z2250⟩,(R u126 Z3306 126)⟩,⟨⟨Z663,(R Z4874 u76 76),Z663,Z663⟩,⟨Z1584,(R Z5572 u93 93),Z1584,Z1584⟩,⟨Z2449,Z6812,Z2449,Z2449⟩,Z3547⟩,⟨⟨(R u65 Z847 65),Z5026,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z5688,Z1792,Z1792⟩,⟨(R u52 (R Z2688 u20 20) 52),Z7295,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4347,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,Z5348,Z1123,Z1123⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5854,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z454,(R (R Z4741 u76 76) u106 106),Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5476,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2273,Z6478,Z2273,Z2273⟩,Z3355⟩,⟨⟨(R Z704 u110 110),Z4929,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1638,(R Z5609 u106 106),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6849,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R u84 Z902 84),Z5054,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R Z5755 u106 106),Z1827,Z1827⟩,⟨(R Z2767 u125 125),Z7577,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z5206,Z908,Z908⟩,⟨(R u52 Z1838 52),(R Z5762 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2803 126),(R Z7591 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z268,(R Z4376 u93 93),Z268,Z268⟩,⟨Z1128,Z5356,Z1128,Z1128⟩,⟨(R u104 Z2075 104),Z5863,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u57 Z3034 57)⟩,⟨⟨Z472,(R Z4749 u76 76),Z472,Z472⟩,⟨Z1339,Z5483,Z1339,Z1339⟩,⟨(R (R Z2290 u76 76) u106 106),Z6518,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3375⟩,⟨⟨(R u7 Z719 7),(R Z4942 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z5614 u106 106),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4035 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z5252,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R Z5781 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2853 127),(R Z7750 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4484,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5391,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2149 46),Z6046,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4808 u76 76),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1421,(R (R Z5511 u93 93) u106 106),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6715,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3443⟩,⟨⟨Z773,(R Z4971 u93 93),Z773,Z773⟩,⟨(R u65 Z1698 65),Z5640,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2619 52),Z6919,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5294,Z1032,Z1032⟩,⟨(R (R u102 Z1975 102) u110 110),Z5808,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4583 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1213 84),Z5410,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u75 Z2233 75),Z6154,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z638,(R (R Z4859 u76 76) u106 106),Z638,Z638⟩,⟨(R u126 Z1539 126),(R (R Z5549 u93 93) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2433 127),Z6780,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3506⟩,⟨⟨Z808,(R Z5012 u106 106),Z808,Z808⟩,⟨(R u102 Z1750 102),Z5674,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,(R Z7072 u28 28),Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4291,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z5325,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z5838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5449,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6390,Z2255,Z2255⟩,Z3323⟩,⟨⟨Z683,(R Z4884 u76 76),Z683,Z683⟩,⟨(R u127 Z1597 127),(R Z5582 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u104 Z2488 104),Z6823,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3566⟩,⟨⟨Z864,Z5034,Z864,Z864⟩,⟨Z1805,Z5694,Z1805,Z1805⟩,⟨Z2719,(R Z7358 u28 28),Z2719,Z2719⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z5220,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1849 104),(R Z5766 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7633 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4403 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1137 7),Z5360,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4781 u76 76),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R Z1363 u28 28),Z5489,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z6554 u28 28),Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4947,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1655,Z5625,Z1655,Z1655⟩,⟨Z2556,Z6887,Z2556,Z2556⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z4055,Z35,Z35⟩,⟨(R u84 Z1004 84),(R Z5269 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1902 102),Z5789,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z324 71),Z4504,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5395,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,(R u126 Z3203 126)⟩,⟨⟨Z564,(R (R Z4820 u76 76) u93 93),Z564,Z564⟩,⟨Z1427,(R Z5523 u93 93),Z1427,Z1427⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,Z3449⟩,⟨⟨Z779,Z4984,Z779,Z779⟩,⟨(R u65 Z1704 65),Z5648,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z6936 u28 28),Z2651,Z2651⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5300,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u104 Z2924 104)⟩,⟨⟨(R u71 Z363 71),Z4612,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R (R Z5421 u93 93) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,(R Z6310 u28 28),Z2243,Z2243⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z651 u93 93),(R (R Z4863 u76 76) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1545 126),(R Z5560 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,Z6794,Z2438,Z2438⟩,Z3524⟩,⟨⟨(R u1 Z814 1),(R Z5016 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z5678,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2671 52),(R Z7108 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4300,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5336 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5843,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4703,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1276 121),(R Z5466 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6422,Z2259,Z2259⟩,Z3335⟩,⟨⟨Z690,(R Z4891 u76 76),Z690,Z690⟩,⟨Z1614,Z5590,Z1614,Z1614⟩,⟨(R u104 Z2500 104),Z6838,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3574⟩,⟨⟨(R Z887 u20 20),Z5039,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u67 67),Z5699,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7470,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3898,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z945 84),Z5235,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1857 104),(R Z5771 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7648 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z294,(R Z4415 u93 93),Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z5376 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z5986,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u75 Z531 75),(R Z4791 u76 76),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u75 Z1370 75),Z5494,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2336,Z6606,Z2336,Z2336⟩,Z3390⟩,⟨⟨(R u71 Z745 71),(R Z4956 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6891 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R Z5273 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,Z5794,Z1923,Z1923⟩,Z2864⟩,⟨⟨(R u71 Z331 71),(R Z4559 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z5400,Z1191,Z1191⟩,⟨Z2216,Z6110,Z2216,Z2216⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z609,(R (R Z4839 u76 76) u106 106),Z609,Z609⟩,⟨(R u84 Z1435 84),(R Z5527 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2424 u63 63),Z6764,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3472⟩,⟨⟨Z794,Z4993,Z794,Z794⟩,⟨(R Z1734 u38 38),(R Z5665 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,(R Z6972 u28 28),Z2657,Z2657⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u93 93),Z5308,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5821,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4640,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1225 84),(R Z5433 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2247,Z6354,Z2247,Z2247⟩,(R u126 Z3303 126)⟩,⟨⟨(R u46 Z656 46),(R Z4870 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1554,(R Z5567 u93 93),Z1554,Z1554⟩,⟨(R u127 Z2443 127),Z6806,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3534⟩,⟨⟨(R u65 Z840 65),Z5021,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5684,Z1788,Z1788⟩,⟨(R u52 Z2678 52),(R Z7133 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4308,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5344,Z1107,Z1107⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5848,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z443,Z4716,Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5470 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2263,(R Z6454 u28 28),Z2263,Z2263⟩,Z3351⟩,⟨⟨(R Z701 u110 110),(R Z4899 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5594,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6844 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨Z897,Z5045,Z897,Z897⟩,⟨(R u52 Z1821 52),Z5705,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2761,Z7506,Z2761,Z2761⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3999 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z5248 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z5776 u106 106),Z1871,Z1871⟩,⟨Z2848,Z7684,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z312 7),Z4464,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5380 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z4796 u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u75 Z1377 75),Z5501,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6650,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R u71 Z751 71),Z4963,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5635,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),Z6895,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5285,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1957 102),Z5800,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z335 7),(R Z4568 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5405,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u75 Z2224 75),(R Z6130 u28 28),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u127 Z3257 127)⟩,⟨⟨Z625,(R Z4843 u76 76),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5544 u93 93) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,Z6768,Z2428,Z2428⟩,Z3500⟩,⟨⟨Z804,Z4997,Z804,Z804⟩,⟨(R Z1738 u38 38),(R Z5669 u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2661 u116 116),Z7056,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4268,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u93 93),Z5320,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2016 71),Z5829,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z387,Z4668,Z387,Z387⟩,⟨Z1232,Z5445,Z1232,Z1232⟩,⟨Z2251,Z6370,Z2251,Z2251⟩,Z3318⟩,⟨⟨(R u46 Z670 46),(R Z4877 u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1585,(R Z5574 u93 93),Z1585,Z1585⟩,⟨Z2454,Z6815,Z2454,Z2454⟩,Z3548⟩,⟨⟨(R u65 Z849 65),Z5029,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,Z5689,Z1793,Z1793⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7297 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4359,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,Z5349,Z1124,Z1124⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5855,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z456,(R Z4743 u76 76),Z456,Z456⟩,⟨Z1322,Z5478,Z1322,Z1322⟩,⟨Z2274,(R Z6494 u28 28),Z2274,Z2274⟩,Z3357⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨Z1640,(R Z5610 u106 106),Z1640,Z1640⟩,⟨(R u121 Z2538 121),Z6859,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3596⟩,⟨⟨(R u84 Z903 84),Z5196,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u52 Z1828 52),(R Z5756 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2769 u125 125),(R Z7578 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28208 ok28208)
