import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 1071957875511640072) (lf 57349)) (node (lf 999903581552459926) (lf 819738700836945944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592289) (lf 9150639001836842729524) (lf 4362592289) (lf 4362592289)) (node (lf 6778806307) (lf 1053965465221333078) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155211) (lf 3375461) (lf 999881586956828694) (lf 1155211)) (node (lf 127005875298467) (lf 8634103130781108699160) (lf 127005875298467) (lf 127005875298467)) (node (lf 180325813092360) (lf 9371954895824997842998) (lf 180325813092360) (lf 180325813092360)) (node (lf 130307900137643) (lf 1130494775062216712) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46730922074131) (lf 810733698323546119) (lf 999900283352629284) (lf 46730922074131)) (node (lf 1450033) (lf 8855355975473992138780) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1035953265466703930) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1130511268944838682) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 954868679756480523) (lf 7969885257028256448574) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 1053941275965210676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 9150639008433912496192) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 2056376) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597575) (lf 3506487) (lf 7010456379322219577356) (lf 1597575)) (node (lf 2886000675) (lf 1053925882802421784) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1144014369366425654) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542244) (lf 8412724223781565628506) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385035) (lf 3375473) (lf 7969849206241004863510) (lf 385035)) (node (lf 1515697) (lf 8264952078723155656732) (lf 1515697) (lf 1515697)) (node (lf 129207314800843) (lf 981890277923356730) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676941) (lf 137998104789004) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 98959939239947) (lf 7969849215037097885734) (lf 117108525670547)) (node (lf 16174817457) (lf 1080949679992782876) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406084) (lf 918839882871832640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859763) (lf 2056224) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 1144030862041055243) (lf 8191327255104513048646) (lf 50031738724379)) (node (lf 12416622745) (lf 918833285802065972) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 9371927886321861476428) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 1130514570432561222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 82473304375316) (lf 2483200005)) (node (lf 1315079680977813508) (lf 918817892639277080) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 55531042021381) (lf 8486421108292781178934) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219110) (lf 9372063002007264231514) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 3473785) (lf 107762474844186) (lf 1695903)) (node (lf 11476967565) (lf 8855256896282189807644) (lf 11476967565) (lf 11476967565)) (node (lf 121509793800333) (lf 1117004865827602490) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 1130496974890811412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1116991671687872523) (lf 972878686393663536) (lf 1237015)) (node (lf 12282388627) (lf 8634103132980131954716) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 9150539929242110165056) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1130500274633703462) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830107) (lf 1144037459983581280) (lf 2214830107) (lf 2214830107)) (node (lf 483381) (lf 9371900851529957670964) (lf 483381) (lf 483381)) (node (lf 69825364418591) (lf 1053958868151484500) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260685) (lf 76974940848136) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3473751) (lf 7231979442191768993812) (lf 319495)) (node (lf 12148056197) (lf 1008889885857857560) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 1026920777310191670) (lf 6912794691) (lf 6912794691)) (node (lf 2040039) (lf 9150666049822886068324) (lf 2040039) (lf 2040039))) (node (node (lf 1812111379) (lf 702645114081869848) (lf 122058139484192) (lf 1812111379)) (node (lf 4228243499) (lf 7822284264148849655836) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 131948912230458) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 1130507970141470742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003801809030) (lf 105557411708939) (lf 1071961177267748926) (lf 819742003801809030)) (node (lf 1499191) (lf 8043600170231632674868) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 8412724209487914467392) (lf 66526426865689) (lf 66526426865689)) (node (lf 16711884985) (lf 1130514568553513002) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214846491) (lf 810731499703140376) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 8412724202890844700724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 8634112170965712289876) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 891787497707929608) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286731) (lf 3244331) (lf 107761266884616) (lf 286731)) (node (lf 53330676293661) (lf 8633895965198249279512) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272048) (lf 9372062981116543303732) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772459235) (lf 1035953265466703958) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3506533) (lf 7969741119849947774998) (lf 1155085)) (node (lf 12416589991) (lf 8634112137980363456536) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 9150611981338590085174) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 138001058430984) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 29138736029701) (lf 864776894657298439) (lf 107763145932836) (lf 29138736029701)) (node (lf 1369155862660497424) (lf 8265096193911231774748) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 1144039658134208570) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023669) (lf 1130522264061280282) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507017) (lf 1026926274868150283) (lf 130854635290686) (lf 119307280507017)) (node (lf 12416639157) (lf 7527136372163099492404) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 9372062987713613070400) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148555360443678942) (lf 138004682702958) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335443) (lf 3244351) (lf 90169349013516) (lf 1335443)) (node (lf 11208532131) (lf 7527136356769936703512) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8043645207327418089526) (lf 15235342531) (lf 15235342531)) (node (lf 15906676933) (lf 9371954915616207143002) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 3482023) (lf 7969885235038023893014) (lf 1187979)) (node (lf 1400875) (lf 8855247889082935050268) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 1053947873035026490) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856929895) (lf 134702523580428) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190661) (lf 918833285130780683) (lf 7969876236634862157862) (lf 99516071190661)) (node (lf 16174686353) (lf 8412697168098940895260) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 8486421113790339317824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007269) (lf 1130496975964553252) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897410068490) (lf 125353654517846) (lf 130856380121176) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 8486421107193269551156) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 8855464088253328293964) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1130534361642156102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 101165002129428) (lf 11074084997)) (node (lf 1315106070263537668) (lf 9150503878454858579992) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125908377247941) (lf 9371864823832450269238) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 9371981940512506298464) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957193) (lf 3219847) (lf 11006148640) (lf 1140957193)) (node (lf 15906152589) (lf 918820090991296540) (lf 15906152589) (lf 15906152589)) (node (lf 1062962225558880396) (lf 1008922871206674490) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 1130512368053829652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 100059450884103) (lf 8781505959779352690736) (lf 47832447000599)) (node (lf 3557187605) (lf 8855473069064303984668) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603545) (lf 1026926274868330560) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 1130512369261789222) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 6715317487938654404632) (lf 18143888187405) (lf 18143888187405)) (node (lf 434205) (lf 1035926877187522612) (lf 434205) (lf 434205)) (node (lf 140202833862875) (lf 8265123246295321624660) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 7231790284410349322248) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3440987) (lf 7969876226739257507860) (lf 1368199)) (node (lf 1368103) (lf 1116976278525362200) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1116992771199778870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040049) (lf 9150639029324633423974) (lf 2040049) (lf 2040049))) (node (node (lf 5570224147) (lf 918817895927611416) (lf 13153894432) (lf 5570224147)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1026940568519524410) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 1130514567211335702) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13745439023113) (lf 119855827861562) (lf 13289062470) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 8633895980591412068404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 9150593972437638709312) (lf 8120901657) (lf 8120901657)) (node (lf 2056411) (lf 138001058758704) (lf 2056411) (lf 2056411))) (node (node (lf 2080595991) (lf 810731501582188568) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 9150593965840568942644) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315872) (lf 8855491114249139077204) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293467) (lf 7969732104954111623176) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 111059801817096) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 864774695634288664) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953518256) (lf 100061329965110) (lf 12953518256) (lf 12953518256)) (node (lf 15504007363) (lf 1144039658134208598) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797112474236461066) (lf 3457383) (lf 882806692101259286) (lf 9887797112474236461066)) (node (lf 1515687) (lf 9372026936926361485336) (lf 1515687) (lf 1515687)) (node (lf 99740291179273090748661770) (lf 8855491097756464660534) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 16442785800) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46732801122309) (lf 954848888546885643) (lf 122056797306916) (lf 46732801122309)) (node (lf 16174686383) (lf 8855392004271011168284) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 1144040757645852730) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 137999849668640) (lf 2056439) (lf 2056439))) (node (node (lf 119309428007061) (lf 1116998270033264704) (lf 8781541999571487998020) (lf 119309428007061)) (node (lf 106115288719513) (lf 8265006135112823734324) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675162) (lf 981896874993303628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9408965512754617893054) (lf 16443228222) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3162439) (lf 104463000387596) (lf 1089541)) (node (lf 11476983971) (lf 8265006119719660945432) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 8633941017687197483062) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8634112174264247173210) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3424627) (lf 855768595756744730) (lf 1695889)) (node (lf 10994736881380318601226) (lf 7084369465202851627036) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 42336231399437) (lf 954875276826345530) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 1130514566540247052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670533) (lf 1008905281906409524) (lf 118758396592166) (lf 117108525670533)) (node (lf 3959857203) (lf 9371927859933582409756) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 9371864829330008408128) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523817079) (lf 1130511269615927332) (lf 8523817079) (lf 8523817079))) (node (node (lf 711654513434574986) (lf 1035947770123173978) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341803) (lf 9371864822732938641460) (lf 4228341803) (lf 4228341803)) (node (lf 53332690034775) (lf 9150639015030982262860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 1130534361910591562) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 9932374036) (lf 13221601413)) (node (lf 12148056227) (lf 8265096191712208519192) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839618) (lf 8412670160794827784246) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 9372026976508780085344) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 3408255) (lf 101166881308704) (lf 3288473609)) (node (lf 129753781928076) (lf 1008892084880883740) (lf 129753781928076) (lf 129753781928076)) (node (lf 1695823) (lf 1080980466318344250) (lf 1695823) (lf 1695823)) (node (lf 140203773485287) (lf 1130525562193559572) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84023517438318590189256710) (lf 864791188308672523) (lf 111062486171696) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 9371999917527620468764) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 1116998268757917760) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371723958) (lf 1130522264866586662) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 121506572230797) (lf 702645110525100056) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956091) (lf 1144013269855027252) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612367) (lf 8634085149367948017748) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 6493929528659879837704) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1677860873) (lf 3277151) (lf 122055723565076) (lf 1677860873)) (node (lf 10847144907794593103878) (lf 9371927857734559154200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663250566) (lf 8855419040162426601526) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076801067) (lf 9150666053121420951658) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14161191059) (lf 1008889888475185176) (lf 972886377069330464) (lf 14161191059)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1117012562409111610) (lf 6107603027) (lf 6107603027)) (node (lf 202317723713584) (lf 1130534358420930582) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 48929945346057) (lf 125351036928011) (lf 13557497930) (lf 48929945346057)) (node (lf 105015777091735) (lf 864790088797077556) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 8855464081656258527296) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007261) (lf 16443113520) (lf 2007261) (lf 2007261))) (node (node (lf 6375596055) (lf 8486313005409049673752) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 8855464075059188760628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 9372026969911710318676) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277089) (lf 96766150443016) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 8191327221019652587528) (lf 1597573)) (node (lf 1335331) (lf 981868287690752024) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 1035927976698921014) (lf 5570601027) (lf 5570601027)) (node (lf 8634112179769926238370) (lf 1144042956669141078) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10537246853) (lf 3457387) (lf 972878684648833046) (lf 10537246853)) (node (lf 12416491657) (lf 7527082315773431414812) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 9372062982216054931510) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941739) (lf 1130525561388253192) (lf 1941739) (lf 1941739))) (node (node (lf 86321931657363) (lf 1026906483658555403) (lf 12349390886) (lf 86321931657363)) (node (lf 1581233) (lf 1008892084881113116) (lf 1581233) (lf 1581233)) (node (lf 121510599237829) (lf 1117024657037197370) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056419) (lf 138001460477984) (lf 2056419) (lf 2056419))) (node (node (lf 972878684850667656) (lf 116557292945492) (lf 130855037943876) (lf 972878684850667656)) (node (lf 136901614297241) (lf 8855301945472603127860) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 1144026463994560588) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 16443277380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 675621310113693716) (lf 4630585349)) (node (lf 15235113123) (lf 8855301930079440338968) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 7822338321638029361206) (lf 6778626117) (lf 6778626117)) (node (lf 65428391780391) (lf 9150639022727563657306) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302663) (lf 3375481) (lf 12349292570) (lf 1302663)) (node (lf 129204361715875) (lf 8264961085922410414108) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495237412451287052) (lf 1026932871938015290) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833839) (lf 1130485979774369812) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822122132367603810436) (lf 1053941277911760948) (lf 7969876238833885413418) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 8855446047466539712540) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 8412670166292385923136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 16845668388) (lf 8523800679) (lf 8523800679))) (node (node (lf 981871590588432522) (lf 1026943869403299936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576050203) (lf 8486457135990288580660) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 981901273039814740) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 16846274670) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 91269397528596) (lf 7231862348606289805445)) (node (lf 1876133) (lf 8855392002071987912728) (lf 1876133) (lf 1876133)) (node (lf 8412670172895966150788) (lf 9150539923744552026166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999717) (lf 9371981942711529554020) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456905) (lf 83571943604235) (lf 107764488110112) (lf 11879456905)) (node (lf 3288719399) (lf 1080949679992553500) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 123151745466426) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 1130493676490096662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985504407) (lf 1053942377691824182) (lf 909831590682116158) (lf 100615985504407)) (node (lf 1098979476296319124) (lf 7084369478396991160372) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 8486484164185122619456) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161176) (lf 138001058709546) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120956816408716) (lf 8633778871607937433624) (lf 120956816408716) (lf 120956816408716)) (node (lf 34638576148527) (lf 8634058110177997701172) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621479582) (lf 8634103163766457532500) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 7969669054559328321544) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3440993) (lf 792716001010778134) (lf 106507)) (node (lf 12282290339) (lf 8855446045267516456984) (lf 12282290339) (lf 12282290339)) (node (lf 5973270537) (lf 8486511180285328752694) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098538) (lf 1130485978969063432) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161240211) (lf 1035911486239457304) (lf 7010555471708161441828) (lf 14161240211)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1053965465221333050) (lf 14698586323) (lf 14698586323)) (node (lf 16175194289) (lf 1130496975293464602) (lf 16175194289) (lf 16175194289))) (node (node (lf 48930482233353) (lf 139647305891898) (lf 999917876880851032) (lf 48930482233353)) (node (lf 135801968320663) (lf 981883680853540916) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006204568) (lf 8855473088855513284672) (lf 136354006204568) (lf 136354006204568)) (node (lf 69826438225983) (lf 138001461477438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 9371756720948718764056) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 8855473082258443518004) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1859683) (lf 1080983764853276758) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 891813890416492552) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 7231979435594699227144) (lf 155653)) (node (lf 53328528793625) (lf 8264961083723387158552) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356162593) (lf 9371999930721760002100) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1080987063388209238) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3391845) (lf 90170020102166) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8855464059666025971736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486529194683838267446) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1130496974085505032) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29139004465171) (lf 85765799510023) (lf 7231979450987862016036) (lf 29139004465171)) (node (lf 62126769446929) (lf 9150503880653881835548) (lf 62126769446929) (lf 62126769446929)) (node (lf 981901281160872082) (lf 1053967664244621370) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 811059) (lf 1130512368456482842) (lf 811059) (lf 811059))) (node (node (lf 101715094462613) (lf 105558888153099) (lf 7969903271426765963326) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 1080962874132086836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 9371999937318829768768) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388927) (lf 134704671424600) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1204363) (lf 3522871) (lf 84671790792716) (lf 1204363)) (node (lf 3422871587) (lf 1080947480969297944) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 7527136373262611120182) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 8634085152666482901082) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647179) (lf 3408241) (lf 7453367393773962166294) (lf 647179)) (node (lf 1450121) (lf 8412526031313100505116) (lf 1450121) (lf 1450121)) (node (lf 129207314768067) (lf 1008911876090232890) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941733) (lf 1130493675819008012) (lf 1941733) (lf 1941733))) (node (node (lf 117110136283283) (lf 98965375107124) (lf 8781505954281794551846) (lf 117110136283283)) (node (lf 16174686353) (lf 1116978477548617756) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406036) (lf 8043699256020504772672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 138003608223776) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 119855827861590) (lf 118760812511306) (lf 50031738740763)) (node (lf 16711622837) (lf 8043699249423435006004) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 16443293766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 7969669061156398088212) (lf 4630814725)) (node (lf 1315106070263537698) (lf 8265060162915189489688) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 117111747289283) (lf 8633995060882726027318) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 8855464099248444571744) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695919) (lf 3506553) (lf 7969876230037792391194) (lf 1695919)) (node (lf 15906201741) (lf 9150404801462079504412) (lf 15906201741) (lf 15906201741)) (node (lf 130305886822541) (lf 1144026463994478650) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090855) (lf 1130500273425743892) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238247673875) (lf 1116991672963498036) (lf 999900284157935664) (lf 30238247673875)) (node (lf 819754100241744018) (lf 8855464061865049227292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287348821) (lf 9371900858127027437632) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 138001058676774) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 1144039658134208519) (lf 15944730714125) (lf 15944730714125)) (node (lf 483357) (lf 981883680853770292) (lf 483357) (lf 483357)) (node (lf 105784551419033653416149022) (lf 1080980466318360660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 5534689829625983565832) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3490135) (lf 104463537258516) (lf 581639)) (node (lf 15369412773) (lf 1026904284635775000) (lf 15369412773) (lf 15369412773)) (node (lf 5839118407) (lf 1035927976699150390) (lf 5839118407) (lf 5839118407)) (node (lf 16712081637) (lf 9372026978707803340900) (lf 16712081637) (lf 16712081637))) (node (node (lf 3422724115) (lf 810731499300257799) (lf 130854232637472) (lf 3422724115)) (node (lf 7449468971) (lf 864776896133988380) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 136347495612474) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 1103489670912180246) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 819742003734659206) (lf 112159246352442) (lf 891820490707484740) (lf 819742003734659206)) (node (lf 30239992635415) (lf 8264961099116549947444) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 8486511185782886891584) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521802424) (lf 16845717546) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846487) (lf 7084360455804573614104) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 8486511179185817124916) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018337) (lf 8855473099850629562452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 9127067656) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 7969876220142187741192) (lf 286739)) (node (lf 35736342700049) (lf 8855256894083166552088) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115624272048) (lf 864791188308705334) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 1053967664244621398) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887580933094851559428) (lf 3359079) (lf 96767089967126) (lf 9887580933094851559428)) (node (lf 11879637129) (lf 9150620972045170425880) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 9371972910223507357750) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498218) (lf 1130507969201946632) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46730922074117) (lf 864776894657298443) (lf 7969876235535350530084) (lf 46730922074117)) (node (lf 11216124835161333678096) (lf 8412670146501176623132) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257522515988) (lf 1053968763756265530) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007267) (lf 1130525562596212762) (lf 2007267) (lf 2007267))) (node (node (lf 119309428007063) (lf 1026926277485690944) (lf 8191327250706466537534) (lf 119309428007063)) (node (lf 101717107974297) (lf 7822284277342989189172) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066907) (lf 8634031101774372962380) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678910) (lf 1130511271360757822) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3277119) (lf 91268860657676) (lf 1597587)) (node (lf 11476967587) (lf 7822284261949826400280) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8265006136212335362102) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 8634103167064992415834) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187975) (lf 3506545) (lf 118757322850326) (lf 1187975)) (node (lf 58827831894059) (lf 9150395794262824747036) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 1080969471201902650) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574827) (lf 138001058463756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235077) (lf 954862082686615559) (lf 108862791794726) (lf 117108257235077)) (node (lf 132504104607889) (lf 8486484144393913319452) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 8633995066380284166208) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 1130500274499485732) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 126450683002891) (lf 130856782774366) (lf 120407194837147)) (node (lf 136902151184537) (lf 8633995059783214399540) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832738461) (lf 9150611993433217990732) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 16443326538) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 855765297221861396) (lf 13221568645)) (node (lf 1351843) (lf 9371864807339775852568) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 954863182332723254) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 9150639026026098540640) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 3416479) (lf 972867685371379744) (lf 2214731789)) (node (lf 96768433094796) (lf 954848888547131420) (lf 96768433094796) (lf 96768433094796)) (node (lf 1062970472097464460) (lf 1026937269984591930) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 1130514567077117972) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832446984211) (lf 100059450884107) (lf 107763951239216) (lf 47832446984211)) (node (lf 29140480991253) (lf 9371981903129110954012) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288983) (lf 1035933474257289280) (lf 6510288983) (lf 6510288983)) (node (lf 17114783975) (lf 1130514568285077542) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830101) (lf 702645108646051864) (lf 2214830101) (lf 2214830101)) (node (lf 1423172670513905692) (lf 1053941275965440052) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 123710025195679) (lf 8486484175180238897236) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 81372987424776) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3473755) (lf 108861583835156) (lf 1630343)) (node (lf 30239724199971) (lf 1143997876692238360) (lf 30239724199971) (lf 30239724199971)) (node (lf 113263053914246) (lf 1144014369366655030) (lf 113263053914246) (lf 113263053914246)) (node (lf 136355549855972) (lf 9150666050922397696102) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10134659219) (lf 954846689523597323) (lf 972885277557686304) (lf 10134659219)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 1071978770998051014) (lf 1035947767908483130) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 16442900502) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 119856096297018) (lf 972886383511928902) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 8855256909476329340980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 9371954901322555981888) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 1130507971886301232) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 8043591147639215128600) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 9371954894725486215220) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556769312) (lf 9150639019429028773972) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178785) (lf 91268592222216) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 118756383326216) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 918817891968040984) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 981884780365168694) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1053968763756265558) (lf 15504007331) (lf 15504007331))) (node (node (lf 10537279629) (lf 3359083) (lf 891813891356016662) (lf 10537279629)) (node (lf 1368201) (lf 6715425576528734748700) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385788735498) (lf 9371999931821271629878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 16845438984) (lf 16175177963) (lf 16175177963))) (node (node (lf 83417800140907063963435012) (lf 1008892087498440732) (lf 96768163708966) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 9150539909450900865052) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 1080992560946430010) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 138000118136864) (lf 2023651) (lf 2023651))) (node (node (lf 828746454143238280) (lf 1144019866924613643) (lf 111063828348996) (lf 828746454143238280)) (node (lf 136902151184567) (lf 8412580087702768582708) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1008918473160179788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 16845881406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7969876222341210996748) (lf 872488965)) (node (lf 12013854883) (lf 8412580072309605793816) (lf 12013854883) (lf 12013854883)) (node (lf 6778560579) (lf 8855301946572114755638) (lf 6778560579) (lf 6778560579)) (node (lf 61029808365639) (lf 8855473103149164445786) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1302667) (lf 3473779) (lf 10335027226) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 7527091322972686172188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 182524098199620) (lf 112155958018106) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826572574799) (lf 16442818572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136348821) (lf 1026919677798285323) (lf 122056931524646) (lf 117110136348821)) (node (lf 3959873587) (lf 8412724189696705167388) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 954868679890862144) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 1130512369127571492) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 1053962166686400519) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341787) (lf 954862082821095476) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701915) (lf 9371999943915899535436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 16443441240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 972858889278324756) (lf 11074183301)) (node (lf 125906229436579) (lf 8412670144302153367576) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 8486457137089800208438) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143297191) (lf 9372063005305799114848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3441023) (lf 11811553312) (lf 3288604689)) (node (lf 129754184581260) (lf 1026906483658801180) (lf 129754184581260) (lf 129754184581260)) (node (lf 5302214727) (lf 1117009263874179130) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 1130534358286712852) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279848181766) (lf 864791193341919286) (lf 118759067680816) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 9372026939125384740892) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 1144019866924793920) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 8264843990133075312664) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356211759) (lf 8265123228703135580212) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612319) (lf 8855446078252865290324) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 828744803935240200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 130851816718356) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 8412724187497681911832) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 9150566945342316298294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 9372063010803357253738) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 1008889888743620632) (lf 13556596768) (lf 10403111059)) (node (lf 11745452199) (lf 9371810766343270563868) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1144034160575987770) (lf 6107619411) (lf 6107619411)) (node (lf 202317723713584) (lf 137999044313114) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619751945) (lf 136347495383051) (lf 14497022040) (lf 18143619751945)) (node (lf 105015642841255) (lf 918833285130829876) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007636) (lf 9150611986836148224064) (lf 136354476007636) (lf 136354476007636)) (node (lf 1941725) (lf 16845766704) (lf 1941725) (lf 1941725))) (node (node (lf 6375858207) (lf 8633886957998994522136) (lf 6375858207) (lf 6375858207)) (node (lf 1144019871287656622) (lf 9150611980239078457396) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101313244) (lf 1008926169741606998) (lf 15101313244) (lf 15101313244)) (node (lf 3178789) (lf 7969786148149640167432) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 7010429357724455305228) (lf 1138823)) (node (lf 2617548835) (lf 1008889885857628184) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1053942375476838454) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1117024657037197398) (lf 1876069) (lf 1876069))) (node (node (lf 13758472325) (lf 3506539) (lf 999900282413105174) (lf 13758472325)) (node (lf 1515685) (lf 7822230220953321111580) (lf 1515685) (lf 1515685)) (node (lf 129206375243971) (lf 918839882200645690) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177957) (lf 1130534357481406472) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516071190675) (lf 1053928081825431559) (lf 972878685722574886) (lf 99516071190675)) (node (lf 1450129) (lf 1026906483659030556) (lf 1450129) (lf 1450129)) (node (lf 121510599237781) (lf 1144046255204073530) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056403) (lf 138001997414432) (lf 2056403) (lf 2056403))) (node (node (lf 972878684850651272) (lf 1008922873824018516) (lf 8781623064364780814404) (lf 972878684850651272)) (node (lf 12953526453) (lf 9150449850652492824628) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 8265123241897275113548) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 16845930564) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 828744804740546580) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 9150449835259330035736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167947781) (lf 918834385313693750) (lf 5167947781) (lf 5167947781)) (node (lf 61029808136231) (lf 9371999951612480929882) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3408249) (lf 999900282681540634) (lf 1433735)) (node (lf 1053937981793255562) (lf 8412535038512355262492) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 182524098150412) (lf 1035940071326974010) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826438324303) (lf 1130488178797658132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7822230220957885309074) (lf 1053941275965161483) (lf 122057199960106) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 9150593952646429409308) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 8486457142587358347328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 1130525563267301412) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 1035951068658057312) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 8634031088580233429044) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701903) (lf 1008922871206690900) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 1130525566756962392) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3359063) (lf 96766955749396) (lf 1105927)) (node (lf 12148056197) (lf 9150539907251877609496) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 9371900852629469298742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892581) (lf 8855491123045232099428) (lf 1892581) (lf 1892581))) (node (node (lf 96766755176584) (lf 85770966892555) (lf 108863999754272) (lf 96766755176584)) (node (lf 4228259887) (lf 1116978477548388380) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 125351037157434) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 1130494776001740822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6715326495144419672198) (lf 1144014369366392843) (lf 12752191550) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 7527091336166825705524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 8855419045659984740416) (lf 53332287332377) (lf 53332287332377)) (node (lf 25233924184) (lf 1130507971483648042) (lf 25233924184) (lf 25233924184))) (node (node (lf 990878240020267148) (lf 8855139800492854706200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823216705591) (lf 8855419039062914973748) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161129118) (lf 8855464092651374805076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277079) (lf 84671522357256) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3473761) (lf 101165136347158) (lf 221195)) (node (lf 12282355879) (lf 9150593950447406153752) (lf 12282355879) (lf 12282355879)) (node (lf 5973254153) (lf 8634085132875273601078) (lf 5973254153) (lf 5973254153)) (node (lf 1630361895557480490) (lf 1130488177992351752) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 1080947482513244184) (lf 96768029491236) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 8412634117704157593628) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1080987063388209210) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990128) (lf 1130500273828397082) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10330573015638421454868) (lf 918839882200645639) (lf 107764890763326) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 1008905279020417076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007576) (lf 9150620994035402981440) (lf 136354476007576) (lf 136354476007576)) (node (lf 1720444884563640414) (lf 138001998348358) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819095703) (lf 819738698957897752) (lf 12819095703) (lf 12819095703)) (node (lf 1144019320927797406) (lf 9150620987438333214772) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913040483) (lf 1117012562409111638) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 12349145096) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 104462731952136) (lf 286725)) (node (lf 35736342732825) (lf 8412535036313332006936) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362477601) (lf 9150666023434607001652) (lf 4362477601) (lf 4362477601)) (node (lf 7181459523) (lf 1117015860944044118) (lf 7181459523) (lf 7181459523))) (node (node (lf 1400971) (lf 3424613) (lf 7969732112650693017622) (lf 1400971)) (node (lf 12416508069) (lf 9150611964845915668504) (lf 12416508069) (lf 12416508069)) (node (lf 50033081294923) (lf 8634103147273783115830) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962027) (lf 1130500272620437512) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 85765799510027) (lf 7969849213937586257956) (lf 29139004497941)) (node (lf 1369129474381430800) (lf 9371864809538799108124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 1080989262411497530) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 1130514567479771162) (lf 679987) (lf 679987))) (node (node (lf 119307280507029) (lf 981890277923356679) (lf 118760007204926) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 1116991671687921716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 9150666030031676768320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204310257855) (lf 138003206307928) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3391803) (lf 855760899175350284) (lf 1335435)) (node (lf 6644097059) (lf 1116976278525132824) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 7822284278442500816950) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 8855446081551400173658) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385055) (lf 3441009) (lf 107762206408726) (lf 385055)) (node (lf 1515657) (lf 8486313007608072929308) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 1026926274868150330) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 1130494775330652172) (lf 1941709) (lf 1941709))) (node (node (lf 99516339658901) (lf 864790088797028363) (lf 7305793449980110340134) (lf 99516339658901)) (node (lf 12953460881) (lf 1144000075715493916) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 8265060184905422045248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056518695862450) (lf 138004682096672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 123154362794070) (lf 122059347443786) (lf 85231410240267290920763402)) (node (lf 136901614280857) (lf 8265060178308352278580) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101304989) (lf 9371954907919625748556) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 16845946950) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 7010456383720266088468) (lf 9463472261)) (node (lf 1315106069256880132) (lf 8412634115505134338072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125907840311491) (lf 8855355989767643299894) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 9150612004428334268512) (lf 16040911075) (lf 16040911075))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 108861986488346) (lf 7600842271574581133446)) (node (lf 11879620749) (lf 9371765730346996776988) (lf 11879620749) (lf 11879620749)) (node (lf 1062970472097464516) (lf 116554004594746) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 1130507970007253012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830433718291) (lf 1144013269854748679) (lf 7231979457584931782704) (lf 47830433718291)) (node (lf 1482805) (lf 9371972895929856196636) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 981890277923536960) (lf 5973401685) (lf 5973401685)) (node (lf 17114800375) (lf 1130507971215212582) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946378261) (lf 1053968763756265483) (lf 1946378261) (lf 1946378261)) (node (lf 532533) (lf 1008905279020646452) (lf 532533) (lf 532533)) (node (lf 105785658228184424664121374) (lf 1117009263874195540) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 666607513789169672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122439) (lf 3359067) (lf 7969849205141493235732) (lf 1122439)) (node (lf 15369281669) (lf 1053925882802651160) (lf 15369281669) (lf 15369281669)) (node (lf 6912860231) (lf 1053942375477067830) (lf 6912860231) (lf 6912860231)) (node (lf 1974501) (lf 9372063007504822370404) (lf 1974501) (lf 1974501))) (node (node (lf 1812127763) (lf 810731499300257803) (lf 882809985133166624) (lf 1812127763)) (node (lf 4228243495) (lf 8043645193033766928412) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 139646433148986) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 1130511268676403222) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253401) (lf 112155286781963) (lf 13154844740) (lf 1253401)) (node (lf 34638307581975) (lf 8412535051706494795828) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 8634085138372831739968) (lf 6510288921) (lf 6510288921)) (node (lf 2089211) (lf 1130525563669954602) (lf 2089211) (lf 2089211))) (node (node (lf 4228128799) (lf 7527082313574408159256) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 8634085131775761973300) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818520) (lf 9150621005030519259220) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195163) (lf 972852292208558088) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 108860778528776) (lf 548899)) (node (lf 53328528744465) (lf 9150404799263056248856) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953567416) (lf 918834384642457654) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 1080989262411497558) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 7969786155846221561878) (lf 81000833945388945089052676)) (node (lf 1450151) (lf 9371981900930087698456) (lf 1450151) (lf 1450151)) (node (lf 58829979607107) (lf 8634112154473037873206) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 1130512367248523272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 918820094950866972) (lf 108862657576996) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 8486457122796149047324) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531270608053633044) (lf 1080990361923141690) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007251) (lf 1130534358689366042) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 1053947873035026439) (lf 8781623061066245931070) (lf 101715094446217)) (node (lf 136901614297269) (lf 864790090273521716) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 9150539935839179931724) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555360443547838) (lf 1130512370872401982) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597603) (lf 3350935) (lf 12349177868) (lf 1597603)) (node (lf 12013838499) (lf 864774697110732824) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8412580088802280210486) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 9150612001129799385178) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302673) (lf 3359091) (lf 122055857782806) (lf 1302673)) (node (lf 10994520702000933650442) (lf 9371756723147742019612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058124478159274122) (lf 1116998268757737530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929871) (lf 1130507969470382092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117110136316053) (lf 98961818288135) (lf 7969885243834116915238) (lf 117110136316053)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 8855355995265201438784) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 138001058660388) (lf 2007221) (lf 2007221))) (node (node (lf 120407060603027) (lf 136348502523990) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 8855355988668131672116) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 9371972922318135263308) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3547567) (lf 16845979722) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 882786895388737556) (lf 10000375941)) (node (lf 12148056227) (lf 954846689658306584) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 8043735279319965663286) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 9371999954911015813216) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 3359103) (lf 11140382752) (lf 3288473613)) (node (lf 129754184630436) (lf 85767678803996) (lf 129754184630436) (lf 129754184630436)) (node (lf 8707854107422429315212) (lf 1035944469373550650) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 16442884116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47832447049751) (lf 100064886734902) (lf 7969876242132420296752) (lf 47832447049751)) (node (lf 3557072917) (lf 8855491083462813499420) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1053947873035206720) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 16443031590) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214830093) (lf 7084252369413516525592) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 1080962874132316212) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 9150566961834990714964) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 7969660047360073564168) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3490139) (lf 111060607123476) (lf 1122313)) (node (lf 56628540137507) (lf 8265123213309972791320) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 8265123229802647207990) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 9372026979807314968678) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 83571944112152) (lf 999906875724562464) (lf 10403094675)) (node (lf 11879702695) (lf 8633941003393546321948) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1053962166686400570) (lf 1728595) (lf 1728595)) (node (lf 24696987758) (lf 16845553686) (lf 24696987758) (lf 24696987758))) (node (node (lf 18143619768329) (lf 123154631229498) (lf 999907981276201030) (lf 18143619768329)) (node (lf 101717107957911) (lf 9150404814656219037748) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493337) (lf 8486529200181396406336) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056413) (lf 1130512369932877872) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 8264952076524132401176) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 8486529193584326639668) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212121) (lf 9371999948313946046548) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 93467615510536) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 122054918258696) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 954846689523875864) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 1008906378532044854) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1144040757645852758) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479126669) (lf 3391851) (lf 909828289865531414) (lf 112710479126669)) (node (lf 12416589989) (lf 810733698726395932) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 9150666024534118629430) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 1103500665089097736) (lf 15906726117) (lf 15906726117))) (node (node (lf 83418980732527781374738436) (lf 1008892087766876188) (lf 891813892429758502) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 9371900838335818137628) (lf 16174686383) (lf 16174686383)) (node (lf 121510330785989) (lf 1117021358502264890) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 138000520839200) (lf 2023635) (lf 2023635))) (node (node (lf 972861642219094152) (lf 1144019867797536832) (lf 118760409858116) (lf 972861642219094152)) (node (lf 12416639129) (lf 8486367063997741006900) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 1053954470104973388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 1130525565012131902) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 122055186694156) (lf 1409359877)) (node (lf 15235080355) (lf 8486367048604578218008) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 9150449851752004452406) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 9371981937213971415130) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433739) (lf 3506547) (lf 999883785980084250) (lf 1433739)) (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 1495237412451287052) (lf 981896874993221690) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574767) (lf 16845471756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283269) (lf 1026919680415924276) (lf 12349423658) (lf 117110136283269)) (node (lf 3691405347) (lf 8486511165991677591580) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 8043735284817523802176) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1130514568150859812) (lf 8121147479) (lf 8121147479))) (node (node (lf 981871590655615114) (lf 1144034161180262490) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 3959775259) (lf 8265096207105371308084) (lf 3959775259) (lf 3959775259)) (node (lf 53332690001999) (lf 9150666036628746534988) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 16846094424) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 999880487445200916) (lf 13221666949)) (node (lf 1482917) (lf 8486457120597125791768) (lf 1482917) (lf 1482917)) (node (lf 1026932878448541828) (lf 8634031089679745056822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 8634112179761805312100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 3473791) (lf 972874282441244704) (lf 9731940489)) (node (lf 1433647) (lf 1035913683047759900) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1144030862041055290) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 1130488178931875862) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 100064886964278) (lf 882809992917844030) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 9372062967922403770396) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 8265123235300205346880) (lf 66526426882073) (lf 66526426882073)) (node (lf 206716307161176) (lf 1130534359494672422) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86321998758028) (lf 8412417942723020161048) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356211743) (lf 8412697181293080428596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621479630) (lf 9150593983432754987092) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293461) (lf 7305586267904576503816) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268844169) (lf 3375457) (lf 8191327227616722354196) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 8486511163792654336024) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973270597) (lf 9371927874227233570870) (lf 5973270597) (lf 5973270597)) (node (lf 58830516477995) (lf 9372063014101892137072) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 1026904284635267079) (lf 14496235552) (lf 14161207443)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1026943867054456890) (lf 5839151171) (lf 5839151171)) (node (lf 24696987696) (lf 1130493676758532122) (lf 24696987696) (lf 24696987696))) (node (node (lf 48930482233365) (lf 136348770959418) (lf 14899675230) (lf 48930482233365)) (node (lf 100617327796375) (lf 954862082686664756) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866671256) (lf 9371972915721065496640) (lf 123159866671256) (lf 123159866671256)) (node (lf 137455329968348) (lf 1130525564072607792) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10671579287) (lf 8855247886883911794712) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287656606) (lf 9371972909123995729972) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101313240) (lf 1026940568519524438) (lf 15101313240) (lf 15101313240)) (node (lf 3195173) (lf 855785093397463048) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 81373255860236) (lf 1204359)) (node (lf 2885984291) (lf 1026904284635545624) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1080963973643714614) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 1144046255204073558) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13758603405) (lf 3244399) (lf 1071957876451164182) (lf 13758603405)) (node (lf 1351817) (lf 810733700605444124) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 954868679756480570) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 1130485979237498892) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108257235091) (lf 1116978478555529244) (lf 999900283486847014) (lf 117108257235091)) (node (lf 1974449) (lf 1035913683047989276) (lf 1974449) (lf 1974449)) (node (lf 119311307415701) (lf 1144050653250650170) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056371) (lf 138002265882656) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 118760544075846) (lf 1269787)) (node (lf 106115288703129) (lf 9371810779537410097204) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853197) (lf 8634058123372137234508) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 7231799298206673846292) (lf 2483134469)) (node (lf 1351717) (lf 9371810764144247308312) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 8265060179407863906358) (lf 6778691653) (lf 6778691653)) (node (lf 65427854647335) (lf 9150666044325327929434) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 3424633) (lf 7231979445490303877146) (lf 1695879)) (node (lf 11879669925) (lf 8486322014807327686684) (lf 11879669925) (lf 11879669925)) (node (lf 121509793849541) (lf 1053954470104891450) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324271) (lf 137998641659924) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230218758660702340) (lf 1053941278180196404) (lf 8781650071668893925418) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 9371954881531346681884) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 8634031095177303195712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 1130534359360454692) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 1080987064931844192) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834533905444192282) (lf 8855392017465150701620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701855) (lf 1026937269984608340) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 1130534362850115672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3408215) (lf 12349243412) (lf 73735)) (node (lf 15369412773) (lf 9371900836136794882072) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 981884780365398070) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 9150639028225121796196) (lf 16712081639) (lf 16712081639))) (node (node (lf 1204243) (lf 105562176487435) (lf 1507360) (lf 1204243)) (node (lf 7449485359) (lf 1144000075715264540) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 126450683002938) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 1130496975025029142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 711652314142883974) (lf 1144014370239397942) (lf 972881985465417790) (lf 711652314142883974)) (node (lf 1098977826827436180) (lf 7822239241346715402292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 9150566950839874437184) (lf 8120901717) (lf 8120901717)) (node (lf 16712130777) (lf 1130511270018580522) (lf 16712130777) (lf 16712130777))) (node (node (lf 120956816359564) (lf 9150287705672744402968) (lf 120956816359564) (lf 120956816359564)) (node (lf 69823216672815) (lf 9150566944242804670516) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621381278) (lf 9150611997831264501844) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293463) (lf 792708304429383688) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3490145) (lf 10066591766) (lf 352267)) (node (lf 15503581351) (lf 9371954879332323426328) (lf 15503581351) (lf 15503581351)) (node (lf 180325813108804) (lf 8855446061760190873654) (lf 180325813108804) (lf 180325813108804)) (node (lf 131407546245347) (lf 137997836353544) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1220629) (lf 1116976279532273688) (lf 12349374500) (lf 1220629)) (node (lf 16040583343) (lf 8486421093999130017820) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1117015860944044090) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 138001058578458) (lf 974947) (lf 974947))) (node (node (lf 10330573011789929414664) (lf 918839882200645643) (lf 7969876249829001691198) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 1026919677798334516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554264) (lf 9371981922920320254016) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1720444884563640382) (lf 138002266783818) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14966579351) (lf 7084369463003828371480) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 9371981916323250487348) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1144034160575987798) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 972878683709308936) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548871) (lf 3195179) (lf 7969849198544423469064) (lf 548871)) (node (lf 53328528777241) (lf 8486322012608304431128) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389105) (lf 9372026952319524274228) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1144037459110920278) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3457381) (lf 91269531746326) (lf 1663115)) (node (lf 1368229) (lf 9371972893730832941080) (lf 1368229) (lf 1368229)) (node (lf 50032947060803) (lf 8855464076158700388406) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411765419) (lf 134702523547656) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 85771235573788) (lf 8781505953182282924068) (lf 46731190542357)) (node (lf 1369155863667154990) (lf 954848888681562140) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 46734814781461) (lf 1117018059967332410) (lf 46734814781461) (lf 46734814781461)) (node (lf 1666396739890462770) (lf 16845586458) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094462601) (lf 1026926274868150279) (lf 122058542137406) (lf 101715094462601)) (node (lf 106115288719541) (lf 1144013269854797876) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 9372026958916594040896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140203773386943) (lf 138003608961118) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3277117) (lf 9395503116) (lf 1597579)) (node (lf 3422904355) (lf 1143997876692008984) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 864791189785149494) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 9150593986731289870426) (lf 15369789637) (lf 15369789637))) (node (node (lf 81605370723245044590002182) (lf 3457393) (lf 108861718052886) (lf 81605370723245044590002182)) (node (lf 828759099600830600) (lf 8633886960198017777692) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634004080183119200394) (lf 1035933474257109050) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1130500272888872972) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 918833289090400308) (lf 107763280150566) (lf 117108525703317)) (node (lf 16174817457) (lf 8265123215508996046876) (lf 16174817457) (lf 16174817457)) (node (lf 9003002017000365523092) (lf 8412634137495366893632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040053) (lf 1130494776941264932) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 123154631229526) (lf 122060286967896) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 8412634130898297126964) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 8634103159368411021388) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1130525565549002822) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 84672327663636) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 8633995044390051610648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 9150503894947532996662) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 9371972933313251541088) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187857) (lf 3187075) (lf 118757591285786) (lf 1187857)) (node (lf 15906250893) (lf 864776894657544220) (lf 15906250893) (lf 15906250893)) (node (lf 990904631520952460) (lf 981901273039798330) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090831) (lf 1103489670777962516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 30238650343447) (lf 1144013269854748683) (lf 7969849220534656024624) (lf 30238650343447)) (node (lf 3557187621) (lf 8634112140179386712092) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 1008911876090413120) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1130511269750145062) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378253) (lf 6641530511643681980440) (lf 1946378253) (lf 1946378253)) (node (lf 532509) (lf 1026919677798563892) (lf 532509) (lf 532509)) (node (lf 123710025195727) (lf 1144030862041071700) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 828743704423596040) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3391835) (lf 107762072190996) (lf 1237127)) (node (lf 125906229436549) (lf 1080947480969527320) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 1080963973643943990) (lf 6912925767) (lf 6912925767)) (node (lf 2040037) (lf 8855491124144743727206) (lf 2040037) (lf 2040037))) (node (node (lf 3422740499) (lf 83572212318232) (lf 12751192096) (lf 3422740499)) (node (lf 7449468967) (lf 8265006121918684200988) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1008926169741606970) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 1130512368188047382) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143619768341) (lf 116553870163979) (lf 972885284000301124) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 8486322028001467220020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 8855446067257749012544) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056427) (lf 1130534359763107882) (lf 2056427) (lf 2056427))) (node (node (lf 6375612447) (lf 7822230218754297856024) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 8855446060660679245876) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315872) (lf 9371981933915436531796) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244315) (lf 90169080578056) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 7969885227341442498568) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 9371765728147973521432) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953567408) (lf 954863182198292534) (lf 12953567408) (lf 12953567408)) (node (lf 15772475619) (lf 1117018059967332438) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887797105876965343236) (lf 3424615) (lf 855785094336987158) (lf 9887797105876965343236)) (node (lf 12416508041) (lf 9371999915328597213208) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 9371981917422762115126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 1130514566271811592) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801187861) (lf 954848888546885639) (lf 118758262374436) (lf 46732801187861)) (node (lf 1450159) (lf 8634031075386093895708) (lf 1450159) (lf 1450159)) (node (lf 1531272257522401300) (lf 1117019159478976570) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007219) (lf 137999715434528) (lf 2007219) (lf 2007219))) (node (node (lf 119307280490633) (lf 1053947873035026443) (lf 108864805060676) (lf 119307280490633)) (node (lf 12953526455) (lf 8043645206227906461748) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 9371900864724097204300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555359906676926) (lf 1130514569895690302) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7231979437793722482700) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 8043645190834743672856) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 8486367065097252634678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 9371972930014716657754) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433745) (lf 3391859) (lf 8191327228716233981974) (lf 1433745)) (node (lf 10994736874783047434250) (lf 819740897981153308) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 1144019866924613690) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 1130512367516958732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626117) (lf 1008905281637974068) (lf 111061815083046) (lf 99516339626117)) (node (lf 3691421747) (lf 9150566931048665137180) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 9150503900445091135552) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1130507971080994852) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820755) (lf 1026940570868416602) (lf 120407194820755) (lf 120407194820755)) (node (lf 9150449853405433594008) (lf 9150503893848021368884) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1826911) (lf 9371981929517390020684) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1130525565817438282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 891794094777696276) (lf 11074117765)) (node (lf 15369281699) (lf 8043735262827291246616) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781959) (lf 9150666047623862812768) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731785) (lf 3383707) (lf 972868784883023904) (lf 2214731785)) (node (lf 129754184630412) (lf 981870486714007580) (lf 129754184630412) (lf 129754184630412)) (node (lf 1062970472097415308) (lf 1053958868151468090) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 16845537300) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84022336846697872777953286) (lf 864791188308672519) (lf 108863462883376) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 9150638988642703196188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 1080969471202082880) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 16845684774) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 7822122132363240767512) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 1116991671688151092) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862815) (lf 8412724220483030745172) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 675614713043927048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677795333) (lf 3211615) (lf 118757188632596) (lf 1677795333)) (node (lf 10846928735012479320070) (lf 9150566928849641881624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 8634058111277509328950) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076801099) (lf 9372063008604333998182) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013707411) (lf 981868290710913048) (lf 13288128544) (lf 12013707411)) (node (lf 12819243183) (lf 8855301932278463594524) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1080983764853276730) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713584) (lf 1130525562327777302) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 48930482233367) (lf 125351036928007) (lf 1071965575314260038) (lf 48930482233367)) (node (lf 105015777091751) (lf 9371765743541136310324) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 8634103152771341254720) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007277) (lf 1130514568956166192) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 8412526029114077249560) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 8634103146174271488052) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095064) (lf 9150666041026793046100) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244321) (lf 7010555456314998652936) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 130851011411976) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 83568655548440) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 1026920777309962294) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1117021358502264918) (lf 15772442787) (lf 15772442787))) (node (node (lf 13758505101) (lf 3441003) (lf 12349259798) (lf 13758505101)) (node (lf 1450149) (lf 7084360458003596869660) (lf 1450149) (lf 1450149)) (node (lf 129206509478091) (lf 9372026953419035902006) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 1130522262853320712) (lf 15906726093) (lf 15906726093))) (node (node (lf 83418980840616371454885892) (lf 1026906483658555399) (lf 909828290939273254) (lf 83418980840616371454885892)) (node (lf 132504104607919) (lf 981870486714236956) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 1144042956669141050) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 16845832224) (lf 2023603) (lf 2023603))) (node (node (lf 972878684850667668) (lf 112159246434380) (lf 122058944790596) (lf 972878684850667668)) (node (lf 16711622839) (lf 8633941016587685855284) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1117004865827684428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 1130534361105285182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 130851279847436) (lf 2483101701)) (node (lf 12013887651) (lf 8633941001194523066392) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 9371810780636921724982) (lf 5704884293) (lf 5704884293)) (node (lf 56631493189671) (lf 8855491117547673960538) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 3252619) (lf 855785094605422618) (lf 1695883)) (node (lf 15771984035) (lf 819740899860201500) (lf 15771984035) (lf 15771984035)) (node (lf 182524098199564) (lf 1008918473160097850) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826438324327) (lf 1103500665357533196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6641530511650192507012) (lf 1053941275965161479) (lf 7231979454286396899370) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 8634085118581622439964) (lf 3691405331) (lf 3691405331)) (node (lf 65426780905495) (lf 8265096213702441074752) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 16443015204) (lf 8121147447) (lf 8121147447))) (node (node (lf 981870491076804746) (lf 1144034161448697946) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576115755) (lf 8412670159695316156468) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701911) (lf 9372062994310682837068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 16846143582) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 90169885884436) (lf 13221798021)) (node (lf 1351813) (lf 8634031073187070640152) (lf 1351813) (lf 1351813)) (node (lf 1026937276495052932) (lf 8855392018564662329398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175128805) (lf 8855473108646722584676) (lf 16175128805) (lf 16175128805))) (node (node (lf 11879456909) (lf 3506559) (lf 104465953177632) (lf 11879456909)) (node (lf 3288719403) (lf 1053928081825677340) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 119852807929914) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 137998775877654) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615582834835) (lf 1053942377423388726) (lf 891817192172601406) (lf 100615582834835)) (node (lf 1098979476296319140) (lf 819754092120686644) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288981) (lf 8412697187890150195264) (lf 6510288981) (lf 6510288981)) (node (lf 25233924214) (lf 1130500274902138922) (lf 25233924214) (lf 25233924214))) (node (node (lf 120956816408724) (lf 8486204919017992585240) (lf 120956816408724) (lf 120956816408724)) (node (lf 69823350956087) (lf 8486484157588052852788) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 9371954912317672259668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 82472499068936) (lf 3162391) (lf 3162391)))) (node (node (node (lf 684626317392527492) (lf 3408225) (lf 828747003898052630) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 8634085116382599184408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 8412724203990356328502) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545429098570) (lf 1130484879457419272) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 1026904286984699928) (lf 999917870841004064) (lf 12013756563)) (node (lf 16040452267) (lf 918820091662532636) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1035951066443415610) (lf 5839151123) (lf 5839151123)) (node (lf 16175194349) (lf 1130494776270176282) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945329673) (lf 139646432919559) (lf 15973417070) (lf 48929945329673)) (node (lf 105015642742935) (lf 98961818337332) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554264) (lf 8634112159970596012096) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2089087) (lf 1130534360165761072) (lf 2089087) (lf 2089087))) (node (node (lf 12819095707) (lf 9150395792063801491480) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287591070) (lf 8634112153373526245428) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101296856) (lf 1053962166686400598) (lf 15101296856) (lf 15101296856)) (node (lf 3227941) (lf 882806691161735176) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 82472767504396) (lf 1335431)) (node (lf 3422855203) (lf 1035911484024504344) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 1116992771199549494) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542276) (lf 1144050653250650198) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7305766419586253045782) (lf 7526974222789667537028)) (node (lf 12416589961) (lf 8043591149838238384156) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 105558888153146) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974509) (lf 1130488178260787212) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 819754097556504628) (lf 7231979452087373643814) (lf 99516339626131)) (node (lf 12953460881) (lf 1053928081825906716) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 7822338327135587500096) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 2007072) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 1144030862041055239) (lf 122059079008326) (lf 50029725442067)) (node (lf 136902151184565) (lf 7822338320538517733428) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853149) (lf 9150566957436944203852) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 1130534361507938372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 7305586274501646270484) (lf 4630618117)) (node (lf 55528894275589) (lf 7822338305145354944536) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 8412634131997808754742) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 9372026973210245202010) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433759) (lf 3449251) (lf 7969849208440028119066) (lf 1433759)) (node (lf 11879669901) (lf 8633895967397272535068) (lf 11879669901) (lf 11879669901)) (node (lf 112713566560397) (lf 1080976068271767610) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 1130494775867523092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957885309060) (lf 1116991672695062580) (lf 12349472816) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 8486529180390187106332) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215052822) (lf 8855392024062220468288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 1130496976098770982) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 532539) (lf 9150539922645040398388) (lf 532539) (lf 532539)) (node (lf 69825364451415) (lf 1035944469373567060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 1130534363252768862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3424599) (lf 972878684514615316) (lf 188423)) (node (lf 15369281669) (lf 981868287690981400) (lf 15369281669) (lf 15369281669)) (node (lf 5839052867) (lf 1008906378532274230) (lf 5839052867) (lf 5839052867)) (node (lf 1974503) (lf 9371999957110039068772) (lf 1974503) (lf 1974503))) (node (node (lf 1543675923) (lf 9060401163) (lf 118759604551712) (lf 1543675923)) (node (lf 3154468903) (lf 7527136358968959959068) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 128649974693946) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 1130500273559961622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 819738705199775878) (lf 105557411708935) (lf 999903583229689918) (lf 819738705199775878)) (node (lf 1098979476296204436) (lf 819754093999734836) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 9371927879724791709760) (lf 5973385241) (lf 5973385241)) (node (lf 16712130745) (lf 1130512369530224682) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302559) (lf 9371648634557661675544) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 9371927873127721943092) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144036915530023070) (lf 9371972926716181774420) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424537) (lf 101164196823048) (lf 3424537) (lf 3424537)))) (node (node (node (lf 614411) (lf 3514795) (lf 972859988789952534) (lf 614411)) (node (lf 15503646887) (lf 8486529178191163850776) (lf 15503646887) (lf 15503646887)) (node (lf 180325813108744) (lf 9150593966940080570422) (lf 180325813108744) (lf 180325813108744)) (node (lf 131407546245323) (lf 1130493675550572552) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 29138736029715) (lf 1143997877296545816) (lf 972878685588357156) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 8633995046589074866204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1144037459110920250) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 1130507970409906202) (lf 974931) (lf 974931))) (node (node (lf 10330573015638421438472) (lf 954868679756480519) (lf 108864402407486) (lf 10330573015638421438472)) (node (lf 9076653869361651925142) (lf 1035926877187293236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 8855491103254022799424) (lf 1794139) (lf 1794139)) (node (lf 1720444884563509310) (lf 2007224) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966841503) (lf 7822239225953552613400) (lf 14966841503) (lf 14966841503)) (node (lf 4362592305) (lf 8855491096656953032756) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 1026943867054456918) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 999900281473581064) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p39768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c3b292fd1cce38cc6868e6d01264bec04e86bb257e12a406192e8a6131d9c33983b51a154c1e95480d31e394c163e188c70f754bc6978929ca60707ec3b28f6305ea0fdc1fd837108214c063558b4aa5ff1d9c3b28d110d56342a97ec7691c6634340d08b48a5f7019c3b692f900ee06040eb52f98eda011402381daa5ef135c26d8fa0a5eb1e74979c7c7014d4bc60fd876505ea0fec1608371054d4bbe45b8834a5db0bd47ac52e983f64b6c3b283f707f60ff41b0830d101a1e543e187fb014e09d497452eb80c2018c7a452e983463bda972c21905754b5e11082709e633cc496b8e8525c3033c78a52d7854a3da2950c7650e3a1c441c0926388220fca92cc41b0a6a11a2798cfb925be20547a082e71e62077c0fd81f71df601ec96b4f31a53a020440a8f411f724ba49508f571e6202ec061925924c64b9292cc22125be0b9c03087690ece4b6c77d925904e218c431d8f6d23fe4b847b780a70ce61f143cc884325b23dd42c08493082611b292cd2db1df64b7c17380610ffe1e743e380a703da4b647ba4f31902a3d047dc929d25423d5c110808125d24b7c17380610ed21d9c3b2871d0e321c441fb83fb071e0d8492c8f31070209bc06292db0ffe3bec3ce87c7014e07b47ba84e509c219547b68f6f0c7619cc68581a31c614a863b282f525414ba63b3807b00fa3bec7ab924d05ea4b9e01482baa5cb4b7c17392d79ed20a6c15292d6a5c70bd415d526381023c540f081e31df6498c76f52e18ed21d9496d8efb03da177c7ba52df8ed21d9c26b84db25bb3dbc8ff8f6ca5b7020c93152d98ed21d942ef52d79e2a3cac74292b71dbd4b568ff8fa6902b205494e52d39e0647fc78252d180e6000c0a752cf8616029a966c08b060a1ef4464880ea5974b1405352c9916e1f62963c7670eca361c6bf86b71af14b163ec92b9916e1f1a40ac28725710c2e3e5830b0f471e8c40a52c3a5863c2c0f88ed4a58707a40f68eeea58301ec03e8ef8a57f034474952bd9df207a476e52bb918e1f5a95cc76b05f2020495982cca56f017c01b80cf02da497603980a724ba1ec295ac2911eb13cc63b280ad24a539fe7988e7f08ee3cca959c76704620aea958c63108d14abe3b28407255b0dbc1f952ab8eca0c641fb52a985b201843b280a724c21f1c1fe879d07e61ffc1b0826ea54f499c1fe836107e549de93b87faa54b07a40a752a3918e1fea950c3fb24e20fda94fc8c90fc94a763b5876725370b3c169808505ea4a5a94cc2d3252f08ac15d529589c2177a949c8c90f894a16072805f25094a46069928ca51f1d941fb80c507fa1344946c2112517029c92e87eaa5131da40dac0830369496638e871100ce01a41c09258a50f1e543d88072a50b1f0c3e287c70f2a1e643ce87eb0fca1f6410981a70b620542941c1f724994a06030816d029e49fe137927d8fb6227c400527b829e01cc93cc7d724ef231c3d847d191921f4293ac8cf115949ce0699260a4e30e3c208526f8186177a936c7dd044209bc935c7a3100522564658894a4d3200c05387a30f95498e3b49262a4cf088413752658bbe3efa931c0f303714986182925f814e203492ec8c70f85496e3b4876709b213547d491ff1f6149663b280b901760fea92bc76524ab02b405783fa914f147409e47a98f52229a929c41107ed494606a8076a49f1cc43d7877ca49b1da4925c0830371492627285dea38f1cc48e343f58e621d5a1f9c3f5017e0fca923c7670eca0bf437480c107ed208e2b1920a8f5b1eb44114235846608d439252458a16490e42c87590f571eac46147af8f5e2332920c2070bcd025604a84cea47f1ccc3aa523d8e621dfa40bc8cb102d48e639692388f5f1ebc45c8758a4771cfc2338538a4730ce41ac523783fe0fdc06185dca46b1cc43ac52338e7a1dfa40dc8cf103548c62f28853119621da917c12703ad48b62798586a45705241b452298e4e0ea43b14855917e2152913c7650e8a1e2a3f0c7ab0fc148964288865919e21923d3c7a7103e0da2458c5870e0e21a445f88b0a44714e4910c85110b7233c42d521fa4361c9290ec40f062f0cac18b80c4a43700a40158618a43316ac04a81d8a42f1d0c2a79215829214ea909c7190e16474a908c5a70d421124262520f8d2e167424e84c4a41b1dec37688cd119e2282905c75524131794903c8bd117e21e2902c545240713bc2845201802a00ac22951dd884a47728ffc08709be109425651fd81d604da8fdc7fb23f3231c40651f78eca1dd28fac06b08d508be05b80bd005d08b6116822f0e4947ce03584df08d547c627480c4a3df03c428151ed8b46132a8f5c0eb027147a62d184cea3cf1a943ba51e58e4e1d143b151e38eca1d9c68b51e18e8a1d2c33551df85e21b9a8eec08709be12928edce8f0b023a622ecc06b083a11b22eac5d9018217528ecc26704a600ba8ebc7370ace1d628eac6a50e361c348e9c5ab0ee947463ab8621239f22ec441c8cb110547362d18774a3971c8c38a81f503ee0dfa8e4c4890b11471e3ab877d238b22e48e1c8cf1199470639a85550eb1374e8e08dd30a8e380a8e0c54d0ab2370a8dfc7370eb146f68de83bf078e2b628decaef078632aa8ddc4fb09fa00ba8dcc6ad0d5e029a8dbc23105e60a0a8dac5b1236713cc2c251b18a9646b28d7c5510ac6351a8d6c46708f9) (ReplayFast.packedGroup 6 0x1e64991c0c126431ba432f86e48f331d943cc531b80ce07ec98d531f8602003298ecf1d03c63ba298dc37102b54c4e9898ed503c23b5a98cc1df1e2607840f18ef925b63b7298bc2af014e4a4c4035315918e2012986c16d00e54bb63b487671ec247fc7af52a9810a0bd43b382bb04324aa295ec8b70ffd4a8676e8ec11d06497e0b4814e9e631fbc71bc8b70f6938ae030925e952319cc7a549c582da084244ec7690ece135c26d879d9e9647fc7a4415580be029c96281548d831da43b285350bbe3d4a006c6c1102a38dc7a58fb91e620034950879d1e7e01f43b3876923fe3d2426d8edb05ba38ac78846c1801a2054950829b0d811e7604387690ece1d9417a82bb005a12b4060879987ee1e561c783fa8d8301843608e37001a3ee479882dd0ed21d9c152879923fe3ba479a8e8f0436034401b879d06121aa43ca479d80c220443ce87b511391e6615287991e711e5613887fb0f2a1ec444ec07302da3c723cccfb9001a3bb497886c10ed61e6431d86a90d6e3a3437d8765113a2a423cccf31257e086c0308fb905ba1e64138489d82da3c6a3ccce930ff61e543d8803700e605b479046c1902a1c447988e370eca4bb41f9871d001a0e043cc8fb90ece1d9498686c11ec23d2c04282f505760fdc10c8f1d03be07fc0fb80d31f5e3c1426e807b25511b0602f876507e60d847dc82dd0ed21d9c38c8711010e47fc32a931501860bd42568f3f1ebe00ac26d863b250635dc4e28275257a1ffc3ce87c7113a029c18186c0a62b1d9c3b491ff010e1d941fb80c103fe12b401682bb262e3cfa986c7690ece1d947748edd010e0bd415d83f7005a030425652ed9c6e003440a87690ece1d9498692ed1dd23b740439318a5db4c3471b800d1e6220547dc87690ece1d9438c8711262a021c8ff865525da3cfc98cc2f5057600b495084ad071e4bd606083faa5db1c7438892f507024bb498c52f58ece1da48ff808700be0b74978838f2632030c17a84ad1ebe3c4c015841309b618ec06981e325063234544814908d220d496092f4a6331d9c3b491ff010e1d941fd80c103fe12b401682bb262f3d7c7b2863b0a6a384a98ac7670eca3d847a5808505ea0aec014821925423c74941838f01a6078c78283fb00f607fc95484dd1f5d4c3640a800d0f324a82981c7690ece4b1e8ff8fa48f3301f471b800d1f723cc416e88150ed21d9c3cc8f4b1db63c448ff8e2b09b63d223cccf31054a4afc03e8fb905ba1e62953c7670eca35dc96386b11b051e6611080610eca0abc40288070f2a1e6440687fd254e0c12978c765074e0e541f94e37a5e21dac981929d01024c349788e371f72135c03f8f310ece0bd415d802904324a0c98992a901a603441528e7ca627078c0f48ef2a61b4bc471b8fb909ae01fc0068f310ece4c3476e808505ea0aec01482191dae4a0c0698ed503c24aa2986c76b05524c0e14d82cca5e3205400692a09c6f205471b8f42a4bf00d40394e37902a3c447dc88151e62003476d84d700fe0b74715c1e3054a0a6c74092b71e4d003640a92f10019068e7a5863b1f41003600681a2936723243de4639a4be0c220d1c8151e9d00367dc88151366068c0068f3126063ee4319c63b1f490ed61b09266834700340fd92db25823cc440a8fb90ce6068c77b81fb25b6088403082dd0eca0abc40288070f2a1e6440687fd24ce0d841f983fd060a03449868e7a83473ee400681fb13663cc440a83cd0c724b6c96086731c6e3d4c9748f490c664bac33984d705ba1dac3b387651c560ed40d18d170f2a0b3412a86b1101a2e041e283069c571dac715823d059938de3b587690ece1d942c08e3b0d621bec71b41a38f86201415782b1043a068c79380a7053a034474046399f7200340fd92db258226cc31c8f309c571da43b387651c761ac471b86690cca38e47158621247a470c44053119f4a4ba47db46398c6a18e411080610ce60b743b587690ece1d941578805100e1e543cc880d0ffa499c1b083f307fa0c1c3588e3b23c60b3412c8583077608f472f930f8c4249d638392751101399e1da8cec801b07ec96d92c113663ee479882dd102a1da43b387651e7e3be4030863b1ebe47fc974930f1ec23d9426b81ed0b02029c3e187c50f8e1e543cc879d101a210c3ff800d04de0d841f983fd061a1ac43548e3a801b1d9c3b4863b1ebe47fc7b084d70ed61d9400684930d521adc37d8e3e936707ec96d8fb91e620b7440a87690ece399c8ff92e913664bc479f8f651df23d8426e807f261e01840fd92e91eca1d940f680a724c21f1c1fe879d07e61ffc1b08274a61f034c78952f1a5e24c360fd876b0eca0a7415282cd05ea494a4d9c1fb1cce4ba496d8fb91e620b7440a93030ce64c2c77b89b31ea54c2e03e806104424b5c984c2af0ffa4c1e464880693673ee440a8f311cce4c0c33984d7055201f416e876b0ed21d9c0f6858113660b3414d829d260e029c3e3879d1e861ffc96b530781a23a22981c07d03f64ba43b3876923fe4b6c7828f4b1f5e07b411084dd260d4ae695c87fea5f7018496b52e989ca4b62733c1fb25b63c1c3b5930305520b3494e807d102a4bac38887190caa3ee479882dd0ed21d9437d93091f5a399c97f8f4f1f4a088496b84db053a1ff495f87992552201c0d182af1cdb1aac71a4e67810207ec96d82dd0ed2)) (q (ReplayFast.packedGroup 6 0x2840a98ed71dc23bbc06782e5272a1edc9ce80a70f8e22dc3ff80bf01661d9c933826f25ca3b723dbd2db03ee054c77082e51dae033c050871d0e2209a41c2805d081e3b7c20189512741054e03687b702a6033c95f8f1482a702840fc92db03be01740a982e523724d540b68ebd1e464ce4750807924f6200c439935aa4f702fc059876724ce09bc9728f12a37301743ee8873100609bc005800524f51ede05081f903be02fc059805d0ece054c17291b90f6e3c8c0b687dd10e6200c933826f25ca3d923eec05d0f721f7496851b982a60b9405081df00ba033c0648ea126720afc75e8f1302d2037c933927d029d1ede0a982e50142077c06080bf00ba1d943b387b7113e1f24400826f04ea002431880a70dd2256e26e925a8f6f054c17280a125b607dc38e871104d20e140ce829f03be030405f805d0eca1d9c3db93a72732256c18e86e5192e3c9435491b925734ae413a5399818202fc3b287670ef23c949d686e48f6f1fc43ed815301424b6c0fb871d0e2209a41c280c1017e1da43b2876718ea4eac3bc8c2927320c9c3728f2482a7028496d81f70e3a1c44134838503f2077c059805d0ed21d9499d8f191f2a033c0b680730f621ed43db88c7116e227c3eb87ef274e053c0a98c7501ba16dc9d253ad8df23c929d5c7690eca31d49d4c3d118254e9e3f887db03be02cc02e876902da053c0a980dd0b624e960db81bb04254e8e44f882aa73f3c4c15e8f0ea733077c059805d0ed205b40a7821101ba4e62050c0a1273d4e8696d8ed703ee3b8420181f91dde4e540ef9260a73f4b6c7765287a50e1f0a9cec07d00f23b749cdc2bf1d394e563b4876709aa136477491ff1dcd02860fb80bf016601743b4876706ca4cec78c80cf02da01cc3d887b3118e23243e187d70f7a4e5405082d905be3dac7ad82bf05763ab4014808b273306ec0db539583ee3c640b680cf03f23e540ef805d0ed21d9c9ca8ec501be054429a8f8d23fe3e3c03f939789aa029a9cac1f71e32033c0fc8f9503be017499c8ead00f2029c99fc4d509b24cfa9c9cf6b06ca3b7a9c8c76505de4cf29c7d2c90fcd4a4e00780a725261e5a94bc7671e563d5c0429296a71b019c0fe815ca71708ac167538981d64c6a41bc82d106d4e1e3b2876709a222747aa938585e24e0e37c86e4a60b4c1405353818f8a029a9bfc0cf1e214df607080df1dee4b6c76d52ad8eca4ab29bdc08526a53aae0df82c51d554d560b49354a6f33cc410853779c6e1efa9bac0e5029d4dce1dc82aca6e313cc2d88586a6df16c4723536d8eca07dc9b5c2ef07ed4da603e82aca6cf0f149b2c3bf17014d8e92680ed03b94d861e0935f878a32a29a9c76726a54d7696d871d0e22064c993837ea6b71f2c05384d509b24c0c78e4825919620929acc05d019e078c108814f25921fba9abd24d01da4b6c91e8eb926ab05cc76b535384620bcc15d4b0f961e27cc5dd8107154d2c3e9a98105021a2c3a9a9ca57021e27629a8c8730f414a2e9458214a69f227c3e4524589e2158492247ab8f5621629a5d2070bcd4d263b2840707e5219e4658866917b22fc45e53478f96029a8fcceff25b63b82429d2db1df91e66431887f11ad1afe4658852853f0a7c3cc86bf23f23e4a9a2c2911ef14d0e7bc92b3854a3a2a923c2bb1eb547e696d92b32692491c38e87110ed647e2959d2470e3a1c443b591e323f30e141bf827b25664d128f1c3fd0ece478a35fc7990ece3bfc35f934b07fa478e9a1934723c5201640291f906094d2e14f87991dfe1afc9a4c40f26131d9c9a446bf8d7e02fc14f8efb0f323bfc16d871d0e221d943b3836104f63bdc1be8061071e4c2417b8f0d1de6079420180d3131e360c930877909b63c2c9748f02a613018477c92c104424c2493346bf853e4d2c35f8ef6a697491c959934aa69b0e3c205534b8ed60b341428efca6934d0c65446bf853e1e64134840f0d7d491e3b5808501020b3a35fcef30f323bdc030829f1df63bfc16d87650ece079420180d31952263c6c1830524c20f6c40884d1116e1ffc13a932f0d7e3c323ccc29f0f32491c77d5345850a0b32994c4071df90a7e14f93370e3a1c443b2831907e60fdc0fd82a1051a0e0214fc29f0e3a1c449948eff06324d0c150828d06f94d0e3b2876726860f3c1ed8d82a6871d943b38c9307a230c2994c2a125b60c6438e871106fe0a7c3b28767265230c46c183db1ef14ca638e871106fe0a7c3b287671ef20f441e78c92853f1c74388876723c60c641878ca9053e4d2496d82a106fe4d1214fc76507ee07dc77e8ef3266e1d9c978829f26524d0c510534985423bf29a3c3d718354d1660d83d71ef14d0e76a816d1cf54cce0fd83808f334cdc0fb93330f323da29a0c73b0b6e1dfa99fd3031f1d4cf60fb83faa5b707d496d533981061da499c533b81061da401980351d5a3b1499cc0ed039e06da99bc2fd266b0bbc006533383ee1d94180800d05fa494e3cc9252a47b05b40b48ebc919b233c466923ca64b3be43398f04a3b7476c73d526389123eb2923d32506021d949319325248e0c0400682fd0e3a1c443b2838103f6494a998c64b0dd14cbe3b2876726414cb616b82d91e7d4cae27485daa48f0c0400684110eca0fcc13f92468f3b136426a879ca6531d940fd837107f54c9e0769282a64b4c7c17e87650ece) (q (ReplayFast.packedGroup 6 0x1fb411487ef0fe222dc44f87b50fb21ffc409807302da077c02e800302a2030405f80b900ba11ac94b8f7505be4b5c29a863108e23db2235c0cf0f8108a61ec80cf04521f5c463880d0f823dca114c1df019e05b410881bb042e1fb43b2822906c20fcc1ec841103fe028402e882901ca05442358fb690533bd478585e308d63c240a880dd01be3aec0298355032204da3f6c76504520d841f983d9082205b406780a103be017416287b10f6a231c45b87d70fde204410b87ed0f823bea3f6c1ff03be03940a8846b1eea1f0616c830488d71da43b285b10b6e4bc453843d984520d840ff816d019e02840ef80c1017201749a48efd1f0e01ec07283d91e5a00dc10d82c50f62231c3c987d7001e0544209853508d63dea1ecc0a11dfa01ec0b680cf03be017415e8eab1eb24a1416f80a709aa13649818f7c858b017477041a59f26077c0d282c502da033c17291b8858b0694050828902da033c0ef805d1dee3d149ba82c50fb23a9445b882907b23cfc17083b907c106960a080a104023e7477b8f45038206921ecc05d057e0b047a08f2705b600dc18280731c6e20420d2c2c51d4a028477b828902da033c0ef8211034a1fc41ec83b9113e3cfc40982bf060a3d02162c0a11dee01ec144816d019e077c0df82110fe2227c3e0803301150696072807b0fda0692144c76507fa0a241b083f31f3a0b12923c0bf01661d9c10c8221248d3e761b28f928fdb1da43b287e511921fb410985e10ba90b161fe876505120d841f9816d019e02840ef805d0eda3bdc7a2807b01ca0f3c1eb8f43144e0b140dd81d7034a049c0c887e70fca33547a888b711921f643f681510a86084a162c0a11dee1db43b28add037a082475f8cff032217da144c16d019e02840ef805d04523bdc03d93750fae1f6c463889f0f621f2414480a7058a3c9c770c03700e50b16067805d00e600cc75282c51e820b0499647bd80663b82144c79d1ea607fc7a28403270e3d02114c16d019e02840ef92d104523bec3de8ef5057a0a2477c47bd82da033c05081df018202fc02e87650ece086c8dc87dd05ce21cc78688031f3908a60ef92d1045205b4067805d26ea1f5c46387b10f7a3a9c0198072a5a305b406782d923711ef602e816d03be4dd43ed889f10021f5c46387b1019e030405f87650ece1ef48dc807305ce001401b88311f3b09cc31886e89dc306fc04548319ece0af479e47bd82da077c067828985be46e2114c05d02da077c11493750fae231c3d887db113e20040b680cf03be030405f805d0eca1d9c8dc807305b20b7c1738005006e4a5c13982bf0c621ba47b3422982da033c05081df23720b6416f8efb057e3be2050c1df018202fc05987690e3a1c443b392db03ee07e40508ee104520a241c2937f1e8a3d4c78887b710623cfc15d8029005a06dc25681bb1e9601fc3de840327563d049d382bf113e3a943e0808a8f7b05b43db937f04224d643f8937d113e3afc3e0933901163a92144d37b0f7a4b2c1448f9ca59701f47b14f9d9f3a4ad69bd8f629f3b3b840fb92db03be02cc02e87691e523e749aa816d1e323cbc75e82e1006603b405381b70f8606ec46387bb01153e7679482291dc207dc0ef805d1f3a000c99d814f05c24b2a958c05d24b94a1e17082d71ed53e760fb81df00ba3ca479d80a705c23e4a79dc05d250d3cbe75093391d793ca60678f208f7b07e47db42299dc202840fc81f703be030405987690ece08a47a98f951e464dec7b28f8700fa0b841428f3b256e1ef4772cfaf23fe12b47d3841f08ee3e723dec0c1017e1d943b384d309ae3e9c7df86538ca61ba21e9c6731f5d08a677080a103ee077c06080bf016601743b4876704524dfc7a28f1102da1e743db88311e7e0aec014802d036e12b40dd8f4b00fe0f4c46487bd01163a9415f8f4108060b6c93043d38f8a1fb405383d3042120c605087b70f3a3b84788816d03ee3d149bf81df00ba01f4170925c8f6f00cc01a8ea526723afa3cec7690ece1e72114c229051313743db925a84533b840fb805d045220c446387b11dca00dc1448f291e310a267728037045220c446387b126f63b8402e82891e263ca6067930c9e370ba47b34289845220d445b87c703be0174036807d05c23ca405380cf257e0a2478a4ee5845220d445b87c703ee077c02e92b1050a3c6c7978f0f00fa0b8477252b1845220d445b87c726f607dc0ef8f59050e01f47978f2980ba0b8478b8ee5819e029a73fc403061908a61148ee5050e0304059806d0ed21d9c79a91ff095a107c73f4f1ba6f63d641428f289dcb3b8402e81f706c208a478d937b1dca4ad278dc0c1017e02e405987690ece3e3c8ff84ad1f1a00b4209853525620a0a772c07d1dc2077c17092b705223c5a114d37b1dc2067414f81f703be01fc11486731eb63c4c1748f59050a4adc794422986c23b8402e8ee5045218c492c8f1b0ca63ccc1428f7a9e373cf41428f888453030405f80b90eca1d9c14186e904523cf2772c07f26f63b840fb81df018202fc3b2876725a21ba403f937b00ba18c492c86531f1a3c6c7728f5ea5a33e5c7928f671dcb0b8495b4ee18142067414f92db1db64dec76e89511dd219cc3db8ef092a3030405987690ece47fc2568ee7083e11dc77247b7818202fc3b2876702a7193437440a183f207dc96d81df00ba) (ReplayFast.packedGroup 6 0x4a9e36f86eb0c71496e92d80c3016a16043b487671f5a47fc256841f1f4a3e6e23b8f9aa52f029c79687c30c62231c36f880d0dd60c22940c0a10eca0fec1b08f6f0c9a0b5c7a5822125023c7292dd25b250b16047d6526982ca057292dc4e3265d491e042876705ee0aec016876909c612b28fdc6311e593ef63298fa49f2f3bc47cb80e5077206a21e9c77907a51f363e680a69eb33aac7ac4f9d8ed21d9c7c68f9523fe16047c74f87a5da16047b24f599eb60b8c7cb4f1b88ee107c7c54f099e2606f47604ee582d205423f6c05d02da0542050c0a1051a1fb2770c29f264a3c32756c7690eca1de42c08b309d570b8478d42b18ce60ac2329c7650ece194a4a8d1ff1f5d22be3b287670d5a1acc6c1482b82da4d623f6c0a126f61dac14382cc86174bdc7d484d31f610ace3e180a6834b4a1c16d8f5a814302840ef80c1017e01743b287671d5625440fd82b30dca1bac41581a51dee3c447a28f530f3a01ec06780a70f86231c406830b1cfe3d02185c8af0565069605f876705663aac059805d034a0c2c79180cf115e3dd420187ed0432088415d8f64861720ac06080bf0eca1d9c15986e90c6202840ef80b300ba1da41858ef3019e264c75682bb005a08642568f2d00fe3c12756d2c11df2088479649938ed21d9c26a84d925a50c2e1858f208f8302fc0598767043208843e0430b819e01ec0d2882b01821d9c3b280bf05661b9437581df00ba22bc7568993014e100c1854ead818202fc3b287670dd202cc26a84d91d3e100c3f6821904420aec9764e9f8c963db24c9c2b3115e3dca0d2c82b018202fc3b2876705661ba4318895103f63aac0d281df00ba47e478c92471f2a01ec067933f1e5920ae06087670eca02fc15986e512a207ec41582e505b20c747b5482b81821d9c3b280bf05661b944a881fb1e8a0b6c18e8f40856725440fd82b307c70f8c17382e91e890f8e7aa82e51f2d0ace794895103f63aac05081df018202fc059805d0ed21d9c1598f551e1a3c947cb8fbf24b601ec05387c30f8e231c45b87b10fe61ffc1f18f67057600b410c822b095a3cf47d88037058a1604796826f048a05e431883610c363e247de83d90ec20a2433587bd864e103a1f1c0a11e1a01ec0ef805d24b6029c3e288c9100e11aa159cf2912a207ec75580a10ed21d9c1f18f531f2a3c2c3de8f6507720acc26b84db10534b547d742b38f7a3d9411080a11e1601ec0ef80c1016601743b48767014e1f144648807056619cc77247bd81423c2c03d81df018202fc05c80b300ba1da43b382bb005a08642568faf09ae3cb4318863b08da3e9a1f1cf2912a207ec3b487650f7a103c1f18993105620a47888f451e963d043bc8e9e905320a40fd840f017e02cc3b487650ece086410d924705764a5c3bc8f131ec23a7e20185811abd20a626e81df00ba01ec05387c7116e1ffc0fd840f1e5a09bc31d83611d5a1de474f88291e3a16041ec4ead8c62030405f80b901661d9c7c68f5b057600b42394e9f8ef220a42018e9f07b120a603d84dd0ed21d946af88291d3f16047b7499392a207ec20784dd0142077c05f80b30eca1d9c77b8eff1de63bec77c877908060aec4c9821910510f8e4a881fb0f7a103c26e80a103be01f41f18ef71dfe3bcc77d8221080620a23dec4dd1e52028406080b30ed21d9c3de829f1dee3a7c99291ff095a3c0c20f84771e013a7e05081df018202fc05c80b300ba1d9c15d82bf005a086474f80791e5a18c431d846d1e051ef626e8f2912a2077c05f80b9016601743b3807b014e1f0c3e388c7116e1ec43ff83e30f7a3c44789939f05760b14014927b02ca0d840af47bd89ba3ca40ef805d00f6029c1f1882b0f92227c43887c3118e1ec43dd895103f63ab43bc8ee10b023d8415f87bd1d613ab603d8f5b057e1ef47564ee19e52077c2e28f6301421db43b48765057e0af40ec8b31040e06fc1628ea29057030405f80b30ed21d9c24184ad005a107c15d8f5d08ee4bb21f1c4dd1e52077c02e807b014e1f2444f882b12a207ec3b487190e221d9c1f191ff0caa25440fd84dd03be017403d80a70f92227c41583e30eca3e4c3bc83b91a224c0c733c63b1e9d0f8e0ef87690ece3b841f18e671f1d0f8e3bc83b908020f8a770c7690ece3c6478e83b90ce6160467649519d56069405081df017e02cc02e87671daa3b6c777807b1dc24e544a88edd057600b47848ef105ce3d6479680d101924e6c76f4f59818202e4318863b08da3b9a784c1a501423b547558eef01821d9c05f8edb272a3b8403d81df00ba1d9437486e50c623c2479682d9063a3b7a796d26904e125460d28eab1dde4e5476d8ee101423b5403d81df018202fc02e87650ece0b7c4a88ef10dd218c4138880310e61f2c7964951834a3aac77780a11daa1da43b389511dd2399e2c086731ccd3cb60538f09819e3b5a770c0bf01661d9c10c822105763b72755c1a503fa3bb23ebc7d704e922be06087670eca02fc9c1482985ce017406880a70f861f1c46388b7101a1ffc18682710dd61aa431892a68fdb0b6406080bf0eca1d9c37486e50c621bac13887d7a3f60c323e0c2bb1e251ed646588af0e0d06960d28f2088d708849b943d98ed21d949d583cf07ae33ca144c7690eca30a46af83db194108a62df8c9e834b06941448f4f03fe05b4067805d07b2)))) (q (q (ReplayFast.packedGroup 6 0x4bb417592c0906301ac04880a10ed21d943bc89b7106203141758f62906306743b680d71d6a3c840ec81bf1d5911ae1f1809101421da438c87110eca1d9c32a8f9b08d618ec4d88e3119d638d41dc87790d563d947b68e3288d71f14464880700f611aa15ec1eb012201ec02e87690eca1d9c05b80c31e120f8c05387c3118e1eec3d887f31f6e3ee43bc8cf307723d8c75a82bd057600cc79c8017005208641628241011605941a28105037604dc767446b88d620c2784c0c303d6024403d80a100ba138c2738fad1f6e3d3c7d282e5014e1f143e388c9116e1f9441a86f924b23bb423c8f091f691be63b287670df120ce41988439192210a7d0c08505d603127cfc08709513e6e3b487190e221d943b38fa71f5219543bc8e3519e638ec4da86a9077238fc7af8f6d85d6021419180c48df318c437c86e09e1302f438e87111e12058c0ae818b06f93c260f580c3016e01ec3b3802901ba03ac15d81a9034e0ee47844f5d9f723a7e3b282fd0142494a3ebc0a7258a05420cfc0a100ba1d943b382fd07ee0fec37286e907fa0d8437586310c963a7c3eb8f48812302443b487650142067c2ef4f51833a1d940f093131e320ddc1fd4f478ed21d9c04384ac833f067c04884e91f26003405087650186067c7c983f7080e3e02799c4e51f49067e794819e9e4f01a417680c49d433c4c15f8ea09d6b3ad415f8f629d5f021c3b4876709c212b420f8f9a833f1da4048876501424a540cf4ea5810e1da43b384ad083e0084254876b05da031406b91e8833f024405087690eca067c26885de8ca70bec3294ea3880632a2733c7650ece4e120a9c7650ece054a158c05d23f5067e0cf82e100f607ac02e80a70f8a2324403925b1f5a0ee4170807b0561054e17d815296971da43b285df05ff13a47dc419f8122067c3b4876501424a520cfc09101423d747cf92b5033d0ba605092d8833f496c17481eb01223d8c0cf82ff012207ac03d82e900ba029c05087690eca49bc04280a10ed21d943b382bb043208ac92487c3118e20343f982e91eda3ccc01b88a784820f1418242ff810a0ba403d81eb00ba029c3e388b70ffe1f0c46387b101421d9c22e82ff1e96068c1388275043200141b08365057601cc77480bb16950bfe03d805d014e02843b4876508360bfc93780850f8a23243cb87c3118e1fcc3d8807b00ba1d9c15d8017005208641158f27006e003c039824101c205941a2847908ee3afc7a888a71e8d0bfe042805d01421da43b287670c76177c06182bb04323cb20cfc08500f60174053809101421d9c17582bd057e0aec10c819f25d23e843e288c90f2e1f0c46387bb00f601747998eaf006e0bfa0cfc07b00ba029c3e288c90f2e1f0c46387bb1d4600dc7338f4b1d4a106c0cf4e6780ba399a751c7c511921e5c3e188c70f7601ec02e8f351d46106c019819f833e022a92dc0911eba3ee27cfd2e9061520c63e388b70ffe1f0c46387b11ece02149a98f55079a0f8c050805d0ece20c4175821b058a0aec1378165003e00a41b0836502b63bc27cec36523713e2e7d284d31f593e2616d82e51e813e1e3b2876705ee4cc27aec7690eca02847a1c4e90bbd399e31d8f2c969705940b0409181223eda17fd2d50116121c0cfc19f001d024617f80908c674abc7c042ff85223e02048d25b250a024473382ff010e1da43b380c3095a107c99a8b4b1f390bfe3b4876723fe0aa41e683b905fe1c4438c86550eca1d9c31987791a22345c35483151a35399e794925b12b601ec0f680911cce3ee4171805d014e1f1c45b87ff0ece1da494291ff1f4a0b8c050805d0eca3d3c7c982210c760fec1b082769ccf496c942809107723ee43bc87650ece345c388876923fe1c6432a8d110d52346c3b58e670df53c6e20f80d7099d399e3bc87650ece1c443b491ff0e3219546888e6705423dea35ec7c51192201c156463385423e22048c76724b6256c0f6807b01421d940488fb90c664dec7c38f5b05f20fec1fb92e506c20ddc1fe8edd1e26039429a882b02aa068466f86bd19c918ce0489285010e1da43b38f630c66030c17a84ad1e363e725a5c4771f1518ce7b1925b1f724a14050876525ca18cc1f182dd05ce0fdc7a084071e8518ce3b48767010e0aec01684ab095e1c448ff87190caa256c0f6807b00ba1dac05387c3118e1eec96a8eb5097e0afc04e86fb16963d7497e86331e9d3d763b386ab0d624bfc0d08b4681234a1404387690ece024406184ad083e3e7c9bd8f8708ee3d727cfc09101864b4c1758f9ea5c303449704f9fa4b61c443b38769250a47fc38c8655010e12b420f84a91f3e1de45a5c76d0eca1dac3b384cf0df602745a581a11a2e34443548d1a96971d943b38b4a9f3f3ea423b8f9ea5a7496c9698f6681234b9495a8090a5cb03440648f631ee60afc75a4091a4b60f341f187110ece1da494291ff0e321954043895b03da01ec02e87650ed6029c3e188c70f763ee43bc92d3057600b425584af0122068468b8d110d52346c37d82bf1d6a4b56019808e812312bc02e80a70f86231c3dd87110e3219543b2876b0ece024475a82bf013a1bec5a5cb5316a21aa45a552d38ef2496c38887670ed24a148ff87190caa1d947c38f3f0c760ecc68852c180ba1d9c042935305763d2c00f802d04320b9c796863108da068a92dd25b1f6d) (q (ReplayFast.packedGroup 6 0x1be43e2cee70f8a3b224c9cec10f8a3b72326cf89012202843b487651e0a3bdc2ef80911e063e1c77c822100fe3bec068805d0eca1d9c4a88f0b132633aa176c4a902a612a432692db0df209dc9708769010602840dc80ed1f124cbc17b82ed10033d2c3edcee91d961f161b2816923711be604880a10ed21d942ef895085db106c269807f1f121da404180a1037203b406e92db00ba029c3e187c50f8e231c46488b70f621e5c3ec87ff05da1be4360cedb1d7e1b0477246f98ed2020c05081b901da037496d805d0442003c01a8eb906ca499a176c769010602840dc80ed25b63b0476e82ed1e7d193625480911e0a054c13b80911df602843b487650bbe024477b932f05ee3be411084d300fe0b6c068805d0eca1d9c4a892968953030c05b876901423ad40dc802925b602f4254864d0df1069694381a51ead1be638e871105060a441bf44a981861d9c05b8769014209dc75a81b900520aec07680dd25b6024427489511e52134402e8f89152201f405387c3118e1ec47948f4f1dda3b3c176c1691c5509de7c986f901421db43b4876b0ece3abc13b937b05da20d47708087095212b478d8f2684ef3abc04880a10ed21d9c7528277010e47fc2568f03005606e213bcea50df20f8c75780a10ed21c7438887651e664b6c41a83850bbe09da15ec05d1de23d9c7aa81ef06ca49b474f427785d61da404180a1037203b406e92db01220a7c02e876512a23ee478992ed057a3d2c7748ecb04421de41b28169029e1f6c44f83111002325c35482769e271da404180a1037203b406e92db01220a7c02e807f09ae19cc79f8ec11dba05a41b2814f0fb6227c3e480a7019e3c4a799c09101423c0c770806b010a0bac18d80c49d4b3abc05087690eca177c75248358eda1da441a4ee181223b82757c28d1d5d3c1e76e882b1e253ad60488f069d5f02447568951018602dc37c80a10ed21d9c1f18ea51e0e4b6c0dc802901ba03b415d92c71e523a82756c0c3016e024414f80a10ed21d9c17f84e11e0e3eb40dc867300520aec7b14ea58e221be438c845d0caa02443b28fb91e0e3d3c7db863b25b61de477685351c293a862688091053e0174548807d014e1f1c45b87d91d3e19cc7a58ee913623b2a74fc05d1de23b4c4d88f549523134406180b700ba01b45488f3f1dba01fc1b280a7258a4a82733c1ef1de23ba4719c6731db926c61b2925e8df31be47c9483581064a240dc801d01da20d406246f99e52399c04884e912a2139c26880b70df20b8403e80a100ba1da405387c30f8e231c45b87b10fb238cc78389b125b606e477680dd01da39b629a8ee51d9d38ce04880a100ba1da478192db03723b9c0768ec91ab300d44b4c16900e51be695a86f8906b035c0ee4829812202843b487671dfe3d6c04189688df3399c41482f1012202dc27184e909ce35647198a9112a20b9403f84d105e2024402e80a70f8e22dc41a8f0713621be496d92591dd938ce04880a10ed21d9c78189691ebd356604880a10ed21d9c77b89691e7d2a4604880a10ed21d9c7828f6112d34b9c0dc495183de07cc77792db1e1520a606480cf1d4102467948090900f100c65047e58bbe3e52048c09101421da43b387e51f4a47fc7d684d526211f9604884d309b23eb47578fb685130f64144430d88060a2215ec7690ece20a2156d2df1eed06a626892471f0e3e2a048c2bd0122003404882bd1d3d0246756807b00ba39b415e81a926f6069405387c51192201c3f292b51f26024403d83b9055906a67568e6d00f601746ac83e3014e1f0c3e287c7118e232445b87b1101a1f943ff89511c663e4c04883e30ed21d9c1dc8ced260606a45488f5483533ab403d8091077206a400180dd0ed225a43b28cf30142017493392d700e60d84186816502b63e5a719cf931e9e2544756807b00ba35641f180a70f86231c4068e6d01221da43b287671ec638cc75280bb018618c475a830d1c763c263548638861b1da43b386b70d620c346764eb588e23ea2752c0a70f86231c40683d306c20f641824e33810a39b43b38e3292a3356415e809112a138ce75282ba92a31c4438c845d0caa1da43b2876b0ece3d3c37d8fb90c7625447194ead83d6078478c4d599d5a0af49438e6d1e9e3e4c11081eb1ab13ab673687671e9e3d8c7c982e5010a0bdc15d81eb1d4b08646ac4e6d857a3dca6fbc7690ece4b72186c3d10619356603d805d014e1f1c45b87ff01224984137836107b133ae15892a6911b18fc3da888c92a339b471846339eea14d476f446ba65a0b7c7a042bd81420af4176846b09a225447de895b1f72135c319495189a2134c26c86338ed21d947db8fad1d4a176a235c2bd05da02844a882bd0c6611aa4d8c4e91f6d11ae15e937b0122017403d8f9308d63d8a4a8c1eb1ea120c671d8e230b6e37da235c3b905c2029c3e288c90fca201c156c1a900160ab215ec2bd05de028495543d3a572029a174c2df24cd0af67c9809101421da43b282bd09a2177c26887690ece0ba44ad8fbf09b6135c4a88f9a85d3134473342bd857a0ba404887690e321c443b2876709ca13a417f8f331e9e195431d8e3119d638d41e886ab1ab20c8471942bd9e9e07ac03d805d057a399c1f180a701221da43b2876708d647fc7dc8831077233b41e98cf290631d9c3b491ff08ba07ac03d8fb71062) (ReplayFast.packedGroup 6 0x4b6c0cf81a3105607c479141a39dae079c777419f8062068c40a8031033e3ca40d180a10eca0be41fd837706c20fdc1fe937b010e1da413b928903720af441a81bb01ba138c78382e31f7109de050803104ee068e0cf82750062068c006419f9e5200c40cf80a10eca0be41fd837706de4dec15887691d6a020c05081b901ba4a240dd8031264e1d941fd836107ee0ff4048829f00da1db49ab935d1e0e07741558a19013a498c50942b18062067c050876505f20fec1b783f70562104415ec769010602840dc80dd251206ec01893270eca0be41fd837706c20fdc1fe937b00d2017441a93571e0e02c4268807d251e029c75e80351e750ac6018819f014209de3b282f907f60dbc0488efc833f00c438e8711033e09dc96d92e126da4e44203838084ef033c0488ef2833f00c405087690e3a1c443b28767033e0b541fb83fb07fa0d8413b808325b64a240dc8381037600a406e8407057611ac7834277806202843b282d507ee024477b82d926523bea0cfc03101421da43b38277010606e401492e304ea00c400682b109a21da413b8083014206e406e9289037600c496d82750eca1d9c17e86e907ee0fec1fe83611e0e067c26992811dd10ac60188277266e1da404180a103720374014928903764b6c018805d0eca1d9c1fb83fb05760ff41b093571e0e01f405387c30f8e231c45b87eb0fb208440a78ed684ef09d401880911df63c1477b827709ae3d7213bc0911e0a01fc01880a100ba1d9405392a90f8e3b8477c88b705fa1ffc1da83fa84eb00c404880a10e3a1c443b282ef07ee0fec2038853070100c604880a100ba1da43b3827700623bfc8fc808325b606e497080290056037407682751f1e47fc2568f8d0186134427184e110520aec7ac8f9500fa07c416080a684eb024401891f91dfe1da404180a1037203b4762816904ee4b8499d829f00fe09d47a2937b1eb606943398fb905624ac40f88f9502a713a40a942b189a2134c3298f8c84eb024401891f904ea078c78c427584ee00c47b5809123f23bfc3b48083014206e40768ec502d24b8471587b1118e1f0c16c807f00ba1d9405384d109aa1f92018c277012202843b48765006209d49bd81a505621d9c3b491ff1f4a1d9c3b480870142017415e8eb503724b8401580dd01da12b426884e105824b2c05342c180ba1f1c45b87d91dda39b47db42bda5b63ad213ac76900620244050876504ea0ac694a895084eb09dc7c487670ed200c48ff80870906024405082751bee3c0c7a480d125b606e407687c484eb00c40d187670ed2021c050871d0e221d9475a92db03720e1401584ad09c23bb47a78fb91f6e0d943bc853518d5068e3b3876923fe024405084e31e8e00ac20f924d1e0211dc781403181220a7c158803126f63b8496d8e67056200c49bd8ee10ed2020c05081b901da09dc97092db1d5601743b281a31dd23b2c7b0803502d201f479d80a709a2256c2ef8fae83470ac4018937b1dc21da404180a1037203b413b92e125b63aac02e876500fe068c05384d109aa135c93241a381220a7c9bd846d00ba1f0c46387b1034619cc6ac8ec083471f0c46387b100ba3564769403183460ac413b809101421da43b283e300624b6c13a81ef12a24924773427584ee0ac40d183e300621da404180a1037203b497092db10020ac41f18277034600c496d871d0e220e1415e827509ae3ee213ac07f0ed2020c05081b901da037497092db00ba029c3e187c7118e22dc3d887d91d3e0bb413a87b71db625a475f427580fe017405387c7116e1ffc3e188c7101a1eec048829f0612498435483d91e5a09d4244800504360d940478ed905823a72176c05d1dbe3b0c4d88f40857b1da404180a1037203b406e92db1e260af2018c09101423c347708efb1e0a3c0c77b807f09ae00c4974895080630344048829f00ba029c3e188c70f6200c476a83651e120f4a018c0d1012200c40758ebb1c5605cc779403180d60214048805d05da0b140398ef5006200e4115802f083a3c02176c0a100d649a20d1c2b104ee024414f81a326f63b8496d92e105da399c770845d06163eb4755805d00fe029c3e188c70fd6024414f92db08da1da404180a1037203b494481bb1ec619cc91e8f250953100c108446d9c663bc2176cf6f1eae19cc7bb41a38122068c4a88ead0df1068e13b82b107c60bb43b48083014206e407680dd00524b6c970876508da177c15883e304ee0bb404192db25c21da405081b900520374076846d08ba0c2c02e81a3014e1f1c45b87d90d820ac413b83e305da4b6c0d18769010602840dc80dd25c2117418586330951068e388845d0e32195403f8fb11dd23ebc0d18535135518ce22e87110e32195402e8fb924c218e431d92ff079e0f4a254cf6f27263b7c319807f02a911b63b380c305763a82176c45d061602447868f051dee0bb40f28ef285db18ec03f80911df6034402e8f2d04363bd414d8efc856312a40a984a90df212a405087690eca177c13b84a905da193404192db01424b843b481b901da2a4417b8f8900ba0ac479f87b71db63afc7a9807d02d21e7492e42b184ee12a4176864d01064b6c05092e10ed206e400e80ed15220bdc0158f8913261f1423687db044201f402e863105624b5c26a88031dde3b44439836502d21f72548cf890eca1d9c374864b1e92))) (q (ReplayFast.packedGroup 6 0x122e0188e7888e700c473b446d806239ea235c0311d15101e40282ae87b31a843ba43d383060dba1dad37900e50e1630a802e86df03ac0afc06702bd0c360688e2a82c3019c0b0430b8d4a0b320dcc2db03710af635284c4856301140329250853f01ac239428f8ec215ea105c699059d069688b83652129054e4168844814f231c3f1407782a63df40a98f7900ee09dc0a9807f033a1c7438892db06fe0a7c20582890916029c9bd81a5041606947b48f1703de017c1b7420b80fe4b6c76b8edf076a100c10540a780ee054c13b8229053a029a0a9c07704ee054c0188e8f051e3d2c14c8f3504363e3c7c492db1dd2017c1b2826f0ff6231c4068f6f1e3a06e606984030609054e152830c814f103c96d81530e3a1c441c2807f033a0a7c7c482890916123424483b503de06e415e8f151e223c3c1b287c124f6200c43987cb0f42029c0668f2f01be0ac215ec1ef1f124b6c0a982bd26720f4a15ec2bd06163a9c795803d04e906e696d81531f120ed404187690372037407683d91e223c3c75e83650436010413783e3801e4d4440143d98ed2020c0dc80ed03de3e2496d815307a70dbc0a98f411d863cac9c9821b24fe0bb21dad2db1dae3b7c0f2836f81a60c2a186c07f033a0a7c96d808300621c743888e8b1d0a39e416d805f03de103c95f8e7d06de100c9a9838524c2122c186420ba6f61d9c031898d1dce082c236436f80fe4b6c0188e85257e39e473e805f03de100c1b78e7701be059c1da81f91d32135405387c30f8e231c45b87eb0fb2085c0a7815106c216c414443b580624b6c73c805f00fe1da43b29289037608443f8889f0f92029c26884d50bbe3a621b7c76b26720b3a176c0df02ce053a158c041001d0ab6015801508ad08a60188e8882a7017c0308eda80ef00c403b81531cf60a3c77e415382a64d1403b4153855a103c03b937b0eca1d9c1588f6f1e3a3d8420183b9195e32a411481531f621aac35b8cab0cbe329a160c15701f50af606980cb1d4d0ac603b82ad081e0a4c9bd80311d0a0bb40a982b0855b01dc14580908417139c329407780ee3bf401882a51cf501de03b820a843300c4959420b80624d0a0f5c2f70dd1061e066926080ef086413b8f8903d601ec38e87110eca103c10581871e963dbc7d88f1d00c2100c06980771f5e07f41c28ee926120d9461b86bb0d564b3a0c3c20b04ee103c10c8031030e07f41568e7d054a3c5a156c71d0e220e141448f8903d601ec3b282ad0806034c984848b057a0dbc76d805f259e1aac1d98cae857b0dbc7aa42ad8e3a1c441c28f41272610041e9418784ee103c10c8031057a3a147a08f15055a3ddc7ba8061030d082e13b840f04323e240f5807b00621da43b283b51d1e3d2c7b78fb11e3a018420180d307b201dc7d7820b07c6176c16087f1113e1f2440980a7115e39fa1f1c4d106dd082e7b78f1d01a601ec3b687690eca1d9c75881d9041606fc0618af315da176c35d85e1251501de0188e8f00ca3c747d881eb00f61db43b4876512b61de40538d5f195e1f0c0d088c715e61fac97c81d90422035403b43d99ede3c742018fb1081e1d943b587671ec20ee46548caf0d561bec65543b584ee3dcc15e83b51e410f4e1d98c0a876b3e247a780d3080607ac03d8b4b09ae0dbe03092608583178406a804500ca085c03bc16500ed0af613b840f04321da415e836f08060b047aa889d1ea616044c2818686df0f4c79142c1881e0b0403084d7081e061c7db42c181a601847c481eb00f63efc4ad8581014e0b0418687c706c222dc3ff829904de086c79e42bd80621da43b28e9b1cfa476c74c84030ef2357a138c06104e1082e042876b0ece4a620c3cf8903d601ec3b4871d0e221d942c0877905820a246af8385030e29c4107820b0b8a029c9a78870856300c43b38e9b1d0639f433983b91d45086615e82771f1207ac03d82191e963dbc78e80610806034c0d49260843309dc3b382bd05ee1d94991876b0ece021417b82bb04560b4c10c801f1f1207ac03d803103520ac427480c501aa0dbc74242b19f1207ac03d8f7306de035406284e725d63d3c03d81eb1f120ac43e388b70ffe1f0c463880d0eca1d9c13886310dc21bac1da83d38b020a9416043b59e46034c73f436f80623a0473e92bf00c20c2e2019260857b0af406087650ece02fc99042bd84ee0af4185431380ca01da185cf6107723dbc3b48765081e3c742018f4304531da46508765195e08a47d742ff8f92029a176c0310ed23a0c7428e7d23b60ee440342bd857a3cfc1dc82771e821da43b2840f1e22100c65085811e863d4a160c71d0e220df42058288857b09dc7c487690eca3d0c03081eb00f63d8c1dc82210d7a0ac67b98f211f6e034c9cb42778546024213ad305011d068e55783d7158d067e18980c481430c5406240919d2600c63b280a10062067c13a82f907ee0fec1fe836106ee024413b93130346138441a427784ea20540184091806209d4050876505f20fec1b783f7082209dc018827501421d9417c83fb06ee0d841fb83fd26f620d404882ff034509de018827501421d9417c83fb06ee4dec0cf92c302a63b8213aceb504ea00c413b800c8557227c3e94091833e024414f93190ce64c7213bc03101421da43b282fd07ee0fec1fe83611e86068e3b48083014206e406e92890376) (q (ReplayFast.packedGroup 6 0x11a441984929ed3018410d87929ecf03943eb4f65a1ca06fc85e4f638bc640527b0c21b04813d7e094835e9ebb07dc0d84f5b8e721df27acc4e708e1233646688b89eaf18947aad1cf0ead3d4e02b88ae9ea33a8c33c4f4f8dde3d2e3d488c082a72da41e28c30801f054c0074f4980a604f2045d37701153d1604282f501893d0e3cb87b28faf017c3eb4f4180ae00ba79fc6110e9e1c9279ec31f0d4a025c16742d785ae08741574f0583ea03cc0b144df89be3c1279dc1f705ea0fc279cc749071a1aea773c5ab1dcd3cd61e28b869e6716842fb4f318d624832797cacb078e3272796c5fb0c413cae27785430a153ca63e288809e4f17ec9874f258bce3c8e3fc88d690ab21544694f218b4a17c278ec5a50bed3c6e18c84109e3304941ac4f1784aa0d5a78ac12507420d62789c5a10ee93c462d08520827f03b40d8413b827e005409d4f0f8d561df2786c8671db53c2e34987749e1313a43734f0787561aea782c425053d3c0e30f8803112d1f1e3b38ed288b71f1c25c445188a2006422d4f0187460d7a77fc4bf08b53bf602884bf083e114a77dc7210c5d3be61d686ba9def166c27c85229deb1d4c3354ef38d7e220c30f87010a113bc627786bf0a113bbe39487749ddb13e42934ee984c60d72773c09d03b93b96224862e9dc31cb43ba4edf8c121a2276ec59d093a163a3e3c7c7108d3b6e43b85e49db3481c3ac4ed791861d6276ac72d1da71a643ba4ed1864e1042767c8bb0eb10f6639483d89d9709541ae4ec9841e17aa762c60d0c1600ba761c5590a1603f40ee4ec189f2163a75fc6cf01893af634f87749d7704cc1ae4eb9824e148a75ac25d06ad3ac61d384109d5f06440eb4ead8fa621aa755c3210df53a9e03f8079096d3a9603f807d1d353a8e45e88969d430c642054e9fa6e221a474ec8bd0eb13a6e2fe867a9d3313c42c44e9785ea4cf2004d2f3001209c2749c07f09ae0aca747c08103b13a362ce85949d17014404f4e898c1e1a22742c5a503b90116022809e9d07020c2e685c9018a00740d94e818d4a133207bc0f7036139fe20181e5076939f60f78365029d227e34a889e9cf706c40da80f90b1d39e6273842e9cef07ec0ae43858c2e0e12736c57f0bad399e30c87249c67169c39587749c5716a43ba4df78852109c3924d598b461312174c36501be0ba493e814e834b06948ac4ceb872a0fc25a5c6cd0d812a4610d82c524ee09ba4d8c33906ad26ae03381fb0189264e34b868e92d31b5c360495b8fe609024a8c6c50d19233e064803300e5232e0ff83f091931a743ba48ad83fe22b2463c0d9062522fe09c813f01de0d5a45bc6c7018922d6075816291671ea43db48af9082115a456c2fd23e122a62728470913f1824347489d81d60572109cf310425226620e84e523e9222e4458112912710748fa4891805a1152447c7270ee9222e95d87ce90e305449c781a68f3f21c41f842ab85561e7a443c1fb02c12216164877490ff139c2ec487d80920c4a439c78707ed21c617e86c090db030c1f848638d320b3242fc6970ee921663c382fd07f1214e3158456909f1fc4383484d83c206f401a83b4909318ac422c41d08ad101e03e821d080d210621184210e4920fe3fc85e4901716a40ec4383819a00f441e437b86f61c5c1c143e190164e8c1f0440785ae101a41ec0792599061e03c818684eb01e413a483b80c23cb241ac047062520be0f192b6905b0b6c73f42ed83c60bb23f6c1e30fd920ae0f192d090530b7c98548278062476a039c05d00e509be030826e811f01e404742af80fa0aba0d3c07b034d022e03c808a892301fc248446980c611a2139c06104e5054602f8150829f017c0a7448f80fe123a046c0790119124e03f8492903f22fc4474819917e217a403c8bf1075201645f881e8fbf22fc3ef4803917e2212400c8cb10911e6e45b879a8fef22dc3fb42b3918e0aca3c9c8c70f251ffe46388408ff720bc40c47f990fe21f23fac87f10d91fc643f88628fcb21fc42c47e390fe213a3eec87f107d1f6e45488988fb322a444847d3915221323e5c8a910791f2645488868f4b233c3d247c7919e224a3e2c8cf11151f0e43987f88797227c1e547c1913e1fc23cbc8c90f2d1eee46487f48e0f22d438347b791661c1a3d2c8ad0e0d0f2e41383ca801f1e9400747a18f42003a3cfc79f001d1e6e3cd800e8f2f1e5c00747938f26003a1dac0cf00ba0ed23cec05d03c203440b98035037a0ed23c8c2f50d8a0aea174c06105d11e3e072805f25491e362d4922e8f17478c98444a5810e12921adc72d06b50d76396835c894f021c25344ab810e12aa345c7670d150a0e03482828577021415d47898eca1e423b1c7650f1d1be63b2878a8d831d943c446bd8eca1e32291c72b0a4516463b485908d1f1d9c34745938ed2164a2cac7690b29163e3b4858e82b7019c0ad416380ce058a04fc081013d0576033815c8c5f1ca431745298e5614a2292c72b0a49148639585208a4f1cac293468d8ece1a32348c7670d211a263b3868886b31cb41ac435f8e5a0d7a1abc72d06ad1aee39387628367020c0d941b1810606c20dbc083036d165e3b4859688df01ac237447180d611c20c1c1832711194e21291f28c9b01a48db463980623a62319c0311d2d17160188e8c89ab00c474244ad80623a02246c0311cf9) (ReplayFast.packedGroup 6 0x18dc05182a11fe1028e03380651fae078c0348feb0436034c05180e68c6f019403c807b11b23f047ed8207039e236a073c2d900b64e049a392870f2e49ac31e863701ce03a413787a5259e22e43aa88fc814701a40328feb05b2019c7eb80b900b60074051846509a609c480887fd0f2e03947ed858d249523e684890db127e23e2981c82f25ca43a249fc82f25c523e649f8479260623e27cec2e51f394c36150915291f324fc23c9091105e01a496691310536443c01b821b0542454c06882d9261623f40398a91074e0e543d888f9254609c2985c067133b42ac0b690f4927f436c4179309123b158c2ab8565133a23f40968127127e0f2448e530980d6467296bc78711fd436e035906b21220084008847708f24364833906f21b6146498492d708a9415e14d9056a5af4b5c8f3485980d2416416c80d10436019c82080b920a24acc0f1882b058a3e741b087b120c64a8c42c82710c7641ca984c06920b2186c3159057006e086c12287f70f7620443d982a120b6034416c830500e6083c8285303a4121d6a86dc47925ce41ba86cc02100221cac39484571d8d424682e882f00ce4c0c0b2856521b611dc982857d0a3a42440b690d8a60b42640b690dea60720bc03380652606066447e856322e54c0e41785730a3a4a92429c0210022214a97fc1150a0a15ca97ec4c30ee94be69658774a5ef17f492c875aa5e31cc43bd52ed893a1a22975c5630a9626b2974c6a5013a133a973c82f0ae54b960c8851d0af94b8e0c8857aa5c3106c2474f6783d23d9a96fc0b9003a474c0d952dd8b361dd296bc0bd017201943b287690bb618e296ac5fb0c3d4b4e2ce8ee0a093019c0329048a5a304cc81052cf828e050c94952cb804200443148456a54f1a8c8fb51a9821a143a8b6c5570a8a2692417d16d075a20ba47cc0b900d6019c855919d06ca18ec8c28859235120be953916d00d601a4033806505420a6c33092cb202642ac898919d221e43d48a9816d05b2236447c8465105d4b2e96585530aca2692965c8f10a9623b28b6d2a700ca4b2c7ff92a7259645b2966c06b234e11e48cf516d80d645e423c916ca59702f405c86bb0e8a1772963cffd02de3f4a824d03b20923f1c0338065258b059c7e9504980ce40ec0328fdea07741240b6817320754126824816920f54b0e7eb92c182ce3f2a95cc16d21c14ade3bf92b5907e235a953c761254d4ace0b6817320814aa62cf8774a54f4a9c035866122d24aa495750db80d6019c03290931ff205b486d52af91f2119c47652ab8d46098c77d8356a553019c03290971ff605b486e52a78ade0eb40108011254e199c22b52a780ca3fec952c06b254345a494cc47722c93b6e8ed8edaa52f1cfc427923aa52b13bc947d23b2517179442d8874a5130434795528785b220ea942c21b25030b9c138527f8b52148293ec0190042009c01691bb0a4949ee273829e9013107c252479b8e9a1be2171c03d05c608743cd8809055d49de2c5924a885b10b4392526f80aa1152936c0f502c521c60f480e5037a059c43852698e5a479a933c1d91d0a03b4925526589c61a0c21684a6a4c71cd439b92631a9e0efc670486b8fb621aa931cc6724bf0f9c1c7840ca4b7496c92f89d5021a2c2a92fc105021e294a92dc9ef1546041c5db52599176220c30f48b18666068445852538d9649463a586c0a49313ec22a523d8e920e5c35d522f8e060d3a915c43d23f717f430f51f98b4a17ca8f9c38b247147c63a683e70d79478e21c861ea3b7155c8ebc43d1de546e645186f4a36f1274266515989661f8e3f18888a22f1aac781c5fd1e0619da85ec33d02460d72858c6a90c0619da84ac6a5013a0b3a825c56d1ded411640188a4a04b020404286a304c60b42811c2550595408612a835ea03715bc35d47fb8ff63b427dfc85b0a753ef60838fa49efb16747be4fb9810e020c2cf85929f6f1fec05a80b307f610327cac41b25253df60438081004e004c7be8457098d3df604380810d42132a7b9d1c30ef92576353876292a31a4c4a8494d8e0e247e3f285088d371a6c3ba49078b56132a462c68f0d221a4c37347fb87523df43fd83190102021416782cb0d321a8c11e839b118a1d5c45d8883078224f47c68934918b1cdc48f47fb87523df44a687fb118a241a491c081010a0c844ae48c587363dca3fdcf871f2a25b411e8fb701fa0d54491832f069e1fec46291d7074e239a7dbc08101060752243c773059d1216242848725253ed61ed91c69f63021c04084ca9f5f12242c24fad8ab63ea6278850a9f2f021c041859b1f2d3e9e3a1922a9f4b13bc2a4850a9efb3df44ba4f9b891219ea7bec39b1ef93e5e27c85949f2b0204042808305a23e4e3b981d88c8b19143924995834242da4aec69f059d254e4ca895d07a2254a4cac3cf07b626527c7c7730f5b02140408f8e86d30da43d6875692a3021c04289509f1f0c641674f8d8bfa18827b7c25505a13db67b68f6e9f131cdc7c44f6d9eda412c0e190248f4f1e9c4694f6f9ede42c27c5c7ad06d13e261b487590f5b1eb4462491f8782247a7c3c081010616940ec4f7d8782250a7bcc0230166058a7bbc1c9037a408a379c3010de53dd636286fa9ee70f244914f6fa08a07248104f6d837a06fc80d496b8b6625aa11cc23704721c927b5c86710ee179a419c4d30836))))) (q (q (q (ReplayFast.packedGroup 6 0x17141ec80a3004200444de46378d6218fa25ec63708f90f6605183d90a3a41721ecc4bd00ca08a41ec483b81ca1dd225ec06b22d20194114877300420044051851908a603942ce92df097a003c033909722e242e429a8581134512162428ff908f6458a242c47908ea3fda171c7350eb105fe3d58508814705fc00785af00d6051424285f505c6028c8ce806b00ce45b423d918f214e147c296899885c716bc2fa806505c645b423c852b08ea266428f900885c701a40339091226242ac87a816d10764c320bfc00f02fe216484885330b5e019429585ef05c6269242cc1450b5e01ac03388592612429c0b8852d11da0eb44d685f50ac6269242cc06900ce11e489890ab22a64c2c41dc4d900b607c429a88df0007034416c82b30fae1ec400180728f7f16bc2f846f19e960fd2242c06b0fbe41ac23c906e85c7178c7f1417f801e01ac033806505420b8c035806700ca05fc8b590930a5a05c40cc88ec82ff019c0328479213214d40cc930511d90516035835522d211e48b940a38b5e01ac03380651fc2403c7b18fd50a5a2692007c85902fe003c051814508ee11e4378848523291bc60bf800f0bed051642c817f001e028c035930908f605148c7467f85be4bea051c00f02fe21640358065201a01940519012828b12142fb40a380ca028c0a284750cfe4022340c8cd07e919fe24280651d22008400887750c521a9422a44858042004428f843b8b46114a1aac0651ff50b8e7fc8fd31ffa3f7c0cc88f885930c243dd880e84eb0b6410d8275011e11943df92bd04e1051605e80b925b1039601080110e561ca422b40a380ca4052007c0a300ca40540bf85ed014601940488e910eea1a9437880a300ca21640bf8ffb0dee147480484150a2606440338fd700d23fac2f680bd0156016c0108011059215fc21d813306aa027c7f38fc10086086c03c800f202216342538fdb0cda19fc34080e5202e0b8c7f6400f80f2105402d84d3096223a44cb848f028a003a21dc065003a004409b88ef087616340e7901109623f0221dc0bd0042165434c84a68593028c032885902fe3fec37b851d20123f8c05e80b90042177c2529011107604cc4778065017a0084252901100fe019c7eb81e300d23fac02d8439087612c47e081cf058e3f6c7f882c90d46039416c80d31fce26bc10d848491df249c1e08962907702ec05c80ab00ca0044741809f1fb63f040df84b112191bde3b081910af11bc6051853380d6019480642258d0e0aea051c54102fe2164051806b00d2019c11284770a6615b42b5919f2256429c87780cf02da078c47e88ed0e6a1d5445c91c310b614e427988ef0b9223fc7ce877e8a6711dc218806b00ce007400892a1214e064409e813921de0d540dd80cf02da078c489910c844b00c40bf885901460084008892f0bda08940c8856d22ca115c9658eee844b216401880210022089449f9164844b21640bf80a3125e3f2c2f6883b00621504831872b0ad61474476877511fa1cd446c80cf00d601a4033918f214a449c23384630a661d5446088b90f52088c11282e705b2466437886f711f5418e018801d002204f409c872d06aa06ec3ba92cb019e019c852910903c6244a7e5c0310042004487489bd21b924be0188021002224bc8768fcb127f147422b893f08a53f2e0c890e0937b147422b8453032224fe350893e925f20ec497499b80620f66010801108ae0f64229492f819e019c00e8011232e45d4856851d0322078c4298139222206ec489c213058920ee0188021003a00440b2883b0a3a115c22981390e5223c635091d29077019c852816d21d105fe051891302fe3f2c4dd417f81462164489817f107601947fd817f105e4b8c42c483b80420044478851d107523c623b806b00ce4a84852819111e205b4981417f9226028c41789bf017a02e40358069125e11e48318fcb1376269439a87551176230444187a902fe4b342ee874b0caa1a9c36586ed137924be4cd892f21213f2e23389a49337028c41789bf00ca266c2ae9013014620bc4df899b0aba244c23b899b1f961d6a831c4772329244e051882f137e01ac489899b0aba4b9c8ce4913a0c62164051891311e201ac03390a702da43ba831c85920c620bc035806525c63fe2831c06b233a24be051882f137e21642b488f11227049c0968913079224ba42cc06b10b241aa7f4c7610ae53f2e45d86bf0a1d21663ef80a31f9641c4033904120ba2164478816d20a1216682b83a70542216482d4fcb8fbe11dc86c847900ca11cc033907120ba419c83787610bda414406792b31f9615b497c4fcb80d24164033904111da236447e84670a6614dc23187551172088c11282e705ca41cc831924f25ad20ee32d8456844b078c41d4223844a088c3d249b98eaa24763d288b891f305bc29788ec8fbf01947e5417f886217e4313861f1371028e03285e111f23f2c2f088f900d60194806882f123a05fc47c80a300ca0a6c7f3417f82fe20bc47c80650af63ff20bfc8f900ca3fec0c880a311f2019414d8fe8814723e441780a3123a17a443c87df02fe22f403290db0eb623f40c88fdea1b723e4417891d2123019480940a391f2028a49fc01d002204f409c88db8e5a474a31ec75b090218de3ee88c2814720bc03280a325d6404a051c065202a3fec417854125ca064480484150086) (q (ReplayFast.packedGroup 6 0x4400e908708aa186c31587d5210502962d581dc80e3019400480671fad016e03380e51dc5007603383d908ee4292004c00f014a007423b90e9022a003c00e8477014a01a4893800302d2016c00480708147169c293401d800600740b380a2803b0074299800f05da039c2bd42ed803a14cc08a82ed0ec223f2176c01d014a14cc2a0800f000603f403580690ea623b495785790a6a14dc2d085270eaa1c5438f88c1117219543d491c30d4e1dec47f86cb0dda23ea13ac6a10e5205162d191f6814b00742998541022a000c2188761014a059c47e863d0a6604543b0801d0af602940678003006a14cc08a8761003a059c47e88d90862150406f800f00b609d40a292af08be14dc3aa88bb110601cc32d87b111ee1e4c300861e84eb14cc08a8761003a15e2052c533022a1d8400e800305da10c42a080a504ea1202052c003001e045417680a4861b13c428442ed80ca05a47f142138e221dd2073c0e7105d05463d7877a815749ac138401d801e02ac03283551fe2045400182ed04260b6405180d303c6059406f80b900ca00740a88e7d25921fbc10881bb037a06c47ed415180ca028c0b29005074e078c06f805b11ba0544186821085db019405583551fe20454051840300ca0bb4802430d80ca00740dd81bd1eba3f6a176c3fd017602e467541518fde1fac96482b308c60542109c06900ca3faa055c00f000600d4299811502ca10ec05280cf05da0c34039847700d2449c01a80df017a02e43d887b325761ffc3e882130fda02ac899845f08c612bc25f85d7225e15fc247430d819e11dc01a805b00120a6c039807100b6002401a80df0f621ecc95d87d10fda02ac22f84bf0542454487d807f1ed100260f180cf01be0c3416c87b11c6e4aec95187ed08ce118c00442ed8536037c17680cf017a02e4034902b20520b143d892bb2546084c3f68e7d206a119c81885dd250a1e1c81b42ed8ec2033c01a80df039201cc3d987d125fd029623b803501be01a402d90e9219a0bb4813807901920a6c864821b014a0b1422f8f4285db0bb414d90c885db01a4866803500b6086c17684bf054243cc869807f08363d0c18640a5843601e406482c50f624aec9518f6902a21184052827082ff1d6c278817e887711dc05e80b9004200743e185990b4610ec2d285ed0366129487491972182464c29a858110e11f0e2b6847702ca1f0c150803500d2008400890d32296444c067845710a6186c87d87d5858a086c3d987bb04891f0e0b2856d0536034401a80730f624a8c95d80df00d2266c23b912721d2442416c87ed04361bde23382708a671bdc00787c308f211dc29991948def000c3e18169001e045437b88c90a6a1f52464c6f70f86000c0b480fd00ce0194417819511f91bde00787c308f211dc8ca800301fa02f405c802100221bdc23385350a6e469c3aa85d711863bdc3fc84570bca196c4dd46f780061f0c0b486f690b31fe42f547d5935a0eb447647c380064244007816b0a5e1bde07e806700ca1bda299c43b0bed0d561508115800603f48248114828b15b4476411586aa045406780d121a2051403592a1022a0324816826b0006019c84b80df00d244647bf803500ca08a414b90fd04364bf4176c02100221154055861b0faa1f0c122426b804200442608858822b000c01a807300ca000c07e8067032623643d892bb0f66003c01a806900b6437484b911905da078c06f815108be118c08a8796842707c429a8150822b09ac15940ab81560084008809f08a606ec477400f801e01ac877400f80d6019c46488df001e078c853400f8a66000c0b980cf006a01ac034806722d244ac853914f01be0c343d887b304264aec3e885e10fda045400785051fd24672477c5050229237e03582a122d1232600180b900d600740dd81bd0362431242cc51908a520ee39a87df8a721fc476b40cba6ee0c32046c1c90196023237bc19511d910ee01080110b4210ea314c5a311910a3e38f8526801f14b42a58551105e26fa001c00300ca3fec001800e814701947f1400f8fbe028c0c8828f000601947fd80a3001e16bc00185f3003a00442d085a50fbe064409c43d980ce01947eb41558b5e02f405c806700ca008400e876909163d1c9268535104e268a018cf4b0dd9000e0aa80030062028c035916920d63e8c0c8876107b21dd2239c3651055084e0b6821300e50f6600e80110a3604e42d2857c82ab000c0aa83d900d641aa1ecc0a30ec2064400787730b5e17cc2bd42758f9623f4460875a84db40f40b6904c81cf14d447640718542452a001c47701ce003c033826d000623b429a90a48007039c23b8067214a01c405181550ec211dc00784d901ce150403481f10a6a237c14d82a1224e44248a5821b000509b605180e708ee419c0c8815581ce4a92001c00308c24a1a073c0110042039c22a862901460194229851d08e6146441d40e787b2028c073851d0ded039e007885901460f640738535086215043b0815509021f2c460875b1359055605183d90ec2003c42c80e70a6a07c426c854100d20a840aa901d097e416482d906d00fe106c0014155895e039c0f882a104ea416a073c0672081000e16c80d100b6000c979816500de4bbc0738469001609b40aa4275819200cc034905900b609d482b485980d6216483548e9843609ba42cc06b00ca) (ReplayFast.packedGroup 6 0x15ec290469b8e521a6a9c3c73710454e1635592f0a70716c478691b4a70313b4290537f8b7e4bc29becf4f07e94de635886eca6ef00c41fa53758b7e1dea9b9c19d0b114db62db9240a6c3119c31b535d90d2206490b535b883e12aa9acc53926af20644345197a32e467c23b9014969f2d3c1e38d80a6ab10e48cb4e9d8b663a729a9c3d72681184e3a786130e494d462df85b31c094d3e29381270af50a0638f8715050219529a4c5bf1bfd4d1e8e78754a68b10e47aa53438b3613e42908ef7083e49ba99fc60326414cf634f8eaaa413482491a4f559eaa47ea99dc43d267348ac48fc91f11114cd6278933189de37ea04ac5ab01293a6621f8e98a65f043428549b9865e26e2996c43f1de54ca61e28d60a64b041c4fc52ffa5fe2222991c5b70ef54c8623385510eb223043ec863ea63b0cbc3a087a4a6371fe498cc5b70bc94c4e3a78380a6230f1455140a186520282987c7450d814c363998756a6171a9c37d442d885610b2984c04f013d4c1613f8654a60713bc57152ff8fca143a7b1cef31ec54bf61e48b12a5f70f1457552f995320f1c5c452ef8b6e2f1a975c43f2405434e8698c02a5cf096416652e589e213bc6fa490587920f0448252e38aa21d5296fd36101754b66104820514e54b5e38d8774a59b021c8dd85210a46107c090802ea19316fc2c250c5a19243127a1cf4315d14b2e2b1856914e54aee06083f8a55f08244ec4ed99db2179a74ec5b71be9225e3988e9c9007225c40191faa54b03b409b52a1878233e2942c1f707ed40ae1e0902aa50300ac00c813ca4ef0efc5bc526b813a499e2ac8ec30eb549661df8b7ea03f2dec1df8b90a02f405c1e0901ea49b0f046515225878a481e1e08ca0a3e70f0467951b78fb63a6a8ccc3c51a7d45b61e28d56a2c70f146b95151865e0d3a897c23d1fcd444e0869244a2230c74169510d8e7a0f5c3be51098b7e2f1287dc6fd0ea93b0e2d588bb0d7e3b0a54fc3c3153d003e3018733001d43ce3a586070ca943b63f288888dc31ccc37090b0a1c32a941e38b949f3b3e7446950db8d62493a86cc1f501e606ca869c3d716d14346382850aa19b10c431750c987920f1457850c595560f1c5cd5073a0e63f52860c3c9162142b62a38bcaa12322ec3ab506791761d6a7e5c4310a193b7e8338fca923b247476f508b912a421e45186ec9ebb0c647ae50838e721ac43bd506b87922d426f4d06b1bd141ce1e483c515dd41ae3588de0a0cf0f241e28af29bc71aac35b8de2a0c7043c08689dea0b71aac35b8bf89d3313c474c92250a11416677988baa0af015c22b504987922ac281bc86510e940d627186faa063490c287502b878a32b229bc5590a1d066629b819881774d945cb401f803e02ec15d5029863e0b4a80fc3c51939405e5ba83bf171540462f592070eb53fe63548de6919b23343ac4ff788ce18fa7f6c6ab02293fa621e920491f324a447c4fe786320b4a76bc7e50e6a3b5a7f0c6ab249d3f6e2fe87b49fab2aa41e38b989fa71f6c46a877c9f972ab41e38b9c9f831134132c2650c5d3e7645e83f49eb71ac47ad4f7d87922c8a7b1c8bb24693d8621e8f569ebb096416948fd924e23f27a1c20714653cbe5c983c715453b8e77183c9078a2b82771ca9b078e2e2a76fcaa7078e2e5a741c20f138d0bce11882f3057533ae1e08ce2937f2e0c1e18aa8937b02bc05682bb005206c24ddc7450d7926be1e089ca935b0c6c16949a593360f244d1c3c115a1266e5bd899987862a824cbc93f12c70f041e48aca927f2a6c1e18b74925f2fe435b8c0692530f241e08ad6924f0f141e483c1158d24761e283c915d9244e17b86e4921b1cc439b8b6e91ff2df41e18aa291fb23dc47dc3c7077e2a5247ccb8107862a9a47bca9707862dc2477c5a524cd20f6066883c8c6f1ce431b48ed9f2e3df2174c1ef05d10f6639a83d8811f00f4047484d8b3a46da416c0371ec118e60b9884c8757034c41640e783f2039a046c03b011905562d592e8817b0eac80d40b987ae48ca032c0b900ca01ac2e28769017a1d940aa85df0c71237e34a8ede81f307e407c48dd824a47ca46ccf9f094e13e420f8526919313a4438c2f70189214e1e6840e905f0f141e089608de71d8c20786a70de51fbe3e887ed8f5647023eac319081d1f460868fa48f871bd4180841088b715ac35d407980fe01e435186990d4a24cc49d89290872116c75247af87ce1e6a370cea30eb11b7e37a8f4b0eb518f639183808a6f058445a819a8a67138c17b86870dc5123e27481ff0f0e176a231c3c1077e278a22fcf2f077e0f0c570443b877e0f0c57143d98a8e13bc29e4355939e15744ee42ed8b42148a045c73f0e6a1cec73740338066022a07cc0f924ed09ae10d82e504dd011606a804482a313e42c841158e620542064c64b24f5022e064808b00e5039e270858d0bb50396079931a81971a5c30a849b0d1101c62d28ebc80d307ec1fc40678dbe030c370405b8f761ff2010c5490a9e15546ea401d80960c4a008c7330bf649643ab400f923a1d5a004c63b2501000e033800f0012000c1ec84792155000e004800300ce41f2001c06700120454007800300d201c401a8173002212bc00e9087203e0a8404680cb21150076008802104d60072010c47700b6019c032848b25fa0072008c173019e00d403380690042))) (q (ReplayFast.packedGroup 6 0x385a032c06503b20774041928301da4c9c02a807720ff107c01750538ac6157466450438956182c20f862e9f9b41fc8298fcd02da410a861c32105a541fe8348fd902e641fa834c16702d23f923ced0eb20164534834879d218553c619082cd29df103c9ddc2f505754a0e01680290ed2492c94180c11e8f3d1c03b4e77870239dc1be514f8ac64eea374c2fd0dd1452e68e83cf19313fc67f8914b08ee453aa1fc59f0a0206b4a1f94ed866e1652a1fc59f293a164425381ad045d4cc6a1f93311b9953ae0d58590a9d340d47cf482ba1323ff48a0911b1056437a7c5c7311f1648d2a6ac74f29b61c92a55d4ab29a9539e67e94e58b6e338aa71c41d29b9439e2b190e681eb0e0407a8724a9c302bc05683f6a9bf047c01754dd86760cf401754d7888e535aa6dc33f068200baa6cc6ff0a11535e09994cca9ab32b41ed8c34a9a716dc6fd54d1995e0f045ce54cf9aa616c46af54cda17a0d7419d802ea997345435b8d0ea993142418684ef1be5531e099835ea98b06ac0eb5481a8e25202a61c4f30b7e48eaa60c5a9237600bc09085229f3b16bc7ce54bf813a241aa5ec12506bd52ee1e883d718214f0e9e18c58a973156460754b7a77e35042ab8d68a77f15749df54b5877e33caa59c9eb0b7e27a2a58c3cf144d297e52f8a6d0b7e29829efc55727bd52be53885b114d552b664e83db184952ae1eb83d1183d52a666a83bf1a85529e2cf81ab0b2952963a4949ea947169444740ef81de03c439254478e62511aa50c5a903b9527e1a0837c9d0316ac740549d8b3e163aa4dc331065e3052a4cc76122c9525e2d99230a92b024c0ec5493818a024c47754918a02164270ac7331c29523e5ac83db16e13e767ce92f0a91b1a64a45c767291316943ba548781260c7c1675481a9023502a38d4710a8e51c42b08a2ca90b13fc25354838aaa2962a38cd330aaa28aaa37d4710abe51baa40cd510a9228eaa3fc55117954f061eb93c0a8fb15a44f354798aba51e2a3dc55d0ad22932a26c023289951e66e0855514ad51de2ae85511b8151d62a88d32a8e715142af89e8a8e337142a98a5aa8df1514534546d986228dc0a48d4ca8d713cc4dc54698bfa478aa33c7310e6a3872a32c7310e6e325aa31cf0503ad518615484830cf5517e05780ad07f1517620e846ea8b717f433b54598912365a90ac5bf2429515e9db87549bf313c42778df8a8ab0e6c768545382924262a28d42b06ad513e27884ef1a8948562799214a84b10fca12544d802604f49ce4ff78d523fda843c883210d512ea098356a89315e42f854478e761cf4634544587521042796d2751e59510e2e68762a147052485154418fca480aa1fc4f109e63712a1ec5a90a4550ee2a68dbca873184c017538188624e02a1bc5511c0d50d62d78762a867110c29354319f3a4e12469c6a70d81233639888cc912f4d0444b88d29f7f3efc45c4e9f8a9a3a7aa17c7350e6e3172a16c57b0a4550ae126825b005d50a61d38ed0a84f1cd439b8c609ed30f145b2495b9ed2086c4ad4803900650324dcc737137150963a1894ca73322ec9cc51cf8eaa473c7c6541591061afc7c694150a15508e21c8010a8431d0c19787069d5b3ab425953f78e864fda7b9cf731141507e4dd94090bad50760a4855308ce42a2a0dc19d03ad3b6e2ab8edaa8331f744444f259e4a1dfa9fec02927f9505e2a192ea9b1f10f46c74f6b8a9e3dac8da541581fa08f41ae5413850e0e02a08c19d0b0d188e2188622a81f16cc2db8df894bf16cc2db8a5e9fa73f4ca06c5fd0cf1476e8ed9086a8170bdc9135409a44e13a44dd486b90d619da281c02d0a05501e28690ed23f5501644487dd0901500e07e850ea803210422a45e78b62179a9aec4f30b624d749b853ffa1da189299cc43f26714ff60eb81d927f7013409e53f98e7e4fde277894ca7731cd49dc53a7a74e16529fac5750d754fce2d7853a9d3f1cd474f4fcb89e20d7431780fd1f954fc606182f70bae1d8a9f7c0f502bd4fb63a586f8a7d74d5c8da439d873a3c629f4c4e11f3d4f9e8df8c80a7cb1aac9be53e3890610c426253e18a8a157c53053df8a9615945265231886e155c918830ca7bb16dc84153db89e616c490b53d988620c329ebc6ab22194f5624490b08f8b1f1445053d38162177219bc4e1094d0cd621b920485570cdc19a82ab02253eb60868faca7a313c42448557086e142425987d310ad4f3e21b830ca79b1aac37653cb802e00b422953c9888a18ba7a8cf510ead4f1e6a083c5177d4f1630186b70cf14f0e2ab8c7ea7831aac8e353bf8ac634da9ded3bd17d2155c5df53bd8ac615745da53bb8aba313a9dcc6030d524c826eacdd50aae158c9dc40219baa155c2b18a5b004237126eacdd50aba4eea6eacdbb0aa237529ddc5451c094ee62a58dc4a76f1cc439b8733191d4ed60ae837aa7671834127862e9e1b4dc42d88f0ca7633e7c9d7c4e109c64c3a9d6c6030d5219e29d5c7370e6a2d7a9d3c4e10bb94e962b2854b13d14e8e24491a4a7434e845ef85b117a14e862db85b317854e7e9cf89ed0aaa2f1214ac40d052a103a9cfc5670a9a27a2873c5690aa229822f1d1870bc6439a9cec0830102076a9cdc60d04754e663ac93978e6e1cd4613534f8b524d3c290539589124e0a9c9c7350e6e317a9c8c4e90df14e3e06185d6a713) (q (ReplayFast.packedGroup 6 0x12ac8c9423184620a06acd89ec84634bdc27c8a6d0e3e13b4521865b14e623cc0019389026a04cc8dd89d3046229dc24482810d4e516c44d87f52392068450d42818cb629cc38f823114ee17f44e98a6d14c213b43a586f90d8207fc2d785d709ca0a0450187431162286a118c74b0da21be436081ff0bae1394270865504621a429c4d3890e461dcc294835d00ae09448dd538989fa13ec391871f0e961d94a158512a5ef198453d93890862439c32d8a730d324bdc53b4891802e22429c4c7730a42196c5399389148610e4a4c53898ee64e22acec0d10589566e1e08a1aab331b443d755978b4e11242904f63886e3d8aacac4e909c23a22ac9c47d2a520c32ac8c5ab0b4a167c6cd508183d207840f69080ab1f03440698fe2a5bb1cac3b492dcab1b16cc978558b8e6a16c490555899e8e107c03b5587a45615749a3558580aa1482911d20309de488a7d7c4f31f5d560e3558678914f1ff495e87bb1022229aac0c5a90a4d55fe1c489b0a41b1ac439c920c8d871b0c744557d9afa329c1ed8c2eaaf7019c37184e90d7955e617b82ba87730ee46695577aa2a1af2abac5a70a514b1e382853c9e973d2c37a4215842a204e3e088129fe74b1c0bc816d21313f467e8817902da42327e8cfd102de3fcaab9c72b1e2555c60138454aadf03bc09b42b98daa0ae434541b38afe06caab6c1b12acf0054ab3556b83f206c2ab4c1fd02c1559e0158454aacb00b401583431081445688a836522ad558e34c94a2aac32cd44eb820f15d5557e4f689e90b6e27e20fac5e3230903ce07981f4a3fb011c8fe555d808e04f2aadc16102be02b400a8312aab316dcaac820f04122742aacca2d040e2b8a4efc9df1ad628f41038af293bf277c59e820514f9277e107820913bd0cde20f8336aaaf13742f2552f8d2a54baaaac05f00c20daaaa9c2b1054d554634f82ccaa9f1274746554d8b3217242c8554b950e377c2b68e468ef71acc2dd877a8fa31afc3e8554986021bd2aa3c12d06bd551676b9202912f153444b5543a9ba00bc08d8358aa8316bc2c7553f87ce1032a9ec7690b3e223aa9dc1331ded3cfe3968f3ea53f170c0d3929f10dd54e63588fb4aa6f1d9c34b888ea6d310e459cc6ed208a187a1dbcae726d20edc59d866916722cd418c83a9081654d61e694559eb60f861f088d4876f4da459a83b70d3e2ce4a06c6b100624c329b4c65f076e2ce43308b3b07ea23043d48699279a2cda7e0d0350d8e1a221f2c3e50811268e3ec88d4922b12f43aa43e18d6253d21dbcae707c2230445c87a923860edc33083a9166a19a459c86b11eb63f0437743b795a224545998b3b076e471c332936916710ede48a8b3315ce0f6c55c83b713454da6358865b16690ede12e83b69f830f347e0534d8946163a48acae726d22ce459d873107c222e440d91c3118224540018319281a3f9c1669455166e0adc568934d238e3d6c1e086a7166a2a843078e8907363c5c4d8835f065a1c5c19e8ab9009a0d9c0178269084a19529a6cae7079a0f6c9a68ab8a9eb1ea437654558d564df2a06c25513454da6a2a89a393462a82452c6a726790f861f08b3907ea2cec33083a90cce2cd459985fb0d624da418082a30dde228c4528883103e187c31b84771ff54da61fa944516750f8633483f516750e1e1c39238876f0e1c4d84227876e089c1f09368a6fb17f43e487db281a1882969c6ab29ea103c180937ca1171da49694677a11619daa99c05720fd3bc62a38ef1246954c644186bf0c4a0d3428649138d0e244aa97c6090d1554b6362868a82a3166c0a8552b8ade4792a94c6bf10711e9e39d87a726814ae684d92b91ffd549e24186889d7316a475c4fbf9f7e0b8a7a5cf4b0ead547639087130701544619687a4a81b503411e82a905994b3e04f82d28a271cac392851306b93bc677888ba9f830c04205428f8d460a3c31743e384720aea135c21b07c609aa740c09d1d011a6e3b2869a9ecf1a947e04ee58d423b9247dc3c511f5023e066808e909b1a5c42641ad8b3e06b24abc74907325472264c05f259d131e2648773098d01ee03d8f66833f0c7c0cf48ef8eca256460d83c3077e0f0455f8c3116d216948fc8ee10b9e17344778957058e0fa420749598b3254424abc95912ae306c1e19493157d549602a92010271548e3a286c105fa26eaa90cc1b07822da236ec74b0dba1be2a8fc7452a3b15c435d551b8b9e17ca75ec7651d7954662b682ec9d7f1b3475f5517957e0f1c6184495892a163aa8ac3eb07d20312a89cb6907922afaa88c5c90be537462ae85631ba1543e2d99232a053024c814550d80a201540ea46e5815e02c4372550b817e03043724e8f81063a3a266c081010e1332a84c1570701541e38a871701f554167828192aa071c84389837eaa030f444fd54ff83fe0fda9e1d3bd078a52da8a7d14f2785535e22794d6a9fb13e427e924a9e9307740ec80ed1e9153e602a813ca9a70d04925514ba6a2534c7134e15a2963622045c08b1c2951d65da830d17a50c4616882d306220aea962c1dd03b2047ca7c4f3f86723cfa81dc55d28e93f1e81d8fdf258a3f1aa7dc44709f6149aa7cc083005d41fe043907ea9230f3c5b741ad835a52429b1c77526c60762a7bc5dd0b2553d61e691c683eb07d40ae54f383ea03cc0ad545983ee492a875cdfb28b2) (ReplayFast.packedGroup 6 0xefcb1283f511761afc0a580a7187a1c5c15783db18be1a042df85c314e635841ce83c117c1170e38487110d461dd42cf9591066a3722157d62507ea22ec35f814b014e332467a83352c5a32da0a5c0a70cb637fa089c3c11789029e3979091187a58940dd872f104a1afc86487ef06660f6c2e1854709de317c91a8f8b119a493c3da88b9029a052c2df85fd0c02206c1b382e7078257b4778844102261f3c98a80a7055e069c1de45c3987a58943f790c9104a1cbc38b87111e2a3b2c61e962507b60ccc0dd872f0aba298491a8f8b119a493c45c8147028613742e1881b253e21bc1b383bd260e088416f9587055d3c5619986bf09e21ed42fe8e010d323b2c2ae8a61061a444c21f8bc511b6364a765c3bf0782351c1ce8bc48fdf589461e90c90d7e1d1c3f78ecb1e2a37cc6ea843d06193c5635f8ecb0a8e1afc62788672c4a13bc6738cb70b7e0c342c2843109063a02765cc3d0e2e3364627854709de32dcb158cf90bfa26e478a8b7a8fdf589461e90c90d7e1fbc66c8c4f0e5e32dcb15958719f11fbe39787170fde29846f99113248a3b2c5e247efac4a157491a8c3d0e961c5c9a285bf14be1fbc5e986bf2bda3b2e07e8ecaa68b13bc45c885b0e5e14ec0a48a1aa19336ec6648c5f14a231b41e08bb498db1c5c78a4c5f87b60ccc0a485551f15313e2a392ea987b1d3c32d8c772c4a0fd445d88670d7e317c3979345189e151c9758c3d18da561c63d4c6d8e9e313c34c962921924f6463650c98d321d3c62f8c4f09de58a48648e80a68b1d3c32d8c770e5e1c4447986990d4a31ec9a28c3cac5b16ac35182138e12084a864cc6d09064322b15c6972c531d2c38a954f1dba06acb14562780da1202a31d463032558963a5962517d6589c70385510e5e1c5c3ac88bb0d7e3ba407e81332bda375ab14d5950bb9589e3a58e070aa21d3c64091bf0e96391cb138e070aa222ec3a58e071bae13bcb14843d1c8d58a635f85091bad589e3a58e072c5222ec4419626ac53154417156278e961c5438b962317d604cc1ae823d2b0210c431256258e96588e1e08cfeac4312744c9426184c204d41ae54bf8d4a52fa507c4bf26b527f64fe8a0f07ae0f6c50851ff898e1a948ff859d099d587e028907eac3b019c37384e30d1d49e634b8e88829f053c93c82c4ac37192c7ac56199d2e1022b0bc23306ea0a0ab0ac6090c5d584e32585d901921b8c33584290d2a18bab08c18b02b9583e34c82d2844b0bdc112560d8f061a14392560b80320c4ab04c1e505b60aca7a0c8411e81002e005826e8c9306e420181e5042919163248644ac0f024c0ee56059d7e1beaa68d19508ee404a4e9c55d0ad2158c52849cf939e274c2ac89dc9e6b53441df8f34aafb15842b38dce9a231a7c18e95c8991f55f468883cf191d580e6458d75079e3422a58d4b1185a0f6c65254b187ae0f4460b507baafa0f5c1e88c18941f27f4a588a3c93fb27f45074fdfa1be3f7c0b8907a9c2b52ac70a503998560f6c651417782e205dc0bc9038938b033c4e25601a0c62972a75c59f29d534d669a8d1f1f5e34caaffc5ab0989118e2318a11078a27825a5c5cd16953bfe02887290e563bfaad0c0512b41540620f8456a64b275c586810d154927f6a8089fca0c7418c9928aacabfb0f441eb8c14abf70f6c95b55f998b633541e78d42abef339463583cf1aa557d6a15835aabe715c42ea55f1802e00b422b55ef826616a49ce55ed89de151c28555eb89e2041c28555e9871248e27b7c081010a3dba405c0810106202aaf3c5a523ed57963518f5c80373e5c00d8081004e008c0098025027204f42cf92c484170204042820a90d712244358584a9ef02dc0598087010653da8e9c6a523a557761d38f1aa1af435c0b6908e9f2b134c7ca4991abba2642af1c0a900260c4aaf0c5990b29577e05a80b307ed57761df8974918b02dc05a8087010a2312aedc51d08ad576626f84caabaf00b401583428c4713b438086232b013e8612a94bc803f0b44169801f1f4155ae39a95d29d1b00ac27f8e8d2ad6163aaeacaef15e63d6c57555d3a68e47ea88bc4cf099610c42419116aba3049c77355cf8d463bba44fc085010e227a132c6a3089e0992ae6c2d12b97035c04f55c984aa0b32ae3c43f23f557161468654ab87120ca2d55bdab7a2efaae0c27f0cd556fe32a866aab7b10fc5d755bb81a23dc2adcc8830c4956de1d98586ab6b0f0450b55b3878a28aa93ad2750c3d56c61db8b3cab5f11ec7cc55ad843656ae16c8270a6534ca45f055a985060a9aad3c7270e563752ad2c195054a065aad1c3c120a55686394872b1089567e589810d155552be1e28c34a9332f3c0868a68a7132a2c0868bfa949b27a44e8810f1499297e52f94af14f93d4634c860f0d1529b630186a91ea10a061d48ea0846308c4536828114614bde1e089ec85030e6c1404e2b86024df2479c72b1c5508c6118866114f522c61f7815c846308c44588a770da21d2c479800314da28c436086f92b2a5454192c325082129b61df8a1a94870df41c081fb01ea0572458c65b14e617f4118876514360f0c1e083bf13a627b4518872d2a7e47dc46d8a030b52167c521873706662944536843f09e249d48fd42318d4a196c11886611161464e7798ece916329ec5398a4314a210fc228855d0afa465244dc66d0912)))) (q (q (ReplayFast.packedGroup 6 0x187a3f6c1070fda57b2871c5a30be5435e86b866928fe300286bc6691802435c45d88830cca197c5f78bf70bf6187c21e8bbb17963ccc2a086691802435c45c885b0b5e179c5ec84f32476197c5fb463f8bf618fa7b1c55d1ec5435e1718bcaa13b1a8c18c92e69cd7043c2874e699cd239ac35b8e709cd31aac3588e689cdf39bc73a86a91ce53fd686b8ff4a003438c84e816d2001229e10d80cd007a229a9c2c1e703ca233273dce7b0b254dc64b480c50ba655da4b4c5d112d14d5e34c8e8891631d341be88b107014d1e6e3856114d5268e2fd9083134618da843c6ab210e47ea995c68f0d124c9617b86e69ee73dcc37653178d6221ba6ddc55128f529469ef93e114a2154c6dd525d8b4e1482920c51d151d01f603e9316a4730154aed52178862365c22491fb1c1d4566aeb8df6a0ab1ac47ad89a30c8140de9c689ba93630a9c17cc2f905050e361c689b09f2b0d5c38b86ba817b1d1405e4f5d8d2a585279fc3330f69354e2a682e290e7000c6a988730f0e07fc17e83fb071e0c926d2cc0507823462439c2fd03fe21ca6a9c78703fe22b404181d91f0e167c9954c499c7e186490d8017026d2cc63a585cd0db61b02592c06b29c506c60d881b703f2163a547c0552502115a53ecdf723e929c69928a71020e043c4f84a7194aa04145dc446989b214d42344a4b8e961af23cfc79f0d7927060ec804d03ad26de03f8f94936b017416c925c903f0e842d0812d0a461c8c27d84fd2be920661d18f168bd30ce479f94388bcf1a7c96e439f9d8a098c0a5438784c653320e0c04d013d06860e081a11c3e0684592851b0ade0e1c2c485e6870f29ac1c3839f0bcf0f245e8439f873e0d641af833d02be0a747e34387878e354a0d0c1c1164a146c2d3859b0b4215042ea81a11b4236dc6d284f30ade16c45258207070e312490b881910f2179a1c3cda51496081c2c48bb1020a41520d0c38703822c942cd851b0b4215042f489b502ca15ec0d0881f18ea05241e48bdf136e0e7c1e38d5e936f0d6484b833d02bd207e2c483c917bd16261c692388343122427989b70b62392440f8589034233fa434cdf708dd207e39f860310d2207c7fb86691ca126de2798faf10d2219c40c88772476490472449b58a8221944da856f1c8239bc24485b109e64fac91d49b594e2297c54684f31f5e4d5c91d45e9870e07042cd85a10a8217a443289b50ade19645388a5f150e10e43f749b5a72a3902432ce530ade29f22f4c1650cc215ea1c3c1c1164a166c2d085411c9a38ec739856f151e386410385b10bd221dc43393710342345a0e0c1c10b3638ec2d08e4d0a82562c70c41c1964a07042d383870912166c43241c183822c92432c3c319e507060e085a7070f0f0c66141c18b36146c2a0838703823bec717859b136a26dc1e4884b17bd211e1e48bea870f16841c384b3096e10e404488471c8d212e13185c2908f16844e080030ee609647ae85c31ad60f145f54387909622f41e383c91ad62fac1c393e6838315040e084b7108e1bfc3aa88c3039a2162423c1cd038e17ac81b91c88383212c42387d3117a219443d87550bd6070437f91c8964b2d442d38b050b422cf42cd8b31091215045924efb887217f48ac91e2964b4e0c59245c38ee6170c77d835ca68b277c86f5307a976309a97bd14b1ca54bb634b92eca53f1c2438891e6a45f4d1c31251f3874252f2888c883102e48bc31050c98d3e095c8884f0b8d8a1be245bc7671e151b2636488b6a12353741ae4ff3887e187a1c5c44b01450d6e19c838b02520d6a0bdc75b02f61f844614ead9d5a3f7e39887351bf93dae12a957e9e2b1a941694ecb9d963282778c3c7077e2b3a765c3c315c93ab675687351a8a1cd439b8c5d07ce103439a8737071e3172756c735077e335a71fc02b003204da70ece1d020e04345544e1d962204145de4dc98b623daa636d62317d5044e0898cd8987b16c470e4b39a3e62f7a530ce25281e38fa437c5fb16711fbe2448ead1f5d19c67f98fde8b87111c227851f29990e7619e811f1dd10ae635486ec855f1d9499b83f682971a8c31740a7814e1d1c38b8715029633642d483c1178a04cc2918ecb0af5052e0a582af1436155461e8149014e1d3c3a387150b5215ec291836f21550abe0a580a70b5258943a387151d72049c9a78541086248d446087a9055e0e742d781ad0b1e53ac15c8cf92ad633d433293cd19f50ae638a8747014e4d3c20f81270b5258ac25082b9096b115402881dc857332dc24196250e2a029c75c8541246a23043d487cb117620043a3934f086225b400187130cca113c34a8cfb20fe0ae437a8481096a0314180806d0112036a1ced625014e16a40a581270e2a3ae42a082af246a22e48e188bb10021d1c9a784310e26045435381dd011201441ce8cf92c5632dc2e188df0c03120c25a45c388aa128c298c6990d110e769c28cfb0cca55ac67a42afa46a22ec4338ce709e616fca0881d68297029c61e96250e961c541ed8c5f02960abc75c8541119a16fc63683c117a50abe1ed85a914be23342a0852302664bda0a5cc3d2c4a0f6c053871502960abc466414b814e1c540a582af8a823ae4a9d83c1273d052e05385af02a20674b128c3d07b60ccc3978631246a3e2492788bb117214c441287b510360ef41b386711051029e053865b19ea) (q (ReplayFast.packedGroup 6 0x1b04418919323ce37f462e8dfb1bea1cf4ae951e78b6e38bcab58e40a327388497b8df32ad6388a15ec5a70a3a0af28c7c545263506862d481a09d1b1cec991449989323a324e2c1e313893f063498fc0a02300a48084ec3817e3b0a87dc4d325c12eee3858bbaa1b7168c94f508b8d4a422a86cc5a728653e861d08fa0a1af06048fe4d598d3a3562869c7672ac5430e19095509227138c48950ad8d2654b2045c753011541b634f90c29d83166c76046c38d261b0a834c69f29e103d61a080f486231a7c18850598e6a4c82820c56d1e65404600a943ea01b049ca504f078e764852761c3e927e139f62d492cc82d705ac834408b8e62022a601cdbb28dd30062cf94c48c270cfc30948718d121a3c273887086f300ac0af837506f237da5ffc5a30bed002e96492bd001639f225fc051083e12fc22a4befa8b203b4b034be583ee3d1231ec7150c792f2e5e58bd9a9a211e423a9008979746748c7847b20192eee38987210e3221a25d5cbab040e083c5764baba55e28da5c0c43f0ab2464a45ec5630bca21dc43c8883117a2a9e87d91e28b0b161424195fe93e71014808493d8ed24aa249cd0590eb507162778ec28177071405d4937a83246c2455c8570d4e53d243ac5fb282e43b47f9483f8b6e4ada403c69f11e517061e78ef8838b07145f28bcb0b8215342a78c01107e27ca2e0c8071806170460081c517ca2f2c430c5b70e76208a2e0c80718062f2c4308bff038a2f942db85e510ea470c9ee85c0907f2f2c4038c03038a2f942db8861107e2ffa403c1c517ca2f2c45585b117b224dc60085af1376201c47c48ab838a2f9449c85e510f61ea44554939926e30043a28bcb038a2f942a0854f1e0e27ca455c937180221845ff86f506025112403c765126e30042cf888f038a2f944308bff154e2eac3a28bcb127224f42a586a317de10e445586ed0dea1a9c18086c10b5e17442f2951510f2024c403962701b522ae21c81c517ca228c455880123ae1fe42598bbb0bca120c27c9540954f24dc60087270eca4f848e98aa696d305240bd493b829242aa49bd0410f5e2da45e58735038a2f942a6886117fe0ff449b893b0eaa230445c88c30f52206c3fc86ed0dea17942f5955705ba034c2d785b905661d8c3f593e717020f0c108504197961cd40e28be50a9a21845ff86a728213d861ed90da93471cac2d391e68d971b2c3d742e3a6960b8a430c7bd11f22f2c0e2869f06422f9449c893d10c22f643b4859f0eea1c3438489a30b5e16dca4e8c03206a55dc3609029290e3d3e11595789347071434f953d1802179c5dd8bcb13462f92430c3cd179621840e2869f17ca16c499e86a727be07145f2924f1346300c5dd8e378eca23ca5fbd1e3087250124d1c7350ab2482a430c1c50a962f9241fc1c517ca20fc46b93dd17ee41b432c856f17de3b6c5dd483f838a2f942a5883e8607158c90441c59796071460083030b5e38dc7b089a3180617245ec84f320822fdc39f84670cce2fbc2fd90ad13e6154c7a7929724762da41968861072e1f641c082690c8542b61d6951e9e9f2fdc39f84f3038a300418185af0292154c7a7853b0ad621748eb8bbaa08307143308c00934707146008661038a300418185af21ae268c5ff4f61838a300418185af21ae2ffc3a287471806268e5fb84671346199c5f74f4f97ee0c0c5e58e371152507277cc3331f4d3b5e9738fe89c6f23e42d2830303fa3b5c71b81c5247a300276bc5a5038a3004181857101e64e3407581d69c6f3c1445a81d6914349b445a85228b8f15b475c41c591f20c0c2d785c7180617245ec8bcb09e61cd43ab88bb10ce161c0ce81c5177616842e685cf127224f405d819f081e07640499514838b0c0c2e38c030b922f645e584f30e6a16bc2a3875911761afc4338fa90b0e071455385a511412e5e35288f28b973d3c3ab45c7860616bc49c893d07ea1a0445d83cd10ce2e041e88b97081e0ecc2e3819f0b9638da2e3c3030b5e171c71bcbcb245a2f62450c4f11f52161c07e941a8f8710c4a014303a1ae2ffc76b8c0327b215043e18c01246a23043d486f506024d945cb830313e62f2c208838f16d2317c5c047c381762f2c76b8e3721ae2ffc601873b1142470c3e1877d079a0a0271bd0d717fe3b5c60186ed0f871ac42e0c66117ed0c0e5e58ed721b21f0c5cb90d318061cec86b8bff1ee61ac45fb8303180215c43a38ef88607435c5ff8ed7180643643e18b9721a61cec7b986b117ee1ad43598165126e24ec8568681118217043e587a90dea0c0c979865b1c6e2fbc2a890410ada2eec7b0843d058a1202820d0410be11f0e76b8c030e7641042f885410ae230043aa88c10f520e9c86b87c317fd436686b8bff12ae300485688c10f524d945cb83910f8542b676b8c030e764b8a820d0412bba2e5a838c55d279d41b63a38f06a08316941e38aa69daf4f642a085f30b4216942d1859917762a9c5d58bd91dae27cc0838fa90d7e22ec85690409daf15042b88c0117963b5c19a504197b22a9c5dd89f30276041c838906d20a216041029047172e43648f8904116d205245e5541180621d529f3cbcb079a3e9c1998b80a7b34f642f853b18aaa514a856c5a1177616642d193b11f3e30045988bf7215a48fa9f0c3c317014f7e3348c00a7b3169447c50d791f2435c8fc52e7a1da) (ReplayFast.packedGroup 6 0x222e44589ff141a151c50049ff8a921584634488b93fe312c2aa8c588f1f037c445878e9c8307540ee859f28b138ee1f8915a9c5300d4067817300e5389e14e835e9c4b39a47374e238e4613ec27e942b1d7514b621f92ff1fe514ae295852d213d386635284ce9c0f1514902952908f9380612c814a9be717ec8f14d9b856e08ea36ec3ed0db9366653e86549b27565c38f8ee49b23152c27985b1252d33ce67985650abe2ed2679c9ed0aae279a673c6d11d113396009957099af138c2524c7582de3f0a635c081059531768319601162a04145e0484980ae21220d1caa703452eae1258257005d085e06983051026085a553caa715e60f6c55849bf975626fc4f04bab820a041c5ba49dd93ba567c0838105177d277652d89dd021e27da59cc3d707a22d5a562d491170d2a9e1e883cf158929de107820515a126fe4df8acb021a272a4dfc10f020a285246bcd71077e341244dc1f70f3d20c614682f305951fc61e48ade8fdf2eac6b28b37040a29da3efc045054d195e326828305f654ba29cd2650b1d12f6a589602846f32941e38ad284671c5c387871d0e460f8a0d0c9bf07820f2456c411383621652035c56d0ca647d4272806b06760cfc39080c9046e1a4411981a10fe215bc25e8c6d0a8215b432991f509ca3b04035833b067e1c8406482370d2208cc0d087f10ade12f4089939308ba48d445c885b0a722f4c1e08ce68a7313cc2df8538897b11bc32991f509ca3b042a0845d097a484432b87df02561d5445c91c30fde31746328c6b187616cc9d147ef9d821fbc41883db19ae337c2d993a3196520c63bf950f0efa298435588308fdf2f441e08ce48fbf1cd43ef87551172230c8e1885b0ff21fbc59c85b7268214fc1b291328fdf4c6463a44bd8ca647d42728ec108de032422e84bd0e6a1f7c3aa88b923861fbc44d8c750b6e3fb432f8c709137470c44d8cf30b6e4d4c7f68ca1267a33ba44dd1c310ba0f045ef485d87b64d023f7c8311c7631bc67683db246512f609587ef09791fc638b86c08fdf1c8c3f78bc70782336a3f7d5d308624d3c33ac6750f132ddc1e18a9c8ceb0f241e08acc897b02ec15ec3c119bd068632980c908de47d4272806b067608dc19f87211d82005c34881a108ba15042b7865b097a0cb415e84550f121fbc6cb8c470e8619d23f7d3a3113616c421c8e0e8f13385c6d88e5d0b624d5215ec653019211bc8fa84e500d60cec11b833f0e423b0434881a108ba15042b784bd0e4612bc2d382bd0a4e10c423e88390f96220c43d85e50b62485c70b44bd8ade3b04678830387822f720d0c56f0ada389c7258e0518fe13cc3a181a10cb639120d0c56d0ade0cb439185fd0f6e1f2430f91e30862368c15e80a280d7194c06487210a6201aa095c7370e6231aa035c7890ada15bc03591f5016e047409581650fde12f439a85410606139406180c9065a117471187890ada15bc03591f5016e047409581650fde12f427987350a820c0c237832d0e46141422e87f10342149c218885d2a9621962fe927490bb1c8c22e8657242a39423f8c4f30e6a16fc29c885d0fe2219c3da88d725e219bc8d944bd8a820c0c237872308ba12f4703873110ca37fc32b92151c052196ae984310872028c6c944bda3ea02dc2a0872308ba01ac25e87370e6231ac0d094db0a4e0e2c22784311b322a9c70844bd8a821c8c22e88230b6612f2181c8651c0238642d9830290cb117439a84f30fbe366c72647ef8a8211743f78e171c9639cc27985b10e764a2c29c47ef8ca647d42728ec1016e1504196845d00d637cc27987ef25ee219439d8d910a72368c42e92111fb639123f7c06b0ca647d405b84e51be6030c06485411c4a1c8c39d8c990342536c293838b08621fbc6db4e25865a1174711c2bb0ce937ce76087231be60e2ca6e8ce307822f3a64cd4470e86326233ac4f30b6214e442e88670f6a46d433786752279100646684011db137f62d992088fbf1cd427985b10fbd37ce8758e1f229646926cdc5bf0fbd364627993591f5d2a9e23e88390f96220c4608aa68fdf16c43f7478982561e2403591f5016e047432984e51d8211bc064856f0ada150422e8d911bfa37cc7138ead1c4649e446f8d9b1229388e76087231c4638a432b8fed1c4938a6710956b0862028c6cd4dfd8ca647d42728ec10ada15bc064878908de364471486c31bfa15049044dfd9d82030c71c91ab1bfa4692714c65323ea139476080c923ce38a471c8e3d0d5646aa714c65323ea13947608fdf104537f633982bb227536466fe8e411c521cd4411478980d647d405b811d0ca61394760846f019215bc2b6871708ba47f47f0878923ce464c39188311fbe48545308541245a48d446087cb08fa195c6c8522d8a8212f60d085270eaa10c425e52158a821d5448a88c108621ea429386ed0d5606828f3c7210a61464e8a58e409fc301ac8fa80b7023a032432987210a620f340358653019211bc8fa80b709ca47f4760856f0ada1504391812b1062479c90a85270342452c8c986571fc229828c9d1931b23366c74e85b7087236426cdce210872366a90ac431089e464a8f3c0c1018602dca6d83faa32720c48c991e71bfa37ec6fa87312ba504ae8fa84e508de0324928411d823a04ac01751fd9d8215bc2b685410e2e1c8c9089279057a028c1c5843129b6))) (q (ReplayFast.packedGroup 6 0x58a6539855914a5589e1e28bc8ac4b0f1c58e4e698b321dd2710ce691c41587e0a884e12c293126624956eaadb3bb4ab68150ac2b13e42cd811301da1652b02c37107014f4e05693d2ac070f1c56656018e561da427c8724964f1cac8dd942a820b0414593543b8862480a6e7d43b1b9d57fe1f680c486e30ce41b8815d01d60d62aa8c1352aa104762d395f50a461484221811cabeb169c27d91bb023a112c29455db8bba07e42ca55c3a12e05b47fd5585ab0a148aa3ec55d28f94d1e9a385470aaa2972adfc3c1193d567e07681b6a8cf498ca335597877e3342ac8c3c1144546668cc8bbcaae355c4ac5c3c5077e2e0aabbc3c119f555c665583c11731558e1e28bccaaa3048c017554b87922fd2a97d52f15460f0456945e9878234221adc74f04fe0e54a84872d06b617a2aa2d53b15d154261a09508a98327bc1e28a3287cf0f9ca605543878a55061df8b7caa6754cc652553d847a3c52988d31115d154ee1e383c9172554de6b78f0f1ae954ce1e08b92aa5f0f0c1e48b7caa5b03ac1c0435b84b60d6aa94c3c11a091ee63dc8b42aa2b0f343de54f589461a22a78d5ef1c45538e09995ef1c460bb2a6fc09d0b560762a6ec69d11b51e9e0a487a6a9b704b482554a19c46148a25ac4b5013a5282a6bc6ab1c5553562a08f1ca9a3168c93441db8b56076aa66c7670d2e236a36ac5ab086203f40ed46d38da61b5406249ff93fe3a221d2c56f074a47922ebc5d70f3d53163b28806903f15b440f4dc989123722a60c391081952c6abd86f887370e6c78d54a38ee60b4aa0fd38f283e489a9c7c1ff271e0fc2a0fc7450f0e55ec05f941ea7b3149c90a84fd09f64f62a49c30f06360312a48c8c90df112c6816917109624592a43d459249652162e786bc896b16a4291852909f612d2a41d45903b13c869578f21081e17342e7947f87d24f72a3dc2dd040651be106926086571d14987952306561e7aa31d3df0701514e9a18ec0a8a303cc0eb5445853a518aa21d4f303ad4a26aeb8a7c9b331c7c3918d98a16b0ac47424d5383ee075a195c0c10dc503e62d485c7024e15b42f880f903ad0c5e2e7840f06560c5c75f94428f574a243d58d528007000c85a48c980062322840c0032101388e0018e229757000c5d5411d80060472438c00310e12f960018be4a6e3000c9b840a18006028240fc003103d0e1e00183869097000c4255091800642421cfc003073d170e00185c28bd3000c2f4521d80064872364c0030d9150fe001961e9e83000c7a05439800654caa19c0032c0950ae00194d49d8b000c762541d800655da0cfc003033d506e0019514a80b000caa14ebf80063afa83fc00320fd4b1600192c4a807000ca6053f1800653729f3c00329ad4f8600194cca7bf000ca6d53dd8006524a9ecc003285539f60018e7c9e8b000c7a248ad800622b218bc003062d476600191d8818b000c062402f800600ba8ddc00323754f3e3528144a7471724aa694850b253cb62fd873f1e594e8635291f6a7270aa41809094a6e71a9cae152af8b324aba9b2c1251dcd2e063808ff2923f10fc5c086fd0dfe247c30f4ecfa65a3b3a9aac43102a94d362b09340a693120c361422b8eca474c384831d1e2a4254115934926970aecabc82f50df14d2618e869d1ee9076e04e8e8103b6120c9b952eb8b5654da8dbc23d23e53a66352809d05a138ae3d48e2b0ddd035e06b81d8877717f424484f1087e3a64975894d10ae0eec8db4f0389123c0a281c0290a054d069969066a6470ea478d531b8b5e47e298cc6d7261d4be62fd9274a5cf000c840934d005d4b8e392838580060e12970c48309654b362e486c0a593000ca2852b78b3a217a957c5c90be14aa63689250a3d31a748f4529f888649720a7c0d1029d4a5e001812f29bd449e23b91269fef180c7fb4b698aaa2da2757c19d1d5d214e4298fa6a517098c16952798bca1bb4469c5af11a549b62a6958aa42b48541ae4ebb82663aec3919580a4cb04cc75d87230a45051e0a381f31f11485e90b835ca47f1584083852ca4771cac919c5a123ed48b623b90ee9daf10f42fd8ed6a42f1c8c176507982665602776c59b1dd93f767ee907902e2435290ac7230a4d484635188f2a413095475d51ef8e6647ba8fec6a9017547be35485ca85c715341714f15813a3c528f3c6a3294547162a395448a7713cc29d51158f5657b2794c1332b021c8c1ac46378bf6119c30f8f290c6d427e88a909ea3671a7c77051aba5da1c7c76e51a58a8e480a89ec439097544ee1d38324a2670a1cadf502785ea08ca80ec6ad0dd9070e2d48528837f041caf641bd837a070c0df9050837b40740de9026964f2c9c58c85bf167944265db8437174d39be9d08e6f17a5033681680cd227d135e26e84d723493a662448e9882571cd409550eb8b4214a285ad1bb0a4d420628084ff005d05060a081e3210207c485a50638df2177a80dc51723dd3fb61cc874920353f862608e8a94db1ccc53647f1a5f20f143f84fdf887212ca7edc6091c012aae1e183c115553f0e2b4855114cd3b667218e0d0b6e398a3dcc3c917e106e63dc87a303713ab634c8617056e1a2a751c5472905232604288c8954f07dc07b41a383462a9c56e4e6fa2122faa734d3491c8d39368df91c52219280691f8ea3275927fe329865493b738744ed810f13e9) (q (ReplayFast.packedGroup 6 0x5052280c5692c5905ee396865f02f632849e7850099431d4c2a0966729c652041df8adf95be151c2b08a1695bf28542aa8cc49117272c2aa8acc8a033dac608865f02f6196c4458adf0eaa22ec45c886710b6328411b85a50a02598c6ca8cc7077e349a6cacc110eaa22ec35f8437066a0c346fa4ca1982217f46504c118e6a1cdc9cb83bf182132863aa88bb1172219c42d8ca10b4a598c2808ecf198e0efc611944f1e7d331e6068a1327e632ca280c5a52cc6331c1df931b0a01331e6638c0e99432994767845e95ff365437f87350e6e4cec6254adf91de1cdc3aa88bb11ae1afc8eb8ca11b4d235e66783bf1a79222e12a865f02f61d2c7b5865b217a59aca4388d711162b7c11b488b8b42222a56fca6508723becae98489285d299657f8c9b07862b7a46bc5a11062222e09981d69063299465483c315d905ee0bd8f6b04aa196c418888b11ae36ceb3d8a2f85423c52445cea3111651e246bc12b0eaa22e48e18a2f11ae36563aa88bb1106574c8eb94692ce2291e1df8d1e945f04ac3aa88b9103622ec35f8a47145e475c650c3351c1528be6f68ca118a920c60bd8f6b0256095432d94c72412538caf78ebb145e150421887571172470c4188f5511af235c25e92c91e1e58aa418c12b0eae22e440d865b2782291c41884bd1502382c6818ef91909291e6d98a471b2a32f462f8c42a783344c1df8d7e82f73dac095865b046e59f40bd958708bd222e3a9934711164f04a40417bacce196c11b82550cbe05ec3528f6b2cfa04ac3aa88bb112a574c21885a12c3e0a8418582a91d36120c262567f8e2a3662b3eca65146e360c6548d4d18be30c20bdc17b2ccf15a42a8843b142d29961e383bf15ad24562b4855114c905ee8de85a10cb608dc7b5812b04aa05ec1ae92150862574c418891482f73dac09587551176220c32d80fd2cce05ea48acaff1a5520c639087170eaa23043d488bb100210e4376891509761a9c22e808910621952b33d1bd0cb608dc7b5946915fe34c4b338c2295ff0f1c1df8ac882f704ac3aa88b9103622ec400888302f5073634f957282f707340bd9516839b2d041e38d6e82f72bfc51b8d2b28da2bb421c84bb039a05ea57fc3c715fe27645a88b1f23c60f5c3818fa684fb09f418782a6935b1a9404b89acacf71a9412a90211e2e0cecb3b88bf013659e6169967305a159de74c8f152ce70c3c15d561f8d4a3c5c38e8e32945f1c8c1a88a2eaa9b086cb39882c827f585425380c1027e587aa32c72328ca553222cc84100aa1162b3ac3f529ae2302b39c05b04e128fe21e8439147d55b6060956ca8031cb41309400ace310f421c8cb0ac5b154451655f9956e2afc55984392ad552b6afc94ad07ae0efc60744f789ee010c27a4dc78ea6150487382ed180535162a8855d1b8d3286b168a5692ab096c02a835e903f255440f8c4a945f4364b3449858e6e35146508a2f130a59be1998f3f2cdb13dc27a566b89f21724aa6889b0d795286af794a0acd30cecaa8838b27e108c62b1856904614fce27793f2998f33146638a1509e64fce0a493f323f1599e39b96658eaa23043d493ccac5b333c6e083db1df14b1e0a492c71f4d54de6e0814914ad4b2625e95368f2f0e849f892c8846f1e5c11b54c1a982159c3a983af041e437a3fecd492bda34e2302c6051bfd1e5e1df962c8c0b29cc6b085c119e913d640d81491f4e0dac10d82e504e21ff43cb860509ea1e92b31cb310e9617249d181ab0f3d39363558e4ca7af02ec5ca93d717f94b26a0280292591099e04484ba84a704cc75d958104ce094a497c92f017559860af836f09fa0bb20e3c1c709713a8e7518dc30ac2299ab2fcc7d0ab2315ab2ec0fd1dd9596e5b1855916b94bee58595ed1635471621f91c49bf337e42844e598d563962870d0e107924beab12d6251a95558eab18d4e9d3b2f1c1e28d489c433a74710565997c215645db5657a4b22e52653c3c1078a329ab2ac7370e66320aa9dc3c1078a3292988cce90b62336a864c09921914b3ea9d9310a0f7005c12592ce9a6b04ec92d905e991f41ec6474b77971a0efc5bb45019a6a34f20d7c5010ba606bc2cb4dcf8aba373a18bc787062d4c263999308aca70f245fe56299bbe1564723557daafa58a2b28caa703ee593e09f8358a94304cca505297ac9e096c1269296ac9f0d5c1af812f27e14a5e94b93f106b1487605780ad01620fec90e4b098ac22c2266cccd90aaa286a984c7350e6e318a29cc5990a71499698482cc8a731c4c29c425384a646ea8ecc5a9026653ec932852309fa4762b26c489096d51962e4964ca4c7498ca32564d954e1af28f9c25d23e5592e223833b2aa159265b5964787823072923d1b31a22491c03b564583f21772b21d487035617243cf5641aa160feab1fc5af0be958f61868bdaac77166408956398e3a01c26d4c4371b513da67b48c2ca59b111ca0145398e3e172429c92cc8f3703bc09c404f809e014c0ee46cf87da1b3c3cd56378b8e4d3a586d0810b1d097e1e18b0c849f097c127802ea1a31d6445d86bf102e43441a740f181e253e2945c6a3251558d60ff85da82b305641bd55618aba2c22104d561040a082453a5309a6120b3ab19cffd20be05cc86f5631a43603baa42c74d07de5212a99d5432a6558be1e18ca6ac5b0f0c5744ad387922b4ab15c3bf1a11) (ReplayFast.packedGroup 6 0x1704685490b971a2e5410f8b988fdf27d410f89e88f17216c40d8aed13b22d1c58f814908ce14fc29e92c70b5e1c041e683d720b225745a84387a6e61bea170cac1156e087c55e42c9879a50d202dc3870cca017c98487551176220c3a9805b075e0b242bd90df0fde2a5c48585fd23f610c417083c9130a2ac2170c9b909da14941b783c9078a4264571814913990b2602d8387063a1a7c02f82c92a26249c5b28b6716be17f4985905885931d4c1c3805b075e017c98487551172206c48e82c9047a473ca9d8b7d178e2e4c2e089ee85930c7434f82d32ae60ac4114405b870e0c7434f805f26121d5445d889511061d4c1a282551a220aa432682d305620b243a8857b0c661e2c170805b152e51a471983c71845016e86590d5219e3f9416c882d00b623a2170cab715760b8474d95f90862120c2d384c48f170e1c34f8255063a0b4c15887530ea215ec319834500be344432682c905524c243aa878b0c061a7c3aa88bb112a2c76985867890973f340bd478b8d3e22e442d88bb110638cc96e878b078e35b4a348d288f172cd458e89d727b62caa3a8c69f063a1cac2d091f707e6491c37d42c98d3e0b4c15886eb0ea215ec3f790cb21aa433c7f282d9105a034416447518d3e1cac2d0957323ee1e2c1f9846a870f1d4c1c383af1b2a017c984891d20e609643aa88c10fb24384320c60314da1aa48f782a90c820c0416582692aa50e1e6ca825900be1d4c81287510af60984223844f070e4fc428f8357054a18ccae74261a17a08fc0a5872104c11d4612c90250d461cac2d091f70ea2388c223844f0c4e0e1c9f896010a3a212c1ab8725054a18ca711d0bd047e04d490a4d9580be3bd2643cc871906321410f8c60998f311415c8c409933323464888ef18ca17ec9b08c92952f2a5c96c8f431ac12da623784270a412c3e6b68d71043e3522554c7232cd1247e2ac891e94531da495b49b78e6a32624daccc704a5262638b946484a757bc129492dabde4762078c51701e1229e0fb81b49097108480d44998b3a12623f0c02b202101963b680648f9f13ec86c47a185b2229a135c06104d51e4e03189b68c9303444da462389ce584a2ffc7652c1914ee01b8e7e870f40941c3450581a658221cfc0d30c910b862a8956a844f0b84113436ba04a212a11fd025073d087e39f8ff682fb1d6c45d817d01fe1d6a0bec3c51a7a28dc3e88d4c822f17f48fd8f8d28d2561c218823d01c62e7a084c36f288502ae1df89e080bf197c32d80ab13121d6c27b863100be54cc07fc3c5272e22ec44a8883117217f48fd8f8d28d23a9411f8431047a0d1c07187b5184628a4690897b2cd9017e3ad85a9275603fc02f953281ff03fc5f88b6513de2f1c5c98b69080a1b7a07fc75b1176225444185fd23f63e34a348431047a04240718ba1171203fc4f28b69041e2e92071ce9928c23a0202fc0fd1172216c45d8895110614140dd85fd23f63e3475284330862010cac084ed0f4a087c07181170f9e1e4c02f80630a7a24b2084c15516b503fe3ad88b910b627949d58ca51742598c8fc8149174616bc29d40ab8cb6262405d875b1172206c45d888309ee1d4c1d78631078a4e5c6bf946d1ade28dc6188433065e0dac07f80fd069a04243118223015503fe134875b11861f8446087a91176205c8a8817d047a01b4aa482a681571d6c45c881b272e51b451b8c31131e26347c4836b01fe1e8417280aa886710cc2ff861e89ef262427b813b0ea60ebc2bc905f0cb6496c587875b1176220c9158ee2952f2ba44ea820f1665261655c820f1391242e4858a9713c6081c5c8490b878e3a0c5504909952e2aa47268aac89ef2624318865b123a13dc4c2875b1176220c460865b0e56168432f8d9489ef1d6c45d888311720f141e4939715c624244858ae915622734ab585fd1f1a0cbc27b89b89b2b3f5496794690fe21a948fb94d71dbd32965d68b8916b639345d84c9daac230462ac854d160d29de02a88be93130e6c46bc10111ae0e8412a8fa12a8e261e2ae845e887710ecb018d9491af04041d0865b04aa3e84aa3883108be08dc27ad5870dfe4cea0bdcef1078e0efc4e5410b901604cc711943c820305ec8738f6b1822095432d817b0c621d4c3aa88bb11721afc42d8a770aee4b2498d88d71ac235245198c2d1312261c3fe8d6f1a7232940a493db01fa042c08083331aae13d42cf94432109235e98d817b0c62196c7b58a7718221d5445d8895110622e49e088d723f63e3475285fd1942010c64e8c25145625fcb3748d798221d5445d91d711ad4f067b58c110eaa22ec8eb8d32a6374b24318817b0cb63dac53b8c110eaa230c3fc83bf263633d47648a1ca6370efc608875511861fe445c88bb26364f046508cc91d922852650c5fd19414f061df8cf911ae247c779935519794c6e1df888319be33148fd932d0862055465952c98c6205ec32d8f6b14ee30443aa88bb046e37d68eb845e94ef1d4c4c281330af612d24c2cc110eaa22e442d88bb112a220c11b883123f63e3475285fd0862010c53b8d9515ce3bc477d93db1bea59744c24efb98160f0c5584ef1939a0f0c5084df58eaa230c3f088b9117605245b4817d040e0174b378ac695cf2b9c1e18ca29b2b10ec64f4a77878e0efc5688aaf159a272c9ed8a771de259745b44cc7abde4f9a650c4ef2a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c45d888300b60424515922b16ca28143e88c6082fb13bc39b83628213190c1e3805b021205f43f78101102208fc8df88bb0d7e1c04351825d0ea615e415282a105220b3418482a90f862c8453696248f8705240bd423f8e6e46fc45d86bf077e225411f470184ba0d7c3e192aa847f097448582a1073a1a8c94582cd01320aa411f843124061424380867919ba1aa4670490b86be4aac07e8431206120463f7810102fa3bd23f7c05b0ea60ebc2bc917282fb05f418e869f0202199468882a90212190c8df88b9103622ec44a87372b0e27343018b1c82fb042439b805b0ea615e41d7866502fa561c69a417d80b61d4c2bc8643075e19947c18f85021201c40be4605aa0252fa0bec7370ea615e4ac394c1265104268df88c10f52016c3a98579021204040be890b0fde052429e829b054a0a84148866b06130d1435195c905520c2427bc15f02c200a405f82ba8613421484690891fb2086c16c882d01a21fcc3fb92a3102209c4536830882fb0424321805b04aa0c74332845f0ea615e434f82d3056218cc1648f15237e230c3fc88b910362bfc5298ec90c0904268df88c10fb21cdc02d87530af20ebc5418ac102fa04ec27b905f0cd60424538417d80b6190c3a983af150646fc46087d90e6e05f432d825915112b063a9857914b214f46e14a89a3320f143208bb882fb2a0c02d8753075e46fc45d889511061cdc3358a890c6205f408b4a8380b6190c3328ee30ea60ebc54491bf1176225439b8a550e6e1d4c1d78a891506574a544c7530af2294c29e8dbc95070efcb384a7f878e2ad252ad1cf0bfa574c519c23d0862038a515c3c516b926d61e289e89217370c15c8dbe8fdf295415c8a588c874e5c02d87551176220c3218c25245630b432d8c27272e1d5446087d90fde30ba321c05b0ea64e5c3aa88bb0af2220c32188d7075e196c485853d123b34cc9158d48921728ac9158a328c87016c3218d331a964e5c3aa88bb110648ac6a486651239190e02d93970eaa22e442d88c10fb2242c5158a3509de0d8e301800f08ce190c1b183d89217016c9cb8755117222ec3a9857910b623043ec86bf029214f4150829b121625740df83d908ce2bac19a8f151a51257669d821f1a7d242e33281490eaa22e442d881b1176220c48583d908ce48ac6b6490b829234e469d85fd08ce4c84963853f0d4e1adc1e685af0ec6350a29ec53d2ab64ec22e2c8b9117634fc6508d708a7b4ec41b7963285931cb4a444289917222ec69d8d6d1942352a0a9c3c7077e2aba07fc3c5078e2a4a02fd4f120f1016e07f805b00be4c243aa88c10fb20a2416481530a7a171461387ef843e199461945c581fe0b240a9805f26121d5446087d900b60a2429e83c516be087c3328b6a8a7b180c3a983af26121d5446087a90fb222ec44a88830e5614f42e2890b0fde0f149908c2d0d6e51a461b822b1845242e218945d23f631842338f7b22d601c42bd47ef912a220c6308f8d28d208f40718c3a8b8b22544418b651f1a47eca34823d0862038c5ad453d990e3e348fd9469047a10c40718cc682a703fc1448152859303fc144805f16ce0f14617428980b616a402f93090eaa23043ec88bb11061cac3a994f102660574ac08523086251742bd90b505120b248fd895d190d0b2646087d91176220c6328c8508ce32646f985c50c52310a144cc8323f632320aec25d1369042612c864081ff016c2d4805f26121d5445d888311721cac3a98289059214f41d7815d0d3e0c7433280ff0c061fbc233932102121adca628a3c8fdf35247c69469047a3c5469040ffa6121d545ca80ff1ad905763a9805f26121d5402d8289059214f41d788b910b623043ec890b065e1fbc00784ed123a087c23384f31472356c0a4853f0b5e5274a7581ad0ca60574849491d9512353a3f7c05f26121d5446087d900b60a2416487530a7a329c485453d8b5223043ec88bb110657bc099825512ba4f644da843123f62c3a164d3090eaa22e442d881b146e51b46a68d7708ce4b1c29e853f079a1c042d793210d4e1de43b18d828513016c2d4805f26121d5445c885b103623043d487d91176220c3958753123a29fc1d782c90d3e0c7433287ef0c060f14541846720b21adc08494c513f1042642d881b0ea6052429e92c709e60a24a44810895072f1c541953d1f192a0e5e3946917411fbe1e29258821315ec08493b085931d4c02f93090eaa22ec44188c10fb21ea445c881b10b6016c48e8a7f15060b241e287ee85932a0c3a9805f26121d5445d888311821f643d488b91036216c02d891d14fe2b041e286031172216c40d88c10fb2087c233905902924b1c29f86a7059224ba560ca892ac52af6536939323dd2a263aa88c10f520ae2541c75300be4c243aa88bb110623043ec87a91172206c42d805b123a29fc54183c513e12a0e541805f0ea64c243aa88bb110623043ec87a91172206c42d805b123a29fc2e083c516fd2a0e3a9805f26121d5445d888311821f643d488b91036216c02d891d2c4e29fea78813304aa2574ac089b5086247ec4e68a7f043e119c6828a83079e4b1a53fc2b91c19273653f8e090b8234024c2c2cd05a61934aa9495d8b5253c409987512859247602d805f26121d549b388b9103623043e5805f29e204cc12a9581136a10c448e8011235a382a48ece131512) (ReplayFast.packedGroup 6 0x1cdc35c8263235e1d5445d86bf0fde3ba4390845f2876052a3f7d1af0eaa22ec35f80fd2bda117a382c7211dd11ae600785c5825a0dae1b5902504c60b8e1308ee929f6113c9f842898e6e1c048d787ef0eaa22ec441891d11821f6417185c5043e235c14442e380d61fbc3808737235e1c143aa88b910b623043ec88bb0d7e202c6b087fd1a72072c0be82e30d7235b2405c755117222ec650845e8fdf1c043f6c00f0f8704b43c5c3a120411c163ab88b911762b8c5748ca115c11c06035892711ed1ae62d785b724a635d2337c1cb0bd5171e19783c90f6a4c0c77145859176220c139c34d1f19070e22293f0820316940ee80991dce171c2b69249038501ae035800f0e6e1d5c45d81010a7e161481d866f23e616940ee853f2076022440087370d463b9c12c82731a4210dc25d42738d7e13bc90190cd0bf209cc3da466f8e6e1d5c45d86bf01fa57b48188431086e055469045858a7e1cdc3ab88c10fb234cc332865b12b914fe2d281270ada075c78295a482031cdc3ab88bb10ce220c035800f0a7e04042c28ee70b7340ec33745858e6e1d5c45d88950d7e220c07e87fd2bda17f48fd8f8d087e28cc6904101801e01ac39b87571176220c433853f112a34e481d8a55020114fe2d285c7024e15b482584ed03ae070c0ce843123f6355cb1f858680d701ac9df87370eaa22ec35f853f1a6e351c19a8d252bda03f4773453f8b0a1cdc03593bf0eaa230c3fc88b9103623043d481bb001e05942dc86b90cca0274933870509de55544c18d4f203a14fc37646b9801e16148f986b88a7f1bd435785eb01a614fa35cc73700d64efc3aa800f02ca23043d488c30ff216142dc86b92b7e2e3235cc7370eaa22e442d88c10fb222ec35f833502fa196c69445b9837634cc4c0897f0cca16e469f4607a3e6003a2c2c73700d64efc30385850eaa22ec337c6bf0cde34e434dcd49066a349a337c88309ea0402303c737277e1d5445d8d371a8e358427785fd1e7e328a2c2d3bf0eaa22ec44a8a55013a34e46a484ef24cd01ae8d7806a89572aa41ac42538b621612053c4f929da0542035c00f024e01ac0e180a7125a19942248253249a2e42053c00f0e6e049c03581c30862574c3808d6080d7003c39b87011a8e1ae4053866500d6359ca0886ab1ad5029e2d4866e80d71d5446087d90b521a6c6b3821f1ac6029c09394fb1176219c4058d2528221a9c0358d55095613cc24491c91d5e45c2035c6070eca16a409394fb0e5613e43f08eed2c02113c035802f046a43ca35cc6b91ac11c062d4872b001e1d4c380866504a6112435092d72c6d1c06380800e8cdf112497442538e6e1d5446187f911821ea445d880103760594129897d1a4225ec69685b9a03a208c37686f50bd616e43c542538b52049c39b875303ba022425d84b708621224b1b82531dda2e3c2768d5b137219bca08478b8d5e4a42380c7370b52049c35c8d49104649b42d78d5703ba3bb425f8ec08d731cdc3aa88bb110616a43a985fd239e3d54a34823d086258dc75d84ed13724ba45c4464194fe30922e5c3c7156d003e38085cb0c82003c1e386b88e03140400746f78aa2290235cc55113a119063a9800f0a8219040858c028c87279c2ac89ec8c83118c2e5c569001d09ce19782728b831da42cc91b28a7f17ac90581e7251914f609881211d890c8e3018f3e84671a7c057832304660b3227bc0ff20922d621ecc2dd28dd0d8eb1881388613276c70e8a5885c324bc8868c0684e70ccc5b842458af24aba11fc76529b9088e39b9586837f1d948d94109801a01da080d4691a3d016e18e869f1309003e02d800f0fde042462a8a0918ca47043f688bb157e1afc080825d18aa0cd46d98c4282031fbc084800f18ca016c62a8a090fda2afc8e088bb09de04046469309190a4cb46218255013a3c549338301063a31ec64888ef0b961ac46494109801e04246a683bf19bd042602d800f0fde040498487551172206c084825d0d4606fc3a98579044628dc1df8a20844713bc3aa88b910b60d140a483d90a7a0a8415282912b9213dc7ec9085211a422416c8223105a1fcc95186f6837f295c69e8dc10b82333a084c7ef0202003c02d82450212384c705843d0021042602d800f0fde040412293090eaa22ec35f81091fd22a02084c05b001e1fbc08082450ea615e49848755021222e440d88bb0d7e17040df8149047e1e2a122d3090eaa22e442d881b11821f646ec8a571b823784a9b84670c7e4b1c29f86a70ef20f342d787631bd908fe12a823f1d323c5427b82a1213108fe681932d1979042645d93091a7a35dc6a68d6f0bf613bc79f8ca8801f091411f810126121d5446087d91176225435f810900b61a8c33283090e02003c633827318c5003e12e8335001e281c62081bf145e0b82007c33509de1a8c396860320b2087c00786b7188a0cb464b8ee9028a03f47958c7c84e747bc9d6830105525722122c23f02024c243aa88c10fb222ec084805b048a4c2464395870611091612a86bf11060c74122922b140a31840df833515763c5461f42458d3e3144985937c847f042402d8753075e08fc32d93090cca186c3ad88c10fb20964351824518ce190463142458ea615e487f898505460a347fe911b006e086c12287f3254609cc47486030d724162184cc4b18a64ee462b423f8c86)) (q (ReplayFast.packedGroup 6 0x98c95583570252070a07cc0ff01f201ac00781c5102204940a941c581fe03e4035800f0fda071437f85590fdd07160e287ef98560f1c7d08ab88dff30941e38fa1156907163ad88b911761fbc0e286ff078e2aec55b873519411bfe61693971942309a0e2c09d24d6071437f85c718c11fbe6128c5118960f1c39a85c7156903fe4bf898101f201ac4bd87ef078a4eac07f47ef9306309a07fc97d01fe0f1433287ee93072d6461283c909de49ac5584981801e01ac07c897f089205542e2497f92fe01ac2b1897a92ff03e4035875b117622544418f690bfa47ec7c68431047a038c27b40f980d6054c418860701f125f64bd965b0ab20f14612497b98560f145b1483180d620c45ac83c1181517162e284f682a7054c77d48d791ae4c2207cc97b00d603e44be83c715722acc55d891f156925f66158c23185a247c61240f98fda03e24bdc00f1f4203e24aecc0f182a305c48f8c0c81f303e40358831878a0efc5ab44018b6e100207cc06b184630b46158c27272e153421c95d280d701ac07c8830925f151c496d243070d249e2ac85ea81f3003c7d080f900d64d9a48ecb812a61218637685eb0bca1bd4aab82dd03ce4a4207cc06b0e6e003c6a680f91dce03f40938757222a34f207cc06b1a9a03e46b2800f1a56218439486a30a7e579c69e8d831217151c91a88bb0d7e0cd2430c06b1a56353407c8d650e6e003c6b781011a7a16d62a38ece81f301ac07c8d7f131e26340dd8737001e05942a687551182230c3d487f90bd6179437681e70dea16d416e929081f301ac0078d4d10c2199407c8d6f1a7a51dc4848d2b013a47a47738bff297e107c91c49098e6e3b3a430c06b0e6e003c6b2854d0eaa2184695809d2ba2071469e486180d635944308d83298a34f448f86651add1b5627893bd1f521b5418648f7810a0204168481184c61a941ae88110e424f22408c263204a0d7484887211ecd03de07b964e8e030cec38245c78eae22ec44a88830adb17f47aa8a331f190bb634f808501020c7416742e19a7e34b48388d5a84a30f0464d41c7a40e2e3a0bec6a3022f1ca449e406b801e045c380817d00d615041708fa1130d01ae007806b022e1c040be81c726ca0f1c1df845f0a8e2b320e3c1c70a821cdc096957508623d542a082ed09fa1c8c38d87152aea1cb490b82511e8215444d441c78a821d4c0e38dd505c304b42249574838f1cdc0e38dcf0bfa474411e8f5508621d5c45d889501c60f1c64e41c78a821cdc09685c72ae905f6007806b022e1c041708fa10b8a0efc46b81c7078e05f2170c1170e021cdc03587571176220c007881105c215b41e383bf1596151c57b95c716352046380811700d6003c17083c70f863272144c3a105121c7478b47018e02045c17088f70e6e20421c3c263070d05f639b87571172216c46087d9159a05f456a48f7846e1cdc3ab88b91176117c650843a90231d5c45d86bf04c6117c21d8387870e480a3fec0b103811fc665c8cdb19d24c447d747058e2e55e481386f88adb04b4a8c87230e361c542d0856d280214a2380c7ed022d0b860078fa1022f1c0408b806b001e0aac17084358aba10d2170c53f078e154454e42ab8ac615445e241c78aa2331208bc11700d6071c15585a305c21c04332870485c301ac08b81c705561c0433282750cb61cdc3ab88b923860b8455e93d685570aac39b806b0eae22ec35f87fd0e0220443f883c7066a2a72408c3c715351ff603581170556071c38086650b4a1ca439b875711761afc35191f7194a1ff47268bd1066a2f023fecbcd066a2ef23f7c7ef157a196c35c8be28fdf2f9c5e68bbd09de49aa382c729078e4a9c48442ab80d6071c007853f11f5071e380806b038e1cdc1df958b0d722dea0e3c665022f01ac00781c7022e0f141558bc70a8e2eda155c7370eae22ec44a888302ca17f47aa91d11d4a10c4021823d086a151c7f98ba101c60aaa21ac5511765045e0e3806b001e059408b87011e5e1cdc3ab88bb112a17f4ae991cf1d4a010c155c7370eae22ec35f88b9078e3b8c48082ab1539045e08b9532855713bc21a95ed05561e9208bc1c70e6e01ac3ab88bb078a225444181168b8f10c47aa85c68203049c0804701878a01aa35cc9f31e95028605086fa8b8f15442b18dfe838f071c47d806a838f01ac0e3800e8b73049c25a41c78e6e1d5c45d83bf024e3b9c44183c52a8651a45b9406b80d6071c38086b9001e1cdc3ab88bb20760e843f745858ed21d2c4c48724870f57b421880fd0e0a052a144c72d0d3e408412a831d1e2e18a409482d30466027a0e3c2891a92071c69c87370a8e1d5445d86bf2bda03f42c2878b001d0a2639b8757117622544608f55038e161439682890b721a940a283872b0e171c69f438788620e1a2e3d4d71a85071e2c2828900d6003c2b6812d0b42148c29494db0e6e10c427d84ed025a1d5c7aa88bb13162ba46ab81c7089657d41289090838f219c4008d270912071c8e445858ffa01ac39b87571176220caa285fd0b8e16149158b8a870f1a9418e83871ab1161639b85850ead171e35f87370b8e2e34af68b8a8ffb0a24007806b0ff9202e2fe861f27021e923fec7370eae22ec44185a10ada55147aa946908621fc429086a50e3655ca3f7c6bf04c64aac1af843101fa143c22f428980d610ec144870100d6) (q (ReplayFast.packedGroup 6 0x3d7a4bccb210932008ca02496d886e10f46d5487d887210f46c647fd8042457235cc207040a35a2054c0a910fa02c41cd945f0562295c05780d90e5a3c5c12a87230e2e2b82054c39b07e61ae4054825520423e541b787fd180645723fec67113f902a635c902101fa3c5c38e82630a820e6c1f980a90af219841b794d10ffa12f464785fb08be14b4532496b80d6385242fc76710bd254e3b48e6891cf17ec30f8df3087a59c461c83cf1a3d238670a8e2522c11ae61cd80a90d725984338817a8d731ae405448bf94760efc51246b9873615ac810836f07e61ae40358e150ffb3fd40bd46b99e2e1c742f1c5a11da9176eb258eb4896317cc9f486b881530e6c25880a92bbe21f42f1801b1ef202dc05985db0ffa3fd495c895312da25ac4bc47fd91ce0f0c47045e39ef202040418fc713fa3db447044b18736178c0358f170e2e12c43fe86bb13051ff62ba84b19e2e1c7412a87230e2e2cac19d90212aa212c445f929f0ffa1aec54547fda6865852258d0211e2e0cecaa8871d04aa1c8c38b8b2b0bc6408428e851b0af63c5c1cd89cd0e3a12c4330847124d21ff2258c9cd084a47fc2588a64930700841f9915d29564d1245fc7210e46592c55c464191a6457a2f1c39b0ece3c5c12a90210e461c5c59585e3117e190400c857506de19c44fe83f31306280e23789cc9307198401091848bc73c5c391833b204204d44c18a850ece095438b8b2b07360fcc19e86991562057c2ea8a7b0ce219844fe8a5f130a29a414685e314c2280a595c72d10fa0ac406c80af15c12ac6558902095671d9c7194a8b8056057c4c7857b0ce22aca542c02b0b36128c0894a7b87e6263c2bd867113fa29a62ea8a5f231529265348a7b14b62a14545887514912c8624c859d29ee00ba58ed36f1c5d2c4e0f890ba95ef175457b422f8c2a29fc11786e69327126c4c94b0f8d52396257fd3a70b212bde574917895db10fc6f74aeb9f522cb2574d14b25ee464c2d88e1e95c74edc3ab487d90fa0c4c023835e95c30b2c169869907c52b066d48dda957f376421b8da694af1db43b4876b0ece01dcac48a5689171944153446da12e456c1b2911883c307840f1846d25b6122a55ed17b200a11dc8bf45c38b8626c21aac3550abe15a458945c38b864b047f1480990124caa2e1c1690b86413423b904e8b8705cc0b6903d08ee40fa171c5c305c52ae629087730c5d2ade0ff91f8935357bc4d48f28895757bc09984aa956b2ad4a508450956b16a42d584509567175452f91a6931b26348b94ab18ece146c76a4a9d8ca63d6446f49b1a14a26c47eb4983a7e2260a4c7d0e7131d2a6e043849b0f2d121624287c295131a647f349138d32244c24d95cc950758743454a8181624caa53fc68b0d1a021c1c2479b80aa1e6a53ec05508ad29de2288bca94df11444e64a61a2be426c1b2911c94b33d642174a05940a3faa515c6a31455295e2678f9e94ab00ac00c8138948322fc1af488d8c061aa44464a37a3ea2f2a519c3390e9e5812515c35f02521cb407f928b059a027c05783e29413193c6fb822f14f9281e17e9640940b449c89549f388e22f2a4d8c477214d102e4d8840a93b7386c71e85bf1ce927368b492991ff526a628e84ab888612aa4c7c98f0aca152c534498f94f6154c7024673a2ee45c43399134931b3fec23c91689317086c3d095aa91af1a8471948d391a6235a4c3c721085d260eaa88358930322a47ac930e92ff221cab486bc92fb29a45458a4914de25ee23384372b251f0e3e19166925f394c1038b54925b29a470282071645242e354930091af380c72885bf14c1234ea078c3d14c120c606192f48fdf0d5c1ac805323d51fb617886e28f873ff423b916a8dff10f49ff8fe88d7322a42174263a556098c320ca7706bd181e8ed88d31db5172e97f92d48b8f10dc70345c58bf614b22a3c4370a7f119c70344f78ad215445314311910622548fd93e328b50bae27c80a7083e165211fc7350e622f420e2cf151d320bac1f140f98e6a4cfa035c0f900d6545c007c00f038a4d9441841c581f201ac62181c511de324c0078c650a7e242c62a41c580d603e40e28c9118f630c463287350a9a1ae2119c3c10175071607c806b18ca1cd463d854d0eaa22ec35f88c3038a315419a918f1886324c11f9520838b03e40358c6518f6003c09387350a9a1d5446187f911821f2c2f2926d0b5e16dc6378c931dda494c21891b119190406119809f062103e627b80f90b8a04040358641038a172c39a892e838b4e5c0e243878a8e0e1a0e2c1c5125a309a27bc0f90c0e040207cc06b09ee03e42e2806b0f861d5c77388bb01fa1afc37f40f98b8a040407c806b09ee1ca435195e702561d5c45d86bf0b8d1bfe37f83c516be57b45ae46ff984a57b461345c78b8e0f145af8b5b066a2d722e3cc25184e0cd461145c5820203e4035800f0a7e171227ac2fb0df107166128547184d040608081c500d6003c9b28152820301ac0808c2d077e305a080c1c5020201ac00785c709ea1cd42e5939689eb1d5c7aa88bb110613d437f83c7087e2aca2e3c1c5001e235c2fe91b723a107160358101038a3da427b85c70f874e5c1e293aa89eb308cae38c24838b3da40e2855d145630920e2c75b09ea22ec61c81c3910651a2080c00f0f86003c03580f9020213da07fc811204a) (ReplayFast.packedGroup 6 0x531c255839b07e618147ae8c030af210c401e91848c0b12ac33545ada38e4d1a255c01f034a12ac298c5a5024a5114a5e452b8d3227fa255d021003e198432d839b026603f41f98579180625b48ae428981864aea0d2c01f034a0a22245c3bf1a5d06960d28225003d10a6a658d1c844b197c25541a5844a0694065801f005a090a07fc0ff1bc637a2121c2552ced069600f8225034a09f420e8f29091610a41218fa104aa3ca42ba8f94885310a4298448b88520e6c1f986611baa15cc298842b801e38548c241a58916089400f81a50486199c21592d108a110ae2158f1704931c8c4c342438736003c1f98e150cd638940ae91f30afa00848c641a58cc218440d2865b08a214ac14394c6800b090c00282488857007c20f8f2908563c5c12a8fa10e3a1c5c59585751795122e1128615091614c2295c1a50caa2ad438b8f190af5122e245841f0a562f2c14e8f948a57122c330841f085e007c794839b07e61504295902101fa2af425e94ad191e10f497f88e68a57007c14e94bd0ae9122e20f842f044a007c245866a89d736141df8d1889c71afc25e94ad265a3ea46918cb507a23682245c41f0c2a0696794865b034a44cc32a94bd052615f45e541a58e2e0d5c2b981a4844b007c1128289a52e3a3c3b98f6e844b007c112827d083a3ca414484e30cd20e6c0078e15084e0fcc24544e38d8612ae12a8fa100b50a26112828909ce19842384289803e089420e8f29084e09f41cd83f30512003c70a848b891629a2144c225083a0a24217c25d1eb90a26112864b0cd509f60438425252d08961cd83f3003e09f4112807729ba089413e801f0512199c740895509561812144c39b07e6089403b801f04fa16ac396885f11b6003ca858e150512130c00f827d044a16ac747929703b200ac210848b24950a2600f82891e3204943918721273a10bc94b4289803e3ca42bb87fc84fb09f433482888917167ca4e859509d2591221dccff1ad60f3c640428984fa199c112801f0cc2019c78b82550512531c228422f815e02c437340b580ce0e14342867d016a08ba144c7230e420a220d2cab503490a2621788c5252d09f600f8289297a0a7409291f304fa1144a82878c85133c5c38b872304aa15ec1cd83f3044a01dc00f8b2b0736042c010902101fa2f2c21883f308a2461432d803c844b08947d0801e84fb0a744e64225803e021c94b802d044a344412a84e304fa019c8ef8699130909f6330801f010e4a5c78b87170e3a107c12a8f29085615f45958bca843b0b44100c1d31dc106660cc95f6834b0a745e54199a60e0f6ca5d8c9e81ff37c47fc8dec81ef03040cc40a9894610ba00fc0a913063c5c12a90210e461c84aa380fd003e199432d86a3204a4aac33380ff14f61e5c218841f083a19340d888df265603dc35380b1018213a4acf81c105a622d41518201073600f40d2839b07e6461c295843a834b0e6c01e83f3230e069428788570fca1ea446194570dda276a0d2c21d216e427c0d285811b96119c6dc421d903e31342df8c5a840315cc0cc41b19306095407f86a314f63c5c19d87170e3a1c8cb398a2a81ef03dc46f403d9c2a52b452b93b72061007e12a803d1f2a3c5c01e866904fa0a24054898303621a947b7879720420cec12a848b12f2567caa389ad01fa1c741cd83f3031e0614af9820124d2150410e806707e6007c59291890c8213ac2d6915489d72c3c68183c31681007e3528abd083e1304275801e843b12f4a56843d04390a26330803c84fb02a44c181b10d4a3dbc3cb90211e2e0cec12a803d091625e4aa3839b0cd203f439083f31536264c06582b50d4e198413e932b0c9a10c442280c109d222d4144862322ba10ec295915e8c4752b410e854508750a26acf80fd0a82063c1538301043a0fcc8c388d305121bbc6fa88a2851338845a28d09132a38ba10ec4bd295a172c64741b184aa00f47ca839b01520954aa3902101fa3c5c01e866909160a24330821d08a20cf419d872307e6063c55e818f01fa194c23880c3016207040d882bb0ee60b420d8c21d08a20fcc0b281b10cfe087403383f30c46462233fd003205e3d9401946238b5a2afc5878ac08b5b10f422f448b8ae23e52144c0a91306095434c9547007a3dbc3cb866104831144120427d8e421c8c3438e790dcd090634c8f170e421c743918ee10b5a128c52c8688843b068c25e94ad191e10f496a88890fca143c2ab83c715cd00f65308f170e3a53445308f1706760954054803d063a0a2434f8d1105a60ad432f80452b5100f6530902101fa02a412a954707360fcc228896d0c4601ac43e866b1e2e0cec38b871d0e46408412a898302ca1cb41a28631043a00f4881421d922608742458ae0843b1dcc13e818f0bed00f618795cb057640bc89b803d043a09043f987bb25461ecc33f88cf223e0a2c8014623873602a412a954720423c5c4c186991ede1e5c335869901fa25b422883f30c46244e169848b808a122c55e46238d321c8438b87230c463a2421295c48c471a6453d82b508a2244c3114a7bab9a0b32534c5731baa1754574918a94c30e6c05482552a8e408407e896d07e637542b9918492db12f470a94ad14ae10f428788570fca1f2446187550dfa187a43ec87d12da377207bd32b018213a407b85968c47188c2174a579c2a1574a56498384b6)))) (q (q (ReplayFast.packedGroup 6 0xccc7c583bd06ce050c17381a70fce1fa43fb87a3060e43e441682a51fdd09f611b83d707860ccc57283bd033a054413e43d7958e0e7610385ea870f02740bd81530ace46fc45c88c323861fe4764877d119a493ca8785af0d4e46ac76542e3887657f481c427d8afa1144245917c84bb28ec35c8af0807b3f8c91690e8800b007c1d1839b007a01ac275839b003e0e8c01e867f07360fcc13e825d003e0e8c01e806b1c2a0b8c7128067220e186c1a2800505420a443f9914922464a8c16c88e90e7a3dca171c65b04f900f61cd801f074600f4275803d07361b0c1cd801f04fa196c9db825d007a10bc150843107420b8c1eb91c70d4e237c8de815d0dc90b8e3ab88b9103623043e58d79186632ac51c8fb507b60ccc2b483670c7611f201ec39b003e0e8c01e827d0cb610bc34a825d054a0a4415083a10bc638541f986090d2a188c3b382e325160e7478a8efd0132114c46f932b08420304274815b293a492c100857918061814890821b22090b8e34a87670e5a4a2c77e88df045e3f843ba403d87360fcc13e865b003e0e8c1d093b70eae22ec35f803d05c60574a5483870af2066425542e384fa1a5421782e30bc71ff41b542e3807a178c1cd801f04fa196c9db825d0eae22ec35f82a1113e182434a842f25163bf402888df265652a411780c109d23a2c7f08e7b088a4fc47e594b4807b0e6c00f83a304fa196c9db825d0eae23043d482a1085e00f40ae928b1dfa237c35386ec807b227c34a803d05c61ff63b387bb8e5a1ff201ec03d0c121a543dd881f25151eee44f844d088a424201ec43101fa00f48e386a711be1b9677e960e8bc70e6c00f827d0cb64edc3ab88bb0d7e10bc34a843107421cb42f18caf147a15a4372815d1a860c3449e8d5e8bc70e6c00f827d0cb64edc12e87571172470c21786090d2a0a841d087bb102205741ae94710e464a2c77e88df26561a9c27491c7293a178c0cc481186d6182434a928b1022207e77e8a811d151eee1cd801f074609f432d93b704ba1d5c45c91c3054210bc07e80550f76057408f881f1e2a4f2a40fc43120fe237c353803d238d1eee34a87670e5a1eec3fec51f0ee91eee07e8431007a3d6cb1795d48efb32bc372c3c315e51b0e68d83bf1b0d0f5e1e883d718391a1e6c083bf1a291a1668383bf1ae519fe0358d1d077e362233ec67d077e0f0c578467d95b60f1c6564645877e0f1c56d44b18a3a12c2311c4df10fe1a2213ec01f074609f4335452b8d325722289c0c305050c2e34b8ab284fb007c152851306161cb412a852b06ba1c5c38e87230c46071400f827d07360e8c0078e150e4216949ce82911d0a026459286550d4e19147328e751ce636dc2fe93688c8b511c3be88d50f521bb4275462384aa0c2c295835d0e3a09f42d28ed48bc74dfca08868507b633ba295c2550a260c2c00f8133145e1142289c39b003e0e8c12a851307e60c2c1ae805f0c620d1415082911e2a178c007852a8bc7007c148805f07420e8c34c85790e421c5c5e5864b13fd144e185839b003e144c007825500be18c41d1834505420a4478a83f30a57385443e90032206447c33f91448a271a643b3811f025e0d4402f83a107461cb415095c9056e15e45048bca885735041df8cd2861709f400f83a307361cb4150829b052210ac28983f30c4614ac70a846b0bc619f428886870c8a1b9419d957906163a2c811430b8f9e0c2c55446878cfa0fcc70a846b0d0e1444672872d06ba1c5c390865511262c94061805115c11a1e3e7830b08964f822f1c39b003e0fcc1d1852b1c2a11ac13e85e30c451a169d48c288a5710ac289801f073615043ad88c10f5201ac307829b05220d7438b852b0caa1a9c37691bc8a57183c325852a8cfb168490a464fa0c2400c0b990e48c47007c1d183a10af210aa289c42b003e0a4414d839b07460e841a885790a3a0fcc311806b1c2a11ac55e86470c9e144a311c7670c1e144c32783f306de147450289b1157a0d940a94605a00e44848a3910520ca42848c190bf2302034401b82d901be07a43c9442b8736007c1d183a104fa3ccc215430b810a0c2a215cc030c4509f600f83a30cd6007c1528631003e0e8c1cd83a105420a6c14886050cfa00842be872d068a0fcc13e85ab10be10aa13ec3f304fa44848a39105200e19fe16c954c8cfb169c39683f324d2217c4b5846a8c0b007c1cd83a307421814010857d08a20fcc8c294ad097a10f48ca464190fa4652311c3f304fa4612302c01f07460e8430286118af6042a302c01f05360a841d1839b07420fcc302857b131e4612302ce1513fa12f403585690d321d6c16988bb0112200489e8a648a633b0452f44b194aa29f205ac617016912ae601918484fb068ca56827d12d9122e21c9671087a291a19bc33707b60f5c64d4337981a0f4461140b5870a02d40428a7e84fb041c4fe4243a6b60cdcab688d8834b122c660401f84aa007c0d2872d048658e41ab4243803e06942d28243252e009400980812589090e81084ab0a62181433384b1003e049409984ff04fa1da40168f1704aa090c38b84511656273213ec27d11525272258d0211e2e007c016853104860694302801f0e421c8c2d281330cce14c4255845109611816255853100ce007c1cd800f07e62382298c1a5003e14c412a801f034a434c1af80fd003e) (q (ReplayFast.packedGroup 6 0x117c1a9833d091604e4023804d2c1e0c6c187869905a2295439687650e421c5c3cd839b088a030414f89cc893f15d48f2448b8eca0574396844d23ca117c28d8ed288d702b405885d688bf0574810442f82ba3c5a214c56b23c90dc63228d73147630d46bd8d2f1a8232b46ae8d69087e17ec3a0833309e2156c4a6435787420e8c30842f9a5664b0a083c107117d0a0e322842e84c30a0c17c84f482bb0e24002815d04c20a6c1508357037e1a7c0e982d286af0e8c335838902ba098415080050eca0dc49454261874609840ae82a5074215e41ab426182ba0a94150829b0712001409a8261037e1a7c28f851b05a610a404f4107820e36046978d5104ba35a46e48d5c820f041c5a783c7165e2c0c5918dc9167510ee2e783f084c305741c4829b000a1d941d1866b0d461eec1304429816227ca1abca552a4a082e2378bca840335ec6978d511aba25ec6a0415d82ba0a6c1c4800504023444380835c84030e6c0ad838907460e84002829b06ba1c5c19e820b08be10a41528357040229221abc39b02b60e241d183a1000a057414d835d0e2e0cf4105845f08520a942bb802105421a8cae4902704020d5a214c5a506d7590c0eb420b87460dac335420182be0084214415d85420a6c1c480050eca1a64b07845f04020a841c480050d323dd41c480050d320a6c1ae87210542583c22f8099041642441c3872d2bce024c1d1833d02ba1c8c29582b5018a0f7415283a102b615f4010815f1f9a10ea1abd18506ae28ea22fc3a3089b056c1cd867c888b0fc4a48879e887725f452d415d82ba19aa217cd73290235ec69785c51a8110a62bb8fcc879f1a2c346861509490d5e51283cf1419056e1cd8f6b00d61a64002815b0c1e1d2c3688357051a27fa1abc25507363dac035869902b6196c7b7800508520d5c81086d119ce183c3a582d3097e01349f884250caa0a4c4e643df8da2183c3a5869907bd10a61cd8f6b00d61a64002815b0c1e1d2c36883df852227fa1ebc4a307ad056e7b58005073601ac34c815b0d8a0c7437d43dd8ba653aa1c3c49f060f1b5c34442e191961b020adc7530cd60e6c7b5806b0d323dbc0028765085e056c222844d27e23c5c150928b0982573a0adc25507363dac0358699085e10c43328f6f000a056c02a830706ae176c391871706760cf432b907f11be1a9c36b838723e60ef4180949307ae1d4c98483cb05c10f5e2e986bd2ca2165a1e5c5411baa173c2fa42e18eaa22ec46086bf0f520b821dec2550fbe4a2a1c3c39b1ed601ac002842f04aa056c18383570676015419e907f11be1b5c35387230d323dbc2ed84310cca1d4c396898514820c04a4995e700424c243aa88bb11821afc3d494a705c31bbc170430787363dac035842f0d323dbc002876507420a84945852b056e0c1ca92837183a6573a0adc39b1ed601ac34c842f086219947b780050ea61cb4810878b06d63ba415082a527964804391928b0a5650fc15a88df0dae056caf38093004203143ad88bb11821afc3d494a70ea60dac010806b11be1a9c37682e185c237e4acb415b86d648049458e8b015a056c1b587530af2300c425433786262732183c4472aa10b263a687651162486c521427d8d921a2a054d0810151086613d81a6840b009c22b84cc834f4a14a7f8590834729fc042838529ea00ba0a9c74f04fe4c4c1be81fb06e10516274932a821752e460a405f8d2e0512002c05f0cca0012083c20f040a2cea02fc39b0216001402f801f0746385403586930ece0b240d183a113fa17043a894d1295a157c08384e320cd042e002805f07360fcc00f83a10e5a095418e869f05a61d4408582b108be08dc0bd846b087a18a4228864f0df62af432f8a5524f5042e10c82c880bf001400f83a30736017c0358e150d0e3444154810b077e307c6838d1d0e7a3f4c32f84288217017c1cd801f074601ac1d088bf1c2a30d46c48cad04fa35a202fc01f07460e6c1d0805f1c2a27f417185670eb6230c3fc8ec90736007c1d080050746095418e960f00be385425e82e313fa159c3ad88bb100202240858caf0786068c78a8d31034e004425c9349191d042e1cd801f074200141d18255063a017c70a84bd05c60d1408583db02a63c5419b88bd05c616dc0cc410b9c2a0b8c4fe85670eb6230c3fc8115181625844af810b07ba0f7c0dd83cb05fe050e10685ea822b555c2dd81148217385417189fd0ace1d6c46187f903464db40cc405f803e0e8c1cd810b00be33f41df8d6880bf042c002831d04aa583c044801f07360e8418383bf078e33d467f814315a248d478a88bb196e200402f801109724d2467b405f886210fc02f8cc8860f35ac6518c2b1462317c6a34143803e0e8466c410b803e0e8c1cd83a1028622fc18383bf078e083c60f8d1d15b61cf4a728f250a82156c0858cd2860f22fc61a8d89195a09f619987a71aa1050e2b1801f0742050c1df827d144e30848df88c30ff23b2213ec3bf112e48d446187f91d92285a0a1c39b003e0e84002831d04aa583c1c38089028635d46988caf186e0f0c8df8af3117620040d3801109724d246be41a7873610c421f805f1a85050e1cd8897184e0e6c00f83a1000a0c7468882552c1e233444b8a2d246a230c3fc88b9103622ec41285b30b7a16bc398924f07460e1c15483f30dd60d1413e81bb193e) (ReplayFast.packedGroup 6 0x1a9c46f42558aba0c32126c5611d9d090e91f85610dfa3b3a120c76725c508064208200847310dc91142378e6a3efa112c3ef2bfd08766978d8109123572100c22d1ccd071667e8cd30a86338a0d2c6d90dae0312083c743020d064e43b88a324f1046e47588608217304c606810b0236306a096c6030259056e3498f7482a71d9411c934a826b273c2b38b0882671cdc1998368825f33ec65f8d05123e3342096c6a9091219da094c4f90a721612092ccc5268232ca091c20710b2230a080c10119b1046e24486e0820f213c9ed41018ace153450b401b861a3672002c01b0cc2006c1cd872d0236048c3b48101000a0ce43a7827f26260df40fd95df07ee030c17e81071b320d6a083c33926261d3c092410180361d2c09187690202046c0ad872d025211342cf8e8f252e00b4015801909fe095432d8fa1025a0714083412d8da21a640d14129825204b408d90208247048c7d0844c8247046c00d8123000a0ce40a94125824a0df2091cf6b0252040408d801b02b60e6c2268991252e04bc32d967b02461a12097c01b02b6196c36880cb048504a60808611089904960fd8a3282033dac00281010eca5342080c39b0036001408d815b04aa3c5c32d832d023e11340808fa1298e1a1409288bf0d0e0efc2fe8ce319a6330460f84ef0a92509208fc6d11ea24aa49f682b508750406598874b0201046e226811b04aa28ba08dc44d07120e8400d815b0736047c094832d06ae008421581a50cb6046c3428687087e17f409783bf186a4fdc6a8412f99c64fdc60f41238856069421f8021266a142491081228253047c226801b0742056c32d92090485048e45f8125077e338c6788cfd27b6307a08fc44d00360e24002874b0736169408f833d06a20daa08fc15b04aa046c2268389000a1d942d295cf0736006c598874b07420d74904811f2c864e8c3428123024b30d46978d51195a35746c094811a821d0c1dd41238736056c1d088bf0736056c1d0801b07120014226872d0eca1694ae78255023648241ae874b023e11642d28b310e96590c9d187650b4a573c3428b311f3e1d2c4bf8687077e338c6698cf11982307c244843f2145046e00d838907be0012080c5c90b324e8c44d8a4a803704cc1d1810100360ce43a488dd2bd20e3408f82628037006c08085ab02660e8c1cd80050eca47943a289811352236c08d8125025e047c2ba96432432076418984c31399046e1cd8133000a19a4396801b020216ac42f83a323ca26a43a2835f06b20a7419e836b0aea0894600816303250406094813502020904099874906720e8c1c081851e71040609481350246040408d8132824704cc3a483390746048c096821d1ced04d6099858902510406080813502660e8c09487490672479410082370aea0614a25423782660e8c19c86670e5a0e94164821d850e0e32100c5890265040609983a3025248f42b58957020104a609a81330746006c1cd80050eca19a48f28745040208742ba8225093223b4126823702521e5a126c1330cce1cb4126825b210218649f88724846f3c040994225a83e0caa10ec0050eca534400d4201800a1d9400d85a724d104d67b5813482371d241d18241023504d600d86970ece04cc1d186670736001433491e51302150440c8f6f1346422c81094d106760cf42ba8129153600bc1248431046e04d435391bd0dda21bc45191d704be0a0a099c133089a006c10082551f4236ca100c44d299a006a099c01b089a57bc09994f107161f3c12a93e081431a7436289510141057699a850c803f4a140ec401b82ba007c100801b02ba0e6c3b28f6b04aa3c5c8108fa1044a1c8c38b833b16561c1413082a7043a0b1c18794b107e207dc7c942839106475c96a8ccc84871144010857d0c8108060ae8201003d08967b582248403090c100801b02ba056c1418fa1020f127c08342838486080400d815d0cce47cc010857b22e5090e0ae8243003d098e1438e768487006c39686992bcd0906143957e8403006c0ae92d08037057400d801f9ed6007a0dfcdc508ce37920d8c2432ace58ea08dc01f06721fbc1c04101871a1d2419c87ef2825006e00d845f02ba04048f2818f1302199c0968a6e8203046c00d845f0252057412a8f1703620cec080866a8237006c22f811b025a04a40ae839b1ed6095478b86990e2e0cec7b78a7b005e0ad410081bf0cce547c12042018d8a0b8478541bf8736080400d845f025a056c34c815d1e2e1c8419d811b02523dbc01783871ed6095453d864d0e2e1c8c6ea8107077a524c1eb81be840319ac34c815d1e2e262400d845f025a056c390833b023604a47b7802f070e3dac12a8a7b0c9a0e6c1de9493079606fe322820082732bb46da4135a61e4e3c91340a9815200ba083c4511baa15cc320401b9ed6041c09c876502ba1cb422f844d0cd247943a289590aea006c27c813f2c2a00b49d7842d04c20d4c59582a729261fb42e986c0820f3dac0df815d020e127c0ad839b06e20574131410788be0e6c0df813902ba04d408391e50e8a260428e846b066d041e1cd815b020d06fe141874502ba0b440df8451027226043b2872d08520d8c02389cc88530a0c0ae82d1037e11444c08e2713990a0e0ad81bf05a20e6c22f80fd050506fe2d081bf02ba10a433582d182ba098c3b285a12b9d04e6217833902ba))) (q (ReplayFast.packedGroup 6 0x11f2131c91f1d9e1cdc6404197887e24720abc5630bc9022eaeb842c804b020c0438592801f196c007401fa0fe2c32007c359003e1d94908875302120d5400293c306b21a8c0458355001e1d4c131814b2766182c0129679071215cc237815705622f2a0abc3950232055c0cb42638d46022c0848005279659e4044843104c61d6a045c00f003e1d343b28729113e3d74304830f089e111c9ef872506be46ea00fc3590212003c332808b0b520b0403386a3242205f401282e120861c6438e8077051e1474132800d266e007c15f82f285c316a4351921102fa410c03b93371aa60fda160c359011616a4170408b82121994002808b0ea60d5408482c100421d6c46087a911761afc4008665000a1a547ae860908620dc2160c10906aa0d64332800f000a0c3c351817d071a1d6c45d88c1004a1afc3d495711e6a0e84218862f07121c7c38c87210c1a046416043a18dda03fc35886ab061a38c2160c2c12b9e0744b3c438d8ea64f0a187c1090ea60d541ac8665000a3d742188dd502fa0c3cab8435586b216941aa838b8eca573a1aac3550cca0424002808b9e6a0014084957101161d5c46087a9021200149e692de804b0094040967884c722ec35f88010976098a1c4c6a30296183476280992cf10df62d295ce86ab0d541ac4371aae20da4131c26307820dae1df8b8886d31bb425986a72a4d0d8e1e48ac886bf09e46cd435d8aa215a4535435982120a0a1abc563286d0d4e2d4813103b90d4605d83c11a2d0cee09f8eec85e709e49cd41fd85e60a9a096d49f271a0dea091c3910821045e0fe8150821715a437b4109801e006e18c9270801f048c00287290036042c2d48117001e199435191f702125484b24812d078230840bfc6f1279904b6096833a82131994084412d8ac62d8a08bc7670246042c34a88f28217006c0918005022e05fc332817d2c92196c09683c1021630621a1c2a914d905fe0918117001e1ca42d2866506b21a8c3ba91f720860d7208bc01b000a1d4c7ae843106ae045c332817f229e0c3e3ad830f07820d4a0bfcc572cbe05fc63843238782305200dc123000a1ca439b835f0d460d0c0078359003616a433291f70eae22ec400865b213a3f9c7db82a901120a3c218832306a229b425d8ba9078232ea1a8c0bb09760f0465e43238e6e1d5c45c91c306460d441e08c0720b63ed21a8cd0d19de33ec68d86b72b190c8e05d83c11a25006e1ac81230686003c351835f0e6e001432d909d0cca3f9c154808906d63b0c3ab88bb112a0c8c00d814b0bf20d4453695830cf60d8c2448e3486a302ec6e883c11372333c2788cec8037196c21888bb0d7e20041b4801a86471cdc84e86a306d63b0c3ab88bb0cb600146e9835107820c8c05d436b85764f2c9d9436994da12ec1b1c8c10f524f346d7401b9ba212ec00d8d8a86871a8c091876711e60d0a1a8cd1b19de37f467d43439eba10c41af8737000a1d4c1ac86650eae22ec35f83430782414c1a9835086874ef4187c8bb0d7e0c3c12d8342822f048c34a811684cb0994966435f8cca048c2d287290d46579c1ac8357001e410c3ba835d80ee281c1adc31900190d660be812286af1a54091872929150d56394869529150a3e2d4814b0a7a0a3a1a9c8bb0d7e096c65a830d19610d46677830d19a10c8e5de8bdb17062fe42788322868758f45de433d976a2e9421b947484b723043d488bb1002096a19dc90d2cca2dba19bc8c30ff222ec35f85590cde14da196c3c907822aba187cb9f061a2e8a096cb6b16b62d9c05d812d16c1036606c82d2836b1ccc39b8c78827f38fc09f4123850600143a986a31fce427432d8319008a193415383a70cca06d409d830f004215f41968123061241ba196c6a30e5218247ae82b700a23a2c77e920108a602c446f834308424cac2ff840e861f06d414186a31fce011418c865b213a193433282a7074e00143948953061e0c2475192630eaa22ec35f832d07922bac588432d977a3ea45ed430f800a0a0c3518fe7213a196c18c80450c9a19940da832d054e0e9c1548753061e51e4536833707920d5219bc55d17710c3e002865b0506427415483190d463f9c022864d054e0e9c0da872912a61994196875b11761afc18780bb14da29c45dc8fa917ad0cb639486a312a61d9c3048f5d00a23a2c77e84530162103c46f95650f0620220dac1b50cca0cae00281a0836b0a0c3518fe7008a0c6432d909d0c9a199408482a7074e00140da81238552048c154830f87820f244948a6d15a9048e05d8a6d061e27c45f18aa502461d6a0dac2830d463f9c02283190cb64274326866502120a9c1d38753131e1ca400282830d46196c18c8fe70112011484e864d054e0e9c33281090c123d741328081056e111c0178e8b015a02c419584310eb622ec46088c310021ea43fc81b52656120c1e483c109722b220dad1f70b36147c28c840f036a221c1e095071f9a49e450d432ba73e10c41fe875b1176230c40087f9065647dc2cd851f0a3226940da85eb202641bc31c90c686574cac24184b917622d6c5b98f611751042618c865b0d461ca4789895324661d9c821806702110c3e2b18be285c31a543b38eee85a30f2458242c98332119c6474283800a23f2131ccb1240632ca12fc21b0f42002212dc4b30dda120c12d41a38126026436981a284b7) (q (ReplayFast.packedGroup 6 0x478c18782c187820d8a122c0052a5d04a60948005001e54ba094c1290ac6091402d8005108e2cf2122c1290ac6091402d83fd07920eda122c12900b6001415541b18bfa1aac9b4412982520f7c0948005026b2ab41e18b868253016c1fe813507820f24ad8812915920f241e0923511861fe445c91c311821ea445d88010e620ff41958ea70ef617ac37a86ed12064e140cbc2dd24e504a602d83fd026a0f24ad892351172470c0948327032e1a7c2f3838915f104d6002830f026a48d446187f91172470c46087a911762004398800500b60ff41b8866d06562a244d28031011217ac2f286f50ef61ad425b84bb01a616cc18284170926210c4074135a46a22e48e18129000a016c1938197174a1a7c09a4197a46a230c3fc88c10f9622ec4008883000a016c13289a4826b179c1d04129832e04d40948165000a016c1fe800f048a59640d89628848b065c00783bb032e016c002800f17c22fd45518bb7246a442419b419785a2016c1fe824505a2016c09a812902ca0ff41e083c92b62065c1608b04832f48d456488c30ff223043d488bb032e2c44488890f10c10b46002875300b60a3c9de8731000a0c5a147cbeb1782247c5d8424587923044ad84135a85204a609a8245071e001409d805b001e1d4c168800502521cc414742d1acb2496c2be905e85834d0458a4245848a04d602d83fd079256c43a98135000a003c3ad88bb0d7e0b0492d8b0b15f610dc29b42c18ea6016c1e481350eb622ec1fe95b105820b440cb8b1485830f243ad88c30ff223043e588bb1002220c160826515e90b063ad91d711750916002890d000a016c007875711861fe41228be12cb227bc1ce8aa2848b001414742438f121cd421a87551176475c49f41c3948a10dc529405babba070c02d800f0ea60e3c18c8ea1064a090cae082a684870c64022831315120b2c00b93ba8387016c1c78ed082532f045d88aad048627e202dc2c12082003c02d942706321d5c45c881b02520f244ea8abb163604fe19788528253001447f405b86ca0f241e0813f05821cac170805b025224a41968acf11162b342fe946a80b70b04095875711821ea402d836505c209141e4926316021d5c17088bb03862d321b2c2c1000a4eac3ab88bb11060b8405d9469061d0b06aee82c0851f0a3c18bc93f1d9e0c3a160c005001e54bc16083c107920cb41b2896312122b22160c005061e0d549a6893e842f27e45e0934d1761050618c8699151241ec022840a827f0504aee8005001e085c22282e1027e4c243ab88bb112a0c5c1e482c116822cfc57d93d516510b061e493090eae22ec44188b90b4215041d182c11f190c5e10b844526121d5c45d8895001e0014aee82e1027e02ec18b8bed174e4f545ea4317888a085c984875711821ea445d8883062d11160a095dd000a0a3c1b2c9630ac20ef2147c3550ac224fa10bc00500b6003c93187571176085c3dc4141800a016c007814105c20a3cb2a875511821ea43dc836507922cfc15c8b4086cb1d5446087a917da0ae405d428f80b6050417080050eb622ec46088830f52085c18b83c9051e23e218bc2e1000a02ec15c946917510b061a3880a851f0ae4a348afc848b0f7c9e68928842f220c10b83c9169237cc580421797f237cc5d64141abba0014007875b11761afc0a0925b042e0f2497d4217a4b627bc5db8fa5178d050600295dd0eb622ec35f814107920f044b182c11591050635f893f0582279435f82c115323ef45d040c9862600740238eec80b7197c1938005048a17841fe800f0d3e248c861906d2bba193402d82b1051e48ec09d8451267a1b1418b9069081e17d4014802d07d6229cb0880c90b8626c45028ff1007a050416c8216851f5774193933d0d4e0a3c2a0840f0bee0f342d085ac851f4cf435393b70eaa545445d8883000a471c14783df08890bce83d9578848b197caee80050bce04ec2cc87690d3e1dd43868dc70ea6091417942eb8b360baa053c59b014d002e1b2800a870f18541c3444f89f64a7a145c81505164ab4114420987fa0822012c02525cd113639d883e85cb06ec4df400b85ca002a223cbef114d0bce861864d064e41b402282a7074e1a7c002800f0bce254c09d845105e60a3c62e8ec70872363a179c69f12a6430c326832720da011400785e708a20a9c1d3800502760bcc1dd925b176e2e9c21b8ec685e74edc3aa88bb000a0bcc8eb8962888b00145fe80051be62ec221dc1d903ba03b4a2c442f8e2a5272216cf97289910ae3d486ed1a090d661ac8bac88531d6c36f88c111861ea43fc88610dda17942f586af0d5a079ca3743df87920f0456e43d7878232da1e5c3f51176065c19dc3c1199106c61fa88c30ff223043d483c91666245c48c8b4316161564430413f8b4213e409f81b10675065e4418196877b0f244d743bb87822b4a11fce971f2506760dd8945128e0ff40b2878d047e06745e887571d3e153446088c317be1ea43fc85e710c2301a1d2d33d0d4e4df2170c72b05c10e8e4ec8555163d0e865d18389a6165632126cbb5049a27b21b8c88306bf51a405d435997ce247c5de4355938e0f0c4f042f385e60c3e54c83c316e50bce7b1893e85c31d9c34c8f12858310fca6c8ece857f239447189f510c227b2132cdf304c90a3eaa58b4484cb158c2f2843928d216cc2db84b31066) (ReplayFast.packedGroup 6 0x28541978fa7198901e62f286f50dda17ac021c0a710c1001e000875b1176220c08980071c6e0c6434c80bb0bfa3e348fd80c916b61cdc0218e3700f222e440d88bb16e60ccc79f8419081e0f34099836701d2256a064c0010eb622ec4418113000e38dc34c835e814f13740a383d8800f1d6c45d88b910360c64aee840f079a001c1018b5a800f4cb45ae8b7513ce3be45d94001814e00041ab8001000e03245d840078252029c000800702260454092875b11861fe446087a9117620041fe812b0bca17ac37a8ea70dda0f0426e81e705ba034c4bb9260825704a40538001000e044cb118114824b0f0468d41158eb6230c3fc88c10f520ff44a3894517d6301c0ce85e50bd61bd437689f909ba51ea003c129014e00041fe828f000e03261e08cc2800f1d6c46187f911821ea408981bb04c637c44cf89a11bae316c2f285eb0dea1bb4430832f09ba051c0cb40018192158c003811303760ff41fa88bb100223043d488c30ff2032408a88b923861cc43bd80011036220c219940d0dda3d2c092832f078255544b282d0824b0f046064007822606ec1fe83f51176200446087a911861fe406481151172470c398877b00022d6c5b9885d174100062f285eb0dea3a9c9e686ed0b6616f406982dd060a49844078001000e210c41e8493096d04560948115175a0f0465f411587ea22ec06488c30ff223043e5880111060992064c0c9014e045415581130c36150425a8569024e566a08ac0a7022a0f5c09480a7022a55dc0bf92a107ea23043d488bb1002220c39883fd022606ec34c843923c61bb491785f91e961a9c35a83830c021a2208ac0a702520fd446087a917ce2e949e680bb0d3202ec5f38b6307ea22ec4008b7b26ee54e43538be31d12120c7ef40c981920c6409480a71d62045208dc8c30ff223043d488bb10023a9c4304115822a04d42b385590782285208ac3fd026a0fd446187f91172206c46087a91176200439881130376186c08a83c1025e25741979555023632c450987d10249046e9a086f51d4e1bb42f285eb0256046a09ac3cb07ad032609480a707fa577439880c9026a159c321413586b21cc406483f5117604d48eb8b9e826b0fd445c91c30e621dec46187f911821ea445d8801022606ec9a086f5057e3a9c9bb85e50bd624ac095c2dd0b7a51ba064c24d1749029e18c95dd03060b8408985a5081e104407283cd0bc20ff40dd883123f216bc0ff868107f602bc16a82f51e3a150409585df0eaa032427c88bb110604d411e82cb042e029c2ca82eb084a26c47f8803d2b1e0c140f18214842f073c776843123f60d420c1c319081e577410b40e5830603940eb4217879a044c8fc85af0d024d1c10b875b1176475c1e08cd4825304a408987fb0f7a1a7c1938223064a0a6c814422387d650ca101cb7313ca3be45d0412982521cac08985a9116e0c9c2f3869f100e53a403b81af801a20c432f86e8826b220c7c68350825304d408994290ea615f4010861b08a2432409482ed243a0c4c32f933d22e62f2c14d84e703d6430a09ac12902260c842078ed128520bb490e883105360c8420785a521864eec5f293fc8253044c17687530252197c9db8113219250a43a9861b08a200842be875511821f6490e813506264cf45ec86a70c7e09546d741358f7a0f3445291c6825350a43b3869f0642169420780710e163f04094902901263d22094c5a5025203140ff94488227001447e80050406044c2d3872b04fa1a948fb83df02690506353831082270504089832d0446258a0a0c1130282088c49f411384fa080c35281130e56169c8fb81af20d602ea0d7c3170227090c47c81130e6e0502089c36304061d5c45d86bf02260f241e082e4822722ec441859d093a0cdc51484310e1a1c2c31281131dba4bb4b10823d035e26b4464436384fa0f7a19bc6a5093a28a442687ad0e121c2c04b868f056a4dc218bc30b04050c3e4778c9284fb001413e83f51182080c35294d703421a9419083a484fb001413e42d18d6a158c1fa88b923861cc43bd88c30ff223043e588230bd616f43bc80d305661f347c487eb106e2714234847e84fb23e400282030ece1a5c719827d2bba0b42172cacf041a2b2a168c3f511760b441e0893f28fa475a168c73105a20f24172893f06aa49145bc42d18e622a545678acb2226272a0a0c32d028109f6514870d0e1609f2160c4f904fb4bb476e86a71f390956724891f1bcd080e0028202841b10f412a4203841a080c160420d861e080e10683c900b608f49d58202841b016c11e820d065a1cdc101420d95261cdc02d823d04071d5c45d88830872189202dc00500b623f209fc60f285504a634980bf05ea09f202dc00f048a5774094925f027e016c118812924be04fc32f805b07fa00144d281a104060f041e4832d120a240c39b8429241624a42d792a88407001410191bf02832d5c1e18a92827f04a40078753027e44ec1d383191d4219ac0a083e90d3e430c83d82ba827f001402d813f134a159c103c3bd06a904fe18c812900b60b4400283fd134a068418b872f0eaa22e440d820307820f2419683bd027e2b32101c8c30ff223043d488bb100200141aa8031061e555c75386f50bd60b741038203041a2404930431783421d6c46088c30f521fe493c42d1863204a4002815b0eb623e445d85fd1106))))) (q (q (q (ReplayFast.packedGroup 6 0x1aea07ac57b0cc201642bd801b01ea08241188047020908c62ba85a905620772104c0f50af61d2402c801b0412435c0238e3f28c50826158820904431dcc10cc2a3053a0b4a104c57b0aea0904293804b020b0c4c05694e1049103d600d80590af608242ba8105044216a43a4813304821c9cac0945106f654741c08d5301ea075c91b936b29a63b04a1c82a6820b006c02c857b048208242ba8219020a088692089cc84331d2408b859b06f60e0455392370b21041600d8104841311c406180c107ee09220dcc7530af6439c8b9405980b219a40d6c57b029f263c8b9414591523d643604131931e15ec06e8e3f08de45aa078cef720be03a60df938908ce526206ec98f0af6437c12e892d08ce082202cc27f0cd601648f2898105260a3414380dd139a559c9208145029d037613f866b00b2006c19b88fc80b309fc335874927ea006c13d827f0cd60164149828d050e037407887490e4e09e42d48131024246ec01780e906460864570828f039e0bac4e640e984f2006c13f866b00b20a4c146828701ba03c40908131005e16a40dd87490e4e175407481ad0f8e019c4e690dd227e37dc1bc83731fea400495c8403073e1de4a6741ad8e921c9c920884106ea19c2078c74927ea16a4a28814e81bb0a1c146829304fe037471f846f24de273206ec0dd0aea29448b940dd820a045c0a74059803609e413f8293051a0a1c78a805901ba38fc50140dd827619ac3a48727089603c409b82210462037202cc01b051a0a1c78a829304fe09a402c857514a24d1486f905f2c6643fc7fe9141152e29c4184804101a201cc2fd81b906b10166143829304f2169c16f81ad00b10b7e13f828d050e3c54126866b0e921c9c13c844b237600bc1858220820b175486e905d13be45d47378a5f2ab204120a7d05d06c243747e38ffb227e43f484b80df03c6053a0a2c377206d03a62ea8a5f22e903762ea83610962112c0a280dd01d603b433880e914be3ffc8a19101029e426a110c341243d016602c800283db1c540f6407d80c2088416f807c86cb1a9404e85ab26c506f60de90b3037a3ddc82343639c7e49f21afcf15001d098e131902b17090d6639c905486a716c494a43378e4e0cda1a8c5b110d50cde3b291d2865b119c11c4325853a18ba191c8a909be11bc213858e862f1e6484143118e92116a172c5b70bca3c8c84142d59726083c4f742198e3e045ca8182192a390b463588e5e857f41fc265428f8d32128c095802484fb472ca7e4265812e036a131c3bf07822e6a12ac2d91079093671f87ce849352949da424394d6297476b8a8c84831d2439381ed8e3e1c8c521411781e6045c0f640a99dda04c40908385015108c627c81fd1dba553c39080f3246e0dfa111c55f2351087e21c89371be5085e2279403089604c429442158a8a4fe2102c4ef0a8a4cea101caab170a0f2456d41ff85721f1410f41ed8b3607b20fecedd25da5884aa793d303f223220f6c4f915fd07a62aa8b8c827f1d9c09f41b5856e00920d6c09b0005067638e870f23a5065e04c835283230a8c14e8f14830710f421c8d1e82b31aac1884147802608120a2d1bb0e5600bc12084430196126c7ac8248827b0fbc0ac4135810a31aa099c029067e09e473b412f83fa0b32019c113023201ac34b876711e6044c019811900d6186c04e86970b5647b42678e85093629f2095c1450d1100ce0028032824b126c017403380660464092856908c504960198113023201ac34b87670ea623cc0924129994e595a092c3af0ece15f47c191d28067044c30d80330a8216e408c838c8067059408c806b0ece044c0dd809d23a604ac0928ea9006604a4743412b9f063adc15280331d2904a60c78ee6824b06447734119800a0002012c59f035a009208ac09d0d2e3f9c2d58f48800f16ac04e81d9010610341f591d50822001c021819e812b1aac787831111a1010e2e88494800f16ac05281d902325162000c0010226001c04e804300ca2e5a021c11302aa000200bc0950625001e0898001000e005c2d586a52426475404e8ee703b203b4021945925da1e1c76e40178b561a9404e8ee703b203b4aee801681d303a4589907681d307a40f6909a819303447fd40a78ba21b6c928404384261af40fc924b0b1a132a003c113000202742d581d9000e3a5c18c9094800f044c000809d0b561a9400340179e9204f400b9678800f0c647f38409074e3d22000c001000e010c08983191d62150478e80a71c6e1a642b180e90eae22ec2a080c9254103a611881b48193526c08985a911060c8c39b8757101622e2053c11306323ac42a08f1d13a501e618c8f871e41010e08980070a823c741554007800e1d6c45c881b00860c64aee840f079a0f045098c0d065e3e9c6594043800e00040948079022638dc34c875b1176220c46087a91172206c99680a711861fe440083fd0376032439b832f2aaa03a402183c10229010e2f286f50dda17ac7538042822b22ec441946919f103a644183c128d2344a064c1130376591c1e0894b129230542148c1a80f304a400080070eb622ec44188c10f5222e440d932d014e230c3fc83fd022606ec0648737065e555407483c11992259c03c40e98c360f0409740c98c360f044ae40a786321ddcaee840f079a0f0405382e123c651a43818a21061e3e9c66f40a7981e) (q (ReplayFast.packedGroup 6 0x2fa45f587310872073a0d1c7670d26197c1d18be307860edc550843f11e60cea018cbe9178a1cd45f380310176068c5f1940d24be2faa018cbe700621a9c35587af17d5068e5f48bc50e6a1d5c45c91c317ce2e942da833b2b320e8c5f581a317a639bc27995b70efd0a2e5f483f511762f9c0d1833b134a0a2c5d293bd2659068e34c872b0b3647dc5f5940d17c6183c16086990e56166c8fb8beb07462e941e18aa107ea22ec441860f0e9e58041a084f90e561d9c309869912620e3c18c843907ca18940d1912e876f00445f4403180621d5a1d2d0290ee6111c7c9427d84fa075a1d1c3b719fa0e8c0028b7b07922b441d281a719450e8e0028b7b0746001467a83b719fa006c1dd43b7a6460eda1ebc2af13490f2e086852c87772dec08c83a2876f328c1d2c005078a2dea1d1c3c519450e861e48bce873f37cc21c87e309750e76355824086ef47f46024375a7d64f6a1aacee5001d0c5e1e0800501f105f6ab2926e81f302ac4f7809b02fa27bc055c0ab01f105f60da83a281f303e41bb89f9074a27d40be89ed13d24e94172417d81f20e7c1d289f513f215ac0be89ef0cc227c418b87151e2227a42188636862f03e41cf856b2452118a0bec39f01f20e944fa817d13f103e61cf89f9074a27d44fb837513de06d432d839d089227c44f486b101f20c5c1aa80ba873f27e44f383a113ca0edc4f7843f074a27d498b839f13e10ede33389f7036a0e861d089f706ea026c4f743a193d2279ca39866713de10f41d0944111110e864fc83a10cce27bc4f387270b4648ac42f80ba862f27a41d289f513f227aca59831729850eae7f490ed1be50e9633289ef06ea19a44fb43a193d21cec3bb955f13da0e844f788230747199c4fb43a18eee557c4f38edb13d90e7e1ba866113ed05f62b5817d0cb227c20bec9e90e7616843df8f3081570dd44fb817d01550dd61ba811908c50dd600d846286ab213427c8eed009a553a0bec3770e8a05f44f284391be648a444485410fba46b44f4417d86aa18c43a287270eca05f44d189ed0c0e279a0bec17d279e27921aac66913e905f64f88355073e05f44fc4355895e27dca1181b513dd05f64f887450e4e05f434c89e1077e278c1aa92291c6e579c2ba417d81760dd4354867726d212244f789eb02fa0d521cfc4630cc20a04a9a89f0873b15444f4438d910e103a1c2c7450af10e0e2338e16870329c42338a4c86ff56cc4f3437b865e085218ac18506290abe2d586a5055d068603281b4800306840da8000834306840328000839f3d5405d400197e2000400d957080030004ab8404d809a03b40e7813686f31a7437d43778cc227c21bac5fd0c0627bc32d89f0815702ac4f1437188ce2c8a003c3a7000e16ac04e81d9074e0c64b0c9094810b021404386990d1d0c1e34c83068677001419d8bb486cf53ccab493ef0b210d7e1d5850510190d6eaed85d486b31684228435181a612a2191c9b514590c56075823085f7061444e42eb8e8a4c3c46586f8855f027488b428b893a52fa13bc6610cd20a04033835a836b0964007414b8d320b4c43180990369037678a8f4f2129026e0a580dd00ca026c333867c81bb1834304831929de427204dc1e11346199c0f08729013603742b94213863223f204dc65b0296182c237862701360a8c15084848137096435182d304b204d432d814b0c12182c23786270e26026c7628bcb054a0ac414995092bba01aa0a5c25903c21a8c394814b042609da13fcf451192418a13bc77509820b4a109c2590296045c772865b28ba0a8415186670425045e0f08116842715cc4c641e18d461c6c3b387650e221c6438e87690cb6199412c806704fe078403b8a0f04ee0b4a0f0c71d0e221d941ad800d055e0fcc14582a1266506760f0848c80cb1a8c39485ab013a474c8ea819d04261c64032825904fd0b7e68783c1000a2fea147c73b0d564dd213fc7290c5e1dac392427980ce0bec3268a8284bb18ac22842499586043c62c42418b6e4ad474640fb8e3e1c8407d42318a3a53e2116cb9513e2083c5f142098a22115a0f6c4f306a106e62bf85d4835b1ca43b288f0834f0c6412c835e82ef2cc4a4286dd018905ae31d84db250d01fe031807f09a64bca0b4c2d911d1053e08c806a81e303c47108e10828310e437690450c4904ce329945d098904c62d1869d02821bea096d28923e9045e39480dc820b0f2459d40f58a0608b2078ce21163903a67e6817701d205ac0ba8fce81d305dc63a8fc481bb1a848e640a985de489a02cd0511fc605a483e401f88e211bc058960a802f06e400b86610359005e00b80590036007c06e81ad0e9a04cc02c91e5130203d42ba92410a3604844e682b105460a74a4180a926960b2a06ec74d026208244c0804700aa273200fc0170e9a016400d801f23ca263c7c1905f03da05148b580dd287a03a200fc0590af609042ba80f12b0216a407a83ed07de1d3409983372ace0414a2c8e4100a2007c2e89607018904162d481d681eb1d3409689ba81e3006c47e401781ea005c330814e802f03d402c801b01e204144c7866b02622bdc7c1859f03da0c8c08b8a8f22ce21f434e87c3008e005a08bc3612b0a045c1bd81a729c20c54189882a820b03d408242099c7e04dc9ef952c81e304144c78af720be3bdc07889dd22d6167c19141058e92) (ReplayFast.packedGroup 6 0x1415583c5235d014e029891500b60d740bf820680a7016c6dd854100f213dc91d8005051618b478890eb09fa014c78e813680f3150496582590515016e48a800500b60f1411b405b9b76042c873800500b61cd433a90e70216150403c850080b71d944d180050b4217f42a0875723a222ec45c823d1106202c02d834700f207a4055410b9b76439c2d0810b0bfa053c1b0854106ba1cc41fa86ab27ca50c445d88b9238e220c44a880b03e60ffc1139582846f15a4055410ba1ce17f43a98dbb0a82168408594670eae474445d88b91106202c1a380050345042e6dd85a10e563af40858f550e620d72085c54117fe10e408542079f86199427b4107a6ba0dd42c1810682f73afc06286f905de1bea054c2f1015104c62a5839c823b152c17240299f1a02ea011c029004604741564101826202e450f81010cd2288a080c17b0746040451382070202483451342078b6e285a0bdc35101721c9c0bd85410ad628541cd8a1709de03e410385a50f8e288499d8a1d0cca01945118a13086e08da0bdc0051e3a081a080ca170502285408083a301721d942a2817b01f2081c1888a1d21a60814510417b82020e8c4ac8a1905022854278876501720e6c0bd90d329a2479c5108a1326722872140c101074602e42b5800502020e8c2318079040d040614080b90cd2288c0808a2101721d143b287270d32474c49e88f31426286450a84f1246210dc2ab85af0a1222ac36041018262287c50b82c1142e040414742c1943a087c509833701710a3e0ff8a22846f480c428831123861d943b48a27051e2862098c6610171040633180b98172006c098810114460d0451382c10d62287c30786a7067a28741a188bb0d7e285c5128a11060228546278a1325da28642df82368603285c1a08a27063a28642df8300863b04045118341144e0b043588a1f01721d3c098860f2c020ce42314301944a0d0451380b90262040451182c10d62287c30786a7142e13cc3a78551107611749824237942e13cc05c8361067a28741a188bb10ce1afc5128a1515be0f1c1868fa9046e161c1e284410f1d02e6512833d143a0d0c45c91c3142e0d0451389fb006604645098a1113fa0fcc8e29353017228541d185af0b7e168450c83671d820c0400283ae8603423c29a865322ad0b06180833d143a28941a08a270e620b047ab4301944a0d0c19e8a1d0682289c45c91c3142e4dfc50c81310862483c21c8a12858328940808a23068622ec441833d143a04c41a08a271172470c50b937f143223043d486ef06024bc42d7831d0bf21afc11e861d0296016c8d282c114290c7630f8621086208f4907814b00b504c61a188c10f5204045118341144e4f3451041018cca040450e801b0725040650b8a250682289c3988a1102620e8c0808400826328741db8a21068622ec441831d026251a450943b78d261d9c50e8463142e289477094d10b42284c8e28a1487270d0c45c91c3142e0d045138a25029e27ec089803302321d9c5098a11238a4d4c50a83a30e5601c21a8c00508c50d0e1a08a2707ea28921a0ca25000a0cf450e846324be046219eca25000a03e423181a707790c461be83bc85030014103424387822872104d59101f1005e1cb8005002d04ce2d186a50cd20a0418881330412223a099c5a30d4a0c44330813307e60e5c12143118e4e4f3a140c2810679090e18882430682287c1df8a34868356d41f090830d62119c31b85bf22de10c421e8067241e293a19ec34508c50a2e6c9800e84ef119c8ce41498e1a052210bc1e506a108263b38276839f108410441b18b52085a021c59d0085068e0008c0482931c6cb3f40b58c1e02d2084c2590136003a04ac3c1074501b60368be9203e00c45f3866517c2046432f81ce80db00c43348be6806300c45f18661034500c60848be100da407c5f48031023101b680f809511aa0ea414083cd1eb62fac8f28541134a1c9c04a885700da02ec34c92eb1c6e0522084c1090cce2fa2084c09511824c3204ad01f012a2fa4018811917c206c412c81088363025480f8be90062046404d8be08347407c5f480310232196c5f0403197d201b405d86eb203e0e8c0d88be32b322fac32d8be100620f0c0d18aa08363407c31887330515025604a806d01764bac4cd4095812a2e9403680bb0d3202f63d487d30f92478c21c85f906d101b680f806d03622fa41c9953f17d61aac05e8be10bfa0cf49b48ba4867b407c03681b117d20e4ca9f8beb017a0f5c5f041b1817a2f84036901f0ea600c4352967517d60f9c3d780f90ad21a9c3ad8e2b118102f632d80bd17c5052649e833c817b407c84e8667055229b45f4406da03e01b45f080bd17d2196c84e834317c502f603680958cce2f82036cb63203e186c2fe811917d21c9c5e28743068202545d281b117d61d1405e80f912fe052421c855317ee42ac852806d0ec249047e341b18e4e1d0c04a81b11749025635285a727422fac1d183db01290d065e2820506750a2e3ab88c10f522f9c5f1925f26f22faa0e7cbe3074626643a983b70862055401841a387ea22e48e188bb112a219c35f88830e621d4c498856d01761d9c32f860f05162f4c0d18197178a4dfc35380cb1d5a2c9a0d1c7530daa0cea018cbe90346497c5f583f51176219c01841a3974a068c3658be308720eda0d1cba50346))) (q (ReplayFast.packedGroup 6 0x3cac0aa824885f317ec3018e5c8557058419781ff0e8a4cc43a582df28421f946c88dcd1fd238b20ffc1050e8a05843a582df01f61d3439781ff0cca0be20ffd33103fe381463f8e4b08ce0cbc44641ffa66207fc6348e17065e0aaa0ffc1ff1bd60d4c71c42f99ce2393c64a8e1b1c7a180c178c32f1b21076623387130b620be42418301234106b663481d91c1d04163a281610e960b7c07d874d020a0cec6e28c591b9a0cbc0d68ddd0bf636420d6c573037e2a748ce41058e8a4cc40b0874b05be03ec3a6872f020a31a40ec8e0f035a3df20ecc32f0bf64c747938851069a142a082c7450e960b7c0b08ed703b23914032810483b31d143a582df1dae0bc471681d91fb50bc63a2874b05be03ec1a942378bf60cbca108f2d0fca0d3479541618e8a03ec002806d177e08dc0b042458e261c5497687811db905863a2874b05be00145e78bf30e9a2db43978160846f00143a28bbf179e1d2c16f871304b21a8c31781d9886214fa0cfc205017505865c2833309de17ec43a894d175e4d5410140fb8e8a3752053cbaf07823302021c1090085024e34a8324808709140214083915229da021c0430fa9014e9c886bc80870bc492f8119014e010c00280830126067c044809d01f60584a1380530eb222ec4008867063e0f041d187f11a05058605887c7034a1c24385830681f7029c0cf8099013a020c04980b124be010c3b981d103a608dc0d281d92bba0584a8380fb060f1b042708306846f029c0cf809d0632022475880a70b520bc492f8119008608dc19a41d9849e076219ac0050eb622ec400833507820c7a19acc1716fa33a46658a1d0e6e444a18fcbd5017659345d341d9870e00ba0cfc0a7008610ec3b98f1b05363f9a041c08301023e3c0ec4093814e010c0cf941b0822024c06d829907490bc605380431f0e09148fc85cd033e51fc207424587d61f5206ec1190489010e0218109014f001492f827c8087010c00295dd014e1d942e883190b3e103c20883e90f0a506c04994950b160374814876f15c10376049829901b5029e2cf842c8087010c05380dd05e200960568fb90d32067c049828b00490bc606e8fb9283650743b1871507ba069206ec4a1085e25a2053d1f1023204241224043808604248f88119000a029c38a87090e5e1d2c0298755117654bc44a859f293a3af424183c10719029e02191f10232042400286bd0d821a9ca9780a71f720372053c6a7014e1b34b2a80530eaa23041e0842a81bb167c08c81092836024cb0380fd0782305c39b832f0eae22ec46088170f520d3c376823d20da3412021d1f102320424002893505e216749d0870d0e12010c2c886bd0d82506c18f8f3d01ba26f2178d1f1023200140848b650e6e256403682f1176e15643aa8bc711761afc0028bb7066a2e9a178c005017647c408c81090eca1cac2f38ec10002120c02986e117da1d2c05382f0877b235c007438d9a0a34048588d0283e307c41c643bb86ae2b8a179c2f324c90d7e002835f17910b6e6f582df0c060b6a1dbc3992a110b6e6c68deb1f36373210bc1e505b6085c17fc7c105fd0dae1b58b7286bf0f0466e435786ae1d6c02987570e661cd41af83c1078a327cacc8cdc86bf1d5c1ab80050eb6014c3998735179256640028b7686af1d6c1fa8d4507ea1d6c02982e106ad053e0a7835e82d7053c0b543af829e19221d0c14f0a090e760a792b084d7053c1354393829e4a4a1c8c14f09910e360a787d685ff053c17f42b3829e0aca1bac14f25e50d9e0a7926086bb438c456837886a33f447ee43438b9a09fa1a0c005074107e60fb81f913750cf63b089cc86730f8c28182ba866f001493b430399e20014181431d97aa0f046744317800a071a189c0af01624f72180c7810d110bc604584a68307027474240b9862e02e2080c0050201053e0c1800505e2053a0c1c3c5029f053c0c1831302320014180810912650c060a78183062604641808109029d0c4e00d8182862304ec395956e86030f044b842f98b6246d4279873f08ce152c9ac414f829e0014417892505e30efc490418392c20f040028924829f4c8c0028941078225ca0a5c113029e004439585a90f8d00460a58033029e04643a994b70306347c61284390d321cdc00887591a7622ec4608801017a12cc9a48d3e830700cc08c818312710bbe64f83c1000a2e320a5c005077e0f14019806d16e6046448f9016809f001480b40258b3e052c027802485cb49ec2e142c18b3a4e82155c60311660ae2147cbc7176e151c5d340d5862603540ec405985f20162145d38b05a50a068628113259d09f608c952e849f00b434c8617056e093a092c0870249093e3458cd70d1d036615880d9062508fe2d588fc846f0464abe4227a88e26dc70f4223886e088a00ac15f071a0054ae5410181f20f0408042078c563d4a0f4c60f0c964774344417f85a608fc16540238046559a09bc6671bfd042e2378471005a144a055c54b0899016e15089cc80a7014c055904100b502ae2a880ab0aba2c1c085839b12c62eca085c3c7207502aea6a805b80b600143a995a32779016e002805b0a9a01e604a806c80b7016c0a7800500a615042b1806d1bfe269c1e48b191d7213f427d824f0515016e00280530a82016c1c880ab00f216a413e8eb88157014c002812700f326942a6867480b7) (q (ReplayFast.packedGroup 6 0x194c438860f1775017e0f0837c8023017c0d0809301ae004402180fb800a54ca06bc09301f608ac3328043000a035a07dc0fb000a024c03c855900020d5c46187f911821ea4021800524f255c2050c0050141035e03c9533202e247c050c36b078a0942049c0d70086017c04985a5021e047c3b280a081af017c7c38959290a0c4c0bb80930eca017c2d280a1ab9e3bd2049c05f0002024c367948500022d2c4ac82ed27b9024e5a585a512b2010c08786c51e16254434980930d820f3c2e78f3b04fe035c37d40938d2e168c36283792a360ca40bd405f80860a0a00ac5a3028d00060028709000204e400a8043291a23f200ac09300be04143a5874505be00540028baf179e0eac5f9405f82720004384805f02aa0284021813900021d34384948d022654ea0aac1b501431d2c0aa8139014200043a2869505be041438495e707922c8c58183710b8d05560008275014304e4000871323c21b14349868902aa168c24b951b014105563a2800112b21d2c09c91e10d261c4c362868909be1d34856864d02aa4cc416f810510fa11442339125240a464431a8851263a05841d58c468127024c09c41558e8a00044ac93310e960b7c09c81050e9a1cbc3848c691c1e0cbc2fd87a511023fcc02f8d96827304e43a6810f002a478209cc1390002055434e8eab0f02438a0aac74d021e00540aa87450e960b7c17c800112b24cc4082872f10fa05840ae9275065e0d2c37f8c6882c332241bd8e0e82ab1d143a6810f002a0414002816082731d340878015000225643a293310e960b7c08280050e5e1c243b281390dd605545f98bdd01760ddc0d695bd1e062eba0aac10f22c6043c16f82f912b2067c1979275087e06fc0aa8db0837f00143b281ada3a60a020cfc10f295d04e60008709279e04e20aec959021e10f40ae940710a24c7447741398e8a1d340878015020a001409c8161979e067c5f9413980021d34087874512b20054998872f02c239c47308c9502720cbc43241618e8a1d340878001002a04143bb8161061e31a41028c8882c300043b2870900e21d143a6810f0e960b7c00a82f9020a0cbc43e821506822c8a087c04300d500563a28001002a043a0aac603065e1edc3ed81db2161043e002876506fa4312082c1050212043a00ac001022e1d941be874d0e8a0014af295dd0562005405c813b070a03a2087c745000a2efc0008765020a0df497e41058002256400287450e9a1d2c39780fb05be4cc45df8dc518b237742fd832f0f6a1c1c3db881d0fea1f6c08293c71bd62efc1978dcd2bba436c05c8d8d05b63e9c1dc91c8820b00143a2800101f62efc384948d25f903ee021804e81270004384805e80030414021804f0e9a0414008874b000a024c0878001051e2fb2000c005020a010c3a68011021e4ca4082874d0022043c1e08cdb020a1d34008810f0792000439780fb0eb2024c0aa83c10f56257445c881b065e55541e2811a82ab010c1e28d26821f001439780fb020a010c000875901261d34087806b06d610dc12d410f81260414002872f01f6010c00087591172206c45d86bf0e9a01ac0aa850b265e043c1e283c10692326c0b09555023601e20b0c3c5129e046c6154155801e08f427790d10a0e0f1412d8d2080031d34082801102aa010c00280010cca55045c9415581f604143a6801101260f143a680432732010c35f869b008619941e08caa81271d34082804300d61a5c122801101f6001439781550eb222ec35f886701264b94284843102c23a7412992ce82c31d340828011008600148b68bd48127001439780fb020a010c3ac88bb0d7e1d340358245012610c4186920317860f240328b1681271d34082804300d61a5c389862f0e9a0414021806b0e961d143898573153a024c14d848482ab04143a6804300d6091407d872f000a1d6445d86bf299210c40aa87131c0105560089328820b04140aa8709058105563a2874b05be1d340aa8c5918d2151c62341558e8a05546d18e0506761d2c2a382de82ab05540b087450e960b7c0d681bf09de0f0411b8d06837f1d140b083c119a506b63a5874501f606b43898e0128ba15cc0df919c835b05543a2874b05be03ec0d6920310ae1f2c8d641ad8e2610c4700415582c21d14675410582c21d143a582df01f61d343978713266204140aa8e051b8a37ec6cb8437035a4f442848e1710ae1a5433287d30f520da470d4155820a1d143a582df01f61d34397815518b231fc6398c470b620cb20aac1050e8a1d2c16f815503b207fc10f8d9e83ff1d143a582df03b217ec0aa82f102c1076e1e2821c83b305543a2933101f607646e685b10e8a1d2c94782de83b304143a2874b05be07642a38d9e83b305843a281d90782341a0ecc74502c205542d8832f020a1d2c16f80fb0e5e07646c886031b620e0c11c41d982aa1a543a2874b05be03ec2b98a9d03b105560b081050e8a4cc43a582df01f61cbc19d8da302aa17ec3018e451c9615cc54e827682ab0cbc21b894c820b1d140b0874b05be03ec3a6872f020a07fc17c81db02aa0cec72282051c95076e9988dc518d237ec197931d0e0e253442887f50862142c07e810f03b62c8a0aac7450e960b7c08281ff05f205843a682ab02aa0cc460f41558e8a1d2c16f810503fe0be4155874d18b24cc40b080fb0e5e1c1c4a687e50862) (ReplayFast.packedGroup 6 0x6c080806b0b4a0c6420780e5009a0a6c0bf404d89f23bb402695e10ca626c401e816d201101ae78d95dd0b4a0ea42bc85f680b7341c1e0800517e5009e35285a300f1005628b8a7c8027004c00a829b23c90056009829d0392004c3b28015021e168c2b5801304ba0cf200ac0130eca25643a2856b01ea005419e845100ae0ab42d186a5057d005612c801380d60c6c035801305424792009c06b002617b4987856b0b461d1435e801509ce199c0414015800a1dcc47b87450eca0894096866708a20a8c02d4013802602dc2e680ae802715ac2b880a90026009caf191f5002a114c19e40158d4a026c00a40a9815203142e780afaa461d9403c86a52b9e02bca8d80c4815f4c3c2738083854615ac228833c80d725643a2876500d60b2ca518083015e17c4a91856b026a4c640df4135826a01aca5182cb0106546c0a440af92b2173c1a14083810615ac4ac806b294602bc16587450eca025434c81be8107479415281470cc201aca5185f111522f2a035c1cb0ee6168c2d285a1059a01140ec806b0cce020c2fa4149818a3d14a05406b8cb2114459889590e8a1d945e5864b03d2191c32892270292409c03541d9839617b498785a50b4601142d0866708a20cf43258980839717dc0a5856b0ae2199c1588451067a07263308980826715c407c856b24b604cc18441c793a213cc0e341478cce051a0e3c9c913a227544eb832f0e864be20a3cbff06b217da045c147011506fe0a38338836b051c62441af828e58c20d6c147040d069e0a38200833f051c8ac417d828e05f207ac14701e9062e0a38364825b051c096413f828e04fa0bbc1470f8d054e0a3815282af051c434414b828e4e820a1c147116d046e0a395648233051c8e94117828e22ba077c14701dd044e0a38234821f051c44240f1828e210204ac14723ed01e60a3877480d7051c3924065800a01e2007c00f04b200c2007c031001e0194018800500d6025430483551eba10c4007899711f6045c2ae875b134a22ec46088c30d7e1f2c3d487f9124e1bb437a847d0902143c07885e503ce05cc06982112aae0b7403182fe812b0254195406b806201ac1aa8719077901ae018865b021e025403583bb11821ea407f80050dda1d4c86081a280d700c404a8005021e196c9db855d0eaa22ec44a806b0ea6044c0d183c9213a2d345a48b5305524f12089c10f0cb64edc2ae875511821ea403583fd001e045c84e82a9022602ec1e48b51123605dc59b41138aba280437686ab2ca6242a078c3c9039617ac03640dd8b3a057204ac665006101c60a3948c8063051c01880710296044ca46806a80e303ec018c39b04fa00c40388119012a001c965819f07820e8c398920b0b6e336a04ac03100e206ec3a9804302320ff404a8c8b1c8e270c6d687370ac61d6490588bb0d7e03740b294290236398a06ec5af1b5a2a1c1118ddf0af6514c0784095828e01c408c8731012a1a7ca14893d259605743ac88b92386216c0c58c7714e63c1c6ff409580e2046402183f511861fe404a8e431db2055a04ac03100e20fd418c81bb02320ff406e92cb034e0fd446187f911821ea439886ed1e961acc35a809502860f044b741438bca17ac0a181e706cd069e47a8a45023629ca06ec1bb07fa05941d3840921ba44fc1e680d30d02471c0f386b50422204c1824071828e0374a4681a70062046402183c11a064b4c682832100e206bc3de4183828e5234352818323a60274a6f9283264e0a54b3c41a78062067e02181190bd100c60a3811900860e6c5b28bf50e6e067c5f881a70eaa22ec46086bf0f524f3405d869900625774a4682e112a603e45518bb72bd60572018c11917e200c4021811917ea4bbc0188119270e2d920d3c5690ac6157407c806d20822eda0cfc39b008604645fa83f51172470c0cf806d00862fd40c5952e833f051c1cd811900862fd419383f51172216c0cf869f16ca50a44a980f902ba3c1c5e3419f8ad23ac407c418b828e0c8434f8389127a0572046c9b3011905760ae818b062d0576991815c83170f1419b417b8d5602ea0aec00502f649dc0ae922482f700140e3815d800a057418e8105060505de39883f51172470c3bd88c30ff2158c9bb88231e9617ac35a85bd01a60d9a0aec303034e05720b0d41710aa21720aec00502ba0f0454f415d959e0f245bc41479efe0a94748814702c205743b7961b0df5051e0a381770e521cac2288f98828f051c7cc817788ee3e8a0a3cfa30e521cac3b78771028e05840ae837902f63eac2698f1f02ba3dc402e817702c21bac0a78f9104ca22b20bdcf1f02ba3dc40bb87290e56107c77f8a7d20ae3acc06d8ecd1e6e22b40b981c90a763e420bbc1771f661dc4393872b0be615ca0bbc7710a8217bcad341619d2205ec0bb815d0e521c9cadd8f4d031656bc7d9866b0c623dfc14d81611e6e3bacad692a30f620b140b68f1e8317062c7d184791f66067c14d8f7e833f1ca4393866b0c6205dc7a6815d2b7605ec3958f372b5a4a8c3d882c502ca15e20c5c7290e5611440bb8f4d02f61dc43b7841d2b42415caec8eb31e6e18c44c5417b82ba3dc20bbc2911efd0586393872b031615e20aec2a11efd055668e8d190d563452046c4af0119047e08f86b70d52398a09cce55161e395a08fc2d11cb5041600d811881af0ac441a8e848127)))) (q (q (ReplayFast.packedGroup 6 0x3d40d589c103ae4204017813f015e04840b080a8804b1284026859f292a039c01241598a8609020a1c0e5023a000c04181390d62035a0a0c11d01ae000a08ec083005a04bc09a81a30cb604e4026806d023a03d2055c06d015616dc07a40ab834601b43bb920d027205040ae80f50156152c78683b30175050630784f903f904c62bd81b0824704c407a40d781061bb445188010872421c0218141047a048c0a180d70632099cb07414387a202ea091d3690dfa3dca089c483216204e2084c3c101c9027e1d180fd03da026a04bc19f053d01de3b2811304c101be0cf927a80b719a4002802c807b0cc41978090805b003409a4029800a04d2006c321124600a400680270f7a4a7404b835c801b1ef4332800d02460c8401680ad082205ec190869f0df60bf4353866500060aa4401804302b61e52016c3210d3e1bec3538665001a11440918029009a0e6c001892324ca0aa440180430d923b440fd95dd054a02e4084813b04da3f22014c00d064219941fe869f2bba02e42be8021005206ec02c811900f2048c228802d03a60744158879c805b0c848a68ed107fa41b48198299050a402c894806f04a900a61cd95dd001a00842be8109027641ba006c01b0052179c1cd892306421a7c01685a1039a050caee803d24ae003445690e305e500f603b94e9206a09347a3402dabba1ef4014892306421a7c05c8ed102f60bd40bf906d0562197c37d802d02860c2c36286c724aa26ac7f0809f03820064172402d86421a7c37d86a7055202e43de86650006010c4018431007a07ac3c8802d0af628da01ec5e70f7a0c8434f86fb091e0574014839b0d9a139c01e919700b616cc0ac417f85363b420bdc29b218501c61e4807081c70f04053405b80b601b41e480e280b700a409a40038006016a0acc003125d0556001815482a3000ca7341498006089a0a3c0031b4904e600182de826b000c131412f8006080a093c0030389048e001887c823f000c555410980062772082c00326a10406001894281fb000c67140fb8006381207ac003179d03960018bae81c7000c59d40d780062e6a05dc003170902be0018b6c8153000c5df40a780063472051c0031c3d02860018e528137000c660409980063462048c003183d022e0018cd28113000c4ba408380063022038c00315b5010e00180428093022c25340439a2a0014119400f800630240bd81a28007003c0014033823e04e2018c4f902b9003e0d080310036003a001c109000a000ca974031800603ea008c0d3042d000e008801b00621a641ab88c10f5222ec4008883000a000c21c91e31be617e409483690cbe55c2018c3571176220c002800328d24b7a001c105000500a602c88068023186c01840038142020c0148003057a00a41e4803306ae22ec44a85fd11063e3411e91fb0862038c0018acd078200a2001c02900660d5c45d88951106004403880030bfa47ec7c683c5086208f407183c115ba010c56340038022020c014803306ae22ec001911107820122001c01100660d5c45d86bf1fd2000c041802901fa0222038c01100660d5c45d86bf1fd2000c0418029110601c407e827301130f04667804901123bb2038c01100660d5c45d86bf1fd21cd4001859d010600a444a88830d4a44441e080490ada056456c85e712c501260388ad680230f24014400380520f04014803306ae22ec04c80fd222208f404180030d4a0f140088c9f071e0242008c011013203f4019802906ae22ec2fe911102ba22e439a84f3014d0046014803306ae22ec0418011009224a204cc03306ae22ec0148083002201241a28883013200a404d801100660d5c45d808300920d1405188f90bfa00a41a2867509da00a4019835711721cd4053c3470f49026e0198357117600a4041801100920d144418f8d11f101262d3809d03ba02742d388830d4a03f488884cf086247ec0384003805200cc1ab88bb0d4a000c07e804722220f0411e80110092049c06c4049810600cc1ab88bb0052000c07e83c10022444411e83451106012404cc43123f623e2024d0d70b4e011c0248395031e1484149863c802300cc1ab88bb0d7e05741068083005222544418011199e3354398856d12c5012635280d8800700cc1ab88bb1106000c21891fb0052020c1a2819111f1000e019835711761afc0ae820d010600a444186a5013208f4024824b1f1a0f040018cce813300a40198099013a0ac41ca809b082200a41a2809d11f9026e1a28212813300a41a286a51fce08fc70c40038b4e13340014091863204ba044c4312b7101c611e8f1506324d7a014c071000a00cc1ab88bb1106020c014823d112a02ec2fe91fb0862038c47e4083800a01c447e8767023101c600d803280d7163c0ae405f82a2057202cc04d0ece1dac3b287690eda057402c83191e2a0b3402f8123081e10444188e972c6a3e7c0eb818d104d017e02c876b06320b4c04c80d900b21dac18c82cd26f60ff426a84ad00c20b640ce840f257e4c7c0d4836680b30a74048404d80be0c642078f1b0752006c00281831f0e1694018805b009a25641f583e90876029c18980c501122cc41cf82de809b006c18c840f1062006c18c840f24aa3c6c1d4801b0062016c2d28183000a0c6420795dd0202029c21c80d701ca47e455b85df00b2060c03887e1000a577478e82311e36) (q (ReplayFast.packedGroup 6 0xac48168835018e425c02785750a3a459401f866105260a7400f911921fa45a410d898b05b21e8420a8465072209ba00bc001002e00140b2804f00a6417407990b901c20ac42ba955b205a075400983610cd200ec62e83090cc20a4c14e801f14e2446487e916908c209aca2a4017800205940278f810ad6578caad8667002d014e44e80ad1069013e00090dd02ca45cc0b78175212e417491e836e80072264001404d800a31b2025c00728ba2da2024c0010ad63cca022c3970001010e027803da6460002014c43d0b9500963338000803312047798838801f1e7c029886d1cd9001e000800f0cce001a007c001075a000435d8715001e147c2d485a70ee6066c0228218801b19840004007800e000400787150d7613ec00c40078b4e1454672956711220034017841d000e009414e898c804b001c2d3956719ca14540068891005e10743b980d91319001e28a800d0b52000402c851f086200141d683970cce0a94330800701d203e41e481c680430f1451a400f8002148493f852524ba001400783ad06c6006600082a50cc2082a007c001000a1aec3308749001e0114110400f979611bc23880f71c7d00360008019001e1494023800d0cc211ba007c0012b0a015c02894a30096003c15086ba8037467c8d384792029003e00087470ebe51744c6400d80aa2f2a003c0010b4e1db422a956702be00143a480f106da1aea000c0010051000e32980068003000c000813f000a003407a800d000a003c1e08082801f003400780a10036052400283c100da02bc2a595fa801b003c0068021074603f4053854b020a4e0c353815509064d5a007c003006200340108005001e04bc1e0934f004a0e8c07e80a701360544218854b020a17940aa88770d3200f440092e0807b00c402c80072b2a0d6a012c00300b21a947d8809d02620c64145402180060004002800f01c60014007813f027200941e08020800300042d3814a8043054490640078062044a001c003018a0014000814b0b5604ba001c345025e000c00087650231000e0518029009a0f041d180a70116000c32d81390d62056407e400380520c640018eb10171000e00183c10116001c04d843f0052013405383a30ab646a435f887702a21792003c0030782029c044802901460d140038115055e010a003c3191e2a095c352809d051616ac1d380071dce1024a6f83e501da4a6c5d580e5024a02ac065887300d5000601e83c10052577405c808500e201242f085770042000492f897f000a24ec0574085800a03d401e4071807a001407a802900e2021471b900d058e3ac2042c005023e00f2038c03d000a047c01e800502120214451881d00e202e401e83c10092153c014803d00b600140d185e50b5e47c405783331f4e0f34379408580e2012401485a90172153c01e805b000a225404280310782068c2f281770b5e010c08991f101cd01c671b85a9017221e44028877112a00a401e800507821a8c0bb8003008617f403886790762497c0484071800a016c0d18029007a1a9c03887af079a024677c80ae810b219c2d480490b623ebc0bb804280e31a9c35481430df101260028135000a01240a0806c80930f0401ec029027e001403880bb0136016c04c8043074604dc01e8139010a180c354885710f6577405c8049011603f404f854f006219dc2f284830b5e044a024c10d0ab63eb42e280a90716000a01ec0710086026c09b80fd0eca0e8c04a80d70ff202d404585a9000617f400280bb24be577401e80910172041c2a780310bca16bc02440d7800a02ec410831924be577401e809110a602e205ac0030bfa001405d941709de1f94a10925f0121025607e83a32b9e48440548127272902163d482b9027101c6014813f0d3201c401480850116000400280bb00b602641d195dd01723eb42ad86bf032502160028e37025d01c634c800501760254054807080a739b402981b880f311e487740278d4a19843158287004e015c1cc82290e9201e438f8721022e069ca9580b480f3051c0428399050e009c114824b175650e406580790b56037406b812b027a036c0d2412b873204ac08e4147850e009c0ad833f28721d24391814702a6121c2654147850e009c19f9439059e0e644ab82bb017e030c2ee8907028e05760d9811c82b718ac02b839904521d247f68116828f1a9406e84ca818b001400740bd817a0312078c0f106c5050e3a5813882635744098411d823a45c20a0c04d025d04fe0269323026f001409740f5878203d2091ca3f0385048684b816721b904768ba85812171044e02c806a820b152c12041018062016429140fb800a2e52051c0050049028608280a10b62028a073c11300931d2c3b286c100d61b6c02440e58afe492a06bc57f036d03162ca815c817b12740ae40ab89fe0572054c59f02b901662cd815c805b04dc07d401588420052013c749076d00960168146801f003c01681a2801f020c08e8003001e057401280e5025e04d4026806d024616cc021920d0d32093c09c80d7292e02f435380a910f63a240cb85e50a8239f2012c00f02ba1bac08e8003010604bc09a8059004e01b409185b3008602ac76d80a8801f003c07287690b3a1a9403c400f8dd604740018083020212bc0a180bb025e04d42cf804d00da0504353800f1ea23ab434c82b51d12128c2508025018a) (ReplayFast.packedGroup 6 0x42ac887919d09a600dc03d83af14160534533407d8aa6152c53c407b933a11e40b890a680f33f8c03c90f4807b1394003829f0bb213ec290400f807a003a009c03d01f50006009800080ef07240004075807a0b22039c1f9000101c601e837e80d700f4175800080d300f41164063807a0b52030c03d05c5017e01e819880bb26040004059807a54ca02bc03d2ae1015601e8c8e80a700f44fe404f807a3cd2025d4090001011e3af800080831d14000403f807a0bba01dc03d1a5900e601e8aee806b00f41f84033807a28f2017c03d172900ae01e8b98804f00f45c94023807a2e72010c7610001007e2b58000803b0eb40004017807a2ce4a474011807a0fca005c03d025100260008f81003a00442b780090016005c3348021003e273412e80270982043a00fc29d0011005e0048017053a3fea00bc001004244fc023801f22320b64004801d002215bc00b8661109211c4454916509a245d401c839d03ce4372005c009053a0004010800b00120074008856f1f0200143ae86610cce11c44e681ad2bae415a010c2970011002e01e84d10182030c89f8e3b008e007c88c82d900c2004400e801700420acc1ba87b10016425c0c481851ff6417471490dc803f0a1c004c0010cd2000400e80110ade00bc33086670012586c238945d22ee02dc058801e8013000401182690066199c330801121fa3fec01b82a70056086c00e856f00122732019c2a30065007e0609165003e1a6404940338002004400e8189212e063c82e80df21fa010486e81e3005645c4011821b00c244fc16c80d30cc21e4c8b48f59115211bc8bb84d708260e4a017c001005645c487e80230436007400887450cc205148b4802f0312063c151909720ba437489f81e30082037c06982d90f2500be0008745003a004433081450cce00ac87e8023043609a42b78ffb054e273401b800988a20ab486e84af1ff645c48b4841b09a6005c06780730f624a8c3ff800921f612448bb866d0fda0304274818b02b900ae00090fd0046086c00e80110ade005c329866700563fec4e684bf083e43748169239006a4172015c0010cc20074008865322d2021c00b8189031e01d4151909720ba437489f80df03c6034c16c816b22ee14cc89a82e922b622b48ba84d90a6a07c2011d1190526000487e801d002215bc7c080171ff601743ae828d0cc2199c89f80c92b3a1ec43d987ff1366008c8b489cd055a1144af884af011e40b40408051097e130c01781cf022e45c4209842309a61244015807704f21934339402b8cda09ec1b982bb2af619ca011cf811eb2194c085815722ee45c413d961706e60b74749909703de456a008c0010cc245cc008802300763fea011c001007a00448f2829322320a7487e802306c211c423780c1051200ac0b1846c80470004008804b23ca19a4011803f22ee0b9c4748471018251748b286670546007c89f80330f4240b201fc4e70dcd00ce040801d00ea137c5dd809305861a42011c0c308e1007e019843d01fd0046000917322d211e423a8ffb22ca0a8c89f801f0cce0a4c14e84bf223243f48b88011004605a4027915b05fa0bd48bb91350ce618ec4144023800245a48b984791ff600743338293053a43f423a9165097e45c400880bf2232086c01182a3227e0d8486e816301a6446484b846d03c60bf40b591768023000401e805306c2134c8b984791ff611d4151913f22320b648f2801d002e43740698011212e11b4297807b07f207dc85c4011807a034c269821b05b2018c00b818100d241748ad8041074200fc0f2814f00221e4c3f995ad001221bc081824680a700f4000917308f23fec151913f22320b648f28169257a013c8ad90dd01a601fc0ef83f6809f0b6401f804781a6437201fd2bd00fe00860f290dc803f00048b984791ff6479433482a3019a40b489f8063053a43f4149911905b2086c4c587a111d20024232917700ce19b400f82f705fa44d48ad807d07aa101a00fc03d06c2446416c86e71e120a248ba915b03e6061c20190dc803b000401091e522e6003400f916908f211d47fd916505620074151902d0cd20a4c14e822f227e446487e825f22ed007e006803f003e3fea01fc00d004245cc01dc47b28ba4592010c0010042013c01f803b0cce3b9c228403f80020084023800d009e47e4454803b002e45944e682b1014a00fa027c00d009e4594010803b20ba005c002838128ba45a2027c047004200ec82e8017000a013c00086670266048a027c001008e008401d905d002e0014331865d02460e0487188a922d100d600080cf006a199c0398451011a1eca023c0210ae900fe3338122804300f4006803f22d2001400b80f9008e119c0104047807a001400b8322807f0004329856b002e22a44c0853122e900ee00080051f0200ec8b2875d007e005c33386611152137c8ba847109ce1b04023856b0a61011e09d81230b56131c2628697035e4fea01fc0051f0245a4031803b139a0ac4029829d054640b414990dd212e43f489f911903c60b644c58465080a061a01dc231248200043ae862701dd005e86e8005002e3fec0b2817902e6570c8b9905d062a03ac4e6938d0ca603cc17d811d0182017c94091f4802f0004002801702424174023804f02ca00ec2b5955d027603b42d280d4807700040b280170242417402388c7227e))) (q (ReplayFast.packedGroup 5 0x260068009000600440078777003a011402d80f9002e157ca2a8bbc8023003c3bb8045002e0214010801122420224882821b010e451c16c808b200e18cc0068047105a1fcc951827100ae4634037804c801f003c0368001009d003e001801d01f2022c0068045008e008400985e119e6083c00a8633001e025c0108078802b000c2f0805b003a33cc009802517ea2f0403f8c068027000c021801d01f20094013801300da156c006843d005e0064779802910ee05cc2f54013804a009c0098003011d004e00a800d002500560008023262e00aa004d259005d001e0218003804a022c0018005003a0024003800100da4e9407c808308620084006807900d2018c107807d007d003e02280c3018200d40254007801a001a004c0770005001e0048089010e3c540108003010a0224004801b01160074003805d000a1d940208bcb089600540da92a5017a000c020802100b602140448009003600143b2801d011601745e5844b062206d4000804512fe003c05f806b0d4e1a0c016401b800e000c022805b0002010408085290a46003c225871f0e4602cc05f80c1237608ec03582b70dc500260018045008200744bf808b0042017400080050eca2f2c218817d023611540808051001e01cc07481bd2a1a071a001c045004200c400f85e10012004400181b903e9000e008800301190026018801b0202000c004808b00a9006e045801f00be152c2d885e1037243dc01e90751f76011c0038005002240640b98053032a2284060801a807b007c02f854b0012022c857901902da00f2018c007003e17840088521006206e40fa805f0a9616c48d3401f803e0124030405580be00740068087010a014c02a80750aa60d4404890f1215211cc896403d803a014a00fc01100ca007c00685a10bde00f4046409188ce154c8074057800a015a015c05b0055015e358805b00ad023e21e8042811b022c026400987a60022045c2a50011011e023800881130a6c004402180420022043c2a1001102161488008803704b400d401d803a0022022c0450011020e00480211795006621e8018810310f498b407f887a00de7798877006e17aa03ed1ad28324b52019c3c5006501ee21e8e6a806f155c21e8ef3080a46e200dc04d003600dc02f404da00a45fc23c9184802f005c5628022806f16c42df804c805b2f2c004801d0862000400682a100fa00b480991312346454c855910f233a0b6426980d1006e01ec1d7807f029a2a42016c02d00fe152c53a886f14e501fe1af886f14c500b62b28553005a21bc1af407d8002002400e807f00fa299c2b28e0280ff00241508045003a404c89891a322a6) (q (ReplayFast.packedGroup 3 0x242fd801300860f2c01d40078002016c007400180220224043808b00b6008431880010eee015c00380150006009400e845102464534805910b2336567403387b10cda4c5416b9139264a139c0414015802e0004010808b002218cc01280810029005e0018007003a01c2003c007004a0044004810d0052016200ac1192a5d000600880090002009402c4013878a0022000c003008610f496a88890fca46a421e92d511121f9403d87f90026000401485e50bd6044401b81e7076a0062009c01d0065004602d801d0012001c2af8557001e00440198001803a0004acd4011800e157c012801d0102090a007c01d0411) (ReplayFast.packedGroup 1 0x5001a002c000802101160044319805b0012000c1e283c9023200e2001c0090002016c01295290006001c000801100b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39768 : (runProg 6 (evenMask 217) (s39768,get4 s39768 0) p39768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R Z6847 u28 28),(R u1 Z3 1)⟩,⟨(R Z754 u80 80),(R Z4804 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u30 Z1609 30),Z5413,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2516 57),(R Z5798 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,(R Z7199 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,Z4890,Z958,Z958⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z5493,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨Z2755,Z5980,Z2755,Z2755⟩⟩,⟨⟨Z444,Z4057,(R Z7528 u28 28),Z444⟩,⟨Z1182,Z5009,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5572 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6264,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z574,Z4431,Z7778,Z574⟩,⟨Z1391,(R Z5336 u93 93),Z1391,Z1391⟩,⟨Z2310,Z5648,Z2310,Z2310⟩,⟨Z3254,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,Z6923,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4822 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5430 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5817,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3826,Z7261,(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4945,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1911,(R Z5513 u93 93),Z1911,Z1911⟩,⟨(R u126 Z2815 126),(R Z6044 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,(R Z4259 u93 93),Z7601,Z473⟩,⟨(R u86 Z1223 86),(R Z5026 u107 107),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2183,(R Z5599 u107 107),Z2183,Z2183⟩,⟨(R u121 Z2962 121),(R (R (R Z6332 u40 40) u80 80) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,Z4587,Z7827,Z609⟩,⟨(R u84 Z1434 84),(R Z5364 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2386 126),Z5731,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3325,Z6632,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R (R Z7048 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4850 u107 107),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1732,Z5459,Z1732,Z1732⟩,⟨(R Z2635 u52 52),Z5837,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3862,(R (R Z7372 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R u86 Z1108 86),Z4963,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1968,(R Z5540 u93 93),Z1968,Z1968⟩,⟨Z2848,Z6124,Z2848,Z2848⟩⟩,⟨⟨Z493,Z4307,(R Z7693 u28 28),Z493⟩,⟨(R u121 Z1277 121),Z5043,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z5615,Z2242,Z2242⟩,⟨(R u57 Z3033 57),Z6408,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4672,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5381,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2420,(R Z5757 u107 107),Z2420,Z2420⟩,⟨Z3376,(R (R Z6726 u40 40) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3721,Z7137,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z907 86),(R Z4869 u107 107),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u36 Z1768 36),(R Z5475 u107 107),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5860,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3976,(R (R Z7450 u28 28) u80 80),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z4981,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R (R Z5556 u93 93) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,Z6200,Z2873,Z2873⟩⟩,⟨⟨(R Z544 u107 107),(R Z4371 u93 93),(R Z7740 u28 28),(R Z544 u107 107)⟩,⟨Z1341,Z5319,Z1341,Z1341⟩,⟨Z2258,Z5632,Z2258,Z2258⟩,⟨(R u116 Z3117 116),Z6472,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4785 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z5397,Z1574,Z1574⟩,⟨Z2454,Z5779,Z2454,Z2454⟩,⟨Z3437,(R Z6786 u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R (R Z6858 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z774,Z4809,Z774,Z774⟩,⟨(R (R Z1653 u80 80) u94 94),Z5417,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2538 121),(R Z5802 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3782,Z7223,Z247⟩,⟨(R u84 Z1001 84),Z4894,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z5497,Z1879,Z1879⟩,⟨Z2766,(R Z5992 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z454,Z4069,(R (R Z7541 u40 40) u104 104),Z454⟩,⟨(R (R Z1205 u20 20) u22 22),Z5014,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5576 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z6280,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z581,Z4447,(R (R Z7790 u40 40) u104 104),Z581⟩,⟨(R u84 Z1422 84),Z5341,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5652,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3258 u128 128),(R Z6568 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R (R Z6954 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4827,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5435,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2598 116),Z5822,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3830,Z7274,(R u71 Z318 71)⟩,⟨Z1023,Z4949,Z1023,Z1023⟩,⟨Z1921,(R Z5517 u93 93),Z1921,Z1921⟩,⟨Z2826,(R Z6062 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z480,Z4271,Z7608,Z480⟩,⟨(R u84 Z1227 84),Z5030,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2188,Z5603,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6356,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z625,(R Z4600 u107 107),(R (R Z7845 u40 40) u104 104),Z625⟩,⟨(R u84 Z1438 84),Z5368,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2393 126),Z5740,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3335,Z6652,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R (R Z7072 u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R (R Z890 u20 20) u22 22),Z4857,(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨Z1755,Z5463,Z1755,Z1755⟩,⟨(R u116 Z2644 116),Z5846,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R (R (R Z7406 u40 40) u80 80) u104 104),(R u7 Z335 7)⟩,⟨(R u86 Z1121 86),(R Z4968 u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1973 u104 104),(R Z5544 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,Z6144,Z2855,Z2855⟩⟩,⟨⟨Z503,(R Z4313 u93 93),Z7704,Z503⟩,⟨(R u30 Z1294 30),Z5048,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2246,(R Z5619 u107 107),Z2246,Z2246⟩,⟨(R u121 Z3048 121),Z6424,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z4736,Z663,Z663⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5385 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2430,Z5761,Z2430,Z2430⟩,⟨Z3386,Z6740,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,Z7148,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4874 u107 107),Z917,Z917⟩,⟨Z1791,(R Z5479 u107 107),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5864,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4006,(R (R (R Z7463 u40 40) u80 80) u104 104),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5560 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,Z6212,Z2877,Z2877⟩⟩,⟨⟨Z548,(R Z4390 u93 93),(R (R (R Z7749 u28 28) u40 40) u104 104),Z548⟩,⟨(R Z1364 u28 28),Z5323,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2262 36),Z5636,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4790 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,Z5401,Z1588,Z1588⟩,⟨(R (R Z2479 u40 40) u64 64),Z5783,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3447,Z6802,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R Z6869 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z779,(R Z4813 u93 93),Z779,Z779⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5422 u93 93) u107 107),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z5806 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z271 u22 22),Z3789,(R Z7249 u28 28),(R Z271 u22 22)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4902,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1894,Z5503,Z1894,Z1894⟩,⟨Z2771,(R (R Z6010 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z460,Z4083,(R (R Z7558 u40 40) u104 104),Z460⟩,⟨(R u86 Z1212 86),Z5018,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2164,(R Z5580 u93 93),Z2164,Z2164⟩,⟨(R u121 Z2954 121),(R Z6300 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z588,Z4464,Z7802,Z588⟩,⟨Z1426,Z5345,Z1426,Z1426⟩,⟨Z2344,(R Z5717 u107 107),Z2344,Z2344⟩,⟨Z3263,(R (R Z6582 u40 40) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7004 u40 40) u104 104),Z35⟩,⟨(R u65 Z849 65),Z4831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨Z2613,Z5828,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R Z7298 u80 80),(R u71 Z322 71)⟩,⟨(R Z1047 u22 22),Z4953,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1931,(R Z5532 u93 93),Z1931,Z1931⟩,⟨Z2830,Z6080,Z2830,Z2830⟩⟩,⟨⟨Z484,Z4288,(R (R Z7623 u40 40) u104 104),Z484⟩,⟨(R u57 Z1242 57),Z5035,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z5607,Z2202,Z2202⟩,⟨(R u57 Z3019 57),Z6372,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4630,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1449 30),Z5372,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2402,Z5748,Z2402,Z2402⟩,⟨Z3351,Z6672,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R (R (R Z7077 u40 40) u80 80) u104 104),(R u65 Z68 65)⟩,⟨(R u86 Z895 86),Z4861,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1759 u100 100),Z5467,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2649 116),Z5851,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3882,(R (R Z7434 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4972 u93 93),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1977,(R Z5548 u93 93),Z1977,Z1977⟩,⟨Z2862,Z6160,Z2862,Z2862⟩⟩,⟨⟨Z515,Z4319,(R (R Z7718 u40 40) u104 104),Z515⟩,⟨Z1317,Z5053,Z1317,Z1317⟩,⟨(R u36 Z2250 36),(R Z5623 u107 107),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3069 u107 107),Z6436,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z687,(R Z4742 u107 107),Z687,Z687⟩,⟨Z1557,(R Z5389 u107 107),Z1557,Z1557⟩,⟨Z2441,Z5770,Z2441,Z2441⟩,⟨Z3413,Z6753,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3754,(R (R Z7164 u40 40) u104 104),(R u36 Z159 36)⟩,⟨(R Z940 u20 20),Z4882,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5485,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2732,Z5869,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z422 65),Z4022,(R Z7470 u80 80),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z4989,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5564 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z6232,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨Z555,(R Z4399 u93 93),(R (R (R Z7754 u28 28) u40 40) u104 104),Z555⟩,⟨Z1373,(R Z5327 u93 93),Z1373,Z1373⟩,⟨Z2287,Z5640,Z2287,Z2287⟩,⟨(R u126 Z3205 126),(R (R Z6514 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4794,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u93 93),Z5405,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5787,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3472,(R (R Z6834 u40 40) u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,Z6878,(R u65 Z23 65)⟩,⟨Z811,(R Z4818 u93 93),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5426 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2556,(R Z5813 u107 107),Z2556,Z2556⟩⟩,⟨⟨(R u86 Z290 86),Z3806,(R Z7253 u28 28),(R u86 Z290 86)⟩,⟨(R u84 Z1010 84),Z4941,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,Z5508,Z1902,Z1902⟩,⟨(R u126 (R u86 Z2807 86) 126),Z6020,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨Z467,Z4099,(R (R (R Z7592 u28 28) u40 40) u104 104),Z467⟩,⟨(R u86 (R u84 Z1219 84) 86),(R Z5022 u107 107),(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨Z2173,(R Z5584 u93 93),Z2173,Z2173⟩,⟨(R u121 Z2958 121),(R Z6316 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z597 u80 80),(R Z4554 u107 107),(R (R Z7811 u40 40) u104 104),(R Z597 u80 80)⟩,⟨Z1430,Z5349,Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z5724 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3320,(R (R Z6610 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7038 u80 80),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4835,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1724 36),Z5454,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2631,Z5833,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z327 71),Z3858,(R (R (R Z7357 u28 28) u40 40) u104 104),(R u71 Z327 71)⟩,⟨Z1062,Z4959,Z1062,Z1062⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5536 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2838,Z6104,Z2838,Z2838⟩⟩,⟨⟨Z488,Z4298,Z7663,Z488⟩,⟨(R u121 Z1265 121),Z5039,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z5611,Z2210,Z2210⟩,⟨(R u57 Z3029 57),(R (R Z6384 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4650,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1461,Z5377,Z1461,Z1461⟩,⟨Z2408,(R Z5753 u107 107),Z2408,Z2408⟩,⟨Z3357,(R (R Z6688 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3713,(R (R Z7102 u40 40) u104 104),Z87⟩,⟨(R u86 (R u84 Z903 84) 86),Z4865,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨(R u116 Z2694 116),Z5856,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3895,(R (R Z7445 u28 28) u80 80),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z4976 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R (R Z5552 u93 93) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z6180,Z2866,Z2866⟩⟩,⟨⟨Z525,Z4356,(R Z7735 u28 28),Z525⟩,⟨(R Z1337 u94 94),Z5314,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2254,Z5627,Z2254,Z2254⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6456 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4747,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1564,Z5393,Z1564,Z1564⟩,⟨(R Z2450 u107 107),Z5775,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3425,Z6760,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R Z7191 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),Z4886,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1827 36),Z5489,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5964,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4030,Z7513,(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5568 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z2911 116),Z6248,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z564,(R Z4420 u93 93),(R Z7763 u28 28),Z564⟩,⟨Z1387,(R Z5332 u93 93),Z1387,Z1387⟩,⟨(R (R Z2292 u100 100) u107 107),Z5644,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3231,(R Z6536 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),Z4798,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,Z5409,Z1604,Z1604⟩,⟨Z2507,(R Z5793 u107 107),Z2507,Z2507⟩,⟨Z3495,(R Z6841 u28 28),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z6848,(R u1 Z5 1)⟩,⟨Z765,Z4806,Z765,Z765⟩,⟨Z1614,Z5414,Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z5799 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R (R Z7210 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2757,Z5984,Z2757,Z2757⟩⟩,⟨⟨Z446,(R Z4065 u93 93),Z7531,Z446⟩,⟨Z1202,Z5010,Z1202,Z1202⟩,⟨(R Z2131 u107 107),(R Z5573 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2946 57),Z6268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z575,(R Z4435 u107 107),Z7783,Z575⟩,⟨Z1392,(R Z5337 u93 93),Z1392,Z1392⟩,⟨Z2313,Z5649,Z2313,Z2313⟩,⟨Z3255,(R Z6554 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z6927 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z4823 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5432,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5819,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3827,Z7266,(R u7 Z310 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4946,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1914,(R Z5514 u93 93),Z1914,Z1914⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6048,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨Z476,(R Z4260 u93 93),Z7604,Z476⟩,⟨(R u86 Z1224 86),(R Z5027 u107 107),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2185,Z5600,Z2185,Z2185⟩,⟨(R u121 Z2963 121),(R Z6340 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R Z4590 u107 107),(R (R Z7833 u40 40) u104 104),Z615⟩,⟨(R u84 Z1435 84),Z5365,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R (R Z6634 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7049,(R u1 Z45 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4852,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1743,Z5460,Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z5840,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3863,Z7373,(R u71 Z332 71)⟩,⟨(R u86 Z1112 86),Z4964,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1969,(R Z5541 u93 93),Z1969,Z1969⟩,⟨Z2852,Z6128,Z2852,Z2852⟩⟩,⟨⟨Z496,Z4308,(R Z7694 u28 28),Z496⟩,⟨(R Z1282 u93 93),Z5044,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2243,Z5616,Z2243,Z2243⟩,⟨(R u57 Z3034 57),(R Z6412 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,Z4689,Z657,Z657⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5382 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2423,(R Z5758 u107 107),Z2423,Z2423⟩,⟨Z3382,Z6731,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R (R Z7140 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z908 86),(R Z4870 u107 107),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u36 Z1770 36),(R Z5476 u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 Z2703 116),Z5861,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3985,(R (R Z7452 u28 28) u80 80),(R u1 Z395 1)⟩,⟨(R u7 Z1145 7),(R Z4982 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R (R Z5557 u93 93) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z6202,Z2874,Z2874⟩⟩,⟨⟨(R Z545 u107 107),(R Z4378 u93 93),(R Z7741 u28 28),(R Z545 u107 107)⟩,⟨Z1355,Z5320,Z1355,Z1355⟩,⟨(R u36 Z2259 36),Z5633,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3120 u128 128),(R (R Z6476 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4786,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,Z5398,Z1577,Z1577⟩,⟨Z2461,Z5780,Z2461,Z2461⟩,⟨Z3441,(R (R (R Z6788 u40 40) u80 80) u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,Z6859,(R u1 Z15 1)⟩,⟨Z775,Z4810,Z775,Z775⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5418 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5803 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z268 u22 22),Z3784,(R (R Z7243 u40 40) u104 104),(R Z268 u22 22)⟩,⟨(R u84 Z1002 84),Z4896,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z5498,Z1885,Z1885⟩,⟨Z2767,Z5996,Z2767,Z2767⟩⟩,⟨⟨Z455,Z4071,Z7542,Z455⟩,⟨(R Z1206 u22 22),Z5015,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5577 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6284,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z582,Z4448,Z7791,Z582⟩,⟨Z1423,Z5342,Z1423,Z1423⟩,⟨Z2334,Z5713,Z2334,Z2334⟩,⟨(R Z3259 u128 128),Z6572,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R (R Z6966 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4828,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5436,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z5824,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3831,(R (R Z7283 u40 40) u104 104),(R u71 Z319 71)⟩,⟨Z1038,Z4950,Z1038,Z1038⟩,⟨Z1922,(R Z5518 u93 93),Z1922,Z1922⟩,⟨Z2827,(R Z6064 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z481,Z4273,(R (R Z7613 u40 40) u104 104),Z481⟩,⟨Z1228,Z5031,Z1228,Z1228⟩,⟨Z2194,Z5604,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6360,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,(R Z4603 u107 107),(R (R Z7847 u40 40) u104 104),Z629⟩,⟨Z1439,Z5369,Z1439,Z1439⟩,⟨(R u126 Z2394 126),Z5741,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R (R Z6654 u40 40) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R Z7073 u80 80),(R u65 Z65 65)⟩,⟨(R u86 (R u84 Z891 84) 86),Z4858,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1756,(R Z5464 u107 107),Z1756,Z1756⟩,⟨(R u116 Z2645 116),Z5848,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3875,(R Z7407 u80 80),(R u7 Z336 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4969 u93 93),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R Z1974 u104 104),(R Z5545 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2856,Z6148,Z2856,Z2856⟩⟩,⟨⟨Z509,(R Z4315 u93 93),(R (R Z7707 u40 40) u104 104),Z509⟩,⟨Z1296,Z5050,Z1296,Z1296⟩,⟨(R u36 Z2247 36),(R Z5620 u107 107),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3055 121),Z6428,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4737 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5386 u107 107),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2431,Z5763,Z2431,Z2431⟩,⟨Z3388,(R (R Z6743 u40 40) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3738,(R (R Z7153 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z4875 u107 107),Z928,Z928⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5480 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5866,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4011,(R Z7464 u80 80),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u104 104),(R Z5561 u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2878,(R (R Z6214 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z550,(R Z4392 u93 93),(R Z7750 u28 28),Z550⟩,⟨(R Z1365 u28 28),Z5324,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,Z5637,Z2280,Z2280⟩,⟨(R u126 Z3197 126),Z6500,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4791,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,Z5402,Z1589,Z1589⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5784,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3469,(R (R Z6813 u40 40) u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R (R Z6874 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z780,(R Z4815 u93 93),Z780,Z780⟩,⟨Z1659,(R Z5423 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z5807 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u86 Z287 86),Z3801,(R Z7250 u28 28),(R u86 Z287 86)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4937,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1897,Z5505,Z1897,Z1897⟩,⟨(R u126 Z2800 126),(R (R Z6012 u40 40) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z461,Z4094,(R (R Z7583 u40 40) u104 104),Z461⟩,⟨(R u84 Z1213 84),Z5019,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2166,(R Z5581 u93 93),Z2166,Z2166⟩,⟨(R u121 Z2955 121),(R Z6304 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z593 u80 80),Z4467,(R (R Z7803 u40 40) u104 104),(R Z593 u80 80)⟩,⟨Z1427,Z5346,Z1427,Z1427⟩,⟨Z2345,(R Z5718 u107 107),Z2345,Z2345⟩,⟨Z3317,(R (R Z6584 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7012,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4832,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1715 36),Z5440,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2625,Z5829,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z324 71),Z3839,(R (R (R Z7302 u40 40) u80 80) u104 104),(R u71 Z324 71)⟩,⟨Z1049,Z4955,Z1049,Z1049⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5533 u93 93) u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2833,(R (R Z6082 u40 40) u104 104),Z2833,Z2833⟩⟩,⟨⟨Z485,Z4291,(R (R Z7624 u40 40) u104 104),Z485⟩,⟨(R u57 Z1248 57),Z5036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z5608 u107 107),Z2204,Z2204⟩,⟨(R u57 Z3020 57),Z6376,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,Z4633,Z647,Z647⟩,⟨(R u30 Z1450 30),(R Z5373 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2404,Z5749,Z2404,Z2404⟩,⟨Z3352,(R (R Z6674 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7078 u80 80),(R u65 Z69 65)⟩,⟨Z899,Z4862,Z899,Z899⟩,⟨(R Z1760 u100 100),Z5468,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2658,Z5852,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z3883,(R (R (R Z7439 u40 40) u80 80) u104 104),(R u7 Z342 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z4973 u93 93),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u7 Z1990 7),(R Z5549 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z6168,Z2863,Z2863⟩⟩,⟨⟨Z518,Z4320,(R (R Z7723 u40 40) u104 104),Z518⟩,⟨Z1322,Z5055,Z1322,Z1322⟩,⟨(R u36 Z2251 36),(R Z5624 u107 107),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨Z696,Z4744,Z696,Z696⟩,⟨Z1558,Z5390,Z1558,Z1558⟩,⟨Z2443,Z5771,Z2443,Z2443⟩,⟨Z3417,(R Z6754 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3756,(R (R Z7166 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R Z941 u20 20),Z4883,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1817 u107 107),Z5486,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z5871,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),Z4024,(R (R (R Z7474 u40 40) u80 80) u104 104),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z4990,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5565 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6236 u80 80),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z557,(R Z4415 u93 93),(R (R (R Z7759 u28 28) u40 40) u104 104),Z557⟩,⟨Z1378,(R Z5329 u93 93),Z1378,Z1378⟩,⟨(R (R Z2289 u100 100) u107 107),Z5641,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 Z3207 126),(R (R Z6516 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4795,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1601 u93 93),Z5406,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z5789 u107 107),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3488,Z6835,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z6892,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4819 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5427 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5814 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u86 Z292 86),Z3808,(R Z7254 u28 28),(R u86 Z292 86)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4942,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1903,(R Z5510 u93 93),Z1903,Z1903⟩,⟨(R u126 Z2809 126),Z6028,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z469,Z4105,(R Z7593 u28 28),Z469⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z5023 u107 107),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z2175,(R Z5585 u93 93),Z2175,Z2175⟩,⟨(R u121 Z2959 121),(R Z6324 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z598 u80 80),Z4562,Z7814,(R Z598 u80 80)⟩,⟨(R u84 Z1431 84),Z5350,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),Z5725,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,(R (R Z6612 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7043 u28 28),(R u1 Z40 1)⟩,⟨Z859,Z4836,Z859,Z859⟩,⟨(R u36 Z1725 36),(R Z5455 u107 107),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2632,Z5834,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R Z7359 u28 28),(R u71 Z328 71)⟩,⟨(R Z1075 u93 93),Z4960,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5537 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2839,Z6108,Z2839,Z2839⟩⟩,⟨⟨Z489,Z4299,(R (R Z7679 u40 40) u104 104),Z489⟩,⟨(R u121 Z1270 121),Z5040,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z5612,Z2212,Z2212⟩,⟨(R u57 Z3030 57),Z6392,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,Z4654,Z652,Z652⟩,⟨Z1464,Z5378,Z1464,Z1464⟩,⟨Z2409,(R Z5754 u107 107),Z2409,Z2409⟩,⟨Z3372,Z6692,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R (R Z7123 u40 40) u104 104),Z88⟩,⟨(R u84 Z904 84),Z4866,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),Z5472,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5857,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3899,(R (R Z7446 u28 28) u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1137 7),(R Z4977 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R (R Z5553 u93 93) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,Z6184,Z2868,Z2868⟩⟩,⟨⟨Z540,Z4367,(R (R (R Z7736 u28 28) u40 40) u104 104),Z540⟩,⟨Z1338,Z5316,Z1338,Z1338⟩,⟨Z2255,Z5629,Z2255,Z2255⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6460,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4748,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1566,Z5394,Z1566,Z1566⟩,⟨Z2451,Z5776,Z2451,Z2451⟩,⟨Z3427,(R (R Z6774 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3761,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),Z4887,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1833 36),Z5490,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5968,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4038,(R (R Z7517 u40 40) u104 104),Z436⟩,⟨(R u71 Z1174 71),Z5006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5569 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6252,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),Z4425,(R (R Z7771 u40 40) u104 104),(R Z569 u28 28)⟩,⟨Z1388,(R Z5333 u93 93),Z1388,Z1388⟩,⟨(R (R Z2293 u100 100) u107 107),Z5645,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6544 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4799 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u93 93),Z5410,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2509 57),(R Z5794 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R (R Z6851 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z770,Z4807,Z770,Z770⟩,⟨(R u30 Z1620 30),Z5415,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2524 57),(R Z5800 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,Z7211,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z4892,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1873,Z5495,Z1873,Z1873⟩,⟨Z2758,Z5988,Z2758,Z2758⟩⟩,⟨⟨Z452,(R Z4067 u93 93),Z7535,Z452⟩,⟨(R (R Z1203 u20 20) u22 22),Z5011,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2136,(R Z5574 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z6272,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z576,Z4437,(R (R Z7787 u40 40) u104 104),Z576⟩,⟨Z1393,(R Z5338 u93 93),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z5650,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3256,(R Z6556 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z6937 u80 80),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R Z4824 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5433,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5820,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3828,(R (R Z7267 u40 40) u104 104),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4947,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1919,(R Z5515 u93 93),Z1919,Z1919⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6052,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z478,Z4263,Z7605,Z478⟩,⟨(R u84 Z1225 84),(R Z5028 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2186,Z5601,Z2186,Z2186⟩,⟨(R u121 Z2964 121),(R Z6348 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,(R Z4594 u107 107),(R (R Z7834 u40 40) u104 104),Z620⟩,⟨Z1436,Z5366,Z1436,Z1436⟩,⟨(R u126 Z2390 126),Z5737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3327,(R (R Z6636 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7059,(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4853,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1744,Z5461,Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z5841,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3864,(R (R Z7378 u40 40) u104 104),(R u71 Z333 71)⟩,⟨(R u86 Z1114 86),Z4965,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1971 u104 104),(R (R Z5542 u93 93) u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2853,Z6136,Z2853,Z2853⟩⟩,⟨⟨Z497,Z4309,Z7697,Z497⟩,⟨Z1288,Z5046,Z1288,Z1288⟩,⟨(R u36 Z2244 36),(R Z5617 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3045 121),Z6416,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4695,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5383 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2425,(R Z5759 u107 107),Z2425,Z2425⟩,⟨Z3384,(R Z6733 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,Z7141,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z909 86),(R Z4872 u107 107),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u36 Z1771 36),(R Z5477 u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5862,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3987,(R Z7453 u80 80),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z4983,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R (R Z5558 u93 93) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,Z6204,Z2875,Z2875⟩⟩,⟨⟨Z546,(R Z4379 u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),Z546⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨(R u36 Z2260 36),Z5634,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6484,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4788,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5399,Z1585,Z1585⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5781,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3443,(R Z6789 u80 80),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R (R Z6864 u40 40) u104 104),(R u1 Z17 1)⟩,⟨Z776,Z4811,Z776,Z776⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5804 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3786,Z7244,Z269⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4897,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1888,Z5499,Z1888,Z1888⟩,⟨Z2769,Z6004,Z2769,Z2769⟩⟩,⟨⟨Z456,Z4078,(R (R Z7547 u40 40) u104 104),Z456⟩,⟨(R Z1207 u20 20),Z5016,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5578 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6292,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z586,Z4453,Z7793,Z586⟩,⟨Z1424,(R Z5343 u107 107),Z1424,Z1424⟩,⟨Z2336,Z5715,Z2336,Z2336⟩,⟨(R Z3260 u128 128),Z6576,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R (R (R Z6996 u28 28) u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4829 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5437,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z5826,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R (R Z7284 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R Z1044 u22 22),Z4951,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1923,(R Z5519 u93 93),Z1923,Z1923⟩,⟨Z2828,Z6068,Z2828,Z2828⟩⟩,⟨⟨Z482,(R Z4277 u107 107),Z7614,Z482⟩,⟨Z1235,Z5033,Z1235,Z1235⟩,⟨Z2196,Z5605,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z632,(R Z4614 u107 107),Z632,Z632⟩,⟨(R u84 Z1440 84),Z5370,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2396,Z5742,Z2396,Z2396⟩,⟨Z3339,(R (R Z6656 u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7074 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z4859 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z5465,Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z5849,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3880,(R (R (R Z7418 u40 40) u80 80) u104 104),(R u7 Z337 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4970 u93 93) u107 107),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1975,(R Z5546 u93 93),Z1975,Z1975⟩,⟨Z2859,(R (R Z6150 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z512,(R Z4316 u93 93),Z7708,Z512⟩,⟨(R u30 Z1305 30),Z5051,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,(R Z5621 u107 107),Z2248,Z2248⟩,⟨(R u121 Z3057 121),(R (R Z6430 u40 40) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4738,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1553,(R Z5387 u107 107),Z1553,Z1553⟩,⟨Z2435,Z5766,Z2435,Z2435⟩,⟨Z3390,Z6744,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7158 u40 40) u104 104),Z141⟩,⟨Z932,Z4876,Z932,Z932⟩,⟨(R Z1814 u100 100),Z5481,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2719,Z5867,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),(R Z4014 u107 107),(R Z7465 u80 80),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z4987,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5562 u93 93),Z2083,Z2083⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z6216 u40 40) u104 104),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z551,(R Z4396 u93 93),(R Z7751 u28 28),Z551⟩,⟨Z1370,Z5325,Z1370,Z1370⟩,⟨Z2281,Z5638,Z2281,Z2281⟩,⟨(R u126 Z3198 126),Z6508,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4792,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,Z5403,Z1597,Z1597⟩,⟨Z2481,Z5785,Z2481,Z2481⟩,⟨Z3470,(R (R Z6824 u40 40) u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R (R Z6875 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z782,(R Z4816 u93 93),Z782,Z782⟩,⟨(R u1 Z1663 1),(R Z5424 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z5810 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z288,Z3803,(R Z7251 u28 28),Z288⟩,⟨(R u84 Z1007 84),(R Z4938 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,Z5506,Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z6014,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z462,Z4096,(R Z7590 u28 28),Z462⟩,⟨(R u84 Z1215 84),Z5020,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2167,(R Z5582 u93 93),Z2167,Z2167⟩,⟨(R u121 Z2956 121),(R Z6308 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4468,(R (R Z7808 u40 40) u104 104),(R Z594 u80 80)⟩,⟨(R u84 Z1428 84),Z5347,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2346,(R Z5721 u107 107),Z2346,Z2346⟩,⟨Z3318,Z6592,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7028 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4833,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z5441,Z1720,Z1720⟩,⟨Z2626,Z5831,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z325 71),Z3840,(R Z7304 u80 80),(R u71 Z325 71)⟩,⟨(R u86 Z1053 86),Z4956,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5534 u93 93),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z2834,(R (R Z6084 u40 40) u104 104),Z2834,Z2834⟩⟩,⟨⟨Z486,Z4292,(R (R (R Z7647 u28 28) u40 40) u104 104),Z486⟩,⟨(R u57 Z1250 57),Z5037,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z5609,Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z6380,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4646,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1455 30),Z5375,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2406,Z5750,Z2406,Z2406⟩,⟨Z3353,(R (R Z6676 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7079 u80 80),(R u65 Z70 65)⟩,⟨(R u86 (R u84 Z901 84) 86),Z4863,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R Z1761 u100 100),Z5469,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,Z5853,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),Z3884,(R Z7440 u80 80),(R u71 Z361 71)⟩,⟨Z1129,(R Z4974 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z5550 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z6172,Z2864,Z2864⟩⟩,⟨⟨Z519,(R Z4336 u107 107),(R Z7733 u28 28),Z519⟩,⟨Z1328,Z5056,Z1328,Z1328⟩,⟨Z2252,Z5625,Z2252,Z2252⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6448,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4745,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1559,Z5391,Z1559,Z1559⟩,⟨(R Z2448 u107 107),Z5772,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3418,Z6757,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3758,Z7167,(R u84 Z184 84)⟩,⟨(R Z942 u20 20),Z4884,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1820 36),Z5487,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2738,Z5872,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),Z4025,(R (R (R Z7479 u40 40) u80 80) u104 104),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z5566 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6240,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z559,(R Z4416 u93 93),(R (R (R Z7760 u28 28) u40 40) u104 104),Z559⟩,⟨Z1381,(R Z5330 u93 93),Z1381,Z1381⟩,⟨(R (R Z2290 u100 100) u107 107),Z5642,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6524,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4796,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u93 93),Z5407,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5790 u107 107),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3489,(R Z6839 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R (R Z6896 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4820 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5428 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,(R Z5815 u107 107),Z2570,Z2570⟩⟩,⟨⟨(R u86 Z293 86),Z3821,(R Z7256 u28 28),(R u86 Z293 86)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4943 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1905,(R Z5511 u93 93),Z1905,Z1905⟩,⟨(R u126 Z2812 126),Z6036,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z470,Z4114,(R Z7594 u28 28),Z470⟩,⟨(R u86 (R u84 Z1221 84) 86),(R Z5024 u107 107),(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2177,(R Z5586 u93 93),Z2177,Z2177⟩,⟨(R u121 Z2960 121),(R Z6328 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z599,Z4582,(R (R Z7823 u40 40) u104 104),Z599⟩,⟨Z1432,Z5351,Z1432,Z1432⟩,⟨(R u126 Z2382 126),Z5728,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,Z6620,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7045,(R u1 Z41 1)⟩,⟨Z864,Z4837,Z864,Z864⟩,⟨(R u36 Z1726 36),Z5457,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2633,Z5835,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),Z3860,Z7362,(R u71 Z329 71)⟩,⟨(R u86 Z1103 86),Z4961,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1955,(R Z5538 u93 93),Z1955,Z1955⟩,⟨Z2840,(R Z6112 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z490,Z4300,Z7686,Z490⟩,⟨(R u121 Z1271 121),Z5041,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z5613,Z2213,Z2213⟩,⟨(R u57 Z3031 57),Z6400,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z653,Z4662,Z653,Z653⟩,⟨(R Z1473 u61 61),Z5379,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2411,(R Z5755 u107 107),Z2411,Z2411⟩,⟨Z3373,Z6700,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R (R (R Z7132 u28 28) u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z4867,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z5473 u107 107),Z1765,Z1765⟩,⟨(R u116 Z2697 116),Z5858,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z387,Z3923,(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),Z387⟩,⟨(R u7 Z1139 7),(R Z4978 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R Z5554 u93 93) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z6188,Z2869,Z2869⟩⟩,⟨⟨(R Z541 u107 107),Z4368,(R Z7737 u28 28),(R Z541 u107 107)⟩,⟨(R Z1339 u94 94),Z5317,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2256 36),Z5630,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u116 Z3105 116),Z6464,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4749,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1571,Z5395,Z1571,Z1571⟩,⟨(R Z2452 u107 107),Z5777,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3428,(R Z6782 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R (R (R Z7197 u40 40) u80 80) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),Z4888,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),Z5491,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨Z2746,(R Z5972 u80 80),Z2746,Z2746⟩⟩,⟨⟨Z440,Z4042,(R (R (R Z7526 u28 28) u40 40) u104 104),Z440⟩,⟨(R u71 Z1175 71),Z5007,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5570 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),(R Z6256 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4427,Z7772,(R Z570 u28 28)⟩,⟨Z1389,(R Z5334 u93 93),Z1389,Z1389⟩,⟨(R Z2294 u100 100),Z5646,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6548 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4800,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5411,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z5795 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z6844 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3519,Z6852,(R u1 Z11 1)⟩,⟨Z771,Z4808,Z771,Z771⟩,⟨Z1637,Z5416,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z5801 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,(R (R Z7222 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4893,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1876,Z5496,Z1876,Z1876⟩,⟨Z2761,(R Z5990 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z453,(R Z4068 u93 93),Z7538,Z453⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5012 u107 107),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2145,(R Z5575 u93 93),Z2145,Z2145⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6276 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z580,Z4445,(R (R Z7788 u40 40) u104 104),Z580⟩,⟨Z1421,(R Z5339 u93 93),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),Z5651,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3257,(R Z6560 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R (R (R Z6941 u40 40) u80 80) u104 104),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),(R Z4825 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R Z5434 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),Z5821,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3829,(R (R Z7273 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u84 Z1017 84),Z4948,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1920,(R Z5516 u93 93),Z1920,Z1920⟩,⟨Z2825,Z6060,Z2825,Z2825⟩⟩,⟨⟨Z479,Z4270,(R (R Z7607 u40 40) u104 104),Z479⟩,⟨(R u84 Z1226 84),Z5029,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2187,Z5602,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6352,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R Z4596 u107 107),(R (R Z7843 u40 40) u104 104),Z621⟩,⟨(R u84 Z1437 84),Z5367,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2391 126),Z5739,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3333,Z6644,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R Z7063 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),Z4855,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,Z5462,Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z5842,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z334,Z3866,(R (R Z7388 u40 40) u104 104),Z334⟩,⟨(R u86 Z1118 86),(R Z4966 u93 93),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1972 u104 104),(R Z5543 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2854,Z6138,Z2854,Z2854⟩⟩,⟨⟨Z499,Z4311,Z7701,Z499⟩,⟨(R u30 Z1293 30),Z5047,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2245,(R Z5618 u107 107),Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z6420,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4735,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5384 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2429,(R Z5760 u107 107),Z2429,Z2429⟩,⟨Z3385,(R Z6738 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R (R Z7147 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R Z4873 u107 107),Z910,Z910⟩,⟨(R u36 Z1773 36),(R Z5478 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5863,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3996 u93 93),(R (R (R Z7456 u40 40) u80 80) u104 104),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z4984,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5559 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,Z6208,Z2876,Z2876⟩⟩,⟨⟨Z547,(R Z4383 u93 93),(R Z7744 u28 28),Z547⟩,⟨(R Z1363 u28 28),Z5322,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,Z5635,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6492,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4789,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,Z5400,Z1586,Z1586⟩,⟨(R (R Z2477 u46 46) u64 64),Z5782,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3445,(R (R Z6801 u40 40) u104 104),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z6865,(R u1 Z18 1)⟩,⟨Z777,Z4812,Z777,Z777⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5421 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z5805 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z270 u22 22),Z3787,(R Z7248 u28 28),(R Z270 u22 22)⟩,⟨(R u84 Z1004 84),Z4900,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5502,Z1893,Z1893⟩,⟨Z2770,Z6008,Z2770,Z2770⟩⟩,⟨⟨Z459,Z4081,(R (R Z7557 u40 40) u104 104),Z459⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5017,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5579 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R Z6296 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z587,Z4455,(R (R Z7798 u40 40) u104 104),Z587⟩,⟨(R u84 Z1425 84),Z5344,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2342,Z5716,Z2342,Z2342⟩,⟨(R Z3261 u128 128),Z6580,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7001,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z4830,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5438,Z1706,Z1706⟩,⟨Z2611,Z5827,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z321 71),Z3835,Z7287,(R u71 Z321 71)⟩,⟨(R Z1046 u22 22),(R Z4952 u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1924,(R Z5520 u93 93),Z1924,Z1924⟩,⟨Z2829,Z6076,Z2829,Z2829⟩⟩,⟨⟨Z483,Z4286,(R (R Z7618 u40 40) u104 104),Z483⟩,⟨(R u57 Z1239 57),Z5034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5606,Z2198,Z2198⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨Z638,Z4626,Z638,Z638⟩,⟨Z1443,Z5371,Z1443,Z1443⟩,⟨Z2401,Z5746,Z2401,Z2401⟩,⟨Z3341,Z6664,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7075 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4860,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R u116 Z2647 116),Z5850,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R Z7419 u80 80),(R u7 Z339 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4971 u93 93),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z1976 u104 104),(R Z5547 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2860,(R (R Z6152 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z514,Z4317,(R (R Z7713 u40 40) u104 104),Z514⟩,⟨(R (R Z1312 u28 28) u58 58),Z5052,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,(R Z5622 u107 107),Z2249,Z2249⟩,⟨(R u121 Z3059 121),(R (R Z6432 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,Z4741,Z683,Z683⟩,⟨Z1554,(R Z5388 u107 107),Z1554,Z1554⟩,⟨Z2437,Z5768,Z2437,Z2437⟩,⟨Z3412,(R Z6749 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3752,(R (R Z7163 u40 40) u104 104),(R u36 Z156 36)⟩,⟨(R Z938 u20 20),Z4881,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5484,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2731,Z5868,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z421 65),Z4018,(R (R (R Z7469 u40 40) u80 80) u104 104),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z4988,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5563 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6224,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z553,(R Z4397 u93 93),(R Z7753 u28 28),Z553⟩,⟨Z1372,Z5326,Z1372,Z1372⟩,⟨Z2284,Z5639,Z2284,Z2284⟩,⟨(R u126 Z3204 126),Z6512,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4793,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,Z5404,Z1598,Z1598⟩,⟨(R (R Z2501 u104 104) u128 128),Z5786,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3471,Z6830,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R Z6877 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z783,(R (R Z4817 u93 93) u107 107),Z783,Z783⟩,⟨(R u1 Z1666 1),(R Z5425 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z5812 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u86 Z289 86),Z3805,(R (R (R Z7252 u28 28) u40 40) u104 104),(R u86 Z289 86)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4939,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1900,Z5507,Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z6016,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z465,Z4097,(R Z7591 u28 28),Z465⟩,⟨Z1217,(R Z5021 u107 107),Z1217,Z1217⟩,⟨Z2171,(R Z5583 u93 93),Z2171,Z2171⟩,⟨(R u121 Z2957 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4518 u107 107),(R (R Z7809 u40 40) u104 104),(R Z595 u80 80)⟩,⟨(R u84 Z1429 84),Z5348,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2347,(R Z5723 u107 107),Z2347,Z2347⟩,⟨Z3319,Z6600,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R (R Z7030 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4834,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1723 36),Z5442,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2629,Z5832,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R Z7353 u28 28),(R u71 Z326 71)⟩,⟨(R u86 Z1056 86),(R Z4957 u107 107),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5535 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2836,Z6086,Z2836,Z2836⟩⟩,⟨⟨Z487,Z4297,Z7652,Z487⟩,⟨(R u57 Z1251 57),Z5038,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2209,Z5610,Z2209,Z2209⟩,⟨(R u57 Z3022 57),(R (R Z6382 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4648,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1458,Z5376,Z1458,Z1458⟩,⟨Z2407,Z5752,Z2407,Z2407⟩,⟨Z3355,(R (R Z6680 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R (R Z7090 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4864,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z1762 u100 100),Z5470,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2693 116),Z5854,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R (R Z7444 u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z4975 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R (R Z5551 u93 93) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,(R Z6176 u80 80),Z2865,Z2865⟩⟩,⟨⟨Z522,Z4354,(R Z7734 u28 28),Z522⟩,⟨(R Z1336 u94 94),(R Z5313 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2253 36),Z5626,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6452,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4746,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1560,Z5392,Z1560,Z1560⟩,⟨(R Z2449 u107 107),Z5773,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3422,(R (R Z6759 u40 40) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3759,(R Z7178 u28 28),(R Z189 u100 100)⟩,⟨Z943,Z4885,Z943,Z943⟩,⟨(R u36 Z1822 36),Z5488,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5960,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4026,(R Z7483 u80 80),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5003 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z5567 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z2905 116),Z6244,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z561,(R Z4417 u93 93),(R (R (R Z7762 u28 28) u40 40) u104 104),Z561⟩,⟨Z1384,(R (R Z5331 u93 93) u107 107),Z1384,Z1384⟩,⟨(R Z2291 u107 107),Z5643,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3211,Z6532,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z745 71),Z4797,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u93 93),Z5408,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z5792 u107 107),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3491,(R Z6840 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z6912 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z4821 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),(R Z5429 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5816 u107 107),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3823,Z7258,Z295⟩,⟨(R u84 Z1013 84),Z4944,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,(R (R Z5512 u93 93) u107 107),Z1909,Z1909⟩,⟨(R u126 (R u86 Z2813 86) 126),Z6040,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z472,Z4256,Z7597,Z472⟩,⟨(R u86 Z1222 86),(R Z5025 u107 107),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2180,Z5598,Z2180,Z2180⟩,⟨(R u121 Z2961 121),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,Z4585,(R (R Z7824 u40 40) u104 104),Z606⟩,⟨Z1433,Z5363,Z1433,Z1433⟩,⟨(R u126 Z2384 126),Z5730,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z6628,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,Z7046,(R u1 Z42 1)⟩,⟨Z884,Z4849,Z884,Z884⟩,⟨Z1729,Z5458,Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z5836,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3861,Z7366,(R u71 Z330 71)⟩,⟨(R u86 Z1105 86),Z4962,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1957,(R Z5539 u93 93),Z1957,Z1957⟩,⟨Z2842,Z6120,Z2842,Z2842⟩⟩,⟨⟨Z492,Z4306,(R (R (R Z7692 u28 28) u40 40) u104 104),Z492⟩,⟨(R u121 Z1276 121),Z5042,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2214,Z5614,Z2214,Z2214⟩,⟨(R u57 Z3032 57),Z6404,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5380,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2413,(R Z5756 u107 107),Z2413,Z2413⟩,⟨Z3375,Z6708,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R Z7133 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4868 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1767 36),(R Z5474 u107 107),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5859,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3939 u107 107),(R (R Z7449 u28 28) u80 80),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z4980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R (R Z5555 u93 93) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z6192,Z2872,Z2872⟩⟩,⟨⟨(R Z543 u107 107),(R Z4369 u93 93),(R Z7738 u28 28),(R Z543 u107 107)⟩,⟨(R Z1340 u94 94),(R Z5318 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2257 36),Z5631,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u116 Z3106 116),Z6468,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z705,Z4750,Z705,Z705⟩,⟨Z1572,Z5396,Z1572,Z1572⟩,⟨(R Z2453 u107 107),Z5778,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3434,(R (R Z6783 u28 28) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R Z7198 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),Z4889,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u52 52),Z5492,(R (R (R u36 Z1843 36) u40 40) u52 52),(R (R (R u36 Z1843 36) u40 40) u52 52)⟩,⟨Z2748,Z5976,Z2748,Z2748⟩⟩,⟨⟨Z443,Z4046,(R Z7527 u28 28),Z443⟩,⟨Z1177,Z5008,Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5571 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z6260,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4429,(R (R Z7777 u40 40) u104 104),(R Z572 u28 28)⟩,⟨Z1390,(R Z5335 u93 93),Z1390,Z1390⟩,⟨Z2295,Z5647,Z2295,Z2295⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z6550 u28 28) u40 40) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4803,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u30 Z1608 30),Z5412,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2515 57),(R Z5796 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,(R Z6845 u28 28),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39768 ok39768)
