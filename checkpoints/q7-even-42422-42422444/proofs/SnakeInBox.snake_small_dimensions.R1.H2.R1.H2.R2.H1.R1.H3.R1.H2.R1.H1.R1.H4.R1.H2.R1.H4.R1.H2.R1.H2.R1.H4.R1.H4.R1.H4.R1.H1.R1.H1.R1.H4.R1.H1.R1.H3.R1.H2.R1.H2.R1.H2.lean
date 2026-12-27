import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s18019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870278714) (lf 155653) (lf 155653)) (node (lf 11437512784544503578662) (lf 7969669054559328321544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407277777095) (lf 125353654517818)) (node (node (lf 1187975) (lf 116556286296128) (lf 1187975) (lf 1187975)) (node (lf 57729259987013) (lf 7305631310497920057364) (lf 57729259987013) (lf 57729259987013)) (lf 132507192074417) (lf 7114014744)) (node (node (lf 2214830107) (lf 9372026965513663807564) (lf 2214830107) (lf 2214830107)) (node (lf 14295916739) (lf 8560145025396877279270) (lf 14295916739) (lf 14295916739)) (lf 3162391) (lf 1080949679992602652)) (node (node (lf 1368103) (lf 1130512368456482842) (lf 1368103) (lf 1368103)) (lf 15101305045) (lf 3359091) (lf 9371927868729675431980))) (node (node (node (lf 1597587) (lf 1008922871206674490) (lf 1597587) (lf 1597587)) (node (lf 4228341815) (lf 7305676339897124077576) (lf 4228341815) (lf 4228341815)) (lf 57731273498697) (lf 1026932874287022156)) (node (node (lf 1812111379) (lf 126450951569472) (lf 1812111379) (lf 1812111379)) (node (lf 57729796874249) (lf 1044916484390387732) (lf 57729796874249) (lf 57729796874249)) (lf 1859795) (lf 131948912115736)) (node (node (lf 12819112095) (lf 1035953265735155812) (lf 12819112095) (lf 12819112095)) (node (lf 121510330671253) (lf 7969849220534656024624) (lf 121510330671253) (lf 121510330671253)) (lf 3309863) (lf 8486529180390187106332)) (node (node (lf 1400875) (lf 1130511269750145062) (lf 1400875) (lf 1400875)) (lf 14967070879) (lf 3473791) (lf 8053538870))) (node (node (node (lf 11074117765) (lf 1144039658134208570) (lf 11074117765) (lf 11074117765)) (node (lf 13624729795) (lf 7969876220142187741192) (lf 13624729795) (lf 13624729795)) (lf 1630361895557480490) (lf 131950455947370)) (node (node (lf 14295474325) (lf 1080980466318344264) (lf 14295474325) (lf 14295474325)) (node (lf 44535388921869) (lf 972859988790345750) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161176) (lf 131949449314328)) (node (node (lf 1297089473536073752) (lf 1130484879457419272) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1108007568621060246) (lf 7969885257028256448574) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3490125) (lf 1144008871808253996)) (node (node (lf 1062946280693907620) (lf 1130507971886301232) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709823844512) (lf 85771235688476) (lf 131948912115766))) (node (node (node (lf 1663115) (lf 126450682888256) (lf 1663115) (lf 1663115)) (node (lf 954875284410613892) (lf 7969660049559096819724) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203907735783) (lf 94561892663320)) (node (node (lf 10330573015638421438472) (lf 131948912394312) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14966972619) (lf 882793493264105504) (lf 14966972619) (lf 14966972619)) (lf 1148555359906676926) (lf 85766739279900)) (node (node (lf 15235113123) (lf 1130507969470382092) (lf 15235113123) (lf 15235113123)) (node (lf 15034163412) (lf 8781623064364780814404) (lf 15034163412) (lf 15034163412)) (lf 3490145) (lf 1008900880973955116)) (node (node (lf 62126769446957) (lf 7305541231908302716936) (lf 62126769446957) (lf 62126769446957)) (lf 1603338648727093284) (lf 1035922481624170540) (lf 131948912394294)))) (node (node (node (node (lf 1138821) (lf 126450682888250) (lf 1138821) (lf 1138821)) (node (lf 532539) (lf 6125039683181291503624) (lf 532539) (lf 532539)) (lf 127008828350631) (lf 139647305891898)) (node (node (lf 1695883) (lf 1080983764853276736) (lf 1695883) (lf 1695883)) (node (lf 44535120453641) (lf 7010528441314304147476) (lf 44535120453641) (lf 44535120453641)) (lf 132506990739632) (lf 116553870213144)) (node (node (lf 2214830101) (lf 1026937271326900308) (lf 2214830101) (lf 2214830101)) (node (lf 1728659) (lf 891803991053746214) (lf 1728659) (lf 1728659)) (lf 3293463) (lf 85769021095964)) (node (node (lf 1368229) (lf 1130496975696117792) (lf 1368229) (lf 1368229)) (lf 14832803997) (lf 3375481) (lf 1026915281094344748))) (node (node (node (lf 872488965) (lf 116556286296122) (lf 872488965) (lf 872488965)) (node (lf 17047216286) (lf 792708306576998408) (lf 17047216286) (lf 17047216286)) (lf 66528037642341) (lf 1035944471588290644)) (node (node (lf 12013707411) (lf 8053932096) (lf 12013707411) (lf 12013707411)) (node (lf 1663051) (lf 747680006884605974) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 1008922871206674456)) (node (node (lf 14966579355) (lf 1080989262411546724) (lf 14966579355) (lf 14966579355)) (node (lf 990909030104334484) (lf 7969876242132420296752) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211591) (lf 8855473069064303984668)) (node (node (lf 11476942986) (lf 1130525563401519142) (lf 11476942986) (lf 11476942986)) (lf 1843297) (lf 9060139032) (lf 119852807749686))) (node (node (node (lf 7231862348606289805445) (lf 1144040757645852730) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1613893) (lf 891787498379329544) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 131950724448368)) (node (node (lf 1252030384833749010) (lf 1080983764853276744) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 121509793849541) (lf 7305658335394219212826) (lf 121509793849541) (lf 121509793849541)) (lf 2056429) (lf 774704902110019612)) (node (node (lf 1008894837821505680) (lf 1130494775062216712) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777753) (lf 1044939574134571070) (lf 1777753) (lf 1777753)) (lf 3391829) (lf 954857684640153644)) (node (node (lf 401451) (lf 1130514569895690302) (lf 401451) (lf 401451)) (lf 7181492323) (lf 1080949681536499740) (lf 116555346772022))) (node (node (node (lf 1207006484530044932) (lf 139646433034304) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1026937276964839556) (lf 7010483400919983849484) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131957436235982) (lf 1008900880973791256)) (node (node (lf 1270064574820999186) (lf 954875279242330188) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 16040845519) (lf 1044923081460154400) (lf 16040845519) (lf 16040845519)) (lf 3482023) (lf 1008892084880883740)) (node (node (lf 1351843) (lf 1130488178931875862) (lf 1351843) (lf 1351843)) (node (lf 1558297154224275482) (lf 8191327255104513048646) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424613) (lf 1080958476085624876)) (node (node (lf 16174686353) (lf 6493920521460625080328) (lf 16174686353) (lf 16174686353)) (lf 1062977070778040516) (lf 94567329103916) (lf 4832362554)))) (node (node (node (node (lf 1138823) (lf 139646433034298) (lf 1138823) (lf 1138823)) (node (lf 532509) (lf 8560009900915381501960) (lf 532509) (lf 532509)) (lf 9076870068535266394278) (lf 9329000512)) (node (node (lf 927828394321723526) (lf 1080987063388209216) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 48933703852101) (lf 855765298430066708) (lf 48933703852101) (lf 48933703852101)) (lf 1666396739890462770) (lf 8053587992)) (node (node (lf 121506572181645) (lf 1144030862041235540) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933972254741) (lf 8560262118987189125158) (lf 48933972254741) (lf 48933972254741)) (lf 3178785) (lf 8265096193911231774748)) (node (node (lf 1908903) (lf 1130494776941264932) (lf 1908903) (lf 1908903)) (lf 192420978090074) (lf 3473785) (lf 112155286782006))) (node (node (node (lf 1409392645) (lf 1144034160575987770) (lf 1409392645) (lf 1409392645)) (node (lf 4362477601) (lf 7305766411889671651336) (lf 4362477601) (lf 4362477601)) (lf 132506789404901) (lf 1144034161448697946)) (node (node (lf 7748434236364146507923) (lf 981896874993221704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 120410416455883) (lf 7231979443291280621590) (lf 120410416455883) (lf 120410416455883)) (lf 8523800679) (lf 116556286296088)) (node (node (lf 8191210140627843104918) (lf 9372026978707803340900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14967054535) (lf 8560262124484747264048) (lf 14967054535) (lf 14967054535)) (lf 3457353) (lf 1080949680529866780)) (node (node (lf 24741897609229) (lf 1130507971483648042) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457315872) (lf 123154362794008) (lf 7114063926))) (node (node (node (lf 1630343) (lf 131949449314362) (lf 1630343) (lf 1630343)) (node (lf 55531042086981) (lf 8781541966586139164680) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 85765799510040)) (node (node (lf 86871553228934) (lf 1035953265466703944) (lf 86871553228934) (lf 86871553228934)) (node (lf 130305886822541) (lf 8560181047596826542106) (lf 130305886822541) (lf 130305886822541)) (lf 69826438225983) (lf 85766739247132)) (node (node (lf 123156108116112) (lf 1130512367248523272) (lf 123156108116112) (lf 123156108116112)) (node (lf 66526426865737) (lf 891820483728162884) (lf 66526426865737) (lf 66526426865737)) (lf 3391835) (lf 94565114003500)) (node (node (lf 352295) (lf 1130531062570352702) (lf 352295) (lf 352295)) (lf 15504007363) (lf 1144000076588236828) (lf 123152416636982))) (node (node (node (lf 95118293049477) (lf 1080976068271767616) (lf 95118293049477) (lf 95118293049477)) (node (lf 1468229558448218178) (lf 8560262104693537964044) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 62129856913489) (lf 4832280600)) (node (node (lf 711654513434574986) (lf 8855464088253328293964) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 62128917192777) (lf 882795692287361060) (lf 62128917192777) (lf 62128917192777)) (lf 3211529) (lf 85769960505372)) (node (node (lf 1417381) (lf 1130507970141470742) (lf 1417381) (lf 1417381)) (node (lf 9224371956933029675162) (lf 8781695132953935151192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359083) (lf 1008900880974020652)) (node (node (lf 1466531) (lf 666607517010395144) (lf 1466531) (lf 1466531)) (lf 1062977070777794724) (lf 9060679734) (lf 123151745286202)))) (node (node (node (node (lf 1204363) (lf 112157300195386) (lf 1204363) (lf 1204363)) (node (lf 4362592315) (lf 747672310303211528) (lf 4362592315) (lf 4362592315)) (lf 9076870067985174806694) (lf 112159514787912)) (node (node (lf 10805715081) (lf 125351439925312) (lf 10805715081) (lf 10805715081)) (node (lf 48933166948361) (lf 891794095449096212) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 123151745351704)) (node (node (lf 990878240020267148) (lf 9371972930014716657754) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119311307530437) (lf 7969885246033140170794) (lf 119311307530437) (lf 119311307530437)) (lf 3195173) (lf 8412724189696705167388)) (node (node (lf 1450121) (lf 1130534359360454692) (lf 1450121) (lf 1450121)) (lf 17114603743) (lf 3416479) (lf 125351036928054))) (node (node (node (lf 9463472261) (lf 1035953265466703930) (lf 9463472261) (lf 9463472261)) (node (lf 13356277955) (lf 8781505937789120135176) (lf 13356277955) (lf 13356277955)) (lf 131957033582820) (lf 123154362990688)) (node (node (lf 10537312403) (lf 1144026463994478664) (lf 10537312403) (lf 10537312403)) (node (lf 981896882577490058) (lf 8560172038198548529174) (lf 981896882577490058) (lf 981896882577490058)) (lf 2089207) (lf 1080989262411497496)) (node (node (lf 53330676293661) (lf 1144040757646000230) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564253847) (lf 7969876249829001691198) (lf 14564253847) (lf 14564253847)) (lf 3375437) (lf 94562295398444)) (node (node (lf 97318390292621) (lf 138000118448170) (lf 97318390292621) (lf 97318390292621)) (lf 123709890961569) (lf 9060679704) (lf 112155286896694))) (node (node (node (lf 79174032212100) (lf 116553870278720) (lf 79174032212100) (lf 79174032212100)) (node (lf 117111747289221) (lf 1044909887320621064) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 1008892084880637976)) (node (node (lf 18143619768329) (lf 1144039658134208584) (lf 18143619768329) (lf 18143619768329)) (node (lf 1062970472097464460) (lf 7231979448788838760480) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140203773386943) (lf 85769020948508)) (node (node (lf 6644097059) (lf 1130531058946473992) (lf 6644097059) (lf 6644097059)) (node (lf 53332287234073) (lf 972885277557784644) (lf 53332287234073) (lf 53332287234073)) (lf 3375457) (lf 94562832351276)) (node (node (lf 909351) (lf 5534653800828964536328) (lf 909351) (lf 909351)) (lf 55531981545509) (lf 954857688331354156) (lf 1144039658134208566))) (node (node (node (lf 6346382602072256233604) (lf 1026937269984591936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503843527) (lf 8191029990041315360788) (lf 15503843527) (lf 15503843527)) (lf 1657386792662138960) (lf 4295442456)) (node (node (lf 981871590588432522) (lf 9371981929517390020684) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1728595) (lf 7305703377987562766374) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 954848888547180572)) (node (node (lf 1876133) (lf 1130494776270176282) (lf 1876133) (lf 1876133)) (lf 15101305051) (lf 3285391) (lf 1144008871808401452)) (node (node (lf 1351829) (lf 6493929528659879837704) (lf 1351829) (lf 1351829)) (lf 65427854647335) (lf 9328721978) (lf 131948912050234))))) (node (node (node (node (node (lf 286725) (lf 119852807815226) (lf 286725) (lf 286725)) (node (lf 11437512784544503578646) (lf 8559964864919107715080) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407277777063) (lf 126453166161978)) (node (node (lf 1302673) (lf 1144030862041055296) (lf 1302673) (lf 1302673)) (node (lf 40136939708425) (lf 7969714097152671875092) (lf 40136939708425) (lf 40136939708425)) (lf 132507124990184) (lf 8053538840)) (node (node (lf 15944730714125) (lf 8855446078252865290324) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295916691) (lf 8781505954281794551846) (lf 14295916691) (lf 14295916691)) (lf 3211543) (lf 85769960554524)) (node (node (lf 6912663591) (lf 1130514567479771162) (lf 6912663591) (lf 6912663591)) (lf 15101305037) (lf 3391859) (lf 1008900882584829996))) (node (node (node (lf 1597603) (lf 1026937269984591930) (lf 1597603) (lf 1597603)) (node (lf 69823216705591) (lf 765686708812726280) (lf 69823216705591) (lf 69823216705591)) (lf 66528037642343) (lf 1080976069815566412)) (node (node (lf 1812127763) (lf 126451891093568) (lf 1812127763) (lf 1812127763)) (node (lf 57730333745161) (lf 7305631311597431685142) (lf 57730333745161) (lf 57730333745161)) (lf 1859763) (lf 8053653528)) (node (node (lf 14966595743) (lf 8855473108646722584676) (lf 14966595743) (lf 14966595743)) (node (lf 990910679573217476) (lf 8781505959779352690736) (lf 990910679573217476) (lf 990910679573217476)) (lf 3359031) (lf 8855464061865049227292)) (node (node (lf 58827831877675) (lf 1130512369261789222) (lf 58827831877675) (lf 58827831877675)) (lf 17114587343) (lf 85770966892568) (lf 4832362550))) (node (node (node (lf 13221601413) (lf 126450951569466) (lf 13221601413) (lf 13221601413)) (node (lf 14161600707) (lf 8191237149027105013768) (lf 14161600707) (lf 14161600707)) (lf 16175177957) (lf 9329115242)) (node (node (lf 14295408773) (lf 116556286296136) (lf 14295408773) (lf 14295408773)) (node (lf 1495239061920104516) (lf 1044917583902015510) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 206716307046488) (lf 139646433427480)) (node (node (lf 123705863954589) (lf 1130485978969063432) (lf 123705863954589) (lf 123705863954589)) (node (lf 1108004269683425430) (lf 8560181067388035842110) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3178833) (lf 94562295431212)) (node (node (lf 1062946280693907596) (lf 1130512369932877872) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1859683) (lf 1008892087498440732) (lf 139646433034294))) (node (node (node (lf 1155085) (lf 7114129472) (lf 1155085) (lf 1155085)) (node (lf 1026932878448541828) (lf 675616915288408076) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203907735759) (lf 94562295316504)) (node (node (lf 1269787) (lf 8053932104) (lf 1269787) (lf 1269787)) (node (lf 16040714443) (lf 891800692518862880) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 918820090991296540)) (node (node (lf 1351717) (lf 1130494775867523092) (lf 1351717) (lf 1351717)) (node (lf 1794139) (lf 972886377069412422) (lf 1794139) (lf 1794139)) (lf 3514795) (lf 1026915279751872556)) (node (node (lf 11879686289) (lf 8559919828922833928200) (lf 11879686289) (lf 11879686289)) (lf 130307766132963) (lf 94567328989228) (lf 139646433312822)))) (node (node (node (node (lf 1204357) (lf 7114129466) (lf 1204357) (lf 1204357)) (node (lf 483373) (lf 6493974564656153624584) (lf 483373) (lf 483373)) (lf 135805726941383) (lf 9060286528)) (node (node (lf 1302663) (lf 119854821228608) (lf 1302663) (lf 1302663)) (node (lf 57730333745223) (lf 7305703368091958116372) (lf 57730333745223) (lf 57730333745223)) (lf 974947) (lf 123151745286168)) (node (node (lf 2214830093) (lf 1035944469642133588) (lf 2214830093) (lf 2214830093)) (node (lf 14698569875) (lf 7969885243834116915238) (lf 14698569875) (lf 14698569875)) (lf 3326231) (lf 85769960620060)) (node (node (lf 1450151) (lf 1130500274231050272) (lf 1450151) (lf 1450151)) (lf 14832738461) (lf 3408249) (lf 1080958476622889004))) (node (node (node (lf 1409359877) (lf 1144030862041055290) (lf 1409359877) (lf 1409359877)) (node (lf 17047216286) (lf 7969786148149640167432) (lf 17047216286) (lf 17047216286)) (lf 62129454227529) (lf 116557293224020)) (node (node (lf 14161191059) (lf 139646433312832) (lf 14161191059) (lf 14161191059)) (node (lf 58829979623499) (lf 7010528442413815775254) (lf 58829979623499) (lf 58829979623499)) (lf 8523817079) (lf 1026937269984591896)) (node (node (lf 12819095703) (lf 125352379498596) (lf 12819095703) (lf 12819095703)) (node (lf 990910679573102740) (lf 891809488611885104) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227975) (lf 1035913684256079900)) (node (node (lf 1417261) (lf 1130531060959739942) (lf 1417261) (lf 1417261)) (lf 53332689952801) (lf 9328607256) (lf 123151745286198))) (node (node (node (lf 1122439) (lf 131948912394298) (lf 1122439) (lf 1122439)) (node (lf 46734412161093) (lf 7969885227341442498568) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 139647305891960)) (node (node (lf 152833727062034) (lf 1144034160575987784) (lf 152833727062034) (lf 152833727062034)) (node (lf 130305886871749) (lf 7305703371390492999706) (lf 130305886871749) (lf 130305886871749)) (lf 2056413) (lf 774704902646890524)) (node (node (lf 123156108132508) (lf 1130500272620437512) (lf 123156108132508) (lf 123156108132508)) (node (lf 53332287332425) (lf 1071961172301447230) (lf 53332287332425) (lf 53332287332425)) (lf 3473749) (lf 1008900880973905964)) (node (node (lf 401447) (lf 138001460625470) (lf 401447) (lf 401447)) (lf 15504023779) (lf 1080949681804935196) (lf 1144030862041055286))) (node (node (node (lf 9887797121271134789636) (lf 954875276826345536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1630279) (lf 7969714092754625363980) (lf 1630279) (lf 1630279)) (lf 139654084813006) (lf 94566053412888)) (node (node (lf 87421711769747) (lf 8412724216084984234060) (lf 87421711769747) (lf 87421711769747)) (node (lf 53331750395977) (lf 8560262115688654241824) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 1026906483658801180)) (node (node (lf 11611185315) (lf 1130494776001740822) (lf 11611185315) (lf 11611185315)) (node (lf 1558295504352788506) (lf 8560262136579375169606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457381) (lf 94566053576748)) (node (node (lf 131953275011216) (lf 7010429355525432049672) (lf 131953275011216) (lf 131953275011216)) (lf 1062977070778040484) (lf 9328656438) (lf 112155286831162)))) (node (node (node (node (lf 1204359) (lf 954875276826345530) (lf 1204359) (lf 1204359)) (node (lf 368669) (lf 8560027915313891016712) (lf 368669) (lf 368669)) (lf 8781695141208057757862) (lf 131950724382784)) (node (node (lf 9731940489) (lf 123153356161088) (lf 9731940489) (lf 9731940489)) (node (lf 57729796874309) (lf 7969849205141493235732) (lf 57729796874309) (lf 57729796874309)) (lf 2056439) (lf 139646432968728)) (node (node (lf 720662262378037388) (lf 1080980466855444564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531272257522516036) (lf 8560145027595900534826) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211553) (lf 8486457122796149047324)) (node (node (lf 1450149) (lf 1130496975964553252) (lf 1450149) (lf 1450149)) (lf 15101321435) (lf 3506553) (lf 116553870164022))) (node (node (node (lf 2483134469) (lf 1026943867054456890) (lf 2483134469) (lf 2483134469)) (node (lf 1597507) (lf 855758701360300040) (lf 1597507) (lf 1597507)) (lf 15638257893) (lf 1026943869403299936)) (node (node (lf 1220629) (lf 112157300195400) (lf 1220629) (lf 1220629)) (node (lf 120410416439491) (lf 8560145016600784257046) (lf 120410416439491) (lf 120410416439491)) (lf 8523800631) (lf 1144030862041055256)) (node (node (lf 1318945) (lf 1144039658134372452) (lf 1318945) (lf 1318945)) (node (lf 16577716441) (lf 8781623053369664536624) (lf 16577716441) (lf 16577716441)) (lf 3490121) (lf 9372026939125384740892)) (node (node (lf 3288703013) (lf 1130511270018580522) (lf 3288703013) (lf 3288703013)) (lf 1585320401054597152) (lf 125353386082328) (lf 131948912050230))) (node (node (node (lf 145137145552900) (lf 1144046255204073530) (lf 145137145552900) (lf 145137145552900)) (node (lf 117111747289283) (lf 8560199052099731406856) (lf 117111747289283) (lf 117111747289283)) (lf 62129856929895) (lf 85766202163224)) (node (node (lf 18143619768341) (lf 125351439925320) (lf 18143619768341) (lf 18143619768341)) (node (lf 1062970472097464516) (lf 7305658338692754096160) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1720444884563640414) (lf 954848888547098652)) (node (node (lf 2617548835) (lf 137997836746760) (lf 2617548835) (lf 2617548835)) (node (lf 48933972287513) (lf 7969885260326791331908) (lf 48933972287513) (lf 48933972287513)) (lf 3473755) (lf 1080958476085575724)) (node (node (lf 516139) (lf 1130534361105285182) (lf 516139) (lf 516139)) (lf 15504007331) (lf 94567328563244) (lf 1035953265466703926))) (node (node (node (lf 112710479093893) (lf 112158239719488) (lf 112710479093893) (lf 112710479093893)) (node (lf 179227241021511) (lf 7305586274501646270484) (lf 179227241021511) (lf 179227241021511)) (lf 62129856913457) (lf 116553870131224)) (node (node (lf 8043492070650799079562) (lf 1026932873280389196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1513262256791060552) (lf 891802891542118436) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3227913) (lf 1144000075715264540)) (node (node (lf 11611185285) (lf 1130534358420930582) (lf 11611185285) (lf 11611185285)) (lf 9224371956933029609626) (lf 3391851) (lf 1035922479140896812)) (node (node (lf 1466515) (lf 8559955857719852957704) (lf 1466515) (lf 1466515)) (lf 1892455) (lf 139647037456438) (lf 125351036977210)))) (node (node (node (node (lf 1335435) (lf 1080976068271767610) (lf 1335435) (lf 1335435)) (node (lf 69823350956091) (lf 7969741112153366380552) (lf 69823350956091) (lf 69823350956091)) (lf 1908841) (lf 125353386082376)) (node (node (lf 11879587985) (lf 1080989262411497536) (lf 11879587985) (lf 11879587985)) (node (lf 57729259970569) (lf 7969885233938512265236) (lf 57729259970569) (lf 57729259970569)) (lf 2056419) (lf 125351037042712)) (node (node (lf 990879889489035404) (lf 8486529217773582450784) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 121510599237829) (lf 8560262121186212380714) (lf 121510599237829) (lf 121510599237829)) (lf 3227941) (lf 8855446047466539712540)) (node (node (lf 1908913) (lf 1130496976098770982) (lf 1908913) (lf 1908913)) (lf 140202833862863) (lf 3359103) (lf 126450682773558))) (node (node (node (lf 10000343173) (lf 125351439925306) (lf 10000343173) (lf 10000343173)) (node (lf 13624713411) (lf 7305793433487435923464) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 1144037459715145824)) (node (node (lf 14295408787) (lf 1008922871206674504) (lf 14295408787) (lf 14295408787)) (node (lf 981897982089117834) (lf 891795194960723990) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023655) (lf 125352379449368)) (node (node (lf 53330676293657) (lf 131949449314410) (lf 53330676293657) (lf 53330676293657)) (node (lf 14967005383) (lf 8560172060188781084734) (lf 14967005383) (lf 14967005383)) (lf 3391821) (lf 94562832269356)) (node (node (lf 95119232770189) (lf 1130525563669954602) (lf 95119232770189) (lf 95119232770189)) (lf 123709958095064) (lf 139647037456408) (lf 116553870278710))) (node (node (node (lf 1155211) (lf 119852807815232) (lf 1155211) (lf 1155211)) (node (lf 125907840311429) (lf 8191327221019652587528) (lf 125907840311429) (lf 125907840311429)) (lf 8523751535) (lf 1026906483658555416)) (node (node (lf 48929945346057) (lf 1080990361923141704) (lf 48929945346057) (lf 48929945346057)) (node (lf 8707854107422429315212) (lf 7969849211738563002400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1148555360443678942) (lf 1080949679992520732)) (node (node (lf 11476967587) (lf 1130494775330652172) (lf 11476967587) (lf 11476967587)) (node (lf 66526963769369) (lf 999906875724660804) (lf 66526963769369) (lf 66526963769369)) (lf 3408225) (lf 918828887084367916)) (node (node (lf 909375) (lf 5903588682303826657288) (lf 909375) (lf 909375)) (lf 1603338648727339076) (lf 981879286095626284) (lf 126450951569462))) (node (node (node (lf 7526974222789667537028) (lf 1035944469373550656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035941177349128326) (lf 7010456383720266088468) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657386792662138928) (lf 4832313368)) (node (node (lf 1286173) (lf 1080976068272013388) (lf 1286173) (lf 1286173)) (node (lf 6107603027) (lf 7231979452087373643814) (lf 6107603027) (lf 6107603027)) (lf 3260685) (lf 1008892084880932892)) (node (node (lf 11611185285) (lf 1130496975293464602) (lf 11611185285) (lf 11611185285)) (lf 14832853205) (lf 3408241) (lf 8265060173910305767468)) (node (node (lf 11946721428) (lf 7231799291609604079624) (lf 11946721428) (lf 11946721428)) (lf 108203214782563847118798918) (lf 112159514787898) (lf 8053588026))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123151745351738) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228341787) (lf 6493947543058389352456) (lf 4228341787) (lf 4228341787)) (lf 135805324288199) (lf 131950724382778)) (node (node (lf 1695889) (lf 1026940568519524416) (lf 1695889) (lf 1695889)) (node (lf 48933703852103) (lf 7305658332095684329492) (lf 48933703852103) (lf 48933703852103)) (lf 132507124990128) (lf 139646432919576)) (node (node (lf 1946378253) (lf 1008922872817385556) (lf 1946378253) (lf 1946378253)) (node (lf 1794259) (lf 7305793449980110340134) (lf 1794259) (lf 1794259)) (lf 3227927) (lf 1144000075715313692)) (node (node (lf 1324114369164140578) (lf 1130534358689366042) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 15101304989) (lf 3506547) (lf 8486529189186280128556))) (node (node (node (lf 7158066364012550996100) (lf 116555346772026) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564830) (lf 7231916385199915925512) (lf 1564830) (lf 1564830)) (lf 62129454243913) (lf 1008922873824018516)) (node (node (lf 10134659219) (lf 1144040757645852736) (lf 10134659219) (lf 10134659219)) (node (lf 99135754527527676485877828) (lf 738672807629848598) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1728691) (lf 139646433034264)) (node (node (lf 10671579287) (lf 1035953266674679908) (lf 10671579287) (lf 10671579287)) (node (lf 990910679573217428) (lf 7305793455477668479024) (lf 990910679573217428) (lf 990910679573217428)) (lf 3350935) (lf 1026906485001322524)) (node (node (lf 11544125578) (lf 1130514568285077542) (lf 11544125578) (lf 11544125578)) (lf 17114587295) (lf 94567060045848) (lf 112155286831158))) (node (node (node (lf 13221666949) (lf 1080990361923141690) (lf 13221666949) (lf 13221666949)) (node (lf 15235342531) (lf 8560172030501967134728) (lf 15235342531) (lf 15235342531)) (lf 16175177933) (lf 139647305891946)) (node (node (lf 954848892909928580) (lf 1144030862041055304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1495239061920104460) (lf 7010483408616565243930) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2089211) (lf 774704901438930972)) (node (node (lf 123705863938193) (lf 1130488177992351752) (lf 123705863938193) (lf 123705863938193)) (node (lf 1108007568620961942) (lf 8560199081786545356862) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3342673) (lf 94562832302124)) (node (node (lf 1062944631225090188) (lf 1130531061630828592) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6913040483) (lf 1026906486276390940) (lf 1026932871938015286))) (node (node (node (lf 1206988891270258692) (lf 131948912115776) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1026937276495052932) (lf 7010456379322219577356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773452495) (lf 94562832187416)) (node (node (lf 50031738724379) (lf 131949449314376) (lf 50031738724379) (lf 50031738724379)) (node (lf 14966972615) (lf 7969885240535582031904) (lf 14966972615) (lf 14966972615)) (lf 3195139) (lf 954848888547131420)) (node (node (lf 1315075282931302404) (lf 1130496974890811412) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 52232909840411) (lf 999907975236288582) (lf 52232909840411) (lf 52232909840411)) (lf 3375461) (lf 1035922479140831276)) (node (node (lf 16174686381) (lf 6051198663690790535176) (lf 16174686381) (lf 16174686381)) (lf 130307766132933) (lf 1080958477629521964) (lf 1144046255204073526)))) (node (node (node (node (lf 1335429) (lf 131948912115770) (lf 1335429) (lf 1335429)) (node (lf 483357) (lf 7305631303900850290696) (lf 483357) (lf 483357)) (lf 131407143297191) (lf 116557561364544)) (node (node (lf 1695879) (lf 1144034160575987776) (lf 1695879) (lf 1695879)) (node (lf 48933166964745) (lf 792714903646765076) (lf 48933166964745) (lf 48933166964745)) (lf 974931) (lf 125351036977176)) (node (node (lf 86322065875085) (lf 8855473099850629562452) (lf 86322065875085) (lf 86322065875085)) (node (lf 1744981) (lf 972868784883367974) (lf 1744981) (lf 1744981)) (lf 3490073) (lf 1144000075715379228)) (node (node (lf 15637815463) (lf 1130507970812559392) (lf 15637815463) (lf 15637815463)) (lf 1826911) (lf 3424633) (lf 4295442486))) (node (node (node (lf 2483101701) (lf 1080983764853276730) (lf 2483101701) (lf 2483101701)) (node (lf 17047216286) (lf 8560081958509419560968) (lf 17047216286) (lf 17047216286)) (lf 66527500738633) (lf 1144030862645379156)) (node (node (lf 10403111059) (lf 131949449314368) (lf 10403111059) (lf 10403111059)) (node (lf 58829979607107) (lf 7305703369191469744150) (lf 58829979607107) (lf 58829979607107)) (lf 8121147495) (lf 116555346771992)) (node (node (lf 14966579351) (lf 1144039658134257764) (lf 14966579351) (lf 14966579351)) (node (lf 14967054547) (lf 7969885249331675054128) (lf 14967054547) (lf 14967054547)) (lf 3293511) (lf 85769960898588)) (node (node (lf 3288703019) (lf 1130534359494672422) (lf 3288703019) (lf 3288703019)) (lf 53332287299617) (lf 112159246352408) (lf 125351036977206))) (node (node (node (lf 1237127) (lf 8053932090) (lf 1237127) (lf 1237127)) (node (lf 55530505183301) (lf 8191246156226359771144) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 774704900767711256)) (node (node (lf 152835740336151) (lf 1080987063388209224) (lf 152835740336151) (lf 152835740336151)) (node (lf 112713566560397) (lf 8560081968405024210970) (lf 112713566560397) (lf 112713566560397)) (lf 1941725) (lf 85765799723036)) (node (node (lf 1008894837821505680) (lf 1130507969201946632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 66526963769429) (lf 8560262132181328658494) (lf 66526963769429) (lf 66526963769429)) (lf 3490133) (lf 1026915279751823404)) (node (node (lf 516145) (lf 1130522266477199422) (lf 516145) (lf 516145)) (lf 15369789635) (lf 85771236081692) (lf 1144034160575987766))) (node (node (node (lf 95118293082253) (lf 1026932871938015296) (lf 95118293082253) (lf 95118293082253)) (node (lf 56629748359235) (lf 8560081960708442816524) (lf 56629748359235) (lf 56629748359235)) (lf 139654017630414) (lf 3892756504)) (node (node (lf 120407194837147) (lf 1008918474770874444) (lf 120407194837147) (lf 120407194837147)) (node (lf 62127843418185) (lf 8560145024297365651492) (lf 62127843418185) (lf 62127843418185)) (lf 3383707) (lf 85769020981276)) (node (node (lf 125905692565667) (lf 1130496975025029142) (lf 125905692565667) (lf 125905692565667)) (node (lf 122610245001371) (lf 1044953867785797712) (lf 122610245001371) (lf 122610245001371)) (lf 3506533) (lf 1144008871808335916)) (node (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (lf 1044961022799544484) (lf 116557292929078) (lf 116553870213178)))) (node (node (node (node (lf 1335431) (lf 1026932871938015290) (lf 1335431) (lf 1335431)) (node (lf 1564735) (lf 7231871349203642138632) (lf 1564735) (lf 1564735)) (lf 9076843046387410583718) (lf 9329115200)) (node (node (lf 10805715085) (lf 1144037459110920256) (lf 10805715085) (lf 10805715085)) (node (lf 44535120437257) (lf 8560145015501272629268) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 112155286896664)) (node (node (lf 990879889489084564) (lf 9372026969911710318676) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1531272257522515988) (lf 8781505956480817807402) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244321) (lf 8855392004271011168284)) (node (node (lf 1351817) (lf 1130500274499485732) (lf 1351817) (lf 1351817)) (lf 123710025195727) (lf 3187075) (lf 119852807700534))) (node (node (node (lf 2483200005) (lf 123152416636986) (lf 2483200005) (lf 2483200005)) (node (lf 4765294659) (lf 7969849198544423469064) (lf 4765294659) (lf 4765294659)) (lf 16175145191) (lf 1035951068658057312)) (node (node (lf 46731190542357) (lf 1080976068271767624) (lf 46731190542357) (lf 46731190542357)) (node (lf 927853687049044106) (lf 7305793441184017317910) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798647) (lf 1026943867054456856)) (node (node (lf 35736342732825) (lf 126451891126374) (lf 35736342732825) (lf 35736342732825)) (node (lf 14967054487) (lf 7305793463174249873470) (lf 14967054487) (lf 14967054487)) (lf 3195211) (lf 1144000075715772444)) (node (node (lf 26941055082509) (lf 1130512369530224682) (lf 26941055082509) (lf 26941055082509)) (lf 123710025212121) (lf 126452897726488) (lf 8053588022))) (node (node (node (lf 1188989885655097348) (lf 139646433427514) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 125908377182403) (lf 972852292208951304) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574827) (lf 85766739034136)) (node (node (lf 13745439023113) (lf 1080989262411497544) (lf 13745439023113) (lf 13745439023113)) (node (lf 990904631520952460) (lf 7305703374689027883040) (lf 990904631520952460) (lf 990904631520952460)) (lf 1720444884563640382) (lf 1026906483658768412)) (node (node (lf 2885984291) (lf 1130522262853320712) (lf 2885984291) (lf 2885984291)) (node (lf 66526426865689) (lf 8191246189211708604484) (lf 66526426865689) (lf 66526426865689)) (lf 3318163) (lf 94566053527596)) (node (node (lf 909355) (lf 1130534361910591562) (lf 909355) (lf 909355)) (lf 1035953273856082082) (lf 94567328596012) (lf 125351439925302))) (node (node (node (lf 112711552835717) (lf 1144026463994478656) (lf 112711552835717) (lf 112711552835717)) (node (lf 179227241013314) (lf 675621313334919188) (lf 179227241013314) (lf 179227241013314)) (lf 62129856716849) (lf 125351036895256)) (node (node (lf 981871590655615114) (lf 9371972922318135263308) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1513271053890756684) (lf 7969885242734605287460) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3293449) (lf 85766739329052)) (node (node (lf 15369347237) (lf 1130491477735243802) (lf 15369347237) (lf 15369347237)) (lf 9224362949183415074970) (lf 3441003) (lf 94565114118188)) (node (node (lf 1466533) (lf 5903633718300100444168) (lf 1466533) (lf 1466533)) (lf 57731273252903) (lf 9328656442) (lf 126450682822714)))) (node (node (node (node (lf 1597579) (lf 112158239719482) (lf 1597579) (lf 1597579)) (node (lf 4362592311) (lf 8560036922513145774088) (lf 4362592311) (lf 4362592311)) (lf 62129454243941) (lf 954875280248963148)) (node (node (lf 1204243) (lf 125352379449408) (lf 1204243) (lf 1204243)) (node (lf 57730333810761) (lf 8191246162823429537812) (lf 57730333810761) (lf 57730333810761)) (lf 2056403) (lf 126450682888216)) (node (node (lf 10805829787) (lf 9371972933313251541088) (lf 10805829787) (lf 10805829787)) (node (lf 121510599237781) (lf 7231979457584931782704) (lf 121510599237781) (lf 121510599237781)) (lf 3309861) (lf 1008892086491807772)) (node (node (lf 1908873) (lf 1130500274633703462) (lf 1908873) (lf 1908873)) (lf 140202833862815) (lf 3383707) (lf 7114014774))) (node (node (node (lf 13221568645) (lf 1080989262411497530) (lf 13221568645) (lf 13221568645)) (node (lf 14161584323) (lf 7453367386077380771848) (lf 14161584323) (lf 14161584323)) (lf 1630363545429098570) (lf 1080989263955099748)) (node (node (lf 10537312389) (lf 1035944469373550664) (lf 10537312389) (lf 10537312389)) (node (lf 1679437) (lf 7969885235038023893014) (lf 1679437) (lf 1679437)) (lf 1693419988264484952) (lf 1080990361923141656)) (node (node (lf 1297071879269613592) (lf 139646433427562) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1108007568621060294) (lf 8781532989073698357310) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3440973) (lf 1026915279751790636)) (node (node (lf 97318390243469) (lf 1130531061228175402) (lf 97318390243469) (lf 97318390243469)) (lf 123709958095008) (lf 774704907143184412) (lf 125351037042742))) (node (node (node (lf 1269899) (lf 123151745351744) (lf 1269899) (lf 1269899)) (node (lf 125908377182341) (lf 8560262102494514708488) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327) (lf 85769020735512)) (node (node (lf 18143619751945) (lf 126451891093576) (lf 18143619751945) (lf 18143619751945)) (node (lf 1062970472097415308) (lf 8560145022098342395936) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1148555360443678910) (lf 1144000075715231772)) (node (node (lf 11476983971) (lf 1130496974353940492) (lf 11476983971) (lf 11476983971)) (node (lf 66526426767385) (lf 1044942872669454404) (lf 66526426767385) (lf 66526426767385)) (lf 3440993) (lf 954857684640202796)) (node (node (lf 1450033) (lf 6124949611188743929864) (lf 1450033) (lf 1450033)) (lf 1603338648727339044) (lf 1008900883859898412) (lf 1080990361923141686))) (node (node (node (lf 7527046280383705464964) (lf 116555346772032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 44535120453701) (lf 7969687075554907602964) (lf 44535120453701) (lf 44535120453701)) (lf 1657386792259289136) (lf 116553870163992)) (node (node (lf 18143888236565) (lf 1144026463994724428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1745107) (lf 7305766428382346068006) (lf 1745107) (lf 1745107)) (lf 3326221) (lf 1026906483658850332)) (node (node (lf 15369347237) (lf 1130500273828397082) (lf 15369347237) (lf 15369347237)) (lf 14832853197) (lf 3457393) (lf 8265096202707324796972)) (node (node (lf 34638307581975) (lf 7305586267904576503816) (lf 34638307581975) (lf 34638307581975)) (lf 108203214782563847118798886) (lf 116557561364538) (lf 139646432968762))))) (node (node (node (node (node (lf 1106053) (lf 125351037042746) (lf 1106053) (lf 1106053)) (node (lf 34638576050203) (lf 7305604282303086018568) (lf 34638576050203) (lf 34638576050203)) (lf 131407143526599) (lf 9329115194)) (node (node (lf 1302667) (lf 1035947767908483136) (lf 1302667) (lf 1302667)) (node (lf 57729796874311) (lf 747678907372978196) (lf 57729796874311) (lf 57729796874311)) (lf 132507124957360) (lf 4832362520)) (node (node (lf 18143888187405) (lf 8855464092651374805076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 882796791798988838) (lf 1728707) (lf 1728707)) (lf 3277079) (lf 954848888547246108)) (node (node (lf 126455045701766) (lf 1130494776672829472) (lf 126455045701766) (lf 126455045701766)) (lf 14832804045) (lf 3252619) (lf 8855464070661142249516))) (node (node (node (lf 1089541) (lf 1080980466318344250) (lf 1089541) (lf 1089541)) (node (lf 2080959) (lf 7305703361494888349704) (lf 2080959) (lf 2080959)) (lf 66527500755017) (lf 1026937272333533268)) (node (node (lf 10403094675) (lf 131948912394304) (lf 10403094675) (lf 10403094675)) (node (lf 99135754527527676485861384) (lf 7305658333195195957270) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1126035161941164210) (lf 954875276826345496)) (node (node (lf 12819095707) (lf 9371981942711529554020) (lf 12819095707) (lf 12819095707)) (node (lf 972894631594852500) (lf 882802289357127728) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162439) (lf 9371972895929856196636)) (node (node (lf 94569476931722) (lf 137999850012710) (lf 94569476931722) (lf 94569476931722)) (lf 9371954918371161129118) (lf 94567328481304) (lf 116553870213174))) (node (node (node (lf 13221798021) (lf 126451891093562) (lf 13221798021) (lf 13221798021)) (node (lf 15235375299) (lf 8781532959386884407304) (lf 15235375299) (lf 15235375299)) (lf 16175177901) (lf 131950456012912)) (node (node (lf 1237015) (lf 1026940568519524424) (lf 1237015) (lf 1237015)) (node (lf 1495239061920055308) (lf 7969714100451206758426) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2056411) (lf 774704901707366428)) (node (node (lf 88521290514576) (lf 1130491476527284232) (lf 88521290514576) (lf 88521290514576)) (node (lf 1108007568218308758) (lf 972881979022901310) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3375445) (lf 918828887084318764)) (node (node (lf 1062946280693858444) (lf 1130512370872401982) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 7181475939) (lf 1035913685262712860) (lf 112157300195382))) (node (node (node (lf 1207006483456303108) (lf 8053653568) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 8412670172895966150788) (lf 7969687071156861091852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139654084813030) (lf 954857684640038936)) (node (node (lf 1270046982634954770) (lf 1144046255204073544) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 16040714439) (lf 8560181050895361425440) (lf 16040714439) (lf 16040714439)) (lf 3252619) (lf 981870486714007580)) (node (node (lf 10773348923200854310916) (lf 1130507970007253012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1558297154224275530) (lf 1044943972181082182) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391845) (lf 94565114052652)) (node (node (lf 132503030833297) (lf 6124985639985762959368) (lf 132503030833297) (lf 132503030833297)) (lf 128108474179749) (lf 1080958477897957420) (lf 139646433427510)))) (node (node (node (node (lf 1597573) (lf 8053653562) (lf 1597573) (lf 1597573)) (node (lf 532525) (lf 720650712538939400) (lf 532525) (lf 532525)) (lf 9076870068535266394310) (lf 125353654517824)) (node (node (lf 1695903) (lf 1026943867054456896) (lf 1695903) (lf 1695903)) (node (lf 57729259986953) (lf 7231979442191768993812) (lf 57729259986953) (lf 57729259986953)) (lf 811091) (lf 7114063896)) (node (node (lf 88521223348365) (lf 1080980466318524500) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734814781461) (lf 1044926379995037734) (lf 46734814781461) (lf 46734814781461)) (lf 3244315) (lf 9371864809538799108124)) (node (node (lf 1368201) (lf 1130534359092019232) (lf 1368201) (lf 1368201)) (lf 69825498701915) (lf 3449251) (lf 4832313398))) (node (node (node (lf 4630585349) (lf 119854821228602) (lf 4630585349) (lf 4630585349)) (node (lf 35738356162593) (lf 7231979435594699227144) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642313) (lf 1144034161180262490)) (node (node (lf 12013756563) (lf 139646433427520) (lf 12013756563) (lf 12013756563)) (node (lf 1486237360156401730) (lf 792716003158392854) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8121147447) (lf 1080980466318344216)) (node (node (lf 14966841503) (lf 1080989262948466788) (lf 14966841503) (lf 14966841503)) (node (lf 14564352199) (lf 972874282441506864) (lf 14564352199) (lf 14564352199)) (lf 3342663) (lf 1144000075715657756)) (node (node (lf 3020251173) (lf 1130500274902138922) (lf 3020251173) (lf 3020251173)) (lf 1585320401457315920) (lf 116557292929048) (lf 126450682822710))) (node (node (node (lf 1368199) (lf 139646433312826) (lf 1368199) (lf 1368199)) (node (lf 55531042054213) (lf 8560181037701221892104) (lf 55531042054213) (lf 55531042054213)) (lf 1080994217999302828) (lf 85765531074584)) (node (node (lf 10671546515) (lf 123153356161096) (lf 10671546515) (lf 10671546515)) (node (lf 121509793800333) (lf 891797393983979546) (lf 121509793800333) (lf 121509793800333)) (lf 16779149532) (lf 85766202376220)) (node (node (lf 123156108132496) (lf 1130511267736879112) (lf 123156108132496) (lf 123156108132496)) (node (lf 53332287332377) (lf 8781695118660283990078) (lf 53332287332377) (lf 53332287332377)) (lf 3359067) (lf 1035922479140782124)) (node (node (lf 909361) (lf 1130525565012131902) (lf 909361) (lf 909361)) (lf 15369789603) (lf 1144000076319801372) (lf 1026943867054456886))) (node (node (node (lf 112711552868493) (lf 112157300195392) (lf 112711552868493) (lf 112711552868493)) (node (lf 179225227747394) (lf 891789697402585100) (lf 179225227747394) (lf 179225227747394)) (lf 1974385) (lf 4295409688)) (node (node (lf 120407060603027) (lf 8486529206778466173004) (lf 120407060603027) (lf 120407060603027)) (node (lf 62128917192781) (lf 7305793448880598712356) (lf 62128917192781) (lf 62128917192781)) (lf 3178761) (lf 1080949679992553500)) (node (node (lf 15369281699) (lf 1130500273559961622) (lf 15369281699) (lf 15369281699)) (node (lf 9224371956933029675210) (lf 1071975465952673872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457383) (lf 954857684640268332)) (node (node (lf 3959873587) (lf 7305577260705321746440) (lf 3959873587) (lf 3959873587)) (lf 1062975421309026468) (lf 119855827861558) (lf 119852807749690)))) (node (node (node (node (lf 1597575) (lf 1035940071326974010) (lf 1597575) (lf 1597575)) (node (lf 35738356244535) (lf 7305658325498614562824) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266164902) (lf 112159246352456)) (node (node (lf 11879456909) (lf 1035953265466703936) (lf 11879456909) (lf 11879456909)) (node (lf 57730333745221) (lf 7305793440084505690132) (lf 57730333745221) (lf 57730333745221)) (lf 2023635) (lf 116553870278680)) (node (node (lf 990879889489084556) (lf 8855464095949909688410) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1531272257522401300) (lf 7453367404769078444074) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277089) (lf 9371927859933582409756)) (node (node (lf 1908901) (lf 1130507971080994852) (lf 1908901) (lf 1908901)) (lf 140202833862875) (lf 3219847) (lf 123151745237046))) (node (node (node (lf 4630814725) (lf 123153356161082) (lf 4630814725) (lf 4630814725)) (node (lf 5033746499) (lf 8560145008904202862600) (lf 5033746499) (lf 5033746499)) (lf 16175145189) (lf 1080987064931844192)) (node (node (lf 83418980732527781374738436) (lf 112158239719496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 981897982156300426) (lf 882787995705966614) (lf 981897982156300426) (lf 981897982156300426)) (lf 17114783975) (lf 123153356161048)) (node (node (lf 53328528777241) (lf 1080990362460094566) (lf 53328528777241) (lf 53328528777241)) (node (lf 16577667271) (lf 882809985938522174) (lf 16577667271) (lf 16577667271)) (lf 3244363) (lf 94561892745260)) (node (node (lf 97318390292645) (lf 1130514568553513002) (lf 97318390292645) (lf 97318390292645)) (lf 123710025179297) (lf 131950455947288) (lf 139646432968758))) (node (node (node (lf 145140366901257) (lf 112155286896704) (lf 145140366901257) (lf 145140366901257)) (node (lf 125908377247941) (lf 999873890375827464) (lf 125908377247941) (lf 125908377247941)) (lf 7584211051) (lf 954848888546885656)) (node (node (lf 48929945346069) (lf 125352379449416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1062962225558880396) (lf 8560081971703559094304) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1720444884563509310) (lf 1035913683047727132)) (node (node (lf 3422871587) (lf 1130525561388253192) (lf 3422871587) (lf 3422871587)) (node (lf 66526963769417) (lf 8560181070686570725444) (lf 66526963769417) (lf 66526963769417)) (lf 3342687) (lf 1144008871808286764)) (node (node (lf 516135) (lf 1130534363252768862) (lf 516135) (lf 516135)) (lf 1876069) (lf 94567328645164) (lf 1080989262411497526))) (node (node (node (lf 112711552966797) (lf 1008922871206674496) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503777987) (lf 7969669061156398088212) (lf 15503777987) (lf 15503777987)) (lf 62129454063665) (lf 139646432886808)) (node (node (lf 981870491076804746) (lf 1035940071595622476) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1513271053890756680) (lf 8560262117887677497380) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3195149) (lf 918820090991345692)) (node (node (lf 1351813) (lf 1130493676758532122) (lf 1351813) (lf 1351813)) (lf 9224371956382669815962) (lf 3457387) (lf 1080958476085690412)) (node (node (lf 1466517) (lf 6124994647185017716744) (lf 1466517) (lf 1466517)) (lf 61029808136231) (lf 9060286522) (lf 7114063930)))) (node (node (node (node (lf 1335443) (lf 1144026463994478650) (lf 1335443) (lf 1335443)) (node (lf 69823350956087) (lf 7010528434717234380808) (lf 69823350956087) (lf 69823350956087)) (lf 66527500755045) (lf 1008918475777507404)) (node (node (lf 1543675923) (lf 1144039658134208576) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852041) (lf 8560181044298291658772) (lf 48933703852041) (lf 48933703852041)) (lf 2056371) (lf 7114129432)) (node (node (lf 10805829783) (lf 1080987063925211232) (lf 10805829783) (lf 10805829783)) (node (lf 119311307415701) (lf 7305766433879904206896) (lf 119311307415701) (lf 119311307415701)) (lf 3260711) (lf 9371954881531346681884)) (node (node (lf 1044931881714614408) (lf 1130507971215212582) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 17114587355) (lf 3408255) (lf 131948912001078))) (node (node (node (lf 10000375941) (lf 125352379449402) (lf 10000375941) (lf 10000375941)) (node (lf 15235326147) (lf 882780299124572168) (lf 15235326147) (lf 15235326147)) (lf 1630363545429098538) (lf 125353386246244)) (node (node (lf 117108525670533) (lf 116555346772040) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535388921925) (lf 8560181045397803286550) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192) (lf 8053932056)) (node (node (lf 1297089471455658008) (lf 1144046255204139120) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 999917878626533526) (lf 891817185193279550) (lf 999917878626533526) (lf 999917878626533526)) (lf 3457357) (lf 94565113970732)) (node (node (lf 792728653582860428) (lf 1130534359763107882) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709958062240) (lf 85771235573788) (lf 126450682888246))) (node (node (node (lf 1400971) (lf 125351037042752) (lf 1400971) (lf 1400971)) (node (lf 1026937276964839618) (lf 7010429357724455305228) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7449960551) (lf 85769960259608)) (node (node (lf 48929945329673) (lf 1144040757645852744) (lf 48929945329673) (lf 48929945329673)) (node (lf 13893198023) (lf 7305793446681575456800) (lf 13893198023) (lf 13893198023)) (lf 1148555360443547838) (lf 85766202408988)) (node (node (lf 12013887651) (lf 1130500272888872972) (lf 12013887651) (lf 12013887651)) (node (lf 15101272277) (lf 8560262135479863541828) (lf 15101272277) (lf 15101272277)) (lf 3473761) (lf 981879282807078956)) (node (node (lf 7583834161) (lf 6493884492663606050824) (lf 7583834161) (lf 7583834161)) (lf 1603336999258325028) (lf 1026915282369413164) (lf 1144040757645852726))) (node (node (node (lf 1187979) (lf 1080980466318344256) (lf 1187979) (lf 1187979)) (node (lf 48933166964805) (lf 7010483405318030360596) (lf 48933166964805) (lf 48933166964805)) (lf 132507192107241) (lf 125351036928024)) (node (node (lf 18143888236557) (lf 1080976068808933452) (lf 18143888236557) (lf 18143888236557)) (node (lf 14698586323) (lf 7969849215037097885734) (lf 14698586323) (lf 14698586323)) (lf 3178773) (lf 85769021030428)) (node (node (lf 15369281669) (lf 1130507970409906202) (lf 15369281669) (lf 15369281669)) (lf 14832853149) (lf 3482023) (lf 954857687056285740)) (node (node (lf 65424633159703) (lf 675614716265152520) (lf 65424633159703) (lf 65424633159703)) (lf 128108608643271) (lf 119856096297018) (lf 112155286896698))))))
set_option maxRecDepth 524288 in
private def p18019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc44e38289139503361d689ca80af036402b402f898a000411380d9133e085c10f86848007039c273850e80030364050802f000225e45d385010b2a13bc0018991004f00b402940038106021c02980270052256c0208079133a06ec5f140018142072c001897d000225dc0db81d112f5000606c80a1011e13140a9800103b215544c285210309000e0e580cd01b22e9c280859509de000c4af802900a5000e06c8ba70a0e15e428f85010b2a13bc04784c503a2014c0ec8003005a03a40c2c185021b0fcc23640e9937e06dc4cc402f805e132c09980a1022e033606c80cd174e14042ca84ef0a0e15e428f80d9011e131402981cb03a20764001802d132a06145f583f308da26fa066c0a1039607444be8beb12f500be26581330142045c07d80d9011e021c263897901462e9c28085050b2a161c277850f01ce03a406689a5173a0adc16689a3134e2684144802f00a903361b289a9025e08644cf40a1810e131c093811d019a13d40c38bc1133e261c284898d13362f9c0d481ab003e03dc07d80a1045e26745fa8beb0af2256c27d806481430364284813d09fa145c050857912c613ec086806512b52f065f48129024e15f45e589b117d2023c24984c5093a076c5e089be97b7074c0e489c0979704a4093857d011e124c262849d03a607544e98bc188da10341a344f783a626ea10ec40d08d9061e27a80cd023a049c04384c7030e267c4c380d90a1226344cd8be7035206ac00f80f701f608742cb84f700ca256c4c9cbeb039a267210ec513043a04f24c6c0cd024e25c60e9899e8a1300a4015895b021a258a0c3c4f5023a049c0c385270b2a13bc284802d12e22f6c4c649718a1200b40c385270b2a13bc5f484f5023a074c5ed89888f9b076c4df4509824e062428481d3132d14265f481891325061e0938509030e2fa40478087098e074c4db8bd903220aec3e689bc830f023c0458087098e27245ce82bb138e008c1198bc1030d1f36119828f04dd14265f480e30bc6049c284843b03b626c2284cbe9024e023c262850908da2fa41f98bcb081a271c0e989b48a13274c0e989be89eb0334093857d12d625c45f481d312d90336093857d17e6075c066400189ea142400040cd97e2049c08e8be5131a036402984ef0b2a14040664795898e13143e6821b0f292fd628380d901992fc65f881270afa2fce0eb897097e304740938087098e07f45f2898d01b2014c278859709ee072c0e889c113622f9c5f581a90356258400f806501f603da5dfc9c103fa25ba4cac995177e26ba0dbc15b036d2fb60528bdc97d7016c0dc81a48143028404f89790afa25aa5f4c05f02b906de02f81b7034d13ce27984f8974f028c06444fd827a03245e28514837b149427e404180b6025c0de804092d30bec1aa8ba689d713ac2a645518b3215422c6c58f0b1925164bf857d12e115262cc85488bc72fa44a28bbd0bc625a44e081c9136205740e5899e97c30b9c1a34b89898a13245f0496997d62fb44b48b8897df07344be4beb97da1fda2f1c4c900be016c0e185e2928b2fa45de894517d62fb62628bed042e088c4554bed898a1f8c10d87b097d7066c4a289d10412126c0c984c903360fac0c58493098a1d9c44c81e5114e10745f588a0928b1d440f287f7128a212c5c4849b09261314264818b0326066c1f5879d1076087c4e8841d10862fae208841512eb0b9c2354945898a08a40938bbb12ea06645e789450d012fa6105820f0fed25a610f879c928b25a406c894497cf01740d2457d824a15f2086c05d098e04325f2c05d098e00a4015896112ce0436053810d01ed166e2ce859b0ec52f8e0e481cb13352f86236846b17bf10d42444bdd809a04ac0684bdb81b2014a5ecc4c7136e2e744da4bd78a2a13ce2c384f297ab00ac0294bd38b2e13da020c04100f12f4614489b8979f04ac5da4bcd8b0e14aa5e5c23704e92f2600f81a8978f07644ce4b9580762e522bec05d0af90006029800101912f162c3850497871654280415d82ba06a25e0c3f304e92efe02f815b035103d6263805d01e92ef6262822697771314090822889cf139c28280ca977314042ca84ee976f017c0d24bb5898a08b25d9cb9d068d15ce2cc85728afb131c05680f889d313a42be4bb1812601625d7c4ab09aa2de425e4bad80ba03e25bec4ab16f92eae2cf84d49753118426e4ba7862a2e862a684c109d713ac2c944ed974213b42cd4ba5826e0ec25d1c4ad084e12f23b1c4ab09ad13b6276858909811d363b182090e992e8625984d68a471674291450d89d614322a3c5470a9f16742a7447f88fe133a1eac01f00420f522aec58d0b1e15725cfc00b004209825cec06105be090415d4b9b87fe129a145c28b14aa0a1c525428b972e29641458a48973313142674b97853a0a145274b958096026402c4b9387fe10142534b9181120234012433f89760cfc02882df04f52e3e1c182d8971b1254250834082a30e0c16e414b82a2020c0a54b8b889a133a5c4c4c5109d125e29385950a850d161a28497067d2e1e0bc83f0970b12bc1ad84c097070e2c2674b818b16159e2cc856686d70aac1b54b7f8956105420c841b08a22df625f8b7b89aa2de62c48b778b3a166a380c4af09811bbe380820904221bba380c701041a1fe25bac301060600925b9c15d030d23b617682f111d9) (ReplayFast.packedGroup 6 0xbc09e836517d2132c0ae8bbb07820cc40ea89b482bb00a407281bb005d04f600084c5027a13da017c02f177a000a017c0e5005204340db84c509920574235846d0912106c200802f0396268a0aec4c7098a00041d384cb099208540288b9d0662057423583c100b612045dd896105b227444e482c105421862102c4c5099208ca072c0e502a304341d640e5898e06dc262800100520e9c1d4810d051203945f4822106ca2ef40ea89b081cb039426381b7098a000401483a70752043410282890441039608683ad01ca000426381b7098a00a41d3815117d20ea4086828904420d94273810d005206dc26384c500020e9c1d480e5051208841b2823704de149c2ca854305ee0bcc16082ab17d213140ea845b12ba191404b840284431314235846d08de0fcc11042bb898e09ce03082ba844309cc24b82f681cb04341358029042a0d940ec84d080530004262810d036e0b9427b8001098a04340148229139500a608681b705d20d940ea810d01ca06dc1748029021a08161b281cf178d00a6086802901cb2fa45de89b0805304340db82e906ca0b8417280010936124c20c802909ea039427e8beb0409039626584c900c60b0416c84c51032207c22e88168053043400084c501ca088401484fd17d613ea27ec10d036e0ba41b281d912b5088608681b705d20d941708220805300a411b82c100ce13e42c3852b09f9100e0278090842b126c24984c5042904360e9810c82a3018426382bb0476005c15b84c90122025c0a8423388d611b42018488842b11ac2368481082904360db810d098e0b8403082bb004606a426384c500020b841d383a900c20aec11d8233056e0af41548bd91366085414185270b2a150c17989b8821b076c08644fd851209ba10acbd104dd057626584c7098a0b941d380910662026c1e0410d836e04344df805f02ba0852086c001098e131417483a7075213f45f4813d08d611b44da846f080604344de8527051e16542a182f7137113f600084fd0a0b07340eb899c821b13141748219046e043413a44fd898e131417483a70996126c249846b08da120420a805106620f0404d809100be08760eb899a836f06dc10e8bbd139d087610e81b703b6275a1d6cbbd139506de10e81b7075a07541b244f78452271a268c001098a08a44cf43ad83a606de00084c5036e0eb45f484fa875b087400084c50452000a1b2cbbd13a508160ec899a836f0d9410e84fd17d226e44df84d1098a132410281b7090a13dc4d741b7898e2e7426481b7075913f610e8215842a000a034c02900d10eb6262884f0936124c429818d08a6103c424436586ca08744ea83ad09cd13de23a8852875b017c1d644e783aa26da1d6c15d044307644d2421d843a08841d689bb098a087400081d3045a273a138c237051209c21d6c4c508d611b400084c900be06940d480150122079c5ef4221843a08844e7822f80022ed2110c21d011208bc27b421d8002132c26384c90442087403083ac843b131410e83650002139a110c21d06ca124c24e82e705c608841a344fb845226c227ac4c509cf08a44e443ad856e0aec00b83ac843b074c1b284c70432087403082e3002e0aea1d6c09104760b7404b8b88845f05740eb89a884432f3c4e4421d86ca000426584c70992086403082e3056e0aec011823b05ba073404881a9012e26ba10cc9b700be05740eb89a4837706ec0e981d5138e04f44e941bb97d226c44da813d030d06de0c684828143036406540018142062c000418783a61f320c2c493093a0d1a050c0a1030a2ef44e0418580022fa405081d3135d04f6262821c814300045f48bbd17b601060e689b0805f271420089c28003023c262802f08d6000409580870142075c0e581d1136201044e040a1811e1314017846b000204ac043899f03a607344cd899d008307940d2402f800204ac001c02f03b2000a017c9ad03ae274a000c00112d600bc0ec8972805f0004043808f005e25b44b581a5098a11ac0e581e512dd00be00081d112d50006020802f00020282073c5990b061242050c08f010e13140e581d103b227044d889d301420692000c02f0002023c2628bbb039607440ec898b1312263c5db80a183ca11aa020c1d7005f000406380a1098e124c24e8979130e2eec091899f1352010401780a3898e13143ca8217043e20c2020c001130e048c4d48bbb133e02844bc808f010e131c020899b0352008c15d89a506ca015e26384c50f52223411187ee808300044c38bbb12e100be1b28bb31349000e0ed899e80032ef400080d90142000c01781cb00ae25fc4e080a3174e13f428080fb01fe1654073896109de0154020802d132d015e0eb802f933e015c4ad899303a6266a001c0a1000200bc4bc899f020202844bc80d90442000a02bc0a112f2000406c808701fe04f40018517040e15e44cd84fb034a06ac01480648007028c001402f814203640fe897f014600bc07d80cd027900be0fe80c70309000606384c50002089c01781fd00ae06160738185005200b44b089970082072c5df4185814225fc05180d900aa13bc074c5950a02032a073c133018e028409889cb05120a7c4e383311399015e05084c5044e07f44bf80a301b203ec02b813f019b139c28a405782660284262822703fa25fc05180c70262036406585010b2a13bc02b80cd139a)) (q (ReplayFast.packedGroup 6 0xd3c4a5c2fb0629251e030805d06f6251a4a4c3c703460aac220494785fe08624a2c4cd022d250e22381c29283018402e8305073e0812446c17103891fbe02d805d0f9b1fbc3e68a7f020629a23f7c7ef1589214e030805d102f0c1410c4615841218523f7ca7b020e29923e6c0fd01fe297a0b0c10314d5057e0af8161094d0ae60a982b884eb08dc1fb8274896312c426a42cb87060b2c267415b82b6069a3d4c42d0852236a3cac20f11351b962118427083e23522cdc59b0b110f8621483e10c432e0425f45e3809a178a30dc38506be14ae17e852a87bf0f1c1ef46178c36185c12786208c370944125861a8dbf14c421f464588f6186627485908bc701441a2459d815e2eb22b8c2df0ae1166653b8a79066229ca2cbc127044916561af82608b1f068c22a8b1489db088c2764587871601dc08d458596ee134a2c1c5830412083410581710d91160e2c186df041e05c436345838422084c0b887428b031b9410887ec8aff0f141ee457d87020c8a2bcc4ab12d115de1828220814f029c078457588aa13522b8c241040d125e1ed8269892e15d212fc25f001e09a22b7c043059a08ec130456b89460fba2b4c37b05fe0c92247c5490ace0f6c24783128ac70bfc194456182fa07ea2abc07705b9155612b8328864f0bf4193454d85fa0c922a2c25707dd150e1e78024817f02fc1944541879e0f34012453f85fe085229dc1450286024229ac0c103f514ce1af83ba8a6316342ba452f878e1102295c0c1064914a6021807a8a4f0de41c180f3001601ea01cc03900f5149618282148a43049405680f08a3f113416d451d815e03c2064c1fd0191146e182837907260852205c4070816129a28cc389099d09161228243094d145e11f82608a270e641dd450f88c608ca284c04d02560242283c4b9073208ba096c12d01a1141622284ce84df111c0e24235846a09ba280c13f00ce2f4c28944ff847e099227ecbd7027d13ee1328449171d138627084ee89ef008c13140e981d213fa27ac1ab00f908a626c822889cf12e411944e5814a0342271c54f06cd13865e180a089bf08e413244dd9772014a11fc23f047a129a26dc1210449134625c839904650cfe19f83408517106c14544cb853e2e5a24bc58f0ad112462cc853a8903161c28d42b98b2a0ae2237c5630ac111b62b1854c8807158c2a043f38ac614ca1d6c57f0aed0dde2bf856e86eb15fc29f43738afe14c21b8c57f0ad50b062ce82c086df16742b843658a4a155a17bc5250a890bce2aa851c800b165c00242e38b2e146216cc58509210b062c08490800b139400242b989c6001215bc4c5175101f602d807c856b018415a42ad80c20ae20d4c05f0351069e02f81a684f713142704271898a1372119c4c509b508be26284de8443131c1b8421d898e0dca10cc4c706e90856263836e840f014413d40d1809a034203dc05b00f501e602d807881e7017407940f180ba03c207bc05d01ed0816263837683cf013c5b941d38002255a0dec00112a906ee0008952836f00044a841a58002253a0c3c00112950576000894882a300044a3413d8002250a086c001128103e6000894c81eb00044ac40e58892133a051c04d023e034204ec44d0381025e01c804b176101661dc84ce8007000c02c818f0a0a043202cc001129a07344a5400383160164001810c80b3000c282405784161b7a020c04b00b1000e0008003033200040eb894880531b3410f86de800706644a64001845e000c014894512fe131c02e800101f2029c4b380d517aa13bc2ca8501013a032a001c00300ae2fa40c340038082000c10280578006141202ac3b70685010600182e9008215f4249849d17c101060148bee8007062c00180290002132c263804112fe272c02e80f501f2004c0538097005225144bf84c700ba000407c80a712ce03545f282e305ce27244e3823700a9010602080290002132c263805712fe272c02e80f501f2004c0538097005225144bf84c700ba000407c80a712ce03545f285e305c60b9c4e4813d138d025e04b809080af074c01480010996131c0728be9137225ec02e80f501f2029c02b8403012f025c04d811a80af00a44bd857d12da131c02e800101f2029c4b280d50056178c17182e70146015c09ec2ad00ab0a240a8805481cb000426280e5042a11ac028813d0439039604481d701c9015e0148001098e260402b89b481cb00a400084c712f2015c4cd40a3805200042638983136e015e5e480f88083028c02b402980021314116802917b603945f4804081cb0004262822901c9054627785950a4e09ba072c02901ca04364cf81cb138103960148504808300a402089ae8053062c00084c5045200a44e5802903ae269a034c061056d00a6034810d0052267c4e3805100060004262846b027a07444d84029821a000c0148001098e131410a846b00a2120409e81d71356266c15080e4827b017c0d281e701210436034810d138e0b9c001410d80d2000c17381d7134501a61358069042a000a072c207100501a6034899f000600a426282e3139208dc072827107e60fd4233848113a1039629485970a6a0abc16081d112c22fac4d8406980060b8c044828903a6075c10c899b046e2fac0d2826f12b606ac29782c1037a01a2014c02902a100be19883c08053043401481b7098e131400083a701ca) (ReplayFast.packedGroup 6 0x144025862506a20abc4c88a4b136626e60cd81cb165926de116863906ba16c24d7c0510096005c003861f04c2098c18f89b9136e26bc52449b9802e001c130831f04c6187c028804b149626be4d789b2936f014402589af09952646028804f1616264458449b393660a7c1508b6a93672d8c1518b66935f106c21b84330c6e18d417684ad097e164427489b508f2116431d49a98c3e098c17689a885830b0402889ab809627bc54c82a1153e013c542819b03962a2a4d4c4370c6d269e2c589a58a920c5a1d8c38705fa0ca2160c2c105120a3c55082c105120ec24cfc017000e10cc1324417934a27c2160c04b13e226940acc04b009e279c0e5819b13d1055e0ac8157058108b602583a9005a105c4f883a9082e00b4028804b045a29224cdc281147d26262dc84c11746130c25485b5083610b44c44999809629624cbc3cb07d52656027804b14360abc50a4993894212541a1422d882e08b2320c013000e2e0c06245f189860a9c1f9c3f30b2508b6016808b009e01340258a1913fe190452a8357069618ac4da822d0be11906025802d055e28fc1408a590bcb15540cd8a288aab012c02781cb1431105e01684170aaa17943208283131f0abc323498d888a2b82323c04f160e066c0e58b268c8301440278b09033618f60e58b2a8bcb17941468555005a188e0278b0d0336263a2f2c5e506ae0d642dc45e5805a01445b145b7897626322d9c5b7055e16cc2e4c28316b916de151829b051e01442db4555882e00b402885550b660a8c14d85b796c601441578b508b6701445b34555805a0a0c1478b5d051a105c157828f005a2db220bc02d0aaa105c2d6c28f1541105e01680511531104e20b8495082516661c3854c8aab00b41d8c04f04eb2a1c0cd81cb151908a616884ce805b08a414a829f04ea0144026802d076211144ca82af156a121606c8ade888b022c040814e876300b4114829505420a7c13a82f11362022c0408051009a121422281490aaa035455e8abf156a0d8418c83b08aab09d4114802d009a0a7c2428445011602040a4829505420bc44d8805113322a7454f8a9b065a0d841d8c3b1071213761f284ce890b037406c8598888b01440268aa301aa2a021d8c9b10116020400b800702920e2419484cf04c6111432086470c7a0f1c4c084c2805b08a41d8802c814300ac04f84dd014100b614a82a1053e09d417582f100a216e42d684c30b1616242b38b77090a16cc2db855506c200b45a9455585fa0e1c2aa45b796d62d5c12b83608b0f10c42abc4bb130d12162db899f0b6a121422884610b7612ac269448580a2013c25d841907860f6a1d8c229052a0a8414f827505e216e42db899b0986162c2c4854916ee02cc028804f062e16bc1d8831f16aa2d5c58281d7166a1d8c24285ba876301440278b0b136a26342dd84a9076100b6028804f161600541eb83e715ea00b4013815309e20b8c0b381ab03a2069c58c422984ea012c0288a4d009601440278a17011607640eb8a51045228c223fc44d0aad0ec60eb84d684eb11fc1788275050e0a14175862304fa0a24027804b13260ec426cca1b0336072c51543b18762013c026804b13ee066c0e589f88763191c261859308de2e942e4850d009e012c1d880e10266136450a85378336072c51244d980960abc2c385e50336065c4f481b313c911fe17882750c8e0a1c14284c30b2611bc13e8289009629744d18a45055e26a44f9427585120a1c142804b04ea29741b0804b050e0a141448a5d04fa291418d83631362133a1b1c017000e11142218262855f0c7c1b0427584fa0a24175808d0116012c4cb8a43135609d41d3804b009e136450a42758096290c4d882ff06f609d410c84cf011a005c4d3427586c6012c0278a1506da28f411b82af0a6e2f3413a847f148d26ae025827d05120a141b08a4089b3075c51781d909b2291a4cbc017000e265c21b8264932f26ac14289b1135e265c4da89b2890b13640cd8484936b12e44c649b39362023404583a706f6133a4d8c08d0116012c26284c7074e074a4d7c9ab135b0c6c26749ab802e001c22283e504c526a64c983b181a60ec24d3c44505692696028804b13e60a1c4f749a380a201340258a03050e27f24d0c051009628441438a0c8c831114320499f878a0f6a4cec37d099d266e2d8899305d611142d6499980a226641448295152d2666028804b13de09f44f6499780a2012c52d828916d12656028804d05122af406c8ae4932716c417885b693230144027804b050a0a7c50b498f83962cba4c6c051009a0bf41a145c79706171a4c5c0d901ba29d24c4c5b3130f014402783cb082926165c8820693070b9c103422d83fa08b45194533873214ca29dc53b12e526062c5856707b525fe230897d896e08ca4bdc4ad097925e61278977878e0f6a4b9c385077925c618282150ae20d1a4b7c24d085a0f6a4b6c4ab097925ae127848e92cf0b0c201856c892f0f1c24b843c92cb07cc05d81fa92c7114c1e4843c8387113403b81c292c3077423d495f80b6017c225817d038925760b881be92b710bc2fc44fb80c2016c00e800909f60b5215bc4b7056d256617684788b7b082c2de42d985b2255e236831292ab110c267421d86f208722dec20d0b79254e1c0835f0a9925461118b7c929f0f1c1ee421d80c201741cb821c929b))) (q (q (ReplayFast.packedGroup 6 0x22c0098bac87ef0d24028804d0ad20d141c981038c4a0d5c31540b78062040c05b41fd802e001c1c081fc87e7041c280415989420ca207ac051009603d451d8a490526293a07ac1ff0b09000607a800100a2012c0ac832d1476292414989bd149d0cb602583f303fe0cb21f9c28104fa012c52c819b039628a21f1c293149109d6028804f09761052116c04d009627ec13e89fe83ff0a1c4cd41d78c3211e20acc0f500020144027804b142e043650a827d143103d6028804f01ea043414a81591611061627e805282b3043414d829501ea01445b3810d052a03d40cd80510c79043607a800100a2013c5828b510542270c5ab40f5821a03d206cc0d90b72075c0ff85ba821b0a2414180010c8d03d6147828905062d74000c22d002e001c1f1800104c20c7c07a810d051216b2086c04b002e001c130831f082d03d600380170002098c1f2822d0096098418f810d13590006000838d00a201340c2822d01ea05641f1804f07e60a3c13a8aa087e7012c4f8415987c60a24143804b02b227ca1f1c0511356014402581b7045a005c0038554876b014402684a1092a0d1a199c459043e12c2152c3f305490b062758312845b00041c685e283ff07645d7418780a2012c0db84ce82bb2eec00140db80a2012c00a828b01b60a1452c4015851a005206dc05100960a2c52e401585120a3c5b6400185820fdc00a818701b60a24141828d000207fc5ac4001830e036c00a828d051e0a0c144800116da2d64267836307ca057431b40db85820fdc00a8187000201440268017000e26cc1168299053e2d4455d81ff032e036c57984cf03360f945958263089a0b442d281b514dd08b602889b300022d8c14a822d16a5061e00a83f705820144025818705160ccc5258a49149e0a441168a3a86670144025828b030e0ccc52a8a5d04fa08b4520433380a2012c1458187050a09fc52c8a3f045b07fc11684cf06c60f940ae422d802e001c28241ff802e001c19081fd870609820e9c447099d061e028804d093a124c1a1415d8b6e10e207ac31f030d005611682c10096005c00381fd002a074c52b827d0aaa290a00ac2c107ee08b40fe81ff076a005413e80f5009e012c00b800702ba155450a4187830e190207ac04b01ea061c196ca45009614da0c3c31f0c6d03d602584cf01ea072c0cd804b030e133a00ac1fd045a012c16083f703fe29641af804b03760ed426781f706660cb431b84a7147e0f8c00a86170c3a09343134015809e012c50c8015089a069c0e88a2283ff012c00b8007050e0a0451f81bb0aa907f611682c100a2012c00b8007036e29240fe82930aaa28ea0fec04b045a0144526832d045a012c0288a4f07ee29341da82c1036e07f41af83330c56133c0fb8637094e28ec1f1824f0c7d07f61fc822d009601441fb8a4d009e285c02689fd069212140ff81fd097a162c2c4854916ee1d8c1a4835f073218b44a5862e890b0e641af85a90bda17cc2bc85ee87f308b4025805107ee0e4c526422d87ee0b0411683f906be0a0c14a8051009a004c0038b6515760edc0628ae303f203ec06c848515e50fe616083f7045a16cc1db8635076a0fe41af800100a2004c00380c503f203ec26786370c760a242428aee8c7712145784637802e001c132844904c118d60008051002e001c2aa85e595be0a2457045b38002005c00385b3051215545ad45b380a2005c0038b550aab0c7c282c26504c2112432040e5802e001c13280e504c1121627e802687f3000400b8013000e0fe418f826504c203142248b8287f3014402683f905122d5455a83b709090fe65ad8ab7076e036457043f7858208b428283f707f20a24141804d055e16c455b80d913190fe6116850507f218d431c842707ee0b040258555055e16122aac3f70692141416082af0aaa09f42c3c04b0bc9155602585b287f30fdc16082af045a0b0428283f70b0e0fe41a4804b0aaa16ce29b89948aab0fdc160822d0a0a161c1fc8349086a106c31c863709861644274827d0aaa11f22c3c3f90c72012c15785870b0b291413e8a5887f30a242d982830512263a1fbc505045a25542c28289051e0a341fc804f07ee2c322c2c955045a18e402585850b6e18d421389b714b916164aa8505045a013c025841b136e286c1fb83f98b6e18d21fbc63907f20fdc25e89b50b12161431d49558a0a08b431c804b0c4a0d444c88955148209f452a4955845a18e43128351009626440288249051625524c8c22d0c7218941a8850505060a3c3128955934e130a319c28916b11416116863900a2012c4c885050c4a0d441b0861f935e292a282c2c1137226fc282841b054216ca282c9bf058226e418e8991045a26c4282863312aa0d2431c86370986164427489c10c6e02042d8808b00a2013414a82ed156a187c06c844915be0b7408781488a0b0d2431c8051009e141431b84c30b2213a44e0829516ae2c144e1c19b03962c924e0c051009e2c240e5847c8a0b01442828b57052a2d9a282c3490c7226c421a8635095a0f1425e858b0ace25bc282861e937f08b431c858700a2012c527804f142e26f60cd89bb8396289a2c3c427085a10bc31a86330b0e18da4dcc051009626e44db8a4a9373264402889b7135f2d4c14a8b62932308b431c82c100a226bc4dd831f04ae2644319842d136e26e45b549bb8c72) (ReplayFast.packedGroup 6 0x27fc01680791346005c00389a880f3012c002804d002600d4029813d04510196083806480b300140098001016600d4079804d000a012c09e801300f200d6026822d05060a2455b40058026014406d8005006a0a0c1448059011a17941db809f16b50236046803480b3036c00980350512000406a83491312164c23780a100b103261c38328813f0ea4000803501aa004c147828301b60d2404f80b30196254c28585af06ca16e40db8390806b004c002832d021900c61c18b98800b036c1a48001049200c4002841b006a034c2dc85f1006a02360748000806b023406d800500620d2400080c901aa267c01a80590aba2622064c0050062161a046c08d01b6001406483610636133c1b183e50871032600080b312a607f4072408b85f60c4a02cc349076616c2002c03100260004045800501aa0164059804b141e254c2224059811a005c003826504c218dc2ab8058811b012c0ae815080b3013c025899900b20fd450c40598c5202d42e34005811600c412480db0692000404f8013002e001c2dc805904ca0d8404684c10b2216241b980c9130e16d41368427054e00ac0658503000a0144027804d161e2ba40ab83b705f20d1a064c05901b60d8431b81fd0926133a02cc08b0062036c1a480590b62262408185928117022c00080d301b60d244c4859308de16441b985b907520d8418c803104920144027804d075e0e341da834704ea12e42da8427054e0364587408b8002034c2d8824901b60d2404f8017000e16e402c82650b5e032c2858365011a022c26080f50721023625484ad130e16d2045c0db0002034c2dc80590b5e09241a484c10b1616242a48b77011616ec26b81db09a5022e028804d09720e641a382f90625016600080358166254a018c0db0002005c003805901a600b42d8859500020164069802d00260a1c144804b057a00c404589e3059a294c0648a2d011a00d40c98a128193034c066408d802608dc0258289050e013c50e800101a600b404f8a2d0326284c15c8511021204fa018c03107e5022e15e800100b2034c01680130512027c059808b009602341f380cb0a162f1417b851505ea04fc0a080fb01fa077c0cd8a050a3a07ea046c00100b2034c01685b10166005c003895304c9016600982890096016422289a1033607aa02cc08d00260a1c14480db009607f4064815d030a06e44f182d100b106e6027804b03760b440cd81b883770574267418581b607f400982870512012c00b800704c606ec0c289e283770574040800700fa112c02c4185802e001c131815d09b903260fe82890096005c003815113420614025828913b60b440fe804b02a2133a046c01301b60004059808d12a6111402582891342066c50582890375023631b8017011a018c16082bb000e032413042c18c6e005c0038261171e0d82066c09f019a08c40a041eb941606ee025804f039628220dcc9dd0396277a086c04f00960432050c0a1000106de26180f585f60b0206dc01301ea0a24146862301b506d608380fd14cd040e23783b281eb004c00080b3009606d4142827f147e03d4046808b00a2013400b8007068a040c1308569136a0e9a07ac013036a09fc142804b147e00040fe804b037603d2081c59902060d2c1a88638836b004c06d804f009613620c2c4dd04c503d626780b301e7254c31b40c98592133a03cc1fd099d014e00b8007059e03ca009c00100f2004c07a8051009a014c06a8aad009a014402781cb154d01960da806480a701e4000801301ea0144015804d00a613bc5e181b703962ab404f80c9030a2c7a0dbc05101ea013c57c8051009e06140e68afc830b022c11240f581ea01440cd8185030f061c14a829b16cd061e5a882a116ad06160408017000e0d8c0f5844d0896098a07ac051033626cc22283b9030d016602c8444802701e40288013030a2b540db805101e906de0cd8ae6830b004c028804f03962b4a07ac2a115c5004e009807900020374028804d01ea028455d40f580f2000406e802b030a00b61d4802c81d3027c06e80f4802700040458051002603ec07e80e901e22b3a074c01301f6022c0008079054203c407440f589c22f52079c31b04c103a607e8051009e2b24568819b03962b2a06bc02d0b8502de2798bd480f301440258001016e283406b83a90096014402689fd013e034c0658bc50a2a06dc0458081000e04fc07d810701fa2784503807b00f2149c5c540d78096014402689fd000202dc506809f01a6032c5e28515149200b409f80fb020e035c4f0402d875600b206bc04b00a203a406b8a2081d3012c028804f03a2285a06bc081000e01e402780510096285c0dc89ba80cf041c03340b7888a014402580b71496035c1c2835f009601440278a17036e133c31b89bd01e9035e0458081028d02de02580510116020400b8007016e0c341a583111476098407480d707ee0e0c0a640d78096014402689fd01ae0d24045801307f216c45038345072603ca1fbc637030d03a605b830d002e001c028804b062228ec13086370716061a05bc04b00a201344fe80d701660fdc05b89e1036e020400380e900f601e422684cf00a2012c1678a49052228ea1fcc04b00a201344fe80d7141a03f42d140e98096014402689fd01ae0d2405985af0712153205bc04b00a201344fe809f07f2281c07480b687f3)) (q (ReplayFast.packedGroup 6 0x15cc2bf84898912058c0d081c08b5b057c0d4451180ee14422a2c4490a890b5e1bc85ac81df0dfc077416d889605b216ac2d7099a0b522e1c045173e03122ddc04504c116e610886d8826f110c09b446388c60242299c3810a6516de042846a8b6b023c235449b888610dc5c3817907d6128424d84a3092a0f3428083f703f60abc05c836d02590b6e02d806105b516ce1e6825507d116c610d866c8ab309742ac416d879e05b41f545af823a2eb22d1c5a3115d16960d481c4822f046c08b80b90b4916b61c985768b5309541808328809f12ec02745a580ba0092185c21f04361cda092cbbd000503be077830a815b049405680d08b2b049c5d642e585ca20141a8882085cb0d342ca420785ca081a075c0eb022a047c05845a390aa085c3f34527856a0862110c0ed0441111629384448b43086c3c7459b847216022ccc7fd034622aa2cac3571001161e1f584a3079a0f3c0fd8585817200922c0c1f103e600922acc2550ab115ee04782068a170c14285455d8aba1a5c1ad88ba8abb0d541a68698890312ac2404559818215522abc13b0771145628a8390888b1fec11187b487730bac1d943b587720ed422289048aab25940fd81f100490ede426845d108d0d2e1db886711020d2c44943b7876e0d441a6885c8a87085c34245378fda088c3d34527843e086c3d040a9815202ac253451f810a023c0a7451582460452288c38b0a3d142e1bf82148a0b086c09f450385d6140a185c30b0441140e125834b16b114061c284ce89fb13f41a883550cc913f63b7835d0ccd13ee27d835106aa1a7a27dc8bf06ba1ab219ec4bb082104b61a1812d067913d61e3896e89e712ac25787e489e3068415484408457020c1154421884224da277c3af097913b622a864512d9138e12884e289d70e644bf44e3849e22da270c251049e22c226ec4bb094e009e1e8802684a7094c194413388aa04ca26cc45104650576255815c89ab05a40bb80248127094415c8092826710a4099448388c2120a269c17703f504ce099857b0ace15cc4a781af0911130626084c2899712f4260cb81129d12a622784ce893b083c39f449389c615920d9c07300f1038e071811482670f1c23d81ad036604cc2444141828212261e3843e890b02cc18b423f847e098a171c25105c512065bd84c0888b0d6446144318552258a123c13b048d105e183827087db05e41f643f9841e1dc21fbc0bd02fe07ea03ec07d07eb010c08c42e183c211ea15ac2e105690fce1e583ec8517110c145431385f60aac1a5824b05d60c4c16183750a9501f608a8119012a01f21f3c00d004609821dcc3b907690f961a6835106aa1a621efc6df097d0ee61a78353119d0ede43b835710b10ed635b86a306961ac21d7c4ab095e12b43ef43ab8792114c21f41d785da075a1d4c12102290e9e02e805b02310e4608a8119012a053a1b6c3cf07962612156c23b05590d961b28429085e234a1b2c929085a23821b1c0d1068d0cb61e984a686332274108872486232e0425e43098976129a17cc435090d0bde310897685eb114426842e392ee0b7e4ab856c859f094412788b2859b094424742b9857215b212dc3f107d6096c2a141e983d20242164c42d12f10b062408164857707740e042b988da0c5a01cc039038d0a2e1e5843107d509d60f284888483090416f82b484e3131425c84a6827304e409a86b484db12ec20c410982121bf2134c4290856238a05fc38704b202fa123c2f1076508de000860a845b0c1c012422983ca071a0ffc4b3043e13520fec24704e507ae12480d8819712b4065896283b7108c4bd41bb869a0d4446641b9885e12f20dbc45908462eba0dac58b0985013e18484a6802b005402741938a9e15620c2c0b512d1059e5d0831682c30d3418b415d8b3613020abc43307d5054622a8bae82830eb42d084d4827f1164258413d823a024209bc43707d504ce13483dc821b162c25e4109826e1a32083c139115903f60f181c681eb11544a840f3896613b2002c41f000903a614781fe81cb0e0c27d40db883e1ea2009c129002503661c5847e81af10742bf406980d20ad417f823b0651033625c8270819714c426040b789461052050c39f0aed027e2c08209041a1be2049c25107bd023632b865506a2197a040c1b502c22b1a033c381064901962158425085e249202cc289030d014e35184230d39005600a828a809f005452c84cb14b9005600a89b2809b1074215842911b9012e46b86e511a100e60498038806b0bfc110402d8252029a015c4a7047e009e1e98024802f10044c1401385c20db41d34007870a074a002c4ad078a260425f4001809a004c0028001000e0a341448ac0800f01340258a01050a27fa000c04d0096001400980590002001c22289f4800f0a3c144804d009e2aa4561819b03962aba000c04d000a004c000802d00560a2406e8007057a005c53180b700cd005e003801700a600d200bc04d009604f41148034800f0374147828900560134040804f002e001c01a8aa91586098c1eb83e703362a945578153004e13c45e982e300ca059c27a8a62805b04cc02c800500260004059804d0096005c003802d13b2041c046803513fe098406b831b023502360008005009a012c01689d9020e04cc02c80b300f2035c4ff40798716046a016c04b000a013402c8013006a) (ReplayFast.packedGroup 6 0x9fc51f44418c3e110414c8291149111065a8829f14751086128834d0c49103e2238518836f088c0db43ef87960ba420743698c8a12fa071c2fb12960da405980e285830b0427c43e987d224dc22e893a87d3115422c8934874324e449f8453127908861d0822087870d0c052812c8737110c1f5423383de039a10ac4b707361194119405780ae1b2410486c680af083c02b405180a2166a078c0f101ee04a410a401f801a007c062425b803e008c1f3825b04c90dd605e80b9004d0dae02284fe85bb0b741be827305a90bae112822e858b2fb431080d0845b085c1118868829b01fc043814c815702ac11641d58c4e205a0c9c54102fa05ea085c17d0aa9041601f807a820304041f78103842222ba080c3ef02020834427410187de04041c3810305560dec082410187de04041068810820b0834418410182020e1c081c20d103d04061bd831d02060bac080842112320dec3178631042601943c041038702040a032c17500c9040e108889482030c6c266834905d60844080841b020610b41e183e9113d040e1758105058a14e41b78102820b042c1d9855b0ae6040e21e81d50881040608082c5020a123425e85930216040a082c10b020a0ecc0c9836a820314f429c83750b1a153c2af84bd07660404246836a87df1cbc3868735070e1c3c1c0871f05d60dec38b82ab07de1c9c210c42d049a0f1c4b3860a87df173c2e8831d02f2019626683ef0ad607ea025c04b00ca1084216842712451086032892f07ae0194210422985de11e20b9c44702e608a22ecc58103f5096612883da8193096406445d787a209dc20745d5889a071a2e9c21104121b9a2e5c8030a87082442d43ef84aa09741908554872b07cc05c856082f7112c1f7415782f6030c0fd40db889605d40ab404d872a150c10f82230cf1012e02580db009a239200bc239002d08d613e823480ab01541a3455d8aba18cc520455d84fa0a0c52a43b5876a0f962ae83e506ba0d5c35445c590520d3c41b45c18ed608243aa45bf888e079431445bd8c2e212410b87de8b631f6444f8217108116ae2d587ad04461fca2d5c21f04361e622d1c617043e086c3cd4337866e0cbc253430b86161ce43a182230ed90c2e1858741042e1d5a2a1c3950a861a4a1cac3950ced111622285a28b4f08243a445a18bda17ba110c37f04410e562d8866e862b087c2d043098f9620ac10b888284df084410486e084cf083c10886ca82930a2413e8a44822f0bf4184405b81820e241d3401985de0eca008c019002217e44ad86048033052402d805d0032044c08b895f0b79006608b80110032257c10585e68033083408b81490bf2016c00c800900ba106c217842304ce03144a2895f04de265c10585e084df05e408b42678182170212bc44904ad045e00885f9072a045c2148267041a172a133c011072a052402d805d04cd045e00883950292016c02e81170b8a099e4a286030416177a08bc011041a0e52049c2fb016a0c52008c0110c2618d410485d4802300441078610802316fc004814900b6006c008801d022e0e2c02e8113018218f405985f90b4e024c10585a70b7e05242fc861300b6017408980b30c7a0304004801b0022007408b838b0412024e004801d04ce018402f85fd0b5617fc2fd860106aa094404982ab162e058c0d7826f0ba9169e4af85a70baa083c2fa45a78b7e00240a4805b0036004400e811712be0e1402e8113018218f405985f90416176c2d385dd0bb225342368593170a174a2dfc6090c6a175c2f9820b0b7d18262f982090b7d180e02d805f111917ce108820d0be9020604085f285b705e41454257870e095c16d4579870a2e62137c05b00be09ba0a4c149010e01fc0a3814f070a0e9c0608609016615e4301820b0c2718d42eb46098292021c03f814f028e0e141d380b3018215e430482090bf2183c21486128c130524043807f028e053c1c283a70182257c05985790c2a180e0a4808700fe053c0a38385074e02cc06082090af317e42fa85fd0b5617fc2bc860912d212b430184d1041e11842ea895f072915e62fe85ab0af217fa2efc5f90bce10a42ef4149810e01fc31f805d05ae052231fc37f10a518f64a3801100b6007400c8009003603141bf81168c7711345c146398b9a083430346378932128c207463583ca18b602d805f1285061e20d828f030d185610585d6816f126405b45f98c2a181a1cac6010c0a10ac2fc425b8892096a0acc38704ae05642a2432d898a12dc1964311862225da158c2b1072a0852315c44b099d18a60b881c089cf0e7c273450f8746143a1efc3c908a6108c1ef42bb83420aea1eec1dd07b9189e01682148c4b123c08644f7801a13da311c17508960faa310c4b9074a08ba249c2fb078e09441ed82ab09251876164835106210c8e4a9838106be0114191443f88aa10fa174c2e908d518661c483288c2f22943fa82230f5d182e12683da8be7298453e80ff1505171e2e3847c8be30074131439181e20ad6005802104c5047e1c8811f0229026604c814e847708ec15a41578796055a20ac3d104ee10522f6c5ed0cd20d3433345ef8efe1e0c1a7866a8bdb0d6c1aa877c891311642118950854b0a9425e43dd878e0dc41d6848907b91796263899c8bc70e7c28543fd823a03c201ac37b0069060e0c183fc8b8f186425f457f8ace)))) (q (q (q (ReplayFast.packedGroup 6 0x85c11687a28747066c0c8839d9642072c57f422d842e08b43f443158d2e1a841ce869a842f156c10b83150f850e76351821d0d29057e0af81a686df0834368432b8bba103c1374325841219ea181c24907c10bd627383248003000413741e1873e0bd207fc1e101fd078e0f1809084df09bc20187e885cf0e8c048427b871215a419283030429090e2ca8bad073a08ba10ac5850231026e1c48569064a0cac181830104c6026c02185848003085402d800081370fd413140018002157c10a8389018217740b8809b03f504a61b7880e81371454094839f0b39011e2bd84e4802f04ac1a34001842a157c1d480c1071213142ac8329097209ec08f83470486005c4c1840b081a01440218047007a0fd408d819f05ce026c000411f815a047a2a1c543101d0ea610a838901820ea41124379810e0de21d4c1270751157e2998214827b0de4175401f803e07ea000c001027902c600080b08ab300042af41e9800207a2085c0010215019600080648aab00042ec41938002064a12dc00104b502ae00080aa804f000401344dd800213721bac00106e91506000854088c70004231453b8002161a298c0010b0114a600085588a3300042aa44d580021352015c001005502460008090804b000401244e780022dd2241c447090513660f5897680631134018448d84221c22218c8e5116e138c2f388ce84cf099c37a82130eb1107e43382e584221c2a10ac2e5042a100a102c2410409100e104820d0de90bd625c85190a51085610a85df05c9085617a821506fe074e26281d2877709041a343798002023c29d436f8412219a0e1c1a103ba070a1b3c1eb091d085617a821505ca13e42ef4259891612bc12c87b8843b10a42f6421585ca17541b382e5042a082442b88670696100c16f885c842b0b942f782f506ce0b9410e83970412083442b84030dea094443189770aca0dbc10a88610862146a1b3c5d105cb0bd440384d9101e0b941b387fe85cb20041288379100a0b9416f841f1012118427342df84a21084245848d05be0f6a1bcc39706f20eec4bf8349101214c440545e785de2d62086c2cd021913663f482f50bce13e426c45e790021ffc4038251101e150c3c784af05ee202a2a9c2e5101d04562ce81148a87201c214880c875b1cec31d86d085eb0bd41d685428a8f113403b81c487bb13a41ee847a875b177c22683ac8a870bd41b3c7e906ce113426cc20f0e89124e104840390ca10a443343ad898a08241068b830de90d9e3f484c5170609ba17ac5f109b2150c26c84030a8e175417d82f512fe0e3410488630556124c1b3841b0aa6120c1d6844712921d6217ac2510412219c43188610a62107c1a582f5092f0aac24b45478ba2136620188071002200c407825105f6202c15584d9101211844bf85e7071a022c2a3836689b3107c25c84d88807100c2f8c7ff0412215a201c5db0be2100c2f744d98556094426c44038be2100c2a145e587320852201c5e50be2174410485f28587100c16144d98926136424b45f384a2218c43382ab0852125c2498451071a25f210ac001042a14ea2f8c80b100e200c406880f0556094417d8429092e0b8c22885e68bcb012c2f985f504a2179446488e111ca236c1558531092e0bd40dd45e584a21794104885b0412218c15585f08beb231c46988d711aa234415580cb06aa1a6a2f9c80b100e200c4068809055609442f8c453092d17be10488648bdb0b340da45e789a20b922f2c20910c11786406820b0eed17762ee85df841608243ac45dd8e8a083c3f445db8baa20022ebc5d1100d175610488588ba3082442f44e39186138c46b43bb872e0eea2d7c39f068116162d7811a83af000405e8584837306e421781d68b9f05f40e344d9871a13622cdc59b03f517360608535094a18622e4c0c10a6a129419245b183f6129403345ab818218622b1c37b0ac50b8622982e083bf077c1b4c42306d1166e25283288b1b05c429a4369895a114c1b4423780ee1752000c237000208242fb457d88a611e22b5c3c5083a0f6a1fac04507e9016602c8a590b922d9a0a4c3a1169d016602c8149149d11de1c4832a857f114c15f847888772d3c5a2843b162511c62388477166514e65f481c086cb2144215880e84d30d944958269127504f602e813c887b11244cb40ff95ae29b407f8acc8163128405841238782048c1dd43df895a0f7a014c0290a721bca15fc2bf087914c620f84ad062107fe3808b7903fd11ce0ed85310755081e1038b8c87d32dbc2398b2e8227044c08d837f0b290e861f483a08abf1294180830309aa14d215cc251057209622aec499094610422adc3151021002600485f08a9f1fbc2e64207840e264a014c0290a7314e438282230d9d14fe17e857c8a7b1c942158730816302c401341d19602074458945398436085c36e4135827604d43744529860a0e7c05084b90a420d020dfc89b041220f20c6c18d17d206fa083c91f020e1cc228cc971066a14842bb450f8b5616c21fec7f304221baa10cc499093e12942d6402d805a0ff41df40f781e20862057c0af01ed04061c48100858b02941624149850e052227cc44d0bc9119625d85d684a70e1c12942b186f20ac220ac4bb082911661bd853e888312e4287432385fa0c8a1b6c3cd06d9090e11c82430651025604a8528850b11042ae828d050a) (ReplayFast.packedGroup 6 0xd1a0d8c3e7034e2e7c02985bb04c207ec02184a5042a075c0d880550482146a0d8c22707ca0d8457b8b4d163629c40d8830a87c3014c27d83e106a20d741e3860b0d4d0c8e127824d1025060617e8953064602ec26e407383021d6a024c07300910c261848537043e08243c9442786d6134c27f430f804e0c3a17ac16902ee07e417a441787a2105a211c27708310ff62638853060a13721f4c05109b90d8e252827b84a607c408980c90a61072625784bd0b1615cc1e384ed039210fa116c50f045906ee23883e882c30d2c13d81bb174205821a5c715042221fa0ffc1ff07f90ba62da82e906c509ee13d871a83ff08241a5417f88aa07fa0b7c0c10b9a18640bf816e881b24a4491893107eb11740ff4393872603ba1f9c46909a104c6113814b0261079e095822e82e701c40b9403983ca111c2df81e702e200e20cfc539033d0e0e2d185bc868312e40488509074a0d02066c62108c60332195c32b07050f8e3d782110dad0e6e10587f0844316643b640ef84420c140778362872f0b6c0fd80bd01560f0a16dc4a503e604b213ac275041e082439b42758f1a082c39c41878eba082c3f6418184161faa00fc1f1003d014e008841b03020e6c025839704ea12bc16d844b02da188c5c384a3079a092402985610166044c0c3835502cd0b6e0c0839b072e0b6c21185e085b71dcc10582da872f06041cd804b0022106c21784270fba0e5c225816d0c462e1c25183cd04921af42b0835d0e0202cc089858b134a24321cbc39707370f8c1f9801108360e6c04d43e387e606041f1826687e706041f180110836015c1f9839b888605e429d839b09460fda1f9c42d0302109c1f18785041620e21f1c41b07ab111c2df817103ca079c0e38097033d0b6e1ea8423101109d63df84230f81061e45e8423118106060c080db04e906060c3818102520b6c0bc83e282df05bc27343e38022106c29483f283ab07542b442db830e099a13ac0f3030f09d406d8187072d09d60c381bf885e10b40df418784ea0b6a074c18701d20f8c51d42db85b61032167c953059e09dc1e141e98f5a08243cc41818302036c2ee81e9072f10bc214424387ea01f40fb851681db090c076839705d510a62148209041e1d4a214c76904161fe2208c1790879100e10f857483d30b6c0c0c181000210bc21681e9037e106c24141e983020004217842d03d21e543c341e98302004420d844108c225fc1d281e88303060420183e102510606214841b030205c420188d9085e24c4100c44708b506060948403085212ec21784770fae05c438085890a461f5c2558011083620f40f782230902080422881810aba10440fd83750ddd11de21482758836111c13a445b83ca16fc0e3809717d2067a1a2c3450e9910a6079840d885a1d34079842d068b083c1a24403885a04a21f0c35d06a21aaa1ecc02708210f5642284271019014e02986a0807300e40cf43cf815203121d6c39f0a4906ee0dd890306b61aba1d4c44b0b9d0e8e1e683cf0225042e089810a87230f34103438f87aa02a21c1c76504161fd21b7c2110cb50d2e10686fc868b082c3f9433f84122102195c209041e1d3a192c2fd068d08861828220862b158c1c8803483ab0bfc1bd81d4861f139c253405780ae0844109820d0e850c0e01f81c684b3083c3a5411381860962005c00b00e2044a0ebc1d702350b3e19182ce83d307a424342cf84c614fa13dc2111121096605d8024845b22642ba889e842f0c1c26e412981e604a20aec24902670d7c29f40f3813609ba071c3890a55031e02d85588137026c07180c680cf030402d855900cd038e2ee832b093e1632063c0e302660574063820906962174079838d071e08b442d40c78136000411380c682bb026c0008227042e04cc0638553100a05741c6838f100608b61bf83050aee142c10ec361015a0d1419f82770ae1031e1c285dd088e000c267409b825209bc063838901c612bc0608133043a08b4104820b04b20d242e48477013609ec0b1824900ee0f843bb425990ca088c214845b175d08b606380e3026608742578001101a150c1168349042e0962116c0c10712172423b816306050876060838911aa201c111854d0692120422a88d282670004408820910d1038e3c782090f45031e1378129045a031c09980e30416087418782cf0f7623041118151117d0b3e255820b098e043418a82cf0eee18ec45a42cf844625b42c5848f0416131c0a882cf0c761dd218ac0fb098e0eb41d4430f91aa1ef4111815111a5087600088d911ce23143bc821d09f222e2099c001100e200409983550cf504ce3c784af102220344b6810d0b161ffc2b3880b026613643a2425982a2202a101c383171507b61b7878e81cf1eec1aa8670818f09bc11680c701c7176c07183550251038e1928686818f17740008217044e031c5a68361070a05c457685d70bb604a426180e30b1602cc2b3848f03f60f6418781ed03e6039c10a807704b1031e0008217044e031c1d140e38986162c2a4894b0b95031e21c819b0322065c1b08001042e17742eb8237062a176c09484c30b1616242a485510a460ea425780c7016625a4270848e818f12bc1c284bb03f60e9c25281ed094607cc1018215018e01c42aa8277068e2dfc02a838d118a038c46543a98f761f0410e87b8845b150c24985d6842f)) (q (ReplayFast.packedGroup 6 0x12bc15284bd0b16152409d86fd0d1a02d418b8093110a217c12584f910d904ee02e889700a612bc25e858916ee04ec44f845d0a1e12c209dc05d112e05c4262813b113607940e98007046e0dfc447885f10da0c4c442413b8196055c154886d0bc604ea152c09b095e014c25e858b0ace03d616480f2813703d40c380f5013e03d402e805301360a94180820910450c06380858b0ae612bc188816304120c8a152c8bd07ea0a9204dc171095e21e41e384bd0b16159c2b989770492026a07ac0f500ae014c25780f5097a162c2b38201049225dc1a240f5860207fc07a8053095e12f42c9846f0b16159c0b8820100b614d430d824901e601dc09e430180a603d425784bd01c3162c2b38977049204cc10080e101e50b4e39983f50e5103d602984af097a16441bb805d01ea060c44b40f580a612f42c5856712ee092410085730b2209bc27a80fd070e113407a86ef0b7e068429782a905a5026e04d886b09ea2162167c4bb05fa0d7c16742f391e20bc447542e7874a0b9a170c333122107763df87c106d20eac0ee82df834218a215ec43707a90a9e3df80010f7a15fc22e87c282df05bc404425b92be112c1f581538946096a019caf7046e00cc0c5815316210a9600088c485171f5c39e82e10fa5058e26583c70622058c124809a82cb0594179852c84b70fdc29d42578422082436642538422083c362422d8492080606385aa83870844107864c83070f2422f818282df1d14170880c82db05e40b74159898a103a0abc3df03860da209cc54504ae0e8c0ac410b92ca064c0bd84a302ad04264af844b0b6605b41f8825d021501f603e81390212223a0e4c3cb0721069e1a682de8037006c0d3416f8846016c0b741b5800223620d7c30104a5069e006825a80cb257c032419392be064a09dc2ab1109026e2a384f10a2101f637e865b02761c6202ec09b00ba01f41a4805701c616840c3820f04160d343f8407d813609d4257809b00ba01f40298411036a061c1b085dd0c3a0d1421983cb02f20eb414583ed15ee0f9c21481a716da2c6c17882ed035e1dea0dac05b0182156413a8619095e0924188834502f2108a02ec09b00ba01f430d818d89fa083c076c0ed06aa0d4434340ed8d120d7442c407d8136015a02ec09b00a6104402e816302f213041a2405d8136015c30d8187070a12ec0298275095e12f42c58549031a0d1421983cb075a0fb41248317016607ec03e81f301da01720c6c3d708c1061e0c38135841e169a04dc09b031a0ed404d817101b6072409a888f01b61eb43468b850b2213a444c805301e6080444d82f108ae11e209ac1c9031a04d406d805301e606d4029856712d60cfc27a84d910d5072604d817101b6014c10484c30b2611bc0e488330cfe04ec1d980db01e60804178883c8393014c10484c30b16159c0c68135013607ac029897701b603cc26c8322831b04d404d817101b6014c02d858d01820e242e6854d023e092403b80f30692130c2c585910b26159c1b9846f027a08040c6888f0d1a21b444d83b905da262c153418d80a625dc1ed837d054a122c0c6413d841204f44bb88330cfe155c40a413d841220d4340855706f904d621f8135013e0d5422d4135887e0c5406d81ff013605c4029826f06ba038421e8449170a12bc2c88311049a03f422680f504021bba07ac45707b9038621f835d0422082409a86e90d9a130c2578593062214342378249049a0ecc07e8295076202cc070409b82e2036c100846908e20e1409e83490392026c1048053067e0c2c3d3851301ea220a0e4c1c901370d4404d41c98cfa0d7404d413d88e211a40b8820101b60af409e87ad0c1e226c25787010b122ddc2f2822c827b014c0e480db0976118409e41c98b1612f44b684af0bd617943db413d80a60cfc18581c90c1a04f215ec47108d205c410080db00a60824261858b0b122ddc23b883b0f3220f430084af0bca0af223bc0db0976014c2308053067e0c2c0e485fd027b0e6409e447188d2027c22d8355087f10fc10882090ca1116e04f80db03fe014c261845b0b1511a60b880db0976254c17e853312ca030c1af83c3044e14fc13b82630006113430183e88427194c109866288c71b3c109873888c325ac04d41eb8412014c41a833f05be123c0f5881888b725ac07944498f1a0834367443f8ca6083433c443d8df608343f8442380b614a2208c3ef0ece082c3fb43ef841e08243a843ad886610421bec86f0412206219fc825041221f207ec0fd0fd6083437b431584d60c3e3fb820d0dfd087610e830b021a206c10488708617209c104887e843b0724086821d04121e440bf881e83930c2c44181c90f4d0c2e104882b02fe1e4a160c4bd0b16159c188896b09ea0c8c104886a857b143c1168575067d0a964258209114d080621a820084d7084410486ec831b128c24c8053097a1644274858b092209344ac82ed054a0b1c228826b00c610640c68636843b21d40e487a481fb084410486e280df113403780fc81430df4182839f075a0874050427b86c22e32121cb43146e0a0c59d423f8976128c211853081f706a42a34077894a07dc13d406b96b22ca423a8b6080670af40d580fb00ee29c401982c100d508f6047831483af12dc262830e8363055c11f405d932e112426684c9051612ec121805d015a06c411e823907de) (ReplayFast.packedGroup 6 0x36424e4005803200dc3d88005093a018e06d82bc800b006401b87b10faa127400c80370f6216e40f28019006e014c02e8171000e1f6c11b87d1095a1f1c2108005045a1f2201bc019006e018c049403780a60064045805d02e200dc22580a500c60f8c10886db08e60aec1b440a58f5e1ecc0ed845308e616440d084e912c2070201bc019011601740318053035600dc3d687af0f660f1c25681db08a60c442c5859107ba15cc274844d057e1e92049c25308c500de261858b0b22159c1bb84e904220f8c36a86db095a0f242b5803701ad022e02e801900c6014c15e84490986022c2c5856704221b4c07a86d481170064031844900ba0af4029821101c21b52031c01904ea024c045805d0032014c04783af09de162c2b98063014a112c0ee82090f361e7c229815703721e42052c053011e13bc031858b0ae60ebc30d82090f32058c10e40638f66018c3db40938032022c13a80078c36001c06682270005022e00c8275014a022c00c805d00a605c40a9809304121e643c987970f361e7c0d381570f21024e3d987af095a11cc04981a10a8d029600c82750116006402e805302e20af40f28447019a08dc1d784ef0b1607a416082a681271eac3d387ad08421e92045c01900ba014c0b682010492022c07980930986162c2c8856709d225dc14587ac81270804124805b02da163403b84c30b16164c2b3846f12ee1eb433a87cf0aae1f12045c01900a6017413a8201049205b40ac81e9075e0c42031c4ed039a054200cc019014a09ac052801907de029400c806300a612bc25e858916ee017404581550412032a045c05d0116029400c806300a612bc25e858916ee162c049808f026e04f40868367027504f64948921066624b209dc8fb11ee0ccc47e4137921e0b84485409380a612bc25e858b0412024a065c84f10960ccc421408b814a006402e816d0412022a052c019061e006420880630032229c257805d1142029444c8155115606dc3fb40a580ba228402984bd0b16159c2b58249040221f408680d910dd018e00c80630821026e1c780c480c7018c00c831480c7018c0f28053095e006404d805d02e208dc104808b104a20ec0868818812707ac41d408b8402092441d80051085018e00c831500ba006404d889903ca014c25784bd0b16159c45083c502e208dc43782cd07b608b443e40198032018c02b401980a6022c00c80930412032c02e80630422029402e808f05a605fc37940a58422112c25780a50c462e1c25182490ac202cc0b0816703be1c4a052c44b0c0612f42c884e90b1615240bc8361027604dc0cd817b0752128c0e48561014a00fc2a0413b86961c4c383813b0e21024e06580190896014c257808b097a162c2b9805d00c604f40b2844b00ba014c04786ef03360b7c049413d889612f42c884e90b16152409e81658c462e1c25182490ac202cc0b3809e827b05e409e8361026e05ec0cd84a1094612540e483a90ac20f0c01f80a506d904de225860304920c5c05985610336126416d83a9026b010c02840cb8032112c30181790216042412e82550a320c7c190819d037a133a049c3ab026d022e031801900ba0af402b40638032014c09a80cb00ba018c045805d0125022e0298019026a032c02e8063095e12f42c9846f0b2213a40478429041e0824330874b048e05ba031c4af097a162c2b98549092208240aa8153072a05e412d844b011605fc0cd83a9046e18a403180710342064c1d5824911be23e417682c681170e540bc825b02da05940cd83a900e2064c124856f0116146c4164165922a0fd448640cb80a612bc09a84bd0b2213a42c5801900ba05b40b280cb08520cac2398369044206b424487428197014c2578429030e0cac1e48453019611cc23d82a9035a178c3a1875f05f608ca0b2c16d02f212bc25e859106ee162c2b9854904b6054c0b2819b072a112c0b683a90c5201c40d08193049215bc045851b11120eac4434165895e060c43d415382da0d840bc825b033606741d48153037a126431581110ac10556225817904b605b425c857906c2066c0a9c3950896180c0b68179075208dc038819307ce098411c8396827b21dc43f887b10b204ee178857c826f22941c18150826b006421b8443026a1c042c5854902f22e1c09b8249094612140fd41358032026c09d816d026904ee00c8443086e05e40b681370c1a054a04dc43702ea096a00cc019054a0d12049c209041e0cac1fa875680e701cc104820f0e8d006602980930e02164427482a500ba04ec00c840d02fe0844493872708a6032c0ab82a902aa08a4155891d0a36246200cc13b00ba0a9404d830d00a610e400c813d011f141c1f9808f044904f61b0814b00fa2baa00cc0190067141c1cc84db12e5006602e813b087200040b882a50126026c186805306c200cc00c82f316d90066380859308de04f41188209107a0064419413d895e082441e85c706d20bbc48d413b82e2017415280930136079409d813d04221c841fa8726827b059422381c7012e1c042c9846f0b16159c1868053046e097c0aa824b034a140409e4165836a0fd4468415591ea0fd4477413b82e216fc04d830d019a007c0d440cd83a611042628171088e07940e3863502e6140403681110aaa0d840668307068100de01b845307be15f41fd815502ca08d2049c09b00a6))) (q (q (ReplayFast.packedGroup 6 0x2bc26680290f9a169409e80d680ef089c0658005088a03e41c38b8b00ee022417a4029844e02040148b47146a0a845a640f3808a04a2065c031076a0d8407981bd044e04a407e863b000a057422280cb085602d207ec3b506c204a40db8227029601340ba8a3515b6003c06e8a928063066c0cb8191006203f41da8361044e0014222839c81fb03c42e680e3046e03f2078c387044e015c5c5816f01f101de044807701e207ea07ec08902a503c617e822703ee02ec06180050112111407c84dc8063066c20d8031076a0d8412f8129050a1004062806b8986162c113813b0612143c166824f01e201ac48040c5818a064c5ac40318322065c4b2803101fa03042e6805b0712031c29a80e30932128c080805102aa01c410a410185d2106207ec031032e066c113841b025205bc07c896509760bf409681fb0202002407b84cd0636071c16d804307d103de1248129000a070407b8319012a25dc37780fd02fe15b447682ab05850406113859b021a0c9c20081ab000a040404a84550ddd04b617e84bb01f207dc09681b100e704e408640318836015c0718349006201760dd85c08063130c2c884e9085200c402e80728247090c0918a2f051e2cd2091c29b050228c2007c00f004102b60918147078102ae05581a502c9012e2338005044e012a055cb35145e0a3459c4035815a0cd401a4089800a022405541a5853209fc518404d80520c2402681a481e303c4111821f0fd503c63c8821b0f4902d61b083b51699012e222804a8027148407880130775013605a804c83830ab411d823d00d106ee105820f0ff506e6044800508d600420dbc227009a03845a640ab88d606da030c01d04ee02aa008c01100c2017c1138643088a10ea0dbc05f044e190c2f486070c961924222858e836b0edc42a40fb82e203ea0beca9113d60a54547416b82fa05ac59a8293167d05f65a1817d169106b6456820910a106ae51c8b3d052a2d2a0a4c42b0ddd012e21c804b0291069628784450612069c216824f062e152c23683710b2612f424583da8327064c0d28908834f11141a88308834b092c12788f28327093412788e8831b0cc41024187835e0dec07b82b300d105360a6854e830b245c48381850e45060e35f86830d8219ac2c786c282ff174c445417d84fa2cea0b5c28705022cda070c16b01c105d659c8a3505362d320b7c005088905b616a8b9d021905ae217842d0d71059e1048682819b0ed406680ca81af001406b413b827628d20b2ca3505062d02097c93308aa24aa081c1030e69005e24c84a5025e005a055c0ab0976058e17484648197032c3c54161848a0d0a0aec789041620fa0acc78908561e2a0abc365107d054602c815100290556198824108b1054e157836100ee07ea0a8c31f0b8504f61ac835d0e3904ee5a38295167104e61ff8336826f0cec1df412d89762e6c1e1410b866e0162022c10b008a0a8c14b829d147d043608680e781ce0a0c14a8b3e821b2cdc5178289166903a60748a0281e7097c079404f809e085c012410b808a042c14c829114b1042e522829f16b9042627e877f06a619aa023c4a1094612541e681c903f6011c1e140f3808a03ca07ac12f06f103ce0798430808b011407a8293052a297207aca5505362db2074cac3052a2ae2073ca3104fa28ca070c6c108561aea062c8ed11fe244c281891e808b2d7c5ac82a1148100860228264801f008400780c481af1a0c105866a80b303a402c40cd83762dc4598847516d9032e1058850814b1cc41068850812b1cb4106884c812710741e282b8811b0bec171408b8b5a151a033c2570891019618284b90b5d01761778229039e11f2018c03104120962029c16b0aa900de032895f02fa042c2b085a904ba14c2018c39b0ec1001e17f852700690016003800509f6001c018868f000a0d2407182110cb900c6018800506ba001c24680368063001c002835500620d7445f403790c6001e01b8007000a014c33983510ce1014e00380370cde00c4108864e806f00dc002835d000e07b201bc00506ba001c073803180a60012003c0070062063400240318062001c00280370386014e1a480e2806f001c01880050692038c1094031800e00141a4835d06b600c41fc806704cd00c6002835d000e1d6410587e8800f00140038031006e014c108808c80a7001407680378062001c25780050692014c02e8381006e112c0be813902122e64085819b097e0ea42c4809516ee0efc026838d09ae1a4c1048684806f01740188007095e014c01b84bf0b16159c099824912ee0dba01bc05d006212bc029803680bb00c400380050116084432c83570ca900c6002835d04de001e25780050692014c0718093097e16245bb805d014a001c225849b0af2032c1a886a108061a92003c0a500ba024c2578053097e16245bb858b0ace00141a480e3000e03cc1a883e10062032e35984030d5d017604984af00a612fc2c48b77000a0d24071835d06aa029402e844b0af2126c460840311890296002834901c60f92049c0050692038c0764037806e1a32045c68b06ae1a1a02ec00506ba03ca01bc15d05ed00661b0812c800b006401b87b10b72006401b800500a61ec4261858916ee01743ed808b093a1f843d881550fc614143ce408b895a1f8402984c30b16159c3ea856b049208043e4810d0f8e) (ReplayFast.packedGroup 6 0x18b40b8801b088a22743da88af0ff612cc10681410e06114422e8173114608fc21a84bb03f602e41ec4003800a06b4113800302f2001422280110742119c007801d04b6066c0c88b2303962c0a008c003000a036c02e400f800a00440018227000a1114014846707420074225800f004e04fc2cf857305ca10945a7819b0c5206841d58014801f001400740298006036c02b4027800a08443954025841220fa00ec00500b9003e00787fa803722a400ac2091099004642a8209115d00260048209001f083438140098de208443fd4007841208443784003809600240ce8195031e000c00381fb0aba25d405b40078076010403f85b706ea0cf2001c009032a066404b8003000e004c4ae4007801206740cc8195031e00140018445044e107c04b81fb03e615742da85b70a3a051c06887cd005a14f454a8ab301a62b72001c007001206740cc8195031e025c01d8b9503ee010403f8083010a08ac2db80030826003c0e384cd005e0ef2007c0a7176e00142228181067a0b5c0fe8059025200a401e4009800e003c30d8009000a111411380f9002212ec2134011800e003c0048015000a111411380f904be0e141d38011094a12640f9801b0a6201440b1401b870a010c10a82cb0a3500560088009001e07e406080bd0172008400d806080230024003800f032e064400881fb0c36097c0f984a3093212941c283a7002a014420c85b501a20e4c02a8114802b0e141d38043036608540a1814505620242008c1f7018202f405c8021003a049410b4009801e08040048171004e07ec1138129094a127c24c81f3002a001404584450326004459d8a8f145e009406a82a101462ada013c00f03ee001400a8227025206e40134015801e002400281710402066c0c88237044e04a4222819315f6072c58e40098056005400780050402089c094844502d60114008817d067212ec197803104d200240ab402b801e001c00a8197032207ec24f8005088a04a41138385074e043420084a9009208fa00ac00f03ee0054002822702520224013c44501f20dd40134015801e0804003819b083602e405e81f7000a0e141138129088a03e40868401080a00ac122827907fa04e4087827305aa0052015cb93027204da00ac227002a11140c9813b166e0a7c5174015844e00540d3806a802b04ec076820f0211004e10c81fa801f001420f8007001e004c026802b12a605c41c080c3063e005411c826300de02b202cc43b01290136003800f000a254c0fb8227088a022407c8180805b0384016402b800e04cc007c02b04be003c009800701ca015c0b8844d003607ec0cf85a50316010c02880b68057003c1138005083e013400980110056048c0ba8339002205f401e8030801303e40af81590346002201ec31908560292018c0e901aa28da008c0e100222cea015c35311020824414400f802600140fb841f044e013400784bb024603e40228027065e102420381ab005616b4052842b03a100b632f86c10d2203fc335402981c210bc21684f30309009e08580448027004c0148953000d00965478a2f01ba2b62009c1970322004c014800503f6128c094804d044e0d2420d802504da039c228804d0632027c033848f020612cc5d54025800e065c0098029000a07ec0f981f108020ce413c8277004a097c26f804300ae11342d240258252013411381ab02fa009c02b8025032628bc06a8ab0804b113407282dd00ea0092015c12f125d00a6009800706be07dc00782270252013407c80728027065c0cd8007002616c40948227009a00a412f80ab080200140c98a8f167228bc59e80df004d00a60fd81f100ae06a404e40138322065c0cd800703ee004c1678227000a111407c818100be027404440278d7e1b0422a86c28027003c1138129009a02ac20080050026064c59e81d915f5004e1138129009a03e400780ab07fe10141e7803f015204a40268227001e00b416b816c80231aec12786b0800f012c003819d033206540c78011002614d4100805b016e00f402840138252025c1da8361002607ec2ae802704be0014062402780f216d404c401386c20ed4094822700760104001801304be03140df80b5039a2cc2009c3610c7600142db80cc8023001c0ce8199032a063c0088227012e259400981fb094a07c420a8005088a0534012803d065213340e38056802700444b28227007607dc020807f004e000c08b4011829604a411383b506c2013456d8b4d00fa06fc03b40078062032c1138129000e0304100805b0712031c071811f0976001422280f9099e004415a84f7089e163410c80130232046c4ae851f023a078a009c071004a0fa40b14011871203e426784bb018e016c10080c1017e054c1b18b8b05a200ac0c4815b00f203ac0a785b703060744134815702b2068c54480099556035450f4007819600c425d82fd005200440f981f700120dec0c38013000d00260658009005200c402b8227000a111400881f7029a08640f982fd025202bc18c80590636052407b405985fa0ca402c84cd06620ce413c86290262078a03bc42b020d00461138005088a03e417e8129022e0f4c1e880110b0607ea008c227000a111407c811302a2102c008402981e2032a004c14b0252089c0658031000a111403b80f3002a13dc00482b504720904012811309aa0754021854d03f6)) (q (ReplayFast.packedGroup 5 0x3425d8001060a25041cf8005000e07dc20b84a7065a044c050827b002a033c27240078002000c002800706c20042003c003000200141cf8941060a003425d837b0ad2158c22c801d006a05c41a3815304f201a2002c5070b2e0b5a000c003098a003425d8005000e003c00581f70026007406d800906d6036400040138006003400282fd0176030c060832d0c72075a005c00d0006001c0078005001600740b880db03f607c401480fb0001003e4bf82b7074a0892005c0070006003425d801d02e207ec4b2802900b608041c4811f0055001e00184c50a0e0e6429982250242020c00381f90016007c0d4801d040604140e284cd0779002e07a8506800f000c28382250256021c09384c5001a001c0b4817703ea02c402740078006141c11280870242003426884510a6613ac00284c503f6005c13b853100ba036c101800b025207fc00980a50856001c439888b092e22a2006c019001e00a41c5801d02e203ec2268603046e00340118053033614ec010847e80330014007802900b6030406380c9035e14640b8805c8003097c00083b506c20312009c19309c5003e00184b900260e7c00785e3048203ba007c013003a000c00780110032023c1b04015803600b2009c005003a05c400180130052096c01985f9002a07cc0fb8027003600c40178025035a059c1048847103a213441788290b8a1074046403183e6000c25c8201071200ae10a806d00e201441738324802b00a4002800300260074019817104b607ec29a802b005e02cc0d68167004a005410485c4805f227434887b5114621cc44087fb1116224c12883c5096a07bc17d834f05b100b625c839f060a0044175822f068e049c0c6402b83ca00b2013c2190b7d00660098038802b00ac01340138006004c00e8019032e066c00a802d83a6111c08881c6802b005421c402b8412211c40e8093105100560098019003a066c00184c5002a0ea200cc01d0026066c0cb8003098a12e400c802b086e111c181809a805710e4009801d0032066c0cb80030752170c01f807b02f6021402383f306c1006600184b903ee131417e82710032074c162831d02c2081a00cc0bb018607dc00182fd04e210e44af85408027065c00c801d002616fa00cc1970336000c00e81fb0056023c0f984a30932129421c801912be0ea409a817a805700dc21c4029800a0022013c89d114621cc0498880803703445ee8620802b04443154011873e12e403281e705d5003e1bd81e08007001402e800f00c6000a007c003000a111400d805d03ca16fc0d0800f04121e8441f88550966050422882f90369003e001800500ba16fc5f481a103ca) (ReplayFast.packedGroup 0 0x3098a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18019 : (runProg 6 (evenMask 217) (s18019,get4 s18019 0) p18019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h64 h84 h90 h92 h93 h100 h104 h107 h117 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s18019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5522 u93 93) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1363 u28 28),Z6760,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2645,(R Z4400 u93 93)⟩,⟨⟨(R u71 Z319 71),(R (R Z5615 u96 96) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1821,Z7075,Z1821,Z1821⟩,Z2911,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u30 Z655 30),Z5751,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u121 Z2117 121),Z7603,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422,(R Z4988 u96 96)⟩,⟨⟨Z917,Z6268,Z917,Z917⟩,(R u126 Z2386 126),Z3833,Z5291⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5544 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1564 23),Z6822,(R u23 Z1564 23),(R u23 Z1564 23)⟩,Z2669,Z4530⟩,⟨⟨(R u1 Z392 1),(R (R Z5643 u96 96) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1837,(R Z7165 u104 104),Z1837,Z1837⟩,(R u121 Z2961 121),(R (R Z4846 u76 76) u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5853 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2180,Z7701,Z2180,Z2180⟩,Z3505,Z5042⟩,⟨⟨Z1023,Z6420,Z1023,Z1023⟩,(R u107 Z2440 107),Z3884,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5576 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1698 65),Z6859,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4710 u117 117)⟩,⟨⟨(R u90 Z485 90),(R Z5669 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1928,(R Z7283 u104 104),Z1928,Z1928⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4901 u76 76) u124 124)⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5960,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u107 Z2238 107),Z7778,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3677,(R Z5221 u91 91)⟩,⟨⟨(R Z1124 u94 94),Z6500,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2506 u104 104) u128 128),(R Z4076 u100 100),(R (R Z5451 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5593 u96 96) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1760 u100 100),Z6897,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2856,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R Z572 u28 28),(R (R Z5702 u100 100) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u71 Z2018 71),(R Z7463 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3261 u128 128),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u65 Z856 65),Z6068,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7814,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3762,(R Z5240 u96 96)⟩,⟨⟨Z1197,Z6724,Z1197,Z1197⟩,(R (R Z2586 u54 54) u58 58),Z4236,(R (R Z5503 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5527 u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6780,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2655,(R Z4420 u93 93)⟩,⟨⟨(R u71 Z326 71),(R Z5629 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1825,Z7109,Z1825,Z1825⟩,(R (R Z2930 u104 104) u128 128),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u30 Z664 30),(R Z5777 u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7613 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3428,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6304,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u126 Z2393 126),Z3858,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5549 u93 93) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u96 96),(R Z6834 u104 104),(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R (R Z1603 u87 87) u93 93) u96 96)⟩,Z2677,Z4570⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5648 u96 96) u117 117) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1871,(R Z7222 u104 104),Z1871,Z1871⟩,Z3018,(R Z4861 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5857 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2187 u122 122),Z7708,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3644,Z5048⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6440,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2454,(R (R Z3990 u76 76) u91 91),(R (R Z5435 u91 91) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5580 u93 93),Z87,Z87⟩,⟨Z1712,(R Z6864 u104 104),Z1712,Z1712⟩,(R u126 Z2815 126),(R Z4724 u124 124)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5684 u100 100),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1955,Z7325,Z1955,Z1955⟩,(R u126 Z3197 126),(R Z4924 u96 96)⟩,⟨⟨(R Z806 u76 76),Z5980,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2242,(R Z7789 u104 104),Z2242,Z2242⟩,Z3708,(R Z5225 u93 93)⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),Z6580,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,(R u57 Z2518 57),Z4110,(R (R Z5469 u91 91) u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5597 u96 96) u100 100),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1764 u100 100),Z6937,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2874 u87 87) u117 117),(R Z4777 u76 76)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5715 u124 124),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u71 Z2023 71),(R Z7481 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3335,(R Z4972 u93 93)⟩,⟨⟨(R u90 (R u84 Z892 84) 90),Z6172,(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7827,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3778,(R Z5244 u96 96)⟩,⟨⟨(R u84 Z1227 84),Z6737,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2607 u122 122),(R Z4248 u124 124),(R (R (R Z5509 u93 93) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5531 u93 93) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6791,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2661,(R (R Z4456 u96 96) u117 117)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5635 u96 96),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1829,(R Z7140 u104 104),Z1829,Z1829⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4836 u76 76) u96 96) u124 124)⟩,⟨⟨Z696,(R Z5785 u117 117),Z696,Z696⟩,⟨Z2151,Z7628,Z2151,Z2151⟩,Z3469,Z5014⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z6352,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,(R (R (R Z2423 u15 15) u39 39) u43 43),Z3862,(R (R Z5420 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5565 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1620 30),Z6849,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2693,Z4648⟩,⟨⟨Z436,(R Z5655 u100 100),Z436,Z436⟩,⟨Z1899,Z7257,Z1899,Z1899⟩,(R u57 Z3029 57),(R (R Z4866 u76 76) u124 124)⟩,⟨⟨Z754,Z5861,Z754,Z754⟩,⟨(R u107 Z2220 107),Z7728,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3656,(R Z5054 u124 124)⟩,⟨⟨Z1082,Z6460,Z1082,Z1082⟩,(R (R Z2477 u46 46) u64 64),(R Z4022 u76 76),(R (R (R Z5439 u91 91) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5584 u93 93) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1729,Z6868,Z1729,Z1729⟩,Z2825,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5693 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1969,Z7381,Z1969,Z1969⟩,Z3231,(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6004,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2256,(R Z7798 u104 104),Z2256,Z2256⟩,Z3735,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),Z6596,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,(R u121 Z2547 121),Z4120,(R (R Z5490 u91 91) u117 117)⟩⟩,⟨⟨⟨Z290,(R Z5605 u96 96),Z290,Z290⟩,⟨(R (R Z1788 u3 3) u39 39),Z7032,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,Z2884,(R (R (R Z4801 u76 76) u91 91) u100 100)⟩,⟨⟨(R Z646 u93 93),Z5740,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z2047,(R Z7541 u104 104),Z2047,Z2047⟩,Z3352,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z6200,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z2344,Z7851,Z2344,Z2344⟩,Z3801,(R Z5251 u100 100)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z6743 u104 104),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2612 u122 122),(R (R Z4362 u91 91) u124 124),(R (R Z5514 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5538 u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1555 23),(R Z6813 u104 104),(R u23 Z1555 23),(R u23 Z1555 23)⟩,Z2665,(R Z4472 u100 100)⟩,⟨⟨(R u71 Z365 71),(R (R Z5639 u96 96) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1833,(R Z7153 u104 104),Z1833,Z1833⟩,(R u121 Z2957 121),(R (R Z4842 u76 76) u100 100)⟩,⟨⟨(R Z703 u94 94),Z5827,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2164,Z7669,Z2164,Z2164⟩,Z3489,Z5036⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z6400,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u107 Z2433 107),Z3875,(R (R Z5425 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5572 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1689 65),Z6855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2713 u100 100) u124 124),(R Z4666 u124 124)⟩,⟨⟨(R u90 Z472 90),(R Z5662 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1922 u117 117),Z7270,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4891 u76 76)⟩,⟨⟨Z774,(R Z5868 u124 124),Z774,Z774⟩,⟨(R u107 Z2224 107),Z7772,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3671,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨Z1105,(R Z6476 u104 104),Z1105,Z1105⟩,Z2493,(R (R Z4042 u76 76) u124 124),(R (R Z5443 u91 91) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5588 u96 96) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1756,(R Z6876 u104 104),Z1756,Z1756⟩,Z2830,(R Z4744 u76 76)⟩,⟨⟨Z551,(R Z5697 u100 100),Z551,Z551⟩,⟨(R Z1974 u104 104),Z7453,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3257,(R (R Z4962 u91 91) u117 117)⟩,⟨⟨(R u1 Z827 1),Z6024,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2260,(R Z7808 u104 104),Z2260,Z2260⟩,Z3758,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),Z6714,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,Z2570,Z4216,(R Z5498 u91 91)⟩⟩,⟨⟨⟨Z294,(R Z5611 u96 96),Z294,Z294⟩,⟨(R u107 Z1808 107),Z7050,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z2899 u54 54) u64 64),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨(R Z651 u93 93),Z5746,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2083,Z7581,Z2083,Z2083⟩,Z3375,(R Z4981 u96 96)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6244,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,(R u126 Z2377 126),Z3823,(R Z5257 u100 100)⟩,⟨⟨(R u92 (R u90 Z1328 90) 92),Z6753,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,Z2633,(R (R Z4376 u93 93) u100 100),(R (R Z5518 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5524 u93 93) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1364 u28 28),Z6762,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2646,(R Z4404 u93 93)⟩,⟨⟨(R u71 Z320 71),(R Z5616 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1822,Z7078,Z1822,Z1822⟩,(R (R Z2925 u104 104) u128 128),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨Z657,Z5771,Z657,Z657⟩,⟨(R u121 Z2119 121),Z7604,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u23 Z935 23),Z6272,(R u23 Z935 23),(R u23 Z935 23)⟩,(R u126 Z2388 126),Z3835,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5545 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1566,(R Z6824 u104 104),Z1566,Z1566⟩,Z2671,Z4542⟩,⟨⟨(R u1 Z398 1),(R (R Z5645 u96 96) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1838,Z7195,Z1838,Z1838⟩,(R u121 Z2962 121),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R u71 Z740 71),Z5854,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z2183 u122 122),Z7704,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3572,Z5044⟩,⟨⟨Z1032,Z6424,Z1032,Z1032⟩,(R u107 Z2444 107),(R Z3974 u76 76),(R (R (R Z5431 u91 91) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5577 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1700 65),Z6860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2809 126),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u90 Z486 90),(R (R Z5670 u100 100) u124 124),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7285 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4903 u76 76) u124 124)⟩,⟨⟨Z788,Z5964,Z788,Z788⟩,⟨(R u107 Z2239 107),Z7780,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3689,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R Z1126 u94 94),Z6508,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2507,Z4094,(R (R Z5453 u91 91) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5594 u96 96) u100 100) u117 117),Z247,Z247⟩,⟨(R Z1761 u100 100),(R Z6912 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2859,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z599,(R (R (R Z5703 u100 100) u117 117) u124 124),Z599,Z599⟩,⟨(R u71 Z2019 71),(R Z7469 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317,(R Z4968 u93 93)⟩,⟨⟨Z864,Z6120,Z864,Z864⟩,⟨Z2295,(R Z7823 u104 104),Z2295,Z2295⟩,Z3763,(R Z5241 u96 96)⟩,⟨⟨(R u84 Z1220 84),Z6729,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2587,(R Z4240 u117 117),(R (R Z5505 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6782,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2656,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R u71 Z327 71),(R (R Z5630 u96 96) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1826,Z7121,Z1826,Z1826⟩,(R u57 Z2939 57),(R (R Z4831 u76 76) u96 96)⟩,⟨⟨(R u30 Z666 30),(R Z5779 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u121 Z2128 121),Z7614,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z6308,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u126 Z2394 126),Z3859,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5550 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z6835,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,Z2678,(R Z4582 u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z5649 u96 96) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1879,Z7229,Z1879,Z1879⟩,(R u57 Z3019 57),(R Z4862 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5858 u117 117) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2188 u122 122),(R Z7713 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3645,(R Z5049 u124 124)⟩,⟨⟨Z1076,Z6444,Z1076,Z1076⟩,Z2463,(R (R Z3996 u76 76) u93 93),(R (R Z5436 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5581 u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1723,Z6865,Z1723,Z1723⟩,(R u126 Z2816 126),(R Z4732 u124 124)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5686 u100 100),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1956,Z7346,Z1956,Z1956⟩,(R u126 Z3198 126),(R Z4925 u100 100)⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5988,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z2253,(R Z7790 u104 104),Z2253,Z2253⟩,Z3712,(R Z5228 u93 93)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),(R Z6584 u104 104),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,(R u121 Z2535 121),Z4112,(R Z5472 u91 91)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z5598 u96 96),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1765,Z6942,Z1765,Z1765⟩,(R (R Z2875 u87 87) u117 117),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨Z626,Z5732,Z626,Z626⟩,⟨Z2041,Z7484,Z2041,Z2041⟩,Z3337,(R Z4973 u93 93)⟩,⟨⟨(R u90 Z895 90),Z6184,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7828,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3780,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R (R Z1232 u87 87) u96 96),Z6739,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R Z2608 u122 122),(R (R Z4320 u91 91) u96 96),(R (R Z5510 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5532 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6804,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2662,(R Z4460 u96 96)⟩,⟨⟨(R u71 Z361 71),(R (R Z5636 u96 96) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1830,Z7141,Z1830,Z1830⟩,(R u121 Z2954 121),(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R Z699 u94 94),(R Z5786 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7658,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3470,Z5016⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z6356,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u107 Z2428 107),Z3863,(R (R Z5421 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5566 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1659,(R Z6851 u104 104),Z1659,Z1659⟩,(R u84 Z2696 84),Z4650⟩,⟨⟨Z440,(R (R Z5659 u100 100) u117 117),Z440,Z440⟩,⟨Z1908,Z7263,Z1908,Z1908⟩,(R u57 Z3031 57),(R Z4867 u76 76)⟩,⟨⟨Z758,(R Z5862 u124 124),Z758,Z758⟩,⟨(R u107 Z2221 107),Z7729,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3658,Z5055⟩,⟨⟨(R u30 Z1087 30),Z6464,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R (R Z2480 u46 46) u64 64),(R Z4026 u76 76),(R (R Z5440 u91 91) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5585 u93 93),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1743,Z6872,Z1743,Z1743⟩,Z2826,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z547,(R (R Z5694 u100 100) u117 117),Z547,Z547⟩,⟨(R Z1971 u104 104),Z7416,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3232 u61 61) u64 64),(R Z4956 u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z6012 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2257,Z7799,Z2257,Z2257⟩,Z3738,(R Z5232 u93 93)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),Z6600,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,(R u121 Z2548 121),(R Z4196 u91 91),(R Z5494 u91 91)⟩⟩,⟨⟨⟨Z291,(R (R Z5606 u96 96) u124 124),Z291,Z291⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z7046,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,Z2885,(R (R Z4803 u76 76) u91 91)⟩,⟨⟨Z647,(R Z5741 u124 124),Z647,Z647⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7547 u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3353,(R Z4978 u93 93)⟩,⟨⟨(R u84 Z902 84),Z6232,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2345,Z3803,(R Z5253 u100 100)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z6746,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2613,(R Z4366 u91 91),(R (R Z5515 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5539 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1557,Z6814,Z1557,Z1557⟩,Z2666,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z368 71),(R Z5640 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1834,Z7154,Z1834,Z1834⟩,(R u121 Z2958 121),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R Z704 u94 94),Z5838,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z2173,Z7683,Z2173,Z2173⟩,Z3491,Z5039⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),Z6404,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,Z2435,Z3880,(R (R Z5426 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5573 u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1692 65),Z6856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,Z4670⟩,⟨⟨(R u90 Z476 90),(R Z5665 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1923 u117 117),(R Z7273 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4892 u76 76) u124 124)⟩,⟨⟨Z777,(R (R Z5869 u117 117) u124 124),Z777,Z777⟩,⟨(R u107 Z2226 107),Z7774,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3672,(R (R Z5210 u91 91) u100 100)⟩,⟨⟨Z1108,Z6484,Z1108,Z1108⟩,(R (R Z2501 u104 104) u128 128),(R Z4046 u76 76),(R (R Z5444 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5590 u96 96) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1757,Z6878,Z1757,Z1757⟩,(R u23 Z2834 23),(R Z4745 u76 76)⟩,⟨⟨Z555,(R Z5699 u100 100),Z555,Z555⟩,⟨Z1975,Z7457,Z1975,Z1975⟩,(R Z3258 u128 128),(R Z4963 u91 91)⟩,⟨⟨(R u65 Z843 65),Z6052,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2261,(R Z7809 u104 104),Z2261,Z2261⟩,Z3759,(R Z5236 u96 96)⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),Z6716,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,(R (R Z2581 u54 54) u58 58),Z4224,(R (R Z5499 u91 91) u117 117)⟩⟩,⟨⟨⟨Z295,(R Z5612 u96 96),Z295,Z295⟩,⟨(R Z1814 u100 100),Z7059,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2900 u54 54) u64 64),(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨Z652,(R Z5747 u117 117),Z652,Z652⟩,⟨(R u57 Z2089 57),Z7597,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376,(R Z4984 u96 96)⟩,⟨⟨(R u90 Z907 90),Z6248,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u126 Z2380 126),Z3827,Z5261⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6756,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2634,(R Z4380 u93 93),(R (R (R Z5519 u93 93) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5525 u93 93) u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u30 Z1450 30),Z6768,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2647,(R Z4412 u93 93)⟩,⟨⟨(R u71 Z322 71),(R Z5626 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1823,Z7100,Z1823,Z1823⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4825 u76 76) u93 93)⟩,⟨⟨(R u30 Z660 30),(R Z5772 u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7605,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3425,(R Z4990 u96 96)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6292,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u126 Z2390 126),Z3840,Z5298⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5547 u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R Z1600 u87 87) u91 91) u93 93) u96 96),Z6831,(R (R (R (R Z1600 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1600 u87 87) u91 91) u93 93) u96 96)⟩,Z2672,Z4562⟩,⟨⟨(R u65 Z415 65),(R Z5646 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1839,(R Z7210 u104 104),Z1839,Z1839⟩,(R u121 Z2963 121),(R (R Z4848 u76 76) u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5855 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2185 u122 122),Z7705,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3613,(R Z5045 u124 124)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6428,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u107 Z2446 107),(R Z3982 u76 76),(R (R Z5432 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5578 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1701 65),Z6861,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2812 126),(R Z4720 u117 117)⟩,⟨⟨(R Z488 u76 76),(R Z5671 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7298,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4922 u91 91)⟩,⟨⟨Z799,Z5968,Z799,Z799⟩,⟨(R u107 Z2240 107),Z7785,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3696,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R Z1127 u94 94),Z6528,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2509 57),Z4100,(R Z5458 u91 91)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5595 u96 96) u100 100),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1762 u100 100),Z6923,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2868,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z609,(R (R Z5705 u100 100) u124 124),Z609,Z609⟩,⟨(R u71 Z2021 71),Z7470,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319,(R Z4969 u93 93)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6124,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2310,(R Z7824 u104 104),Z2310,Z2310⟩,Z3775,(R Z5242 u96 96)⟩,⟨⟨(R u84 Z1221 84),Z6734,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2598,Z4242,(R Z5507 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5529 u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6786,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2658,(R Z4432 u96 96)⟩,⟨⟨(R u71 Z329 71),(R Z5631 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1827,(R Z7123 u104 104),Z1827,Z1827⟩,(R u57 Z2940 57),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z683,Z5780,Z683,Z683⟩,⟨Z2136,(R Z7623 u104 104),Z2136,Z2136⟩,Z3437,(R Z5001 u100 100)⟩,⟨⟨(R u84 Z1003 84),Z6316,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2401,Z3860,(R (R (R Z5418 u91 91) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5563 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u93 93),Z6837,(R (R (R Z1605 u87 87) u91 91) u93 93),(R (R (R Z1605 u87 87) u91 91) u93 93)⟩,Z2680,Z4586⟩,⟨⟨(R u65 Z424 65),(R (R Z5650 u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1888,Z7241,Z1888,Z1888⟩,(R u57 Z3020 57),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5859 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z2216 107),Z7714,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3649,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R u30 Z1078 30),Z6448,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2472,(R Z4006 u76 76),(R (R Z5437 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1724,Z6866,Z1724,Z1724⟩,(R u126 Z2818 126),(R Z4734 u76 76)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z5690 u100 100),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨Z1957,Z7351,Z1957,Z1957⟩,(R u126 Z3207 126),(R (R Z4952 u91 91) u93 93)⟩,⟨⟨(R Z808 u96 96),Z5996,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2254,Z7792,Z2254,Z2254⟩,Z3713,(R Z5229 u93 93)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),Z6588,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,(R u121 Z2541 121),(R Z4116 u124 124),(R Z5487 u91 91)⟩⟩,⟨⟨⟨Z287,(R Z5602 u96 96),Z287,Z287⟩,⟨Z1768,Z6990,Z1768,Z1768⟩,(R (R Z2877 u87 87) u117 117),(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨Z629,(R Z5736 u124 124),Z629,Z629⟩,⟨Z2042,Z7537,Z2042,Z2042⟩,Z3341,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z897,Z6188,Z897,Z897⟩,⟨Z2336,(R Z7844 u104 104),Z2336,Z2336⟩,Z3782,(R Z5246 u96 96)⟩,⟨⟨Z1235,Z6740,Z1235,Z1235⟩,(R Z2610 u122 122),(R Z4330 u91 91),(R (R Z5511 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5536 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1553,Z6810,Z1553,Z1553⟩,Z2663,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u71 Z362 71),(R Z5637 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1831,Z7143,Z1831,Z1831⟩,(R u121 Z2955 121),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R Z701 u94 94),Z5787,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7659,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3471,Z5018⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z6360,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2429,Z3866,(R (R Z5423 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5568 u93 93) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z1663 1),Z6852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u84 Z2699 84),Z4654⟩,⟨⟨Z453,(R Z5660 u100 100),Z453,Z453⟩,⟨(R Z1920 u117 117),Z7265,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3033 57),(R Z4883 u76 76)⟩,⟨⟨Z770,(R (R Z5864 u117 117) u124 124),Z770,Z770⟩,⟨(R u107 Z2222 107),Z7769,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3663,(R Z5056 u124 124)⟩,⟨⟨Z1088,Z6468,Z1088,Z1088⟩,Z2481,(R Z4030 u76 76),(R (R (R Z5441 u91 91) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z5586 u93 93) u124 124),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1746,(R Z6874 u104 104),Z1746,Z1746⟩,Z2827,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z548,(R Z5695 u100 100),Z548,Z548⟩,⟨(R Z1972 u104 104),Z7437,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z3233 u61 61) u64 64),(R Z4960 u91 91)⟩,⟨⟨(R u1 Z817 1),Z6016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2258,Z7800,Z2258,Z2258⟩,Z3756,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),Z6672,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,(R Z2556 u117 117),(R Z4200 u93 93),(R (R Z5495 u91 91) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5607 u96 96),Z292,Z292⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z7048 u104 104),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,Z2888,(R (R Z4807 u76 76) u91 91)⟩,⟨⟨(R Z649 u93 93),Z5742,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z7548,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3357,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u84 Z903 84),Z6236,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2346,Z3805,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u92 (R u90 Z1316 90) 92),Z6749,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,Z2623,(R (R Z4372 u93 93) u96 96),(R (R Z5516 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5540 u93 93) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1558 23),Z6816,(R u23 Z1558 23),(R u23 Z1558 23)⟩,Z2667,Z4514⟩,⟨⟨Z387,(R (R Z5641 u96 96) u124 124),Z387,Z387⟩,⟨Z1835,Z7155,Z1835,Z1835⟩,(R u121 Z2959 121),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u71 Z733 71),Z5842,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2175,Z7697,Z2175,Z2175⟩,Z3495,(R Z5040 u124 124)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z6408,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,Z2437,Z3881,(R (R (R Z5427 u91 91) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5574 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1694 65),Z6857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2740 u54 54) u61 61),Z4682⟩,⟨⟨(R u90 Z483 90),(R Z5667 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1924,Z7274,Z1924,Z1924⟩,(R (R Z3092 u58 58) u64 64),(R Z4895 u76 76)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R Z5871 u117 117) u124 124),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u107 Z2236 107),Z7775,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3674,(R Z5216 u91 91)⟩,⟨⟨Z1114,Z6488,Z1114,Z1114⟩,(R (R Z2504 u104 104) u128 128),Z4056,(R (R Z5448 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5591 u96 96) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1758,Z6879,Z1758,Z1758⟩,Z2836,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z557,(R (R Z5700 u100 100) u124 124),Z557,Z557⟩,⟨(R Z1976 u104 104),Z7459,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3259 u128 128),(R Z4965 u91 91)⟩,⟨⟨(R u65 Z849 65),Z6056,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2262,(R Z7810 u104 104),Z2262,Z2262⟩,Z3760,(R Z5237 u96 96)⟩,⟨⟨Z1182,Z6718,Z1182,Z1182⟩,(R (R Z2582 u54 54) u58 58),Z4228,(R Z5500 u91 91)⟩⟩,⟨⟨⟨Z296,(R (R Z5613 u96 96) u117 117),Z296,Z296⟩,⟨Z1819,Z7064,Z1819,Z1819⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z653,(R Z5749 u117 117),Z653,Z653⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7598,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380,(R Z4985 u96 96)⟩,⟨⟨(R u90 Z908 90),Z6252,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u126 Z2382 126),Z3829,Z5270⟩,⟨⟨Z1358,Z6757,Z1358,Z1358⟩,Z2635,(R Z4384 u93 93),(R (R Z5520 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5526 u93 93) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1461,Z6772,Z1461,Z1461⟩,Z2651,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z5627 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1824,(R Z7102 u104 104),Z1824,Z1824⟩,(R (R Z2929 u104 104) u128 128),(R (R (R Z4826 u76 76) u96 96) u100 100)⟩,⟨⟨Z663,Z5776,Z663,Z663⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7607 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3427,(R Z4992 u100 100)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z6300,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,(R u126 Z2391 126),Z3854,Z5300⟩⟩,⟨⟨⟨Z35,(R Z5548 u93 93),Z35,Z35⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96),Z6832,(R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96)⟩,Z2674,Z4566⟩,⟨⟨(R u65 Z418 65),(R (R Z5647 u96 96) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1844,Z7220,Z1844,Z1844⟩,(R (R u121 Z2964 121) u122 122),(R Z4849 u76 76)⟩,⟨⟨(R u71 Z745 71),Z5856,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2186 u122 122),(R Z7707 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3642,Z5046⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6432 u104 104),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2451,(R Z3984 u76 76),(R (R Z5433 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5579 u93 93) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1704 65),Z6862,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2813 126),(R Z4722 u124 124)⟩,⟨⟨Z493,(R Z5681 u100 100),Z493,Z493⟩,⟨(R (R Z1950 u46 46) u54 54),Z7303,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4923 u93 93)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5972,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u107 Z2241 107),(R Z7787 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3707,(R Z5224 u93 93)⟩,⟨⟨(R Z1128 u94 94),Z6576,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2512 57),Z4102,(R (R Z5460 u91 91) u117 117)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z5596 u96 96) u100 100) u124 124),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1763,Z6928,Z1763,Z1763⟩,(R (R Z2873 u87 87) u117 117),(R Z4774 u76 76)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5706 u100 100),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u71 Z2022 71),Z7472,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3322,(R Z4971 u93 93)⟩,⟨⟨(R Z887 u20 20),Z6136,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7825 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3776,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨Z1224,Z6735,Z1224,Z1224⟩,Z2602,Z4244,(R (R Z5508 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6788 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2660,(R Z4448 u96 96)⟩,⟨⟨(R u71 Z331 71),(R Z5632 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1828,Z7137,Z1828,Z1828⟩,(R u57 Z2945 57),(R (R (R Z4834 u76 76) u96 96) u117 117)⟩,⟨⟨Z689,(R Z5783 u117 117),Z689,Z689⟩,⟨Z2145,(R Z7625 u104 104),Z2145,Z2145⟩,Z3445,Z5011⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z6348,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2404,Z3861,(R (R (R Z5419 u91 91) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5564 u93 93) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1614,Z6848,Z1614,Z1614⟩,Z2683,Z4646⟩,⟨⟨(R u65 Z430 65),(R (R Z5652 u96 96) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z7243 u104 104),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z3022 57),(R Z4865 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5860 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z2217 107),(R Z7723 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3651,(R Z5053 u117 117)⟩,⟨⟨(R u30 Z1081 30),Z6452,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2475 u46 46) u64 64),(R Z4010 u76 76),(R (R Z5438 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5583 u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1726,Z6867,Z1726,Z1726⟩,(R Z2821 u117 117),(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R u107 Z532 107),(R (R Z5691 u100 100) u124 124),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1968,(R Z7378 u104 104),Z1968,Z1968⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z4953 u91 91) u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6000,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z2255,Z7796,Z2255,Z2255⟩,Z3733,(R Z5230 u93 93)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),Z6592,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,(R u121 Z2542 121),Z4118,(R Z5488 u91 91)⟩⟩,⟨⟨⟨Z289,(R (R Z5604 u96 96) u117 117),Z289,Z289⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z7017 u104 104),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,Z2878,(R (R (R Z4800 u76 76) u91 91) u96 96)⟩,⟨⟨Z632,Z5738,Z632,Z632⟩,⟨Z2044,Z7539,Z2044,Z2044⟩,Z3351,(R Z4976 u93 93)⟩,⟨⟨(R u90 Z899 90),Z6192,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2342,(R Z7845 u104 104),Z2342,Z2342⟩,Z3789,(R Z5248 u100 100)⟩,⟨⟨(R u57 Z1248 57),Z6741,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2611 u122 122),(R Z4338 u91 91),(R (R Z5513 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5537 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1554,Z6811,Z1554,Z1554⟩,Z2664,(R Z4470 u100 100)⟩,⟨⟨(R u71 Z363 71),(R Z5638 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1832,Z7145,Z1832,Z1832⟩,(R u121 Z2956 121),(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R Z702 u94 94),Z5825,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7661,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3472,Z5035⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z6368,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,Z2430,Z3868,(R (R Z5424 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5570 u93 93) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1672 1),Z6854,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u84 Z2705 84),Z4662⟩,⟨⟨Z462,(R (R Z5661 u100 100) u124 124),Z462,Z462⟩,⟨(R Z1921 u117 117),(R Z7267 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3055 121),(R (R Z4887 u76 76) u124 124)⟩,⟨⟨Z771,(R Z5866 u124 124),Z771,Z771⟩,⟨(R u107 Z2223 107),(R Z7771 u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3665,(R (R Z5208 u91 91) u93 93)⟩,⟨⟨Z1103,Z6472,Z1103,Z1103⟩,Z2487,(R Z4038 u76 76),(R (R Z5442 u91 91) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z5587 u96 96) u100 100),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1755,(R Z6875 u104 104),Z1755,Z1755⟩,(R u23 Z2829 23),(R Z4741 u76 76)⟩,⟨⟨Z550,(R (R Z5696 u100 100) u124 124),Z550,Z550⟩,⟨(R Z1973 u104 104),Z7442,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z3234 u61 61) u64 64),(R Z4961 u91 91)⟩,⟨⟨(R u1 Z825 1),Z6020,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2259,Z7801,Z2259,Z2259⟩,Z3757,(R Z5234 u93 93)⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),Z6708,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,Z2560,(R Z4204 u96 96),(R Z5496 u91 91)⟩⟩,⟨⟨⟨Z293,(R Z5610 u96 96),Z293,Z293⟩,⟨(R u107 Z1805 107),Z7049,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2897,(R (R Z4812 u76 76) u91 91)⟩,⟨⟨(R Z650 u93 93),(R Z5743 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z7562,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3373,(R Z4980 u96 96)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6240,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,Z2347,Z3806,(R Z5255 u100 100)⟩,⟨⟨(R u92 (R u90 Z1317 90) 92),Z6751,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,Z2632,(R (R Z4374 u93 93) u100 100),(R (R (R Z5517 u93 93) u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5541 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1560,Z6820,Z1560,Z1560⟩,Z2668,Z4526⟩,⟨⟨(R u1 Z389 1),(R Z5642 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1836,Z7156,Z1836,Z1836⟩,(R u121 Z2960 121),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z5850 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2177,Z7698,Z2177,Z2177⟩,Z3503,Z5041⟩,⟨⟨(R u84 Z1019 84),Z6416,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u107 Z2439 107),Z3882,(R (R Z5428 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5575 u93 93) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1695 65),(R Z6858 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4686 u124 124)⟩,⟨⟨Z484,(R (R Z5668 u100 100) u117 117),Z484,Z484⟩,⟨Z1925,Z7276,Z1925,Z1925⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5872 u124 124),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u107 Z2237 107),(R Z7777 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3675,(R (R Z5218 u91 91) u117 117)⟩,⟨⟨(R Z1123 u94 94),Z6492,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2505 u104 104) u128 128),(R Z4068 u93 93),(R (R Z5449 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5592 u96 96) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1759 u100 100),Z6892,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u23 Z2838 23),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z561,(R Z5701 u100 100),Z561,Z561⟩,⟨(R u71 Z2016 71),Z7461,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3260 u128 128),(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u65 Z854 65),Z6060,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z2269 107),Z7813,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3761,(R Z5239 u96 96)⟩,⟨⟨(R u23 Z1191 23),Z6720,(R u23 Z1191 23),(R u23 Z1191 23)⟩,(R (R Z2585 u54 54) u58 58),Z4232,(R Z5502 u91 91)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5614 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1820,Z7073,Z1820,Z1820⟩,Z2905,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z654,(R Z5750 u124 124),Z654,Z654⟩,⟨(R u121 Z2115 121),Z7601,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3412,(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u90 Z910 90),Z6260,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u126 Z2384 126),Z3830,(R Z5275 u124 124)⟩,⟨⟨Z1361,(R Z6759 u104 104),Z1361,Z1361⟩,Z2642,(R Z4392 u93 93),(R (R Z5521 u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18019 ok18019)
