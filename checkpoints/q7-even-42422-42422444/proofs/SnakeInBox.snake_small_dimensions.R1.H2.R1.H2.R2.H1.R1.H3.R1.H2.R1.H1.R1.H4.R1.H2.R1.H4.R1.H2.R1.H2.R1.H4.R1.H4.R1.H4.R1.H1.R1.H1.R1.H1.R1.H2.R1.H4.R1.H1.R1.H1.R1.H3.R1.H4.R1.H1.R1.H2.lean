import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s25426 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8456585223) (lf 155653) (lf 155653)) (node (lf 11068532859376786292772) (lf 981894678385999944) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 135254830153938) (lf 1130525565414785092) (lf 135254830153938) (lf 135254830153938)) (lf 3293455)) (node (node (lf 352267) (lf 9150611964845915668504) (lf 352267) (lf 352267)) (node (lf 1107989974287311014) (lf 1117012562812010586) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810645) (lf 6272640657369000624136) (lf 1810645) (lf 1810645)) (lf 3473755)) (node (node (lf 10256524826167014998022) (lf 981894675969933364) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412670172896167501956) (lf 1130534357749841932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121016393) (lf 747687700647411734) (lf 8121016393) (lf 8121016393)) (lf 1008889885857349643)) (node (node (lf 2886000675) (lf 8486484158687564480566) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 1130500274499485732) (lf 6375989319) (lf 6375989319)) (lf 958517) (lf 9060565050))) (node (node (node (lf 1335435) (lf 954846689523826712) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 8486457149184428113996) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 5682263782215928414216) (lf 16711885013) (lf 16711885013)) (lf 3260711)) (node (node (lf 385041) (lf 954857684640153644) (lf 385041) (lf 385041)) (node (lf 11732412989545260630046) (lf 1117019159479009382) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 7231916385199915925512) (lf 1843297) (lf 1843297)) (lf 3539301)) (node (node (lf 119307280490633) (lf 1035944469373550644) (lf 119307280490633) (lf 119307280490633)) (node (lf 5973286983) (lf 137999044263958) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176132714901618730) (lf 828753601907441700) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 1035922481624170540)) (node (node (lf 6778429477) (lf 954873077803057210) (lf 6778429477) (lf 6778429477)) (node (lf 1695945) (lf 1130496976098770982) (lf 1695945) (lf 1695945)) (lf 2023607) (lf 954875280517398604))) (node (node (node (lf 10000343173) (lf 981868287690752024) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (node (lf 136903761928345) (lf 101164196741128) (lf 136903761928345) (lf 136903761928345)) (lf 3506485)) (node (node (lf 1695903) (lf 918828889097732140) (lf 1695903) (lf 1695903)) (node (lf 13356277955) (lf 134699301470216) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7453376393276635529224) (lf 15504023779) (lf 15504023779)) (lf 3408249)) (node (node (lf 14698111123) (lf 1117019159478976564) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 138004682096662) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 8781560015069509140550) (lf 1958065) (lf 1958065)) (lf 126450682724363)) (node (node (lf 127005875364007) (lf 1117009263874179130) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916739) (lf 1130522265135022122) (lf 14295916739) (lf 14295916739)) (lf 1711434936395595868) (lf 1035947770123173978))) (node (node (node (lf 1630343) (lf 8043699234030272217112) (lf 1630343) (lf 1630343)) (node (lf 11363716796102272647188) (lf 9150621005030519259220) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 747672307484590088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260743)) (node (node (lf 1204243) (lf 1026915280154820652) (lf 1204243) (lf 1204243)) (node (lf 125907840311491) (lf 1130514566271811592) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927719) (lf 972858889278324756) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 6375596059) (lf 8412616117599299239990) (lf 6375596059) (lf 6375596059)) (node (lf 981897982089117834) (lf 137999849668640) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007219) (lf 100062672109575)) (node (node (lf 1333091880531165192) (lf 1117019159478976570) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 121510330785989) (lf 134703463465030) (lf 121510330785989) (lf 121510330785989)) (lf 3318163) (lf 1035953267681312868)))) (node (node (node (node (lf 548899) (lf 136348502573176) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 1008916276150272072) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 1130534361642156102) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 1400971) (lf 83571340296216) (lf 1400971) (lf 1400971)) (node (lf 136901614297241) (lf 1026943868799320160) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701915) (lf 7231871349203642138632) (lf 69825498701915) (lf 69825498701915)) (lf 3342687)) (node (node (lf 1253401) (lf 109958276907060) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 1103472078591655956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991333) (lf 999890383049900054) (lf 991333) (lf 991333)) (lf 83569997447179)) (node (node (lf 11476967587) (lf 8486511180285328752694) (lf 11476967587) (lf 11476967587)) (node (lf 1695943) (lf 1103486373316771876) (lf 1695943) (lf 1695943)) (lf 2023543) (lf 136348770959418))) (node (node (node (lf 1597603) (lf 1035911484024455192) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 8265123241897275113548) (lf 7449468967) (lf 7449468967)) (node (lf 15101272217) (lf 6493920521460625080328) (lf 15101272217) (lf 15101272217)) (lf 3260715)) (node (node (lf 1187979) (lf 7822320301741961707564) (lf 1187979) (lf 1187979)) (node (lf 12819292319) (lf 16845283360) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517664) (lf 891813890416492552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457387)) (node (node (lf 118757524668552) (lf 1026940568519524404) (lf 118757524668552) (lf 118757524668552)) (node (lf 4899512329) (lf 137999715434518) (lf 4899512329) (lf 4899512329)) (node (lf 7315693645) (lf 7969876235535350530084) (lf 7315693645) (lf 7315693645)) (lf 109960223064116)) (node (node (lf 94569074278532) (lf 1035937872303685690) (lf 94569074278532) (lf 94569074278532)) (node (lf 1843405) (lf 1130511269750145062) (lf 1843405) (lf 1843405)) (lf 136905775325369) (lf 112159515033676))) (node (node (node (lf 11074117765) (lf 83569997725720) (lf 11074117765) (lf 11074117765)) (node (lf 1450159) (lf 8412697198885266473044) (lf 1450159) (lf 1450159)) (node (lf 51133398212635) (lf 909801896485765128) (lf 51133398212635) (lf 51133398212635)) (lf 3424567)) (node (node (lf 1140957193) (lf 8265096202707324796972) (lf 1140957193) (lf 1140957193)) (node (lf 13624729795) (lf 1103473177297993736) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7969903241739952013320) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 10335977612) (lf 136347898544180) (lf 10335977612) (lf 10335977612)) (node (lf 58829979639883) (lf 1130496975293464602) (lf 58829979639883) (lf 58829979639883)) (lf 974899) (lf 136348770959412)) (node (node (lf 1035927981531652230) (lf 119853881704506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728659) (lf 138001058758704) (lf 1728659) (lf 1728659)) (lf 69826975227967) (lf 1117012562409111559))) (node (node (node (lf 4899151881) (lf 8412670144302153367576) (lf 4899151881) (lf 4899151881)) (node (lf 34638307680279) (lf 8412724223781565628506) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241869901) (lf 891787497707929608) (lf 6241869901) (lf 6241869901)) (lf 3375437)) (node (node (lf 10403094675) (lf 1116987273641803820) (lf 10403094675) (lf 10403094675)) (node (lf 125908377215173) (lf 1130534357481406472) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 7010510426915794632724) (lf 127008828350631) (lf 127008828350631)) (lf 83571943833624)) (node (node (lf 12819095707) (lf 900819989488533558) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939107644646129676) (lf 16845832224) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023603) (lf 1116992772206690358)) (node (node (lf 58827831894059) (lf 8265060189303468556360) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406084) (lf 138003608961118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3383707) (lf 1117018059967332363)))) (node (node (node (node (lf 1204357) (lf 774702702684110872) (lf 1204357) (lf 1204357)) (node (lf 96768634470540) (lf 1026930674659786824) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526426865737) (lf 1130534362850115672) (lf 66526426865737) (lf 66526426865737)) (lf 3244315)) (node (node (lf 9887797105876965343236) (lf 1008900880973856812) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638576050203) (lf 1117015860944126048) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 8191102041038283653128) (lf 15101321435) (lf 15101321435)) (lf 3490145)) (node (node (lf 18143619768329) (lf 981896874993221684) (lf 18143619768329) (lf 18143619768329)) (node (lf 13893181639) (lf 1103478675661520916) (lf 13893181639) (lf 13893181639)) (node (lf 61030211084331) (lf 747687700647411744) (lf 61030211084331) (lf 61030211084331)) (lf 83571944439832)) (node (node (lf 12013854883) (lf 9150611981338590085174) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 1103490771363348516) (lf 14966972619) (lf 14966972619)) (lf 8523800679) (lf 981894678989979720))) (node (node (node (lf 2483101701) (lf 819738698957897752) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 8412724216084984234060) (lf 12819243183) (lf 12819243183)) (node (lf 123709622493385) (lf 7453151213295266594824) (lf 123709622493385) (lf 123709622493385)) (lf 3522861)) (node (node (lf 1695889) (lf 8486403088396713525292) (lf 1695889) (lf 1695889)) (node (lf 1556664) (lf 138002266234954) (lf 1556664) (lf 1556664)) (node (lf 15101321433) (lf 7453340364479616499720) (lf 15101321433) (lf 15101321433)) (lf 3309935)) (node (node (lf 50031738740763) (lf 1026943867054456884) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564270279) (lf 16443179030) (lf 14564270279) (lf 14564270279)) (node (lf 69826438324327) (lf 7453376409769309945894) (lf 69826438324327) (lf 69826438324327)) (lf 119855827861556)) (node (node (lf 125355869642884) (lf 981896874993221690) (lf 125355869642884) (lf 125355869642884)) (node (lf 15101141137) (lf 1130525563401519142) (lf 15101141137) (lf 15101141137)) (lf 136905573990584) (lf 981901273039798283))) (node (node (node (lf 13221798021) (lf 7822320290746845429784) (lf 13221798021) (lf 13221798021)) (node (lf 1450129) (lf 8412724220483030745172) (lf 1450129) (lf 1450129)) (node (lf 104576584825608357357961290) (lf 6051225685288554807304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3473723)) (node (node (lf 3288473609) (lf 8265123224305089069100) (lf 3288473609) (lf 3288473609)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7305658327697637818380) (lf 6778560549) (lf 6778560549)) (lf 3391869)) (node (node (lf 14765162636) (lf 1026920777309962294) (lf 14765162636) (lf 14765162636)) (node (lf 99740291233317385855918090) (lf 1130511268944838682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811091) (lf 100064886734902)) (node (node (lf 319525) (lf 1035951066443415610) (lf 319525) (lf 319525)) (node (lf 51133264076821) (lf 1130512369932877872) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544902398014) (lf 119855828156506))) (node (node (node (lf 684626317392527492) (lf 981868288764755992) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503578646) (lf 1026940568922259546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 6272631650169745866760) (lf 15101305051) (lf 15101305051)) (lf 3391829)) (node (node (lf 46732801155093) (lf 100062672109620) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289221) (lf 1130493675819008012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 7969885233938512265236) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83566776221707)) (node (node (lf 1297054836638023696) (lf 8412634131997808754742) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112713566560397) (lf 138002265882656) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 116557561364538)) (node (node (lf 783720904639398026) (lf 8265096218100487585864) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834291348) (lf 1130514569895690302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195149) (lf 1117019159478976523)))) (node (node (node (node (lf 1204359) (lf 8486276976612030644248) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1117002667207360584) (lf 3288719403) (lf 3288719403)) (node (lf 53332287234073) (lf 828739306377019400) (lf 53332287234073) (lf 53332287234073)) (lf 3244321)) (node (node (lf 11610988677) (lf 7379517379178834346028) (lf 11610988677) (lf 11610988677)) (node (lf 1564735) (lf 1035953267077333092) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 7231889363602151653384) (lf 15101321375) (lf 15101321375)) (lf 3391845)) (node (node (lf 48930482233365) (lf 112158642372660) (lf 48930482233365) (lf 48930482233365)) (node (lf 8486430125394151096454) (lf 1130514567077117972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 891803990382395424) (lf 61030076604459) (lf 61030076604459)) (lf 954857688331354156)) (node (node (lf 1351717) (lf 1035927978309894198) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 1130522264732368932) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 1035937874518523976))) (node (node (node (lf 2483200005) (lf 819738702179123224) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 1008918475173527628) (lf 16040452267) (lf 16040452267)) (node (lf 119311307448473) (lf 74768938352648) (lf 119311307448473) (lf 119311307448473)) (lf 3375413)) (node (node (lf 1302663) (lf 7822338316140471222316) (lf 1302663) (lf 1302663)) (node (lf 1597507) (lf 1130484879457419272) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (lf 3424627)) (node (node (lf 10404369013426501148682) (lf 123153758814260) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13490495625) (lf 138001997414422) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538181550126) (lf 999906881764573252) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 125353386082356)) (node (node (lf 6912663591) (lf 1117004865827602490) (lf 6912663591) (lf 6912663591)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (lf 1007707) (lf 1117009265149542484))) (node (node (node (lf 319495) (lf 8486403077401597247512) (lf 319495) (lf 319495)) (node (lf 12282388643) (lf 1008922873220038740) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 7305604282303086018568) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 1187981) (lf 8412724198492798189612) (lf 1187981) (lf 1187981)) (node (lf 55531042086981) (lf 1103489669972656136) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 972858889278242836) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506557)) (node (node (lf 4228128799) (lf 100064014319670) (lf 4228128799) (lf 4228128799)) (node (lf 8043708269824413548682) (lf 1130525562596212762) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023669) (lf 981884783653765174)) (node (node (lf 3288637449) (lf 125351439925306) (lf 3288637449) (lf 3288637449)) (node (lf 102762974708232082422267924) (lf 1130525564072607792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227907) (lf 1035951066443415563))) (node (node (node (lf 900803498022609030) (lf 1008889886529028120) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 135802505339063) (lf 9150621008329054142554) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 7231862342004387381256) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 14295441557) (lf 125351036928052) (lf 14295441557) (lf 14295441557)) (node (lf 7822338331541218279556) (lf 134702523580428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 96760244731926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954846692946640920)) (node (node (lf 10625756950164884619280) (lf 954863183674900534) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1695823) (lf 1103473179177041956) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 123154631229498)) (node (node (lf 1417261) (lf 954873080621727816) (lf 1417261) (lf 1417261)) (node (lf 16577716441) (lf 1103490773510832196) (lf 16577716441) (lf 16577716441)) (lf 3162383) (lf 126453166358630))))) (node (node (node (node (node (lf 548871) (lf 9060728938) (lf 548871) (lf 548871)) (node (lf 11068532857727317475340) (lf 8412724213885960978504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135254427451590) (lf 1130534361507938372) (lf 135254427451590) (lf 135254427451590)) (lf 3162391)) (node (node (lf 614411) (lf 1026904286380720152) (lf 614411) (lf 614411)) (node (lf 1107989974220161190) (lf 8486529217773582450784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810637) (lf 6494001586253917896712) (lf 1810637) (lf 1810637)) (lf 3539291)) (node (node (lf 10256632912558071889926) (lf 1008916274136809524) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1630279) (lf 137998641578004) (lf 1630279) (lf 1630279)) (node (lf 991335) (lf 882795691481792534) (lf 991335) (lf 991335)) (lf 1026904286984699928)) (node (node (lf 3422904355) (lf 981884781439172662) (lf 3422904355) (lf 3422904355)) (node (lf 7449731143) (lf 134702523777060) (lf 7449731143) (lf 7449731143)) (lf 2040053) (lf 9329000506))) (node (node (node (lf 1597579) (lf 981868287690702872) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 954875278302806092) (lf 4228243499) (lf 4228243499)) (node (lf 14564368537) (lf 666607513789169672) (lf 14564368537) (lf 14564368537)) (lf 3309863)) (node (node (lf 647185) (lf 94565114003500) (lf 647185) (lf 647185)) (node (lf 11732696719070564040734) (lf 1117019159881777254) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690051105) (lf 7305703361494888349704) (lf 53332690051105) (lf 53332690051105)) (lf 3359083)) (node (node (lf 119309428007061) (lf 116555346772020) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166964745) (lf 16441933846) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 8191102056431446442020) (lf 7315742821) (lf 7315742821)) (lf 1116987274916986924)) (node (node (lf 55528894341157) (lf 981894675969933370) (lf 55528894341157) (lf 55528894341157)) (node (lf 1843407) (lf 1130500274633703462) (lf 1843407) (lf 1843407)) (lf 2039929) (lf 981896878281670732))) (node (node (node (lf 11074084997) (lf 1008889885857628184) (lf 11074084997) (lf 11074084997)) (node (lf 1369121227842879504) (lf 1117004865827848268) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9150593986187708924056) (lf 855758700152012808) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3522869)) (node (node (lf 1695919) (lf 9150503889449974857772) (lf 1695919) (lf 1695919)) (node (lf 13624713411) (lf 137997836353544) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7969885227341442498568) (lf 15369789635) (lf 15369789635)) (lf 3424633)) (node (node (lf 981871590588432522) (lf 126452293746740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 50033081294923) (lf 137999044313114) (lf 50033081294923) (lf 50033081294923)) (node (lf 1949872) (lf 8191327255104513048646) (lf 1949872) (lf 1949872)) (lf 126453166161972)) (node (node (lf 819750800901554310) (lf 1008926169741606970) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (lf 2056413) (lf 1035947767908483083))) (node (node (node (lf 1122313) (lf 8412634115505134338072) (lf 1122313) (lf 1122313)) (node (lf 1387172460461588500) (lf 1035944470984310868) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810525) (lf 792708304429383688) (lf 1810525) (lf 1810525)) (lf 3195211)) (node (node (lf 1543675923) (lf 9150611975841031946284) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182403) (lf 1103500665089097736) (lf 125908377182403) (lf 125908377182403)) (node (lf 6912794663) (lf 999880487445200916) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 4228112407) (lf 8486403093894271664182) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 138000118136864) (lf 1679437) (lf 1679437)) (lf 2056439) (lf 100064618692662)) (node (node (lf 1400875) (lf 136347495776314) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 138001998348358) (lf 121510599237829) (lf 121510599237829)) (lf 3416479) (lf 1035953265466703883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347898544139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8486529204579442917448) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 1130522267282505802) (lf 53332287332425) (lf 53332287332425)) (lf 3293463)) (node (node (lf 1663115) (lf 1116976278928293912) (lf 1663115) (lf 1663115)) (node (lf 16711622809) (lf 1035951066711900256) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 7305658325498614562824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375457)) (node (node (lf 18143619768341) (lf 1117002666804314164) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027736546106405347334) (lf 1130493676355878932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 827465) (lf 999903577189629974) (lf 827465) (lf 827465)) (lf 1116976278524854279)) (node (node (lf 12013838499) (lf 1008906379203444790) (lf 12013838499) (lf 12013838499)) (node (lf 1827023) (lf 1130507971080994852) (lf 1827023) (lf 1827023)) (lf 8523817079) (lf 9060728890))) (node (node (node (lf 7158066364012550996100) (lf 83569997676568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 8412697194487219961932) (lf 7449600047) (lf 7449600047)) (node (lf 16711885001) (lf 828743704423596040) (lf 16711885001) (lf 16711885001)) (lf 3309867)) (node (node (lf 1187975) (lf 8043681230626878980140) (lf 1187975) (lf 1187975)) (node (lf 105015575691422) (lf 138000118751274) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457315872) (lf 909828288926007304) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539307)) (node (node (lf 118759605084308) (lf 119853881704500) (lf 118759605084308) (lf 118759605084308)) (node (lf 5973286921) (lf 137999849668630) (lf 5973286921) (lf 5973286921)) (node (lf 7315693613) (lf 855785095410728998) (lf 7315693613) (lf 7315693613)) (lf 112159514787892)) (node (node (lf 125355869642914) (lf 109958276907066) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101173905) (lf 1130512369261789222) (lf 15101173905) (lf 15101173905)) (lf 136905708437720) (lf 1117004866834595916))) (node (node (node (lf 13221601413) (lf 1116976278525132824) (lf 13221601413) (lf 13221601413)) (node (lf 11879686289) (lf 981901274113589332) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 972852292208476168) (lf 52232909905947) (lf 52232909905947)) (lf 3359035)) (node (node (lf 2214731789) (lf 8412670155297269645356) (lf 2214731789) (lf 2214731789)) (node (lf 14161600707) (lf 1130494775062216712) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 8191264170624869285896) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075)) (node (node (lf 14765211796) (lf 900819985864540214) (lf 14765211796) (lf 14765211796)) (node (lf 58829979607107) (lf 1130500273828397082) (lf 58829979607107) (lf 58829979607107)) (lf 1007715) (lf 9060728884)) (node (node (lf 8486322024707295297670) (lf 1117012562409111610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (lf 69826438225983) (lf 1117012563415990362))) (node (node (node (lf 79791760533807327459983364) (lf 8486457120597125791768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 1008926170412744794) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 972852292208558088) (lf 6510321749) (lf 6510321749)) (lf 3457357)) (node (node (lf 14161240211) (lf 94566456573996) (lf 14161240211) (lf 14161240211)) (node (lf 117111478853765) (lf 137998104707084) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 7305658332095684329492) (lf 135805726941383) (lf 135805726941383)) (lf 819738704125280280)) (node (node (lf 14966579355) (lf 7822338321638029361206) (lf 14966579355) (lf 14966579355)) (node (lf 12249124504285601103884) (lf 138001460477984) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2056419) (lf 1116992772475125814)) (node (node (lf 90068884478223274941366282) (lf 8412634141893413404744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 138004682702958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178761) (lf 1117018061242564708)))) (node (node (node (node (lf 1335429) (lf 7379472332187444281368) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 9150620998433449492552) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972287513) (lf 1130534363252768862) (lf 48933972287513) (lf 48933972287513)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 94565113954348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909034) (lf 1117015861346893920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 8781397851398063046664) (lf 123710025195727) (lf 123710025195727)) (lf 3514795)) (node (node (lf 48930482233367) (lf 1008918473160097844) (lf 48930482233367) (lf 48930482233367)) (node (lf 15503794375) (lf 134702523645972) (lf 15503794375) (lf 15503794375)) (node (lf 59930565173291) (lf 882795691481792544) (lf 59930565173291) (lf 59930565173291)) (lf 94567328546860)) (node (node (lf 15235080355) (lf 1026920779055136822) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 1130512369127571492) (lf 16040714443) (lf 16040714443)) (lf 8523800631) (lf 1008916276754251848))) (node (node (node (lf 4630585349) (lf 7379517368183718068248) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 8486511192379956658252) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930389) (lf 7969660047360073564168) (lf 136904298930389) (lf 136904298930389)) (lf 3211569)) (node (node (lf 1302667) (lf 900814490588217388) (lf 1302667) (lf 1302667)) (node (lf 1556656) (lf 138003608412254) (lf 1556656) (lf 1556656)) (node (lf 15101305049) (lf 8191210127429340741640) (lf 15101305049) (lf 15101305049)) (lf 3482023)) (node (node (lf 50031738707987) (lf 1035951066443415604) (lf 50031738707987) (lf 50031738707987)) (node (lf 13490512009) (lf 16845832214) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 7969885243834116915238) (lf 61030076833871) (lf 61030076833871)) (lf 119852807651339)) (node (node (lf 1368103) (lf 1008918473160097850) (lf 1368103) (lf 1368103)) (node (lf 1646737) (lf 1130534359494672422) (lf 1646737) (lf 1646737)) (lf 2056315) (lf 1035944471588290644))) (node (node (node (lf 1105927) (lf 8043681219631762702360) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 8486511196778003169364) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 6272586614173472079880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522875)) (node (node (lf 3288604689) (lf 8486484153190006341676) (lf 3288604689) (lf 3288604689)) (node (lf 46734412161093) (lf 134702523547656) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 81366008119316) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3416479)) (node (node (lf 1302559) (lf 1035927976698921014) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 1130512368456482842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811059) (lf 900819990092513334)) (node (node (lf 3288653833) (lf 123152416636986) (lf 3288653833) (lf 3288653833)) (node (lf 48933972254741) (lf 1130514568956166192) (lf 48933972254741) (lf 48933972254741)) (lf 3187075) (lf 119856096591962))) (node (node (node (lf 7379382255801213173892) (lf 9150566928849641881624) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512780695877238806) (lf 9150612001129799385178) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 6493992579054663139336) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 10268876947) (lf 1116992771199516724) (lf 10268876947) (lf 10268876947)) (node (lf 125907840311429) (lf 1130494775330652172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 8191246162823429537812) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 83572212318232)) (node (node (lf 10625756950164884619280) (lf 918834387998048310) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14832738501) (lf 138003205521440) (lf 14832738501) (lf 14832738501)) (lf 1859763) (lf 119855827861562)) (node (node (lf 95669055742090) (lf 8412670170690432434248) (lf 95669055742090) (lf 95669055742090)) (node (lf 14967054547) (lf 1130522266477199422) (lf 14967054547) (lf 14967054547)) (lf 3244301) (lf 1117019160754192486)))) (node (node (node (node (lf 1335431) (lf 9150359763266782461976) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 8043735291414593568844) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 7305541231908302716936) (lf 66526963769369) (lf 66526963769369)) (lf 3277089)) (node (node (lf 13758472325) (lf 7527091331768779194412) (lf 13758472325) (lf 13758472325)) (node (lf 69823216705591) (lf 1117018059967381604) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 7305676339897124077576) (lf 14967070927) (lf 14967070927)) (lf 3424613)) (node (node (lf 48929945329673) (lf 981901273039798324) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646665) (lf 1130522263658627092) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609034) (lf 891820483057057824) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 981879286095626284)) (node (node (lf 3557072931) (lf 1116992771199942710) (lf 3557072931) (lf 3557072931)) (node (lf 15101190349) (lf 1130525563267301412) (lf 15101190349) (lf 15101190349)) (lf 16712130743) (lf 1035937872303685643))) (node (node (node (lf 4630683653) (lf 900803493190123544) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 8486529206778466173004) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930377) (lf 747672307484508168) (lf 136904298930377) (lf 136904298930377)) (lf 3391797)) (node (node (lf 1433735) (lf 8265060173910305767468) (lf 1433735) (lf 1433735)) (node (lf 4765294659) (lf 134699301388296) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7969876220142187741192) (lf 7181475939) (lf 7181475939)) (lf 3539315)) (node (node (lf 85232590957989897410068490) (lf 125351439925300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 119310502109321) (lf 138002265882646) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 999907981276201030) (lf 16040911055) (lf 16040911055)) (lf 125351036878859)) (node (node (lf 30239724199971) (lf 981901273039798330) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107603027) (lf 1130511270018580522) (lf 6107603027) (lf 6107603027)) (lf 1007675) (lf 116557293273172))) (node (node (node (lf 581639) (lf 900803495471939608) (lf 581639) (lf 581639)) (node (lf 12282388627) (lf 8486529211176512684116) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 7453178234893030866952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 11879456905) (lf 8486511174787770613804) (lf 11879456905) (lf 11879456905)) (node (lf 117111478853827) (lf 1130511267736879112) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788124324) (lf 999880487445118996) (lf 134155788124324) (lf 134155788124324)) (lf 3539325)) (node (node (lf 6375612447) (lf 7822320307239519846454) (lf 6375612447) (lf 6375612447)) (node (lf 927853687049044106) (lf 1130534358689366042) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056437) (lf 1008906381418037302)) (node (node (lf 401445) (lf 1117018059967332410) (lf 401445) (lf 401445)) (node (lf 102762974726246480931749908) (lf 1130534360165761072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3252619) (lf 1117015861950873696))) (node (node (node (lf 1138699) (lf 9150593950447406153752) (lf 1138699) (lf 1138699)) (node (lf 855785096552530086) (lf 1035947769519194202) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305037) (lf 7305649318299359805448) (lf 15101305037) (lf 15101305037)) (lf 3359067)) (node (node (lf 14295408773) (lf 7114014772) (lf 14295408773) (lf 14295408773)) (node (lf 8412634141899923931268) (lf 1130507969470382092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016421) (lf 12348293142) (lf 8121016421) (lf 8121016421)) (lf 981868290710913048)) (node (node (lf 1335331) (lf 9150539923744552026166) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1130494776941264932) (lf 5302214727) (lf 5302214727)) (lf 991349) (lf 125353654517818)) (node (node (lf 26941055131685) (lf 8412697192288196706376) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577667271) (lf 1130512371275055172) (lf 16577667271) (lf 16577667271)) (lf 3211535) (lf 136348502524010))))) (node (node (node (node (node (lf 286739) (lf 8456585227) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 8486511190180933402696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 135254830153926) (lf 1130514570432561222) (lf 135254830153926) (lf 135254830153926)) (lf 3211543)) (node (node (lf 1155211) (lf 9150620972045170425880) (lf 1155211) (lf 1155211)) (node (lf 12416639129) (lf 1026943867457142880) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 10256632915856673923078) (lf 1026930672914726964) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 56630151028807) (lf 1130488178797658132) (lf 56630151028807) (lf 56630151028807)) (node (lf 843849) (lf 999889283538255894) (lf 843849) (lf 843849)) (lf 1035911486239457304)) (node (node (lf 6644129827) (lf 981884782781349942) (lf 6644129827) (lf 6644129827)) (node (lf 7449862223) (lf 101166076616740) (lf 7449862223) (lf 7449862223)) (lf 2007269) (lf 136348502523962))) (node (node (node (lf 1335443) (lf 1008889885857579032) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 9150539935839179931724) (lf 7449468971) (lf 7449468971)) (node (lf 15101272265) (lf 6051198663690790535176) (lf 15101272265) (lf 15101272265)) (lf 3408169)) (node (node (lf 647179) (lf 1116987273641410604) (lf 647179) (lf 647179)) (node (lf 96114251522628260181950494) (lf 136347898544234) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 7969786148149640167432) (lf 53332690018337) (lf 53332690018337)) (lf 3391851)) (node (node (lf 119309428007049) (lf 1117009263874179124) (lf 119309428007049) (lf 119309428007049)) (node (lf 4899528713) (lf 16844587030) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 828755800930730020) (lf 7315742797) (lf 7315742797)) (lf 100064618266676)) (node (node (lf 125905692565667) (lf 1008916274136809530) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101173961) (lf 138001058676774) (lf 15101173961) (lf 15101173961)) (lf 8121147481) (lf 1008918476045942860))) (node (node (node (lf 13221568645) (lf 1026904284635545624) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 112158642618444) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 882780298318888968) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 7600842271574581133446) (lf 918828890439909420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8191246156226359771144) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 10403094669) (lf 136347495776308) (lf 10403094669) (lf 10403094669)) (node (lf 50032947060803) (lf 1130493676758532122) (lf 50032947060803) (lf 50032947060803)) (lf 1007735) (lf 136348502523956)) (node (node (lf 1035923583015338118) (lf 1026940568519524410) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1794259) (lf 1130534359763107882) (lf 1794259) (lf 1794259)) (lf 2007261) (lf 1035947770391609434))) (node (node (node (lf 1677860873) (lf 8486421091800106762264) (lf 1677860873) (lf 1677860873)) (node (lf 1499191) (lf 1117009263874359380) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 101164196823048) (lf 6510321755) (lf 6510321755)) (lf 3244363)) (node (node (lf 1812127763) (lf 1026915281496997932) (lf 1812127763) (lf 1812127763)) (node (lf 117111747322053) (lf 1130522262853320712) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231)) (lf 3539327)) (node (node (lf 6375596055) (lf 900819988146356278) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 138000520839200) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 100062672109579)) (node (node (lf 58827026571307) (lf 8456585274) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237781) (lf 138002266783818) (lf 121510599237781) (lf 121510599237781)) (lf 3449251) (lf 125353654567012)))) (node (node (node (node (lf 1106053) (lf 136348771008632) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1026930673317609544) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 1130525565817438282) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 1155085) (lf 819749693805723692) (lf 1155085) (lf 1155085)) (node (lf 136351858475160) (lf 9150621011627589025888) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424664121374) (lf 7453232278088559411208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408225)) (node (node (lf 13745439023113) (lf 109959619084340) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736546106338197510) (lf 1130494775867523092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 991305) (lf 891820483057057814) (lf 991305) (lf 991305)) (lf 1116976279532273688)) (node (node (lf 15235063971) (lf 9150593966940080570422) (lf 15235063971) (lf 15235063971)) (node (lf 1958095) (lf 1103489671851704356) (lf 1958095) (lf 1958095)) (lf 8121147495) (lf 9329164346))) (node (node (node (lf 872488965) (lf 1116976278525083672) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 981896876067078220) (lf 11879702699) (lf 11879702699)) (node (lf 14564270233) (lf 7231790284410349322248) (lf 14564270233) (lf 14564270233)) (lf 3440941)) (node (node (lf 1302673) (lf 8265042159511796252716) (lf 1302673) (lf 1302673)) (node (lf 12819308721) (lf 138000521404464) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401323098144) (lf 972878683709308936) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211631)) (node (node (lf 118759605084296) (lf 1117012562409111604) (lf 118759605084296) (lf 118759605084296)) (node (lf 13490512069) (lf 138000118136854) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 891813892429758502) (lf 7315497005) (lf 7315497005)) (lf 116553870114827)) (node (node (lf 1026915284114751620) (lf 1117002666804314170) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679505) (lf 1130514568285077542) (lf 1679505) (lf 1679505)) (lf 136905708437688) (lf 1117004867103031372))) (node (node (node (lf 11074183301) (lf 83571339903000) (lf 11074183301) (lf 11074183301)) (node (lf 1450157) (lf 9150566961834990714964) (lf 1450157) (lf 1450157)) (node (lf 52232909840411) (lf 999873890375352328) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 3288473613) (lf 954857686116761644) (lf 3288473613) (lf 3288473613)) (node (lf 15235342531) (lf 1130496974085505032) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 8191327221019652587528) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 14765211788) (lf 954863182198292534) (lf 14765211788) (lf 14765211788)) (node (lf 99739700883462732043010058) (lf 138001058578458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007699) (lf 8456142859)) (node (node (lf 3288653861) (lf 119855223881786) (lf 3288653861) (lf 3288653861)) (node (lf 1744981) (lf 1103489672657010736) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118) (lf 1117012562409111563))) (node (node (node (lf 110511187370117) (lf 9150539907251877609496) (lf 110511187370117) (lf 110511187370117)) (node (lf 65425170161687) (lf 9150593986731289870426) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321741) (lf 999873890375434248) (lf 6510321741) (lf 6510321741)) (lf 3490125)) (node (node (lf 945853788618653843) (lf 900819985864507444) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 8191102047635353419796) (lf 131407143297191) (lf 131407143297191)) (lf 819738704393715736)) (node (node (lf 14966841503) (lf 8043699250522946633782) (lf 14966841503) (lf 14966841503)) (node (lf 13758980293) (lf 138001863180320) (lf 13758980293) (lf 13758980293)) (lf 2056403) (lf 109960491499578)) (node (node (lf 90068884532267570048622602) (lf 9150503904843137646664) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9002984002601856041108) (lf 1130511271360757822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913) (lf 126453166194790)))) (node (node (node (node (lf 1597573) (lf 7527046284777389129752) (lf 1597573) (lf 1597573)) (node (lf 96768634421388) (lf 1117002666804592712) (lf 96768634421388) (lf 96768634421388)) (node (lf 66526426865689) (lf 630578716099051528) (lf 66526426865689) (lf 66526426865689)) (lf 3178785)) (node (node (lf 11611021453) (lf 1116987273641361452) (lf 11611021453) (lf 11611021453)) (node (lf 11585104751532957909018) (lf 1035953265735155812) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 6494019600652427411464) (lf 123710025195679) (lf 123710025195679)) (lf 3228003)) (node (node (lf 48929945346057) (lf 112157300195380) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503777987) (lf 138001058529300) (lf 15503777987) (lf 15503777987)) (node (lf 61030076801099) (lf 999889283538255904) (lf 61030076801099) (lf 61030076801099)) (lf 819749699509993516)) (node (node (lf 12013887651) (lf 1035927976967716918) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 1130514568150859812) (lf 14966972615) (lf 14966972615)) (lf 7986798647) (lf 1026930675263766600))) (node (node (node (lf 1409392645) (lf 8412535036313332006936) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1008918473831350348) (lf 11745452199) (lf 11745452199)) (node (lf 123709622493337) (lf 8191020976244990836744) (lf 123709622493337) (lf 123709622493337)) (lf 3260721)) (node (node (lf 1433739) (lf 9150485875051465343020) (lf 1433739) (lf 1433739)) (node (lf 12752191664) (lf 1130480481410842632) (lf 12752191664) (lf 12752191664)) (node (lf 123709958095064) (lf 8781505937789120135176) (lf 123709958095064) (lf 123709958095064)) (lf 3359091)) (node (node (lf 10404224882845061103626) (lf 123152416636980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 119310502125705) (lf 138001460477974) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324303) (lf 8781559997477323096102) (lf 69826438324303) (lf 69826438324303)) (lf 119856096297012)) (node (node (lf 3691307043) (lf 1026932871938015290) (lf 3691307043) (lf 3691307043)) (node (lf 1843345) (lf 1130500274902138922) (lf 1843345) (lf 1843345)) (lf 1040507) (lf 1035944469373550603))) (node (node (node (lf 73735) (lf 8265042148516679974936) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1008922871877861460) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 6493947543058389352456) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277119)) (node (node (lf 9731940489) (lf 981879283881033772) (lf 9731940489) (lf 9731940489)) (node (lf 55530505183301) (lf 138001058430984) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370116) (lf 792714901499068436) (lf 134155788370116) (lf 134155788370116)) (lf 3441021)) (node (node (lf 2214846491) (lf 100062672142390) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 1130514567479771162) (lf 120410416455883) (lf 120410416455883)) (lf 679987) (lf 954863185621057590)) (node (node (lf 401447) (lf 1117015860944044090) (lf 401447) (lf 401447)) (node (lf 102762974726248130400632900) (lf 1103500667773452336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139) (lf 1026943869403299936))) (node (node (node (lf 900799099506311300) (lf 981868290106933272) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091763) (lf 1026940570264436826) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 828752500516749320) (lf 14832853197) (lf 14832853197)) (lf 3473749)) (node (node (lf 14295408787) (lf 109955995090996) (lf 14295408787) (lf 14295408787)) (node (lf 125908377182341) (lf 1130496974353940492) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 855768595756695574) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900803497418096664)) (node (node (lf 1297089471455674392) (lf 8265096208204882935862) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13758931085) (lf 138003608223776) (lf 13758931085) (lf 13758931085)) (lf 1728691) (lf 119852807700491)) (node (node (lf 94569476931722) (lf 8486457146985404858440) (lf 94569476931722) (lf 94569476931722)) (node (lf 14564352199) (lf 1130525565012131902) (lf 14564352199) (lf 14564352199)) (lf 3260685) (lf 126452897923174)))) (node (node (node (node (lf 1597575) (lf 900803493190074392) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 8265096220299510841420) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 7969624018563054534664) (lf 15101272277) (lf 15101272277)) (lf 3293473)) (node (node (lf 13758734477) (lf 8412535047308448284716) (lf 13758734477) (lf 13758734477)) (node (lf 69823216705583) (lf 125352782151780) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070879) (lf 7453250292487068925960) (lf 14967070879) (lf 14967070879)) (lf 3457381)) (node (node (lf 48930482233353) (lf 1008922871206674484) (lf 48930482233353) (lf 48930482233353)) (node (lf 4899528773) (lf 1130525562193559572) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261609002) (lf 972886377069330464) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1008900883859898412)) (node (node (lf 3557138469) (lf 100064014712886) (lf 3557138469) (lf 3557138469)) (node (lf 1695949) (lf 1103512761596231716) (lf 1695949) (lf 1695949)) (lf 2023655) (lf 1117002667811340360))) (node (node (node (lf 4630814725) (lf 918817891968040984) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 1026932872340865100) (lf 16040452263) (lf 16040452263)) (node (lf 123709622395033) (lf 765686706262425608) (lf 123709622395033) (lf 123709622395033)) (lf 3424565)) (node (node (lf 1695879) (lf 8412634126500250615852) (lf 1695879) (lf 1695879)) (node (lf 5033730115) (lf 137997836271624) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8191237149027105013768) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 10671579283) (lf 1117018059967332404) (lf 10671579283) (lf 10671579283)) (node (lf 14564270217) (lf 138003205521430) (lf 14564270217) (lf 14564270217)) (node (lf 16040911023) (lf 7969885260326791331908) (lf 16040911023) (lf 16040911023)) (lf 125353654517812)) (node (node (lf 88859811120685952352403462) (lf 1008922871206674490) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745107) (lf 1130512369530224682) (lf 1745107) (lf 1745107)) (lf 2056411) (lf 116556688949259))) (node (node (node (lf 1122439) (lf 9150485864056349065240) (lf 1122439) (lf 1122439)) (node (lf 1387172460461703204) (lf 9150611997831264501844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675162) (lf 8191047997842755108872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211591)) (node (node (lf 1187977) (lf 1008900881645305900) (lf 1187977) (lf 1187977)) (node (lf 125907571876035) (lf 1103490769484300296) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 792714901499150356) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 2080595991) (lf 8043681236124437119030) (lf 2080595991) (lf 2080595991)) (node (lf 981897982156300426) (lf 134701180551200) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007267) (lf 1035927978913873974)) (node (node (lf 303113) (lf 125352782102586) (lf 303113) (lf 303113)) (node (lf 102762974726248130400518164) (lf 138001461477438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3285391) (lf 1117015860944044043))) (node (node (node (lf 106507) (lf 8486529178191163850776) (lf 106507) (lf 106507)) (node (lf 1107989974287311026) (lf 1117012562409242714) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843421) (lf 7969732104954111623176) (lf 1843421) (lf 1843421)) (lf 3391835)) (node (node (lf 954846693886673028) (lf 136347495383092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670170696942895236) (lf 1130512367516958732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040457) (lf 118753161642006) (lf 6913040457) (lf 6913040457)) (lf 981868287690473483)) (node (node (lf 2617548835) (lf 8265123229802647207990) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 1103475378200330276) (lf 6375989323) (lf 6375989323)) (lf 958565) (lf 126450682773515)) (node (node (lf 26941055131661) (lf 8486484168583169130568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568621060294) (lf 1130514570298343492) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3244303) (lf 136347495776267))))) (node (node (node (node (node (lf 548883) (lf 9329164394) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 9150593976835685220424) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254830104774) (lf 1130525565549002822) (lf 135254830104774) (lf 135254830104774)) (lf 3227927)) (node (node (lf 1269899) (lf 1116976278525526040) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 9150612004428334268512) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 7010510420318724866056) (lf 53332690034767) (lf 53332690034767)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 1035937872303685684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12027628456416746422278) (lf 137998641659924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121000009) (lf 891803990382395414) (lf 8121000009) (lf 8121000009)) (lf 1035911484024225803)) (node (node (lf 11208532131) (lf 8412724203990356328502) (lf 11208532131) (lf 11208532131)) (node (lf 1695947) (lf 138001058660388) (lf 1695947) (lf 1695947)) (lf 2007253) (lf 136347495383051))) (node (node (node (lf 1597587) (lf 1026904284635496472) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 954875279644983372) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 6124985639985762959368) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 7527172396562072010796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819292335) (lf 16845283350) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 882806691161735176) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3441003)) (node (node (lf 101165338624136) (lf 1008926169741606964) (lf 101165338624136) (lf 101165338624136)) (node (lf 5973286981) (lf 134701180551190) (lf 5973286981) (lf 5973286981)) (node (lf 7315742765) (lf 7453250307880231714852) (lf 7315742765) (lf 7315742765)) (lf 9060171828)) (node (node (lf 125905692565637) (lf 1026930672914726970) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679561) (lf 1130507971215212582) (lf 1679561) (lf 1679561)) (lf 1693419988264583256) (lf 1035940073541779532))) (node (node (node (lf 10000375941) (lf 1035911484024504344) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 8265123246295321624660) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189211) (lf 891787497707847688) (lf 52233044189211) (lf 52233044189211)) (lf 3408183)) (node (node (lf 1187857) (lf 8043735273822407524396) (lf 1187857) (lf 1187857)) (node (lf 15235326147) (lf 1130493675550572552) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 14832279693) (lf 8456585268) (lf 14832279693) (lf 14832279693)) (node (lf 58829979623499) (lf 1130494776270176282) (lf 58829979623499) (lf 58829979623499)) (lf 974931) (lf 136347495333899)) (node (node (lf 1035927981061849222) (lf 1035947767908483130) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 134702523875376) (lf 1728707) (lf 1728707)) (lf 16779215068) (lf 119856096428122))) (node (node (node (lf 4899086345) (lf 9150503878454858579992) (lf 4899086345) (lf 4899086345)) (node (lf 34638307680295) (lf 1117009264277127252) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 882780298318970888) (lf 6241869909) (lf 6241869909)) (lf 3260747)) (node (node (lf 5570224147) (lf 9150620983040286703660) (lf 5570224147) (lf 5570224147)) (node (lf 125907840344261) (lf 1130525561388253192) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 6494001592850987663380) (lf 131407143526599) (lf 131407143526599)) (lf 774702708119928856)) (node (node (lf 6375858207) (lf 9150485880549023481910) (lf 6375858207) (lf 6375858207)) (node (lf 12249124504285601153092) (lf 16443179040) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023635) (lf 100064887128118)) (node (node (lf 58827831877675) (lf 7822338331533634011208) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307415701) (lf 134704671424600) (lf 119311307415701) (lf 119311307415701)) (lf 3514795) (lf 1117018060974129252)))) (node (node (node (node (lf 1138821) (lf 774702702281457688) (lf 1138821) (lf 1138821)) (node (lf 96768634470564) (lf 9150611991234194735176) (lf 96768634470564) (lf 96768634470564)) (node (lf 53332287332377) (lf 1130534361910591562) (lf 53332287332377) (lf 53332287332377)) (lf 3195163)) (node (node (lf 9887652990688889487364) (lf 918828887084269612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638576115739) (lf 1035951068054077536) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913288357382577569822) (lf 7969741112153366380552) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440993)) (node (node (lf 48929945346069) (lf 954875276826345524) (lf 48929945346069) (lf 48929945346069)) (node (lf 127007083520195) (lf 1130496974890811412) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030211084363) (lf 8191210137324945391642) (lf 61030211084363) (lf 61030211084363)) (lf 1116976279800709144)) (node (node (lf 11476983971) (lf 1026920777712959542) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 1130511269615927332) (lf 13893198023) (lf 13893198023)) (lf 8121147447) (lf 954873081225707592))) (node (node (node (lf 1409359877) (lf 83571339853848) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 9150566957436944203852) (lf 11879702695) (lf 11879702695)) (node (lf 16711884953) (lf 7305577260705321746440) (lf 16711884953) (lf 16711884953)) (lf 3457325)) (node (node (lf 1433745) (lf 8412616112101741101100) (lf 1433745) (lf 1433745)) (node (lf 12752191664) (lf 138001460928574) (lf 12752191664) (lf 12752191664)) (node (lf 15101321437) (lf 999900281473581064) (lf 15101321437) (lf 15101321437)) (lf 3285391)) (node (node (lf 1269787) (lf 119855223881780) (lf 1269787) (lf 1269787)) (node (lf 110514274869385) (lf 138000520839190) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999)) (lf 116557561364532)) (node (node (lf 125355399856260) (lf 109959619084346) (lf 125355399856260) (lf 125355399856260)) (node (lf 1843401) (lf 1130522264866586662) (lf 1843401) (lf 1843401)) (lf 1121531563521802424) (lf 981901276059746388))) (node (node (node (lf 13221666949) (lf 7527172385566955733016) (lf 13221666949) (lf 13221666949)) (node (lf 11879686289) (lf 981901275455766612) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1071931485487022088) (lf 50033349713947) (lf 50033349713947)) (lf 3440955)) (node (node (lf 2214731785) (lf 9150539918246993887276) (lf 2214731785) (lf 2214731785)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 6778806341) (lf 7231862344203410636812) (lf 6778806341) (lf 6778806341)) (lf 3375485)) (node (node (lf 120956615032972) (lf 981884780365168694) (lf 120956615032972) (lf 120956615032972)) (node (lf 99740291179273090748661770) (lf 1130507970409906202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007667) (lf 100059450884103)) (node (node (lf 2617548809) (lf 1026943867054456890) (lf 2617548809) (lf 2617548809)) (node (lf 46734814781461) (lf 1103490772168654896) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902529086) (lf 1117012563684425818))) (node (node (node (lf 110511187435657) (lf 8412697165899917639704) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437512784544503578662) (lf 8486529214475047567450) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (lf 3375445)) (node (node (lf 1220629) (lf 1026920777309929524) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 137998104789004) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 7305766418486741418004) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 83571943882776)) (node (node (lf 122058542669978) (lf 8265060179407863906358) (lf 122058542669978) (lf 122058542669978)) (node (lf 13758980237) (lf 138001997414432) (lf 13758980237) (lf 13758980237)) (lf 2056371) (lf 116553870163979)) (node (node (lf 90068884532267569981440010) (lf 8043735289215570313288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002017000365523092) (lf 1130512370872401982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765) (lf 1117019160485757030)))) (node (node (node (node (lf 1138823) (lf 8412490000317058220056) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 109959619362888) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 5682227753418909384712) (lf 66526963769417) (lf 66526963769417)) (lf 3211553)) (node (node (lf 13758505101) (lf 94566456131628) (lf 13758505101) (lf 13758505101)) (node (lf 11585104749883086422042) (lf 9150621013826612281444) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321423) (lf 7010528434717234380808) (lf 15101321423) (lf 15101321423)) (lf 3375461)) (node (node (lf 18143619751945) (lf 1117004865827602484) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503843527) (lf 1130507970007253012) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801067) (lf 792724797103849504) (lf 61030076801067) (lf 61030076801067)) (lf 94567328596012)) (node (node (lf 15235113123) (lf 9150620988537844842550) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1103500666968145956) (lf 16040714439) (lf 16040714439)) (lf 16712130791) (lf 1026930675532202056))) (node (node (node (lf 2483134469) (lf 8486322012608304431128) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 9150593979034708475980) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 693629111150755848) (lf 136903762026697) (lf 136903762026697)) (lf 3309873)) (node (node (lf 1695883) (lf 900814491930394668) (lf 1695883) (lf 1695883)) (node (lf 1507504) (lf 1103463281693196296) (lf 1507504) (lf 1507504)) (node (lf 1859683) (lf 7305793433487435923464) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 10404368998033136959498) (lf 1117015860944044084) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14564270277) (lf 138001863180310) (lf 14564270277) (lf 14564270277)) (node (lf 13503516619794991923246) (lf 909828291207708714) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154631229492)) (node (node (lf 3691372583) (lf 112157300195386) (lf 3691372583) (lf 3691372583)) (node (lf 1008919579920498832) (lf 138001058709546) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 1007723) (lf 1117009264881107028))) (node (node (node (lf 188423) (lf 8412616101106624823320) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 9150593983432754987092) (lf 3959873587) (lf 3959873587)) (node (lf 104576584816600607743361050) (lf 7010456377123196321800) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309887)) (node (node (lf 11879456909) (lf 9150566939844758159404) (lf 11879456909) (lf 11879456909)) (node (lf 55531042054213) (lf 1130507969201946632) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370084) (lf 101165002047508) (lf 134155788370084) (lf 134155788370084)) (lf 3473789)) (node (node (lf 2214846487) (lf 1116992771199549494) (lf 2214846487) (lf 2214846487)) (node (lf 120410416439491) (lf 1130522264061280282) (lf 120410416439491) (lf 120410416439491)) (lf 111830139851395718072385586) (lf 954863185889493046)) (node (node (lf 319497) (lf 1035953265466703930) (lf 319497) (lf 319497)) (node (lf 102762974726248130400632852) (lf 1130522265537675312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847) (lf 1035951068658057312))) (node (node (node (lf 900803497552822404) (lf 8486511163792654336024) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015777091751) (lf 1035947768177016922) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 7010501413119470108680) (lf 1810651) (lf 1810651)) (lf 3490133)) (node (node (lf 10268876933) (lf 123151745237044) (lf 10268876933) (lf 10268876933)) (node (lf 8412670172896167502018) (lf 1130500272888872972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720617126) (lf 999883785980035094) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918817895927611416)) (node (node (lf 1297089471455674384) (lf 8486457137089800208438) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 990904631520952460) (lf 138004682096672) (lf 990904631520952460) (lf 990904631520952460)) (lf 9224480056518695862450) (lf 119856096297018)) (node (node (lf 95668988559498) (lf 9150539933640156676168) (lf 95668988559498) (lf 95668988559498)) (node (lf 14967054535) (lf 1130534361105285182) (lf 14967054535) (lf 14967054535)) (lf 3293453) (lf 126452293746699)))) (node (node (node (node (lf 1204363) (lf 918817891967991832) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 8412670172889455689804) (lf 7449485359) (lf 7449485359)) (node (lf 14564368585) (lf 666607513118081032) (lf 14564368585) (lf 14564368585)) (lf 3227943)) (node (node (lf 7527046280383705464964) (lf 819749697295401004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 69823216705567) (lf 1117018060370149476) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 8191120055436793167880) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506533)) (node (node (lf 101715094446217) (lf 1026937269984591924) (lf 101715094446217) (lf 101715094446217)) (node (lf 40136939708425) (lf 1130534358286712852) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 6494001601647080685604) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1026915282369413164)) (node (node (lf 6778363941) (lf 918844280247222330) (lf 6778363941) (lf 6778363941)) (node (lf 15101190345) (lf 1130534359360454692) (lf 15101190345) (lf 15101190345)) (lf 16577781943) (lf 1117002668079775816))) (node (node (node (lf 9463472261) (lf 954846689523875864) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930329) (lf 792708304429301768) (lf 136904298930329) (lf 136904298930329)) (lf 3473717)) (node (node (lf 1433759) (lf 8486421102795223040044) (lf 1433759) (lf 1433759)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 106993846205060452603936802) (lf 8781532959386884407304) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3375481)) (node (node (lf 14698143899) (lf 125352782102580) (lf 14698143899) (lf 14698143899)) (node (lf 972888033719779464) (lf 138003608223766) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407076245678) (lf 8191246189211708604484) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726516)) (node (node (lf 127005875298467) (lf 116555346772026) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698586323) (lf 1130514568553513002) (lf 14698586323) (lf 14698586323)) (lf 893021) (lf 1008926169741606923))) (node (node (node (lf 1368199) (lf 900803496814116888) (lf 1368199) (lf 1368199)) (node (lf 1387172460461703188) (lf 1026937271729553492) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029609626) (lf 738665108095631368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227975)) (node (node (lf 1450129) (lf 9150593961442522431532) (lf 1450129) (lf 1450129)) (node (lf 117111747289283) (lf 1130512367248523272) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927751) (lf 101165002129428) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 4228112411) (lf 8265042165009354391606) (lf 4228112411) (lf 4228112411)) (node (lf 981896882577490058) (lf 137999715434528) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007251) (lf 1035927979182309430)) (node (node (lf 401417) (lf 126450951569466) (lf 401417) (lf 401417)) (node (lf 119311307530437) (lf 134703329247300) (lf 119311307530437) (lf 119311307530437)) (lf 3293443) (lf 1117015862219309152))) (node (node (node (lf 221195) (lf 1026904285038542872) (lf 221195) (lf 221195)) (node (lf 1107986675685277862) (lf 119855224012890) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832804045) (lf 8191093033839028895752) (lf 14832804045) (lf 14832804045)) (lf 3440987)) (node (node (lf 84022336846697872777953286) (lf 954873077803057204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172895966150788) (lf 1130525561656688652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 122052099178518) (lf 843877) (lf 843877)) (lf 1008889888475185176)) (node (node (lf 2885984291) (lf 8412697182392592056374) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1130496975964553252) (lf 7449731147) (lf 7449731147)) (lf 958549) (lf 126453166161978)) (node (node (lf 24741897609229) (lf 9150566955237920948296) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060287918278) (lf 1130522266879852612) (lf 122060287918278) (lf 122060287918278)) (lf 3260687) (lf 136348770959466))))))
set_option maxRecDepth 524288 in
private def p25426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2eb8b4b17b22f4c0728385089a14641a88e07026d184e35786128baf07640fd85d717ca37d457045d7844a02042de837f0a3223540f586270bae17ec05380d3168611345ba400397022d145af8b9b172a039406980029c2308ec1558e0b84ee0ada6fecbc903b22b526f9c23b1bb2083c6f982ab04ee2cca6f9c0251bf200a42de80c102da0d845978b2916422cec59f81fb0a32113446a45e98bd22cb25c7cb8f158e0c7c5c945e996c62ed45a48bc3177e034c10f807f01ca000e1c2844d0005174e2f48e0b010a174c5f5823b1be6083c6ecc18f03ed36f626e830c97d7174c5cf81d11765174e7058beb0bd2082c1068049178a2f6c04082190ba602e40a9816d02d2304c5a08b5b16ee377c02b80d3014e36f45d981d315d201c40848dfa9b7b017c11d81871b7a070a6e6c23b04fd174e5bb8dfd017608ec5d98e1315d2384408480591c1617a41068bdb01a637640b88b410c2a37342e986030201384e70585e91bfa08ec5d9820d03a62f6a708ce0b00922fac0384dfd9c1617a41068bdb04162f140248beb05560adc1428dfd15d2383e02e80709c1b05a40a64e0b8bd237cc2ee4e098d9a183a2eec211042a022411b85dc97d717a405480af0496036410882150bbb06240fb4003826e183c30985d70bba17ec33380a700060d322f4c5e917d5381e30986af0ccd38062e9861502e537ee07280571c013786062837902e2029c6f086149bef0aac11882b6960315bc2b1805f04fe37722f4cde5178a17a402e80bb15d20ab45bb8dfd17b517a62f482ad17b517a66f28bc50bd207ec5cf81fd160237dc5bb8dfb15d237f602a80d31bb208640408dfd02da05a46098b4116b6377c0888e0581ca380e0538e018bfa37fe2ed8607020137f6155827703a62eca6fdc0490b8603540d48071004a047c0a58df982d2371a6fbc0af1bca2f142f4823117b607ec5cf81fd160208ec5d980bf009206a40128dc71bc6074c5748df5823e01c26f7c6090d5e18826f1c5c30295300e30186cb0bd517a65f582ad17b6300c2f481ab173e07345d98de31bdb09dc1554c039bde300a6f1c5e9047608c45d98bdb039a06ac5cf4c038b7a1c6c6f1856d0ac602b40b6816918262d045ad80e5180637b26f9c2ad17d537960448de49be30dbc1ae4dcd81c203946e64d75811635d26f7c5bd0ada158c0b6816918262d6c2268ded981e37ae6c084069bd300fc0384de78dc21a9636986a49bcb08dc0f941ab8356004c0d84de396ee37660ab8b408bd317a46ee8dd89bc31b2c2fc4c0396b6377c03f85c3089a04dc0a6814b0c26011c04f85dd06c6199c1a682bd06ea300a6efc5bd07020df46048d81181d377605c80bb055537666ec82310a8537662f48dd7055605a46ec8ae917d60ab45ed81d303b22ecc45b8b9e9bb710a42004dd9915201c45f585c3023e052a6ebc0ad015e0aaa6e4c05f1b8708ec45bc187038522ae02e80768bd315ac2ad8dc30bd22ba402e88a911560cec26a45e98bd2158c2ad85ad04ee22ce0eb8bb2915b017c11d8187038922ae03b8075024a036c15b48a98ad6156c021804509b117a66e184090b7a16cc2b5855b0532135c26a8dc91bae0cdc6af88ab116e22cc607858b068e173c45386dd05de0ea42f488a9115a1a2c2338489094d375e0288dd70ad6158c1928c091bb235a26e4c56b0ab613542b18dc9116a14144738dd99b7a13c26e4c7230b7a235c47482e705ba37226ebcd6715d1375603082c11b7d374e00a8dd1805206a26e7c0451acd37366e38b5a9b971b742f486cf8d9e17026e4c8c306be0d1c6074dc78b7a371604381429b8736f42b6856b0ac6156c26a84f11b8335a42014dbf8ada158c18c8395080136f613b8bea9b7715b42b184029b73109c2004db78b420a1412c827c85cb161c172847f07d1178e14a864b0c9a17a42f186390c8e09746dac1d104dd36666cc864a9b67161c21085ae832306440c98576812f120c04b45e787ae19dc2d385e70d8d36ae2e08dab0da136c62c58d9a9b5f11942534dad8da618ea6d5c5e30d1a129a6d4c6dd0bd21a2c2534da78b4216aa6d2c583051216ba6d1c18d005536862c985d09b3f129c33886d30d1936762c383bd0846120407c83ea9b3716d42e84d998dbe18e26cbc4810b8d35de12f863d8b8235dc31e4d958af6169a6c9c4750b8d1ae635c85568ce71b14339466f8cde19ee36f867a8b57160c2d545e58bca19241384d918d8a18f26c7c2510492031204bc097029936362b5855d1ab1362e25386c30d8a1a3a6c4c58509a9361e008802705f1361611b81f09b07017406d80709b03022c1c782c906c135fe3308d7d8d5e18226bdc0b7017a00aa6bcc5c10d3635de36286d4831b062c0c685769aeb0e441b04d738b3216aa6b8c399018935be2b28571080116c62c185b09adb036c03a44058ac610021ffc4050ace0ffa6b5cae1089a2b9a6afc08b0586357a6b4c38900c20cb416083189acf017406e8d65867201d26b1c38b093d358602e80dd067201ca6afc36d070e0d626aec58f0836169a6adc56d0abe356624185c69aaf11a42dc83470a4a11442e0867b1aab1b7c3674d53847207ca34cc6d30d31354623d85c69a9f16e4234834708ad35361cf83b10189352e35f8d498dbe1b726a3c5710ace13d4277823d038535162bd858f0b4d0f0e1e083c30055) (q (ReplayFast.packedGroup 6 0x10a4424464b8b7a27244f2856d01d2371c0b58bf5091210144e98123084e0a322edcbdd0ab615ac2b18ba70372277c5b5810b10920a2c4f1850d0a12075c27a89ab13b2387c56b41cd8ba2255447d87830f0207346f18169055608c411f823b0ad6158c03b81b909e2277a0e6ce75169a0ab45a5864b168a06740e685db168e083c11d8dd88c9739d41568b4b1bae370c0268b4703a637d455f45e3890a1224202842913a517462d985d10bc6066473388f08bc721c42e885e30c9605a41558237055a16cc10788f1113e160412a819d1c95192e1568b431d4a375c2de8983133a1d8c2b1856d05562c840b68b590912262c2008429084a20e403c8e8c8bc7174447888710ba216cc12a82950c961b7c31c85e313363a5441c8b331d2e2da22f1c5810ab615ac12e85090332178a438c5d111e22abc2e8855b0ad616cc12a82950c961b7c31c825d033206842f1c4d7131d17462e88bdd1bee05a45a645d194e20ab47538a711bba375c2e881991d4205a40b68b4316422d642f1828d10e2042c0888e1d157d178e2c985bd0ac616cc2b685e294e3174475085930b7a158c2d9856d166a2d3c5388bcb16d622a40b58bf5150a178e14588790bc624ac2448ddb12692a16542828c9153021c2de88a902852a160cc80b9015a05ac5fa88711d3e044470e8ad69153170c012801101d222a40d44a7184820aca454c20d02a101de03b8ba28ff71b4c33e45d19d42164c12b85b31d523aac2c082950c96193c32986df0d8a196c31c86490dca097413781a1039e29c43fd8a9b0ba221e41468bdd15aa375c454807094e316cc6d0855b0ad6135c24285bd0ac615b453884891b722a12755cea11d5225142d98ead1b423aac3704ead8b7a24ac2b1856d090a12246dc89349d53164c2d985e31d513aae369864d1d013aa62ad856b0a12135c49d45e38af6095c2f14ea785563a9611f85429d47045c55e4ea184ae251c2c085b3052a192c36f86390ab615ac4a3825d0332068454ec4d7153921e655285bd14fa158c2b684850912376c5484871890a16f42b1856d111221c42448db910f13a7e0858b6a9d3b12142004e9b84823a6629785428d871b1436146718da619c274bc10b169a39d458a4e958ab6158c21785ae9d271604747c25504bd228e74788a29d230ab45a64e8f91d60a6c44f4e8d82222afa745c25504b93a265f8837f17ed3a160438e849d0f05a41554e8583ea07cc01280bf1b8d3a0e016802f15f6051458b4e8184ae0a6c14a4e7f8222043458346dd8dbe1b746d84e7d969214645aa4d6b9ad62afa73cc5db04820ada739c21904362e822edc1d51ce639e46f185db04ee39c40ef8aca9ce3010472a45db83aa090403b8e731cf208fc71f8de51be616f46ee82ab02da39c45958ba10bb62ec402b82190c6e39361c0837d1c9939c60e180131caa39c273dc4ed080d39e61208077047e05a46fc82ab004a004413b8e55159606a473bc1d916f539d60748df89ce709040ea8077047e170c7358169029603dc08f8e7183b6077c5658ac71cdf061c0d44e678b02399a736cb0b02162ca272ac05d1ca939ae14282aa9cd32dc40ab8b3a9ccf09547254e3f9c7e2c840aa8b249ccb2d8c0ab8b2c9cc709042a14e618b7a2efc6c08bbc9cbf16f41ae8afd06c600b40484e5d8d7a187a72dcb2d161e2b3472cc10d01fd395e0e681d3158d395606e80709c8b18642f6c6bd0bd9389e2de8ae11b022b7a03bc0031c4e176c595807702ae2d82713c07b00fe02045a38ba102d2389a2edc0d316c101de0018b2b00ae174c727821f014e17f42ed86070cbe01dc5b0433584ca381a03bc0571c9e391408481110216044c5658b0d175e01740208077066a0cec5d58ba90576137c1864e459c8a394e02b81009ca304440b84e4f8b7a0dfc1c18e4d975a36045d54e0780ae381a722c0e101ca3912725c25d1b320a52724c6df0c95391e06880cd1be22ad2722cdf9168d390e06082aa95fb16f40458d8106ba0dbc57e4e4181a603445614e3f82ae05745a14e3d8c76097271dcbad09ca301271cc6cd0be135562ab85c11aaa1ad26e5cdcb0ba138de0aa8e35814e0244719c5f90d9617ba718c5c3007e01040a74df1870e37c2717c37f07063012716c5fd014d38ae35e865e82f705ec0fb4df1810a16f46f84e29857e0c32713cdc7046e389601281f69c4708dc0fb4e218b7a0dfc1c185d797a636045e840038006175c15b4e1f865e135270ec0710082010c5854e0d808201c22ebc23b0b8609dc70682aa800708ec02f8003030e175c15b4e1b9c2e029a70cc6bd0c0d385e30386bd0bf938562b585631c270e242774e07814e17f42ed8607020d18de0538601048617862f086369c0b38145ac8165164138160ae8161167d37f628c8b3a9be701fc0408b4886a301240d4400380063842187c6cb0c05000e001823b010a376402f85d30b8615ac2b180ad02a605b40b48351010208946f981c3038a09dc6fe803f00e201d40a580f300560c3c2774df380be2e045948b4516be2e6c069838511aa0424085811116162b1c023807091ab015c70245e98476017c2ebc27703850d4611d805f038609dc5db4003847602146ec820f0ba6170c2de8013004a00a46fc8e11015a03040a9816d013e0d840a583630bd200946fc817b002608ec6ec820f00be02041128df300ae) (ReplayFast.packedGroup 6 0xa7c0cd816b02d2054c0ba85e7050e2224415888703d6039c44f8b3481cf033c444858b109209542c085b30bd6001c00280e701c63a3c32181710cb6186435d86bd0aae1a542848503097d17ae0ba829d84ca20020f5c88916d62abc5ba419b82ea179c143805500c60a7c04382650ade158c2d98dc701c203a43b1888910921c24415888704aa0a744008b07107203fc30485eb0d5e0284720862916ca0ab4454828316be08bc0cd819d1bb207ac5b1483982ca058c6d882950dc21936369864c8bd700bc02a86030d9617ac286806a90030154067815702e203fc2d3ce190c310a762f3829f0ec620ac3848849111216cc59280cf053a2cbc15981d90532399a14ec29f164a021c0ba856f0ac60ab44548283166a2ca41178159053a066c0ce8dd902e22cb42d3861a8ec7371c07487628bcf0a7c0ba856f0ac60adc13e81691152179a3b1ce7f16061d8608b8b248bcf07745c3429f82ea179c5a5829f157e074c5a68b470cfb09dc159429f8cfa0a7c7388b048cfb0a7c58285e7169619f40ef8abe8cfb047c5a645e7853e2c142b1856d0bce017402080db00ea01c40908333080518ae2b1856d1d39179e55f8e91053e2c140ba856f0ac60a0c0ee8b45009a061c12681a88b4f1abc31481ea853f03bc6f14267831e08d40fb41cd968e074c5a541758b8619f40a581cd05320acc33e82670ec60a7c0b58dc7004a274c0ba8b0d115207445854175853e05ac6e380e10b7a0734133867d0b4e179c400876102b2042c07f86030d9618540ba84a11ac50a7e0e682670cfa169c2f3880105320ac42b1856d0c562c74559810b053e20e4538864b824a1002315c5bd1306267414c85630ada172c244898b080219142148b1f0216192a2f3c801133a0a6431585e710f1227e59f85cb0c8a2d0243cc29911520aca315c29905662ca4478819d049a227a2efc62b00161a1c2ef480185320acc3b1829b100221e459585d112f22ca243cc801153a05ac59f80ad16060a6c2e1815112ca021c14c82b30562156c2b58049041a027c542828b10f206c426a82e70a1a285a542c76315092a76400829905661d8c6e3802513a62cac4548964950b192c0388ea292cb0744594480185360a64159876304d620046e3802512ca274e11781c292cb251c454896516f5228e2e086c10da61b42400c16b04d60a6c4008299056205644518b0d0f02042c0718889024a2b2c06781711bfe1862451c29b05320acc15887630ab615ac2e88947049a228c0ce8e6d1736222414588790a122a722d3c1cd04ce1d8c14c85a705360acc592826b16c217445af8979928e25960ce824d11d521c60ef8b2e8ecb158c2b684068b4f19f40e682670ec60a642e182b105662aa45838b25053e2b0c06d85a700e218ee01f81508b4f2c1c2e1855b0ada0a2c092899b07d62dcc4bc83d308222db419c8964853f038c0e682990562099c4ce829f053a1d943b0867d0b66018c086883901fe0a2c094860911e2266c20486af04aa162c2d386290d821b4c31d864d04ba0a5c0cd819d03d519f60e682670ec60a6433e8087028a03a46e380bf018205ac438864b080a274c542811100d22dd4553899d155f172c3228b76954f1d8c2b1856d053609ac50b8b61080e0c4c0e44a8585320acc55a8a7104d62b2c2e88dd9158e2b3410981ff114529c65738299133a172c3228ae893a726fc4c785630ada2cfc55e8069080e274c14d85cb12ca2d04189853e93a70cc450b49bf937e2c9408e8abc937f04540898ac2931f2cf45b9811115c921c614c82b10ac615b4401c12308011e062b1856d080119f60e682990566073414c867d0f022afc13388710ec7200c14d876290e307740eb8b450ba22d1a3c0c11f056119f613381cd05322c84325867d157e0174020807101b60aca33ec1111685192e41c829b1111101605680b91c19099e2028267164119162a082b284cf10144f281cd0532099c0748dc70bcf0acc0b58b3f0b9609ce2a08b4084cf10142e1855b0ada099c1f584211b3a0a345994267880a2c0c4aa89e50b2607344df827304ce2ccc47d80f110920a2c4f185e7081210441e9812913560ce459b45e7954e2cf42d381250d822af436981cf1c7909ce4df8405160609cc47d45e38626101a139c405154e25544f2859304a603c41398b331092191414586df13c61afc2f385a6880b25544f285930b7a27240e682990b6615b420282b1051623ec4f185811b3a26fc1dd84670bce169c36086d30cfa178c22945e7881a10444e983af1355176e2bd83bb082a119c2f345d1845e22da202c955109207341358781053210145a6828d16860acc089811116ae2afc21580db00f1101642487810b7a27244f2856d0ba203a46e380ad02d60ac4202828d0856109c4d5807913a601a42448ae68ba317444248781161a2c5414682b3160e08bc089811103862c6c55c8013085635b22e8c8fb1092170c2ad856d01de03c44df83eb084210f614682b0839b17440e68b35169e2f743258b17087a3a7c424443d8b7a1e0c5ee864b162e21c40a180110f02170c2ad856d087a2fcc1f589bf07a62fb40a8812901aa359221ec5bd0f062f743258b1710e2050c01289550f0227244f2843d13a612245fa849f0186070c2ed443d887e10f44f1850d135521c62de89c913ca15b40b58bf516d61224085840513a6))) (q (ReplayFast.packedGroup 6 0x2e8474281f703f200a41b08bad0106044458b869502e2200430d85eb0d5e2c342fa814503d7023c579403382d605a414e803303fe07ac1c286451bbd07fe2de85630ada02040418deb177d07ae14e816b02d2054c02a81ff17722d8c06781eb0ba2029a0f5c29d018202fc2b1856d045607ac5e245d184e60a745b181110bd907fe139816902a60154542899d0ba204445b58a9d044600b405385f90d9617bc04781f903fe2c845af499d950a0294139816902a601544ce80011d0603fc1118e1a950b018c0678e4101922a145b2499d80c626745598169133a2c1c0a980550bda029a583c22304322f2a4cec16b02d2054c06080bf00aa158c2b6899d150a17b40538223044a07ac5fb45ed814a09cc0a980550bda17f254ecaef028a2c1a542c12f00ca033c5778df1150a2dc24cec12f00ca054c02a80c9153a07e40f281ff014e17e43658615133a2c860c385e703512a7606480a504e6054c02a808f0be617b635e8607020900ce14e827302d605a40a9805517ea2dd45e180cf0102088c01980a70bf21b2c30a8a9c80670a740b58bc3010209cc5ba8111018202cc2de8b1d181a36041b08c0705860e0c6008c1300660c7c6f88aff0a8217b40fe8bd8963b030405f837b06fe301c6098b1b89da14fa052c0a502d609940eb8bb1160607745cd45f18a323032052c27303ae054c06080bf016616f4052869516c2044458b8b0517423a140fb81f9005206241b08b7b175a020c58d86cd0be2023c579820903b22e8a58dc61702e12c160eb88b702d22e9c34a812f00ca054c02a80810446029c2fe86bd0cbe2c145d685191766077c2a08ba2962f00b40178af3028a2c32582c1d7116e030405980550b7a36041b08bab05720b0c183831f175122de2de8e4c814b09cc06080bf016616f414e88b7014a0df41c283811bbe398429f84ed180a2dbc1ae8afd02220db42a0802d17f62f4419481fd0bd92aa61158bc4916f077445b4a858a322aa245bc8b70cbe1af42fe826502d2054c02a8b03160a2e2c5af80810446033c05348b784ca02fc05c8a8503ba22dc06080b300aa018c2de8b951b020d845c982b905862e3c1834b05853a2c0c5bf4a85853a09940978065150a146458181dd16fd2c0e05f80b9116d2a1613280bf017201540e181c9030e13747148a8503ba2e7a542c4ed03ba2e4a438c4dd038909ce438816b167e2a140b48b3503ae2cac14e8b2d04462c94067815300aa020405386010d0e1ac405f80b903ba2ca40c381c509ba09cc2e585389567033c7208b64955f0e146ef4aa98a822dda553cb711b022dba54ec1531ca114ce29986af0c3605c2542c5bd06fa0e0459d8d81167129c65e5826b165d26760a9817116bd14ce1108181010217fc31080a7037a1374299853f1bbe304a4c7c2311d0d262e072815d01020a4413581350d763864308497992f22d6a103c189040d25e61488bc492cb0d845e94951835606bc47cc1890421227e1168ba08413021410481f2900738cc05347618092082c0c481a88d2b033c5b045eb81c62caa2f4cbb505222f2a14ec08904cd081e044820703e906c628685030a12075c0ee81df03620a746f145d1821a1d8214ec1b10b46015414e85d1174a2e8c5958b0d055a00bc0868ba70bd22d822e8c05f0bd62e1c2e88bc88bd7017c14681090bd62e046e182b28bd7017c02a85d1055a2ca45858b8b16be00bc2f4c163019e01ac7228170853b04bc03280870ab615ac2f58267053a2ca45c084d7170e2c2c5bf8285021a211412685e88bd715bc2b18ba517460ab4141429d8bce17ac0d4829d041a19f45e4429d810e099c2f385eb0352094612682108363168c2ad85bd0ade15ac2b181b1010e04bc73a814501d201940a180b902d60ac414e8283050a099c12885e70bd603f401581af05c61352128c55b0ad62ca426b8b5f16fe084c12881110bd3079c40b429d8ac615b4401828c836306c414e8b8117922e8c2d2c1870bd10a761568b4d174a2e1c5b48b331602370c0728111053906c62b7856303620abc5d28b8704fa1a520d8c56f0ac606c41328283056609342d24879937e263a2d2c5a5168a2ca45af883981ca201608888008b4b0134737425183562114594811116bd06c607785a30af6156c2de856b0b660a3409182b30362017c2e889d3045e2d1459484d717322e2c0108029031e07242d28b7f052225444ec89dd11f218a413482611b1e0d84321816f172a196c24285190dca17320d8c2b30ab615ac5a38b7b174e0134128824d035206c4010818909aa2e8414888050ad6158c4d4854109e120162e182e7013e0532384c291026917b602a80c9011e01ac2f685f28d77039407f469580be174232bc1d7174518a629d8e148bef371c07481508bd715bc2b18025030e37e414145e78b8612fe026804902a1121e29d8e12833708b40fb406582ea019414f8063050a039e2b78563024e39d413e406580aa0a7c043817504ca16f42b78563033602fc060815302d205ac1418dd901ce019425f8a7f100a179c0888b35167e2cb411182a30cae1a1c300861d014e121c0bb45e780aa021c5b58b7516c6088c15186570d0e18042fb80a706fa0e0472f8b70897f05a40b580c1017e158c2b684bf16d62dd42e581eb16ed12fe0b4816b018202fc2b1856d02222cd459f85cb168207ae73d853e81cf) (q (ReplayFast.packedGroup 6 0x174c0198001053a37cc0a98055014e17ec3668663000a16f43058b371b022ccc00380e506a62cea599cb690066000414e8df302a6015405385fd0d7a181c5994b3783062f8a305c001053a2eda246c5fb0d9a198c3078df302a6030405685bd027204dc003848d05222fbc5fb8d8106a62fc2246c5ff0d5e1a142fd86cd0cc62ee45de8e6116c62f0c5e2834d0b960d8c24684a1094a2f0419883b68be3172c2f8416f967e113459d4005830600040a980c1017e16f40b7816d1552001458e85eb1b022c6c74482910e1209b4305470996820dfc59d426d80aa09b22f5c16d030600cc000829d1be6054c02a8b6f16721c2407281110bd52c7614e8bbd163614ca554caa9044608945f78b1b17ed2aa614e8bb9177a2c6c554400582de05b40c1803300020a746f98153018202fc02a85bd014e17ec366860f0c4e1c246c08b1b155a2c7409a800501ca07bc6fe8b40963b05bc55685fd0d7a181c0b6815302660a4459b8b6a955b17e4365861500020a74556470996722ef45f780e50e11182e3058b768a6739841bf8bc4869f2aa45d4416f830602940198001053a37cc0a9805505420c240b7834f0ba6089405385f90d9618542998b3f1ca22dd2299c001053a060c150803302de0d3c2e98225014a0c246f981530b7a113458e8d8116e214cc59d4b1d830600cc000829d1be6054c5b78b390a67044446a434f814a0004019816f055a060c06080bf16362f8a184c5bd0a822abc6038b1d16410a86730844d1785060e0198001053a37cc0a9805506960d3c0c18b5b16922e0411280a683070a841a58001053a16f40c18309139221c40b68bb917ee2e6428c8bf08613060c150815300aa0c240b6853304da2cd2184c34f069600cc000829d1be6054c02a816f0ba60c240538225173e0394596418385420d3c1a5803300020a746f9815300aa2e6c0c180a7177621c20c1c2a1014a00cc000829d1be6054c2fd86cd0c1e04dc072818316692e6e150834f069600cc000829d1be6054c02a81331736029c5cf8bbb82da2ea65dc822517ed2e7e000829d0066054c06080b300aa16f40b785d3044a2d8c5968bc3089a2cf45df860906c21abc15c82c30cc20c1c18f8bba97370a840a985fd0d7a181c184816d0a662cde59e8b34861317e43658615014a00cc0a9816f055a2da4728834f0002030405f80b9016616f459f844d16760d8418482c3166d2e660198001053a37cc1a7815300aa0a841a58bf71772089405380c1017e02e405985bd06c20c241618bec96672cf45994b8f8b96123a5c0c34f0696000401980c1017e02e405985bd16e60d8418482c316a12dee1b1835c967b01540888100854300cc000829d1be60d3c0a9805506962aa405385f90d9618541508aad967a2d8a150c34b155a2dcc148803300020a746f9834f02a6015455480a70bfe1abc32a8303017e02e42b5856309de072413282a096e7000414e803316b301945abce7d16b50d4e28c8352967b000414e81531ca22cb2554c22315512ab66f88aac96531214438c3030ec90c262fe86bd0cbe0ae40148055063e21c41844aad806625962e1814c8d2b09940e1434f8696000414e803302a601541c18b5b178a174c5fb829116ee09b45a0434b8a8202920f6c361177d06161568be883070ab459940a5800200cc0a980c1017e01540ef8b4b014a2f2c0b6800316ca2cbc5ec853f1636044407284dd17a20c941c081011afe0c2a052c00103be00cc06080bf0b8602947108bdb16362f441bd8ab317a50296000829d03be2ed4111803316960a445568df302a6030405f80550b7a16cc05385fb0d9a183c3138663014a2f446c08bd300122c6c5ed851913ca27240f781ed069e1724224844f030a060c2968d548013088c1488007001204ec1a581ee814b00cc000829d1be6077c5da822302a6015405385fd0d7a197c06080b30b7a0c94052830905720afc4b240a5818202fc26e84df014909b6088869484d309b41348d54964336046064b1783de001409a46bb82221aea586ce2f18120dec6074b058bf2029a579cdf117e12ace6f8814c954f03442a08b64953b16f41be838117e226766c08bee907320e4114822b174d20e65d9822717ed1ade10381cf1689188e28c89c8800300040eb8b2a8c1716f41bf8383154d17d628c8bb88a6705b45b541b78da61adc2ab41b58c461a1c30581068003075c5b0899d000206d41568ba4836b267400081df174500060b680cf0066054c06080b300aa16f429985f51072186430d86bd0d5e176430385ff0002074c0db81b516962f6403f80e5014e002c1be82b912c90006088815300aa000408048398222033c0a981708beb05b41568be90bea073c5c345f580662d3403f8111019e054c06080b300aa081c5db81711bf6088430d80a70d5e0df41c085f51cbe2f92299c16d0222033c0198153018202fc02a81d3107201940e78b4b168a081c2998b48933b075c4ce4a85849a0aca4cecba7133a2bcc0198b470222054c05f80b300aa1a541488ba103ee08240c48e77174526760198b4700fe04440678153017e02cc02a81710d2a186c14886af174217d40f9880183f2174234ac0e500fe17b609a85eb9bfe18422e8c02d011d09ce26e853e83ff2f141038b9e814b14fc5ed403382a6030405f80b30b7a05ac0eb8273014a00cc5d88b61160a) (ReplayFast.packedGroup 6 0x15405385fd0d7a181c288868780aa2eac59580e507ee040408a8bae8a2308ac02a80a70bfa1af430382990a220fdc0e9810580aa29c45eb8b2f022a0412305c22b02be2a7403f8055014e17f435e865f000216f415f860b17461a1c061849f060e0c8c3c6c4b1175d1a1e04481f7031239da305c2bf00aa029c2fe86bd0cbe182a018c089045a081c10481f303f200c22e8c39503d7037c062403180fe015405385f90d9617bc2e88031039e07aa2e8c5f90d9617bc03f85d115e11806115807f02be18021a2c08f03062f14044826717662d04072826b100a2dda134c38b0962127a0ffcbc50112099c5d981cf03fd060e0af807f00aa0e64343829d047a2c6c5de8269068a197c35e85fd0306029a343c001073215040998af284d309a40198bbc84d30c0c1bd8268843b08741138ba28c032e840f78b2c826708e409943458b7a00041cc849f00aa0d1415f830d060e1374191853f0472177e2588bc0868b0c0c134c033177d07be072826b1c0d023e047826903de1a1c0168bf5030b18040c2402d868a01fc0af802c868b03241a2402d982608942de8d81180e0e0c0458055014e17e436585ef0bbe2f646f88387005a2bfa2efc5bd1b0220046098c070706089402a80a70bfa1af432f85df1826301c1c1805517621394185468784d207bc5e1808b04ce2ec43c68686900316f46c08c07063e357c600478d800208b422541ef84d207bc0678b748f17137c4ef46b189ca277a104c22d041107be0478269181a07bc5fa86b1030b2ec40c280028d6309a4300c1850d0d07be047826918260dfc03f805502be08ac05385fb0d9a183c31381ef053a2f0c28c8291162d07be047826918260dfc03f815f00aa08ac05385fb0d9a189c5d8860117861464148818103dd18061348bb1011e304c1bf807f02be015411580a70c021a1e0e98bd88c1713941864601811217e436585ef04d201fc116820903e6200457f402d83fa00b22efc0010a2f08bc225402d96f600b2288c1d317a1112e04585bd070e037c553836084d316f41348d810ec9111e2e98bf6854b0e1c1b0402d805a024a134c44d0bbe09a45f8823b04622a72134c44d0c022efc2ef8217011e303c558844708962abc0b0807f00aa16cc14885cb13ca144428b860b045e2f4c06880a70bfe1abc32a82a504d205ba305c08f089a303c2e58601177e0a445d6860b04d605ba305c2990ade158c14189588c03023c557807f02c2177c10b8055089a08b45e980d1016a099c5d68c0f046e2fc42e584e10a73029c30086870d6214e22efc08f089a303c557816100fe000402a85df177e0894556878b17e20aac1328afb014e17f435e86070c151e2e5df82910b961e343c580c501be0a82556c08f089a303c2ef8bbf044a2abc0b0807f00aa2ab40538afb819e2dc2556c08f089a177c5df8161000201542fe86bd0c0e2ab45f882ab04ca182a556c6010d0e1ac46078225155e172c1c48c05181e137c29c45df889a177a305c16f0d762dc22efc08904ce07dc5d68189039e2e520f6c08b072616f40f6408f811e15040ef8bd8811f182c06180b5089a023c2de8aad1b020d741b683a9074e177c192832917f52bde06880c915ed2bce5da81d317412ab611e8233153b2f4c2f5c1d31759177e4d7848913490c266c782ad160107b61b0801d03d909b62a0826c826702240fb801b02650a8614c82b283db16f404582a106b904ce04481f303ee03140c485de8263001c183408f8266023c09880bb047e17ac5fa4131967e00040988bf5055609944028b7482630a442f58bc30036005c0fb408f826201fc02a81ed0c16085c119823f04720c245dc8a9d1796032401681fd1006023a305c38d000216f4305808b06ba0d841d68aa7803a0312305c541089a09b60ef8bd283f707ec73c41ed889a16f4148826d0036005c00e80bb017a07dc0f645eb80020a445e18089047207cc0fb8189071a17aa150c3ad018909b62268001052209b41508089047207cc0fb8189091a30141c485eb818a15042efc0d904291236044823903ee00a42de839306c109b614883810606113403f80550b7a0e340198bbf16c609b4045835d019e00b41b18e37030708740c14033871a15ac2b1808904ce08e4002c4f50a7d0006019800501a203240008b4b15da37c42a08b7286a32c6c2a08bd0868b37c457f430997ea2bec2268af284db2f0c57a844d1be22efa0c1c5411769000600280d1019e2d9400080a1855a2da2000c005019e03245778df116e2000414e8b6303062ddc28c85bd16d6028414882bd13922db41a28375136d028600280cf01922bbc6f88b7100020a745b1818316ee14640688b65014200cc6f98b6b05222c94072826d16be061c106835084db0154018817f0bbe07ba0c1c005019e2a9a002c0010066030405f85bd030600145a98d8116362dca052c2910275001600281830066000414e8df302a6030405f80550b7a02940b68aa9061217ac6c0848d0c16183c36685fb014e1c247448291139a2724136853516ed182e09b813901ca0a4459a448d817e0304000818302da2aa4019829d1be6054c02a8533155a029a1a5c00906a50c2605f80c10002029458d85ea814b000414e8309069602fc06081831552174c11280a5055a2eda184c34b000202940c18309000a00cc14e8df302a60154053848d055a)))) (q (q (ReplayFast.packedGroup 6 0x7fa03bc077011f0ab40eb8ba480ef002400085bd00ee037c1a283790a823a24047899c868b01dc03f805516d605542a08839014e17f435e8b350c0e2cda0bcc5bd011217d43e3408f888e2e9c2de856b0ac60c0c27284f90f821f1453b89c7018a08b45dc824703ce234a03bc009000216f42b7856302be01dc1bc808f093e1504250817904da36041fb82830e120d14727826b130a14d44c1434580c62a746088603137e38045bb426d825e170c5598b0c82f316f41bc8001093e0024097830307062c34045835d0896357c25883a5045a09b44bc89a2811f0de42de8541155e304c1c1837f16422c0203bc15f00fe0154047838b0a8220e405385fd0d7a197c303807704521a1c047838b02be01fc02a80010a8220e405385f90d9618542de849f0942018c0f784b1164a21e40bc40778b7a000424f8055153a12c41a2807682f709340f9408f801200042de808f0a8205ec5d88bb30b96037c4e687d10fa60314148889e82f7057c03f8055011e150441c80a70bfe1abc34280090b7a187c6c0860b02f60a444e485f1139905ee030800102f6057c0048b8e8c3f002400085bd0ad6158c27c8b0115de13943e089c714f60a442e5817b95fe2f0a047c38d107205ec1c4808e82f7057c03f8055014e17fc3578685001215ac2b1830309f22bf40af807f00aa029c2fe86bd0c3e030c05b80090b7a182c27289c714f60a4414d85cb178605ec0de460b82be01fc02a80a70bf61b3430780090c152d7e32e8b2f8d9a198a58dc089045a031258bc08b06b904c6098813a960316f46038c090b9627343e88291177a2bfe116808903e6093e12780c495fb2ec45c78bb295df17ec366860f02be002403f860b83fe08ce1488138811f00242de8c07175630242e589cd05222ef410381cf172501de181830706160ae415f878d1c76303a004c001011e002403b80c7019e03440648b6b16ca2bbc1188085055a0e2c1194077800201dc3058e1115fd182e03b80010c1604bc2e180df162e184203bc12f163614bc57e8b01043e38fc03b8b2f03a63882597c07f00aa029c2fe86bd0c0e074c5b28b2f166f039459e4b0195fa0004305812f0b8608c406f82ad16022cce0628b17810a053257ecb1b0a5e2bf400485bd17de2c5c6c08e889637023c3058009088e150457f81b1888e08fc29f8001055616f424f80630ad6158c25883b5056e369c27a8e6b00c221e406281b10e1d2bfe04780090c1616f4000849f0942018c57f8b6b137e055459a80e5167a38043014b1790722bf4047800900fe01545f783f7166a2fcc072815d022a380a57fc4b117e52bf6181808f0002182c5584af1825e38fa558c5bd093e2ab62b1856d0962100a553c231089508a61c183030b7a000424f805504520ae415f878d1c762004185478d8b7a1806045836084672c040624229870616f4000849f00aa0c1c186832309ca1e3210fc21f04522e8a004c08f000215bc2b182990012031c06780d101922d942f6829115de0214300838b0c222bf45b88b6f16c201841198283164a2ddc538c26b13bf14644aa46018012033c0648aef010a03445b285ed0522031c000860b0c2237c4300461180be08bc0624601860615ac2b1800509f22dc45bb8b610a321ac22f6cb6304122bba002c56b0ac60012018c60f0c4e1802004c03100110d0e11e81ec84db0c8c18f8bfe8063022c2de808f07220d7409785c306de0532004c0310522057c047807f00aa00241368343180a0fdc59d8c0b01ca04542f645338c0e1af43088134869308f458d4343811e00c400485bd00020de424f829106860d241d489b6846715ac2b182330a7e174427a426d86060dec1368b0c801300c4111815f011e01fc02a80a70bf617f436686bd0c1e189c30380090a6618046028b3b01ca0fdc0808115181514ce0048031044601fc0af8055014e17f435e8607011e14cc54e89df047a2c6c53881df17a12a7602a8c0916820fdc0728101022a3042538c22f04820d424efc08f0062088c03f815f00aa029c2fe86bd0c0e075c34341ef82be01fc0f74533872a0e6460440098062088c03f815f00aa029c2fe86bd0cbe17ec36686270c1e0a4404780010b7a0024300860b093e2004299830690030c8c2588c0a8a67183c299460b8716023a299c07f0a651806148822302be01fc28c8b168a67001c09a40098c022004018822300fe057c02a80a70bfa1af432f85fb0d9a189c307808f000216f4004860b018608f4299849e8c03180454e8031044601fc0af8055014e17f435e865f0bf61b34313860f00120c9418346018c0208bc305880184da303a305c031044601fc0af8055014e17f435e865f0bf61b34313860f011e00240c146018606023c2b585630c02303c1cc800584660012300c031044601fc0af8055014e17f435e865f0bf61b34313860f011e00042de80090716060c24f82330a670c1c2588345864630420c1c00100aa16f41c5849f060e0c3419184dd0a7e12c46084031806204bc2e18ab28063023c0008183068a00c41c18b0d06fe14cc030808904ce393c0e98bd3045a1742018c3450456057c047807f00aa029c2fe86bd0cbe181c018829d177e14442efcbbd165a03941fb8101022a2f02288c29d057e0e2c00080550b7a127c18383230bbd00c61a2822b02be023c30080310c16023c0af822b00fe) (q (ReplayFast.packedGroup 6 0x2d020c2cbd3176a14645ed406780ce0aca0c1c0c50b8603640a840d1819e03445b2410382b22d0a051c007039902861cb840680cf001c03280010b7a15040338b4f088e021c0a18027014214641528bf08143019c050822d1771019e2a0800100ce040c14e822f018e028a081c067000e00042de81830206022c6c0836116a6009c0a141038306150441c8067000e019400080550b7a06140438143018e0384074822d116607ac28c8bad16762c640c0826b021a040c30486af0c4213840de41eb977e2cb40b185bd010e00040a180e901c2001c032805501060dfc28c8ba1161e2cb4086826b01fe182435785ff014e033c5b14185800e00045a9813100c22bfa0c1c0670b7a0004438849f06062ab2063c5c30b7a031a098c00716b1019e00380650002030c033829d030604c40c24183818602f42a0829d014616f405b8001028600940e2856b0ac60c0c2774139965a20145b140a3800e01940008b5b089639f2033c0070716030c05b8065000216f403381850146050c01281f70263060c28c844b07123012051c38916a5019e06180010896001c03385411072030c05b8065000216f42b785630272050c141802501c203a40fb80a3019e04c40f58b768263158c2b5830309f22f0c09981308273001c0328b5b168e1adc73e40a386f2001c03280550146020405385fd0d7a181c0f68519175a2cec09c8b1883db01545a08b1f02722eca051c379018602dc02a806301462e84596808304d6029c70b8e5a82f31464596413984d63962099cbc509ca2e82098cbc517422cb42e5826b133103261138ba0818f021c0a1801901d2031406b81508143001c00085bd169e2ee404380a08147001c00085bd16aa2efc050ce250285019e0b18167167d00265df82071729001e00380cf01a22d940048007019e0282004c00701a2033c5b2807f0012001c05180c90262031c2238001026608bc02f81790466112c5f883530cca1af432f82bf00aa019c18340c781920a440008009000e031c09985bd0eee18441c4838b0ec904ce09981d7174d04ce0648009000e033c2de8291139204cc6c0813903d714645b84139826222ca099c5bd0012032414881310ad6158c27c89c7026216f400489c9139a14c45d9856f0ac606e4141894e8193001c06880c915ee2ed404282670cad032600380c9019e17b2098c00701a2031c00480010b7a0e342a0813115ee2f2c04282910ee6031411e8656805b382432e4007800e00b409c81eb0ba6000c09981d383a6393a0f5c139005a001c000852f047e0aac0f68e0b05320de40d881eb03a622dc5d841eb97a60df45ec4139800e0aca099ce2117b504c60998bb4805b077c016410580fe04e2016c007005a04140018656820b00b4003838d047e04141a88656820b000411f838d0a7e0aac2b58563060613d413b8bc8805b001c004807f00aa2f2c0af821d17b608ac05385fb0bfa17fc36686bd0d5e183c31386630c0e1a140168bd104da041414e834b176904165e58bdb02be00245d18105171e2f62016c0071796057c03f8055043a2f6c11580a70bfa1af432f85fb0d9a198c00480010b7a087c14e8bb5026207ac191802d04d22f5a10fcbdb043e0e2c114421d800e2f2c0af838d043a0a7411e8351176a0c94098421d800e0e345e5815f001201fc0008055043a029c2fd86cd0c1e04cc2f4813884db16f42eb410587ee041210fc3030ac615ac27c85bd17962e8c5ed8bd90b96139453d413180fe01540038b07014e17f435e865f0bf61b3430781e3001217a409841eb979607fc5ed40a59072087c5f540779ce608845d14007801200042de824100ee017c14e822f000e0de40f58b1d06a2029422380df018a1f4c29a87c6814b2abc00480010b7a0294148826d0eee17420f5c22f0606112c2a08b0c800f2bc403b822f053a017c09780010b86001c0f582ab04ca0d1406f8b32868b01fc02a8183030a089405385fd0d7a181c1c4838283d7001c03b822f053a017c120800900fe000402a834506a22aa405385fd0d7a181c0bc83a503d60d720bcc44701be112c0bc80c483d716f40f5435d8b7a2f145dc85cb01be1f4c062434587160e340c18185046607fc052423387122fba0ffc5bd0522172c4e64185871a0e24604418387122ef2003c0010606001c0c1854116522ac40c24183800e060c594838b0309060e18185630ada0d72003c077045e0a74004807f000201542de82330a820d3c05385fb0bfa1b3435e86630cbe14440ff8007005a127c28b834510020afc1a9818283ff01fc02a8077053a08bc1198541069e029c02f8009000216f40ff81eb85221ddc0f5423380ee0a7403f805504660e341a780a70bbe0e2c5fa45df8bf61b34331838d00ee0a741c5802c846701dc117829d001201fc0008055071a0d3c05385fb0d9a198c11985119772111c225835317e105e60bc8bf0874b08bc14e805f001200042de80a5153a145c1d2829113921ddc28c85d118090e9602a85de814b16f46038bc31826360414886231819001e2fe86bd0cbe17ec36686630c1e01dc14e800900fe000402a802d0a2e0c1c1a28007014900b6004807f18262f0c016835318190e0e59c86bb16dd0d4e15f835286bb0e6420343458bfa1af432f829d0a222efa119c07f00aa029c2fd86cd0c1e002411981ff8bfe1abc3428009171e) (ReplayFast.packedGroup 6 0x34c05385fd0d7a197c11e805f01ce061c6de81c481cf2d2c0ed8b4480cb00c4001829d0a82001a018c2b300060a7402f80010ab615ac2b1822f00ca15040188ad717e22ee4223851901ce2fbc27781c509be004c0c38d671716135c5f684d1152900c62a08065000608bc14e805f0002156c2b5856300622b845df8c0f0522039c60284ef038a137c00981871ace2e5426b8bfd09a2275a018c54100ca000c117805f0ad6158c2b6803101b6039c27781c5002601d4080c33d0805039e1c580db0b860ccc03a800f007e01142e8837709320eda064c313080500c614e834f045e017c000855b0ad62ba4566837f0a320a4401886cd0d5a032456f853709ba07146b4818715b6135456384d113b103261bf84df0a6d0196000806515ae036c064887117dd0196001854100ca170c158814d01b608bc02f856b0ac600fc6f48075050a0ccc27781c8818f0e5c1a440a38112354a03bc0451ac100160028dba8013000472b8aca800b0ccc03a40038566000c05980bf02a600145a78b55168e020c02c82270a82001c5ad8207041207cc0fb837f168a2bb40fc8013006e002403380cb168500260008abf06ca359c5a840058012000c00280ad019100262b785630a8201dc5d68283167609ac0048c0f0ad6158c148895912aa14c4278895280ef170c07380030ade158c1418541000a02b405c80c700ed023e02c898a80cb00042e18ae91ad62b9c0ff80e7159900260e88008800b000c002800115ae170c5ee814b023e1012002c56300060304002856b09f202fc059856f00ca2eb46078e3b0145019600180c1000a158c2e1856f0506040407385630ad613e4032808f17562e8414885190f1504062b1856b09f2170c5d98b41181209ac271895312f2039e104814c81470a0c59d826b12a60a440bd8bbe811f09ac047829116590196032829113bd01de0008acd052201da001c003011208b40fb801b0146034606f83890189028e0018089045a07dc00d87650127037c1c580c480cf200c04940038006019c0818b4e80cf057c0ae8b34800737cc0008541000e019c051800315ae036c064c00115ae0184063c3331c6201d2001c56f0ac60a0c0018291018e2eb459d8c0f00b20604072826b12b2255429881b50379031e148856f0ac60a0c00185bd018e03244e481790a3209ac5d940c9852201dc06380c907ee03445d98b2b175e00c402b80e50d9a1814080811316c1034606d806100b209ac5a0870900621b342fd80a7164a0ccc0658075007e2baa064c44d02de09ac5d840c785221d3c4aa817901ca14cc08340a38ac600042b680a315ae017406d8bdd1c6201c409284028147158c2a0856b09f2019c003856f05060a440518bad1676303c71d826b12a5028e0338541000e0a442b7856305061d9403b838b01b601742de85630ada127c2018429084a01e2047c26b16722d040bc86b080ef00045658abd14e22ba2033c541000e15bc2b18283000600045668bb9177e2e845968bc500ba036c135837f00ca07bc1998b6301962bd401f807480cb2f1455585bd0ad6158c2d98bbd09f204cc4a9898113322654147844f0892172428a850f1aa9001e5ab829e8007000c1118221174d000e0648bb880030004033807700ca08ec1558265000e000c71f80d10722031a001c00700ca019c0008002800f019c032800104760aac13b82b7011e019c032800104760aac132829d018e001c06883990ba5023e03381ed00cb019c00085bd00ca022c0518143004e0d84061839105560994068406580ce00042de80a3010e050c0128e230146019c04785d3000f01dc00380651cca1464734408f80ce000404782990a5e08fc155826501a20e640d840d18b7a021c000814301c201dc068880502ca2dd2068cb2502b62cfa03bc067000201dc06880e70262000e1a180028263019c03b80d101ce000411d82ab04ca0a7404585bd0262050c0e680c701c20e4c09c82250ba504c6000807700ce03440e980e681a3019c0008aa701a1039e03b808b000216f404780a30286009c1b080c306f20e4c05281ea80ef019c0038065000216f403b829d04760aac13280e715f6060c043814301a203842a081390a32174a073c06700ee000411d82ab04ee0a7410b82b70b7a04c404380010286038403382ab04ca001c03280630ec6039c09c81e903ca0934408413180ce0004003806502622d2410c81e903ca2d2c10e8309049a1c5a10ec5630ada0e64050421780ce01dc000823b055609dc10b82b7039b16f4043800102860384012806704760aac132829d00be01540638763027202c41bc80811bc2029c0e68b24842f019c03b81ed8002074e11d82ab04ee001c5a6407780ce15bc2b18077030603440c2c98f055a09fa0c1c0cf000e2d0a03bc067000216f42b785630306085c1558265030a021c0a1827f004a038415681f700ee04e20c2c067000e2d1c10d8e911695060e03380010b7a028c0438143004a388c0f6808f00ce001c03281830ba6074c0c2418383da0de42de80a3010e00040a1801900ce39d411f818283db001c032808f00ce028c0f58237047e06142e98af30a3217aa0f5c5bd010e00040a180e1004a019c02a82ab03ee09943b181390102029c2fc85fd0d961af430a860702e203fc59240a38146023e0478066839b01542fe86bd0c0e1a5407f417982f2))) (q (q (ReplayFast.packedGroup 6 0xba4347c3bd040d1a1e1d787f70b161e6c3438d948d130d3c1f484d6858b15c414f8d8900a20b1417c46878c46102420887b508f21a161de82688c4f1b0432686268cef0bbc10e462381de1d043be86230cdb193c335cd911d2519a62d0827c8c4701fc04086228ccb0e0c334466385a207fa32fc2e91b11196e262802a8cb3122422a465780fe020c22b83bb0cfe195633983d68ca7162c6ca464b8d1a1a3c33886498d860f5c2a38d948c871314261802a8c770f14133462780fe0204313424f848e093a22bc46708ad18c62048d948c5f03e4134462b87d20d3a2a2c35b0a8a3652313c77d0c471d04310c255052d187e04180810c21186e4518d948c2312ec26b44578776115a307c2371d0d182e00881a8812f120c04b8b328c1311d41144607809a06ba301c60702ba180a303c60719ea0594687460782c6057c0b38cf68c0705840af8d0a861f0c3c2f745ff8b0a06ba2fec47d02a1126e24d83c5044d13ae1e284710922089a273c33d00f10b3627384eb0aed0b2e16682cb0aed0b1e16382f88bf70e2411245f981fa17d6240814c8be30ef40ff45ed8c7a09822e4c0db008217222f5c0c3076d17a623f85c6812708c40b680928bb305b42ec45df883e0b961de82e48bb308fc6b845d784aa0a4a2eac3091b320a4a2e9c33b1155174601481ae8b9f0e241db45cd85820be22d3c02905f5129625281730b4e394a2e4c11f1c1d17061a486388b6735e426845af85ce16b66c68d888a2f386428b455781b20dd404f453785820bf229ace191ca50b1e16382c50aed0a062d0828284f709ec2b48280820f0394083453382c22352290c5b51b950d4e04183528a3f0df4714451d80c236fa28dc5831ae500160ab800481a30184068451782ae2cf228ac5bb1ccd14462dd8e808a1f00046b544db809a06a2035c5b51b41015602a806a89b316dc29044d78b6e147a26ac5b70a39134e2db851a88ab16e422a44518b721142268c57d09a504d603f8134826f01fc09b413b80fe04ea186c05b06190c2e02d830a837b01640de410780ae041a07fc05701fd0d36041834c812301f404842618b02098212fc58104bd098e2c0826287b315fc1ec43dd8afe0f721edc57f07b50f5e2bf83d684bb160412e44618b6a1732149c5bb0525115e2dc845688a716e422942978b760a5a14ac5bb05290f562bf83d488bf16d42e740c78b06031a22ec6c50d71116e3628648889f1b1434d43518da60d42005c6bd0015112e3658b04888f196c32944058cb6190a1f8c65b0c610fbe349869087db1a4c33b43eb8d2619b21f4c6b30d510e96359866a87271acc34e43498dbe0d221c1c6df0d450d8632c868886bf1abc342435d8d5e186a1a2c6cd06890d6e36d85c086b31b642e043518da217021a7c6d70b810d2e36a85c086931ad42ab400b8bb2002a1a2c5d500150d0e11b81f68647035401f8e0e8633017c4e943098b023a2a183c5991b650a960448d848547022c1ac409f810a027a14fc58509ad070e02f81c2851f022c1ad426d81160d7a0e5c05f0395071e02f81c6838b017c0e241c980be07220fbc08903ed07c604481f083e702240f941f5811207d2134c58707d5099e2de845c846716f422f42298b7a1182113c5bd08b50896030831880e70174039407980ba01e210fc58509b508762c284d8842f161c1f842078b0e0fb20ffc58707d107be2c383ee80eb017403a41ed8b0616b20f5c5830b5d00e61a08038833702240cd41e98002389a0f2c5970b55074e0008ae8839b000457341b580022b920d8c00115c106160008ade8307000456d417b80022b420bcc001159905c60008aca82df0004563415980022b0a0a9c0011579050e0008ab88273000455a413380022afa098c00115ad040e31f80e78d6618ba063c42b1ae5029e24f83c508c100e6001856f0ac6061401c896500060ab411882ab00ca00fc0b68ddd1bae01d419e8780807300e42b1856f04fd01c60218d8280730ab4001c003056500de30a8170800b038c08580fe80070014001803717ba000456b800700be036c038822f024a019c3158bf4806f0ac4002805f000604bc2b1856d007205d44e98013004a371c056816b006e192c0384037800a0a7401b4039800a08bc01c80db0006001c02f8071024a158c2b68067080100e6002822f053a017c001800115c22b342a08ae900ce2b9c2e5851906fe088c0008abd00ae2b0c0ac8083050a00e444480a70216032c55c81451569019e043816b012500e62ff86af0caa17ec36685d50446000455e8057158605640418265010e16f415185cb15ce05ac2e8814311522b7c07080e9158e0afc55c817f0072002a032c00115a900de0008ae1159a14642a08ae8800b000c0028bf100022b5c00380db00ba170c03880370412054408f8bdc806f04bc2b78563050605d45dc85190a82111a002c0030ade158c14180050561001e0208064800b001c06d8037023e049400280658b8618ea002c05d000900de06d805d0b8601c46f4804102a100c602b80591655001e0978175010e00042de8acb15c22b0c55e8059044e020c0ac826b0a822ba41bf8519159a3a141038209045a07dc0fc8ac7156a0094065803700ce371c1a3816b130a172c573400380060a740188b55000e031c5a9837b057e019414e8df3169e2d0c0ac80c716a6016c5a482231696) (ReplayFast.packedGroup 6 0x1740858c4093bf1b8c02e8c648dc71b8c088811719ad1b8e66f810d19f5116e21586e308b5276600c800d01f91b8e05e80b9093e160c2de80bd0156364c1db445b8842116c37181090032003407e81d713af01746268c6d021630d2371c10900be017400c800d1922342408680fd19d9116e21787150e221ba414386eb04a6164c4eb806b0dc21b8c6d6845b1b6a09724ebc29b0ddd274e24182f8939b260438149c983aa31ca4e3cc6103aa318a4dfc1d703be345a4d1c6e906121bba4cec4770b8d265661481d719cd263e4388e929317367c1ea498180c2017c4a7c4c109e9234e23b8150914700fc06a80728ba701142e9489f9af6089241bc3970449201605880af0a7d116622c8dc4832306440e1413b889a04ea083c15d020d1f8e23a835509351f4e06a80748f8f10943848d4c87070e0c31c47a3906e13ec41a4779877a16842bb43d9808222aa180c2d706020f642a8855509a2254c12f43018cea19e41c9840506011dde2a38549113d1abe1e282270d5e101a1e7c551079e13423b8c14d0296011c04f476d898236221f5c3eb0d3d1146232848908a11dae04e82108eb70b74176802a8eb316043d0475189821c6e18984f48e2f094400b47138b2e07b20a7cd9104b9005e00b871b0f1215ec3a887170f461f143bc876d029e1b041a885b70f05053e23584650ee220e43bb40178f8a005c39587350116022438d8723029e20e43e787570f5a1c4c3ff475788fe25e22cac595097a35520a7c0170e361f7c0a787b90e461ffc406872f88d615fc38ec25705361e0238dc72b0e2b16640f645b1885616c2376c47704650c1e05a80210385053e00b872b0ed61f140a7875908ee1f4a0a7c3070e2a1d5c3ad80b7015207ac2d886ed0856053c373c483076d053e2bf84650fc616ec0428087029e03bc34d88b2812f109c2d840178e6a1b9c04b87c50eb617d400b471383ce0d1c69b465587da0f5204bc6e70e6a025c2fac48112f1025e2fa84a1002f095c2bd85bb016e02d40598017010a021c0a68149012e118c23b80ef0caa097c202835b0a5a1cba2fac4a10af616ec04280870fc617d43e3875708d60d641f6814d029211dc07788a28beb021404385f48dcf1c5437387128e3310b420047138e32163c3e2871b0e391b9e38a8085010e1b9c24088048dcf1204373857b010a021c3e2814f0e3a03bc6ae87130d8236b4749480581f2053a395c8d3100a1cac128894e92f3161c2e3496584be256620286c91b29253e38a858f0f8a253c38e87190e3711ac2068d950d8219c40428087029a052423b80ef11521c6a4aac43103fd254e1c9863e91ab094c12f472b91a6201439587510f8a1de43b6894f0d8223543b8494f810a021c240814f01f20a3246ac6710f4615ec235840d06a2021404385b90a9a1ddc1eb8477116f03bc0a7476d9a8a1434204840d0eda140c3b8877f0f530ef43d2c59d01911e8e29387828c4f11e4313472b91a61cac40247a18c7a0c2239ec6c11b5a0c2239bc19d033e1cf239ac0b50166022c15580028c9311ac2bd840d06b20d2c1f686488e5f149c3d4472b816e02d40598017010a021c14687c50292053404b80ef01f2118c23b86551d26190420283ed0e561e943d088a90f451cae2dd857b116d19562dd857b0e6e1cac39787350a5a1952469c28b0bf122de296835a9167103c454c3bb07ad228e1eb83bb0eb120e6045808708e620e2402c789100a228c128872291470214010808703f2136c0a4480590061c8c402848308ee1eb43e7808b01121d243ff819d03ce0d1c693489f87ae222612f8871880a19e22fcc085003e003c04385f9029120e61df8228900b0214043814c9007021404482129003003c01081a88fef0fa432847f1801e00840d7462b8c561352128c085011209423c0c5bb0f0117962f286e28fc7149c3b347d98912114a3e9c08b010e1f461e282288f4b1e9420687a08f8f1d5c206875a8f8b0214043847d0299117622e86e28f87093415b4655881a0eec32a834a8f831a6c1ea41eb8b3210bc0f547b5846a063c0e2479b845e1df23c5c04b013d1e0629381e70d9e39241494195832a065c2bb477d830e07123b2c08306fa112a3b1c59108bd1d3e02180728dbb1b7435f474189761342384c06107fd1c1e02680fc826b057407281348dbf0eec6ab46db8476070a36cc4c70b3e15da357c38f0d5d1b5e23584a70d1a19c418e83dc8dab107421282f88da7035c04f46d1853635146a58d9a8d9b120c04e8150846308c415546cb81260ada362c1b91a551b0e33986e28d7b11f425a46bb88f2171a35cc47903fd1a8e2cd81ec8c47188c35146b79b120b441ea46b38ae23622311c6b30f86188c3f886bb0fb21adc20484650c461fc432b842f0d721c1a35dc6230fe21acc3e18409087e10cc38387b508ce195c35cc0f10e811ade21087b48d6b0efc0ff46b388ee16f431187f10d63160c2e346af85920892356c09d04290c06130855309a10bde17b801506011aa606c809e86e3012c1b882c305f11a8e311851b0fe11a76129840504b91a6e1f683588d2b0e941b4469388e60efc13446238c4614243f1461f8a46187a313c3bd083a09a2311c6270c451a1e17781ee8c47188c3cd87f70b161a1c3ec84171b2918c62d084068c471fdc2c586310d0e1f6431187f70b16365420687b50d23)) (q (ReplayFast.packedGroup 6 0xdb4655837b057e3194005c03500fa038c0ab8091019617cc2f78e190016112c0dd80fe83e30c7c077831b017a02ac00e800d03e111ee05e80ab06ea0edc23d85c695d30c940b94ae782ae038c729453582ca394a28bc01d001a0db46af869305f107c61db862705f1073e2408aea82e707c40b9806100be075c68c417382e6055c0f8806100be075c683417383e205cc0eb81ce895f0ca45fc41cf817a02ac18d83b703e2018418f805f039e33441ba83291a5d073e030805f1a0e038c05e80ab076e0d8c01780910a2e17ca0b9c1f1063e05cc30c811700c2017c0e78d0701c614d20e7c06100ba06140e784af159711f42e344af80c2003400d85ff172105ce25081f1063e045c067817283e3018402e8185063e2b742578cc303e2276625985c683e301740308c47063e31a40ab80e30216394c302831b017a02ac1db83631c7201740308c4718d2038c02f8c8b01de02ec029801b0d9a17a460d837506de32dc660803b057a25e40f88c9a92f302040c083448bd300d4048c0cb012112be18d84af079a0074006806100ba0f4c65b82f9090617a407781508bd30c6c00e800d06ea0be2257c05d00c2311c087840901de04a437c84810d0911ee00e800d08f211ea18fc06100ba12bc18f85e915ce2b2c4bc8c2f00ba01840c2812307ca27624bcc05f00ba0c746168c8902460754650854113b22ba4210897895e311fc575c3bd03dd2b9e2f4831f00c201745668ca895c3018402f859d09e9088610d82209597017400c800d0b0e2b8455b4221844232522f4c3290bd12abe24181ee8dab167420345e980c20c7c192805f03ae34ba280c5010a0e1c143b68702863f12bc18f831b003a003405e80ab0daa0eda18fc5e9095e00640068ae7063e2b2c192805d06c60e0402f8053184e0db461882bf09c6147c32e8b2f069a11142268aaf18412b6e03085710aca101a565c5e9095e2bac02e8061159630ba4e9c40504c517a618d85e915da017403285c68bd30c6c00e800d095e0f8c4e944af863e121438443f986520cac69e431f87f20c9418f83f900c2017c56d832b07f111ee23d82f887f30fe42f4831f0e120c6c030805f00ba00740068af1095e0c841938c47191631a465b811305f22bd42a084f3198e138457b4af580ba018402f8c8b03aa2bd257bc0f90e0912be57b84af00ba2b8c2e346b9877a1ae257ac06100ba2bd257bc0611b752bd6651832119492bce02e8ad702f52bc61d483f895db007400685870b0a0bf218fc3f90bd2018402e831f096232bc6628123063a2bb465e41fb83f605e2577c019001a161c07e4ad7817a017c02e801d0f1a2ab601c81b09153119c454431f87f217a4556841d063e01842588ad71a752ab61fc85e909622ab24acc9591d252bb61f389d895d70f9c56b4ae787ce2b8609180fc955b0c6c259841d155a34e456bc12313b12ab6000801d001a2afc17e43f987f22ab2566c31d194d2b0e18d8ab3817a02ac1db45e98bd20fe402e8061185e33cc1958cf109622ab622d87db0a022ab22f4c3250bd2116c36bc599084e16aa2f4c05d00be309c61a83f90bd21b5c3ed84e3155b141c3eb87d5957a1f5236bc05d085204a22f4c32100ba30cc258805d155a30ca1fcc05d09422b0c22d86d70bd230d46198aad00ba30cc02f8c27186a0184617831b003a003421183f9063a138c61682fd13022b9a556c31b017a02ac1db836300ba110c23f8687077a07bc1b68c3100ba017c6138061185e2acc2718acd0fdd17a636b84a1155a116c561831b00c201742f48add1952330c091844307cb0f942e346d78942116c56180bd0172018402f805d0812105c2058ae10f6e1fbc1ff8a71093e168434987690bd206e464545e986422b5c56186d70bd125e6297806100be137c279850d0fdd17a618d8aad08b617a422183e5155a25e2574c31d197d17a618d80bd0156017400c8ae318fa0edc2f487068daf2ba4561831b08b602f4055805f00ba048c6668c8f076e0c74271836319760db46648ab30fde1b5c56682ef0f652ba618d805d158632b402f8c85003a003418e84e3194e0f9c17e8abd15cf1b5c3d949cd8e1a365428085890e0a141c4e64ad79586116c18d8321063a074456b4ae589820a7a56bc05f00ba323c6428ab519112b3628085070fc12b1e2b8856508052b0e5668ac3158e2b5a570c41708161edc56fc59d14e12b1e030831b08b60cac194832515be2b8455a81231a7e34341fc811113022b1a570c0611a8616744ef4adf80c22b7a56bcacd15860c6c030832506560ca456b8adf9a3a116c0308ab51a352b5e194831b08b6018456f8ab5024634340888ad695bf0cac030805f15b7075c6994ad78e1a2b562808704959b0c945664ad19b5a098a559c2bf06f602f405c84dd093e1114559830c959b0184565c05f03ae33aa563c70d09ef141c38144f389ee15942794ac3864a018402f81d71a592afe2c285c68d0f0ef423f8686957b16744c04ab98b16118255ac12307ce110a559cb5f06992ac67048136955f02e400c8dc4955b02f405c805d0b7a127c0e64aab8d8236b412e46e380ba1b8a290c4650a412aa62cd828703d92a9e07883dc952b2a5438445c18b82097254ec95304b92a562cc89df817a02e403089df093d116e22d851a94ef1664538c061077a100a4efc3c508051b8e37189df1856) (ReplayFast.packedGroup 6 0x7ba34ec5810d392cee1c38b16918f231c23288c891c323846f385908d3f14ac1a846558caa1a7a1ebc0f107ad2ce6233846b14d52cde37085918a6216442304b3587761f02493c46708d6249a514c46708de11ac5144b3381e21dda597c5690ae613ba1eec88907b92cb6009831896571034499465b843e0a7c179865a92a7254c13147c18afe1f02555caab1a892ca62d0840087d70da41f584d0964b094c12e49d393a60d6a590c34f07d2238251ec52316410c1601480150609238625e853109a5223e2938525111d1a7634e835a91832384295852911812386470852d14792c86293852511790c1616782c306092c7e4a98260963b1a7c350840507da2c741304779881a1dde3bb8778963b15541ed4b198a4a148c51f4b0f879e0f52586c387051d2c1e320840507da0d6c2a683da960b160430d469b8d360f721c7c2c9071e0a3a580c58b0b222a5a555c25315552b465688d9495ff0e7430046638812198a3cec00b0f392bf62bd85810e892bee06e80748c4304bc3104af7804e005407e4af584a60982579c0f104bd176e07885da8c23148c30843fd8b320ff2576c3ed0d3d065e0cb8189053d2bae1e4802a85cf0b9c3b647799b2a1b046d686710ef12ba62608ade95c31a6c1ed4adf8b2e13ba568cad10d8111461dd845095af0eec22b866f07a92b562b8840695a701440d74acd802a06ba561c5590b8d2af600d80bb03ed29de125821493b318846cc83088dbb1b746ca44d9897a14c426c48d5880a23524e6c57b0afe2492344c5b70d11268e00587289303102c2068a0e92f30b5c32b495587ba21c413148b380161e3a3e9c33109e51de61eb855504bd1d062da858b0c351c0e205840d12151bfe2da85b7128d1bde206840f10591b4619a85c6894b164c368415b82b6129218fc523063d1b1e02c897887f30c941fc416188ce22ca09dc16102751a362c387788cb3119432c435386f60d4a28fc05b0a3d1a1e23c895480a7189c02946578a461d02306c4670cad001602b80048a03035c15b448d80fe16f40418b551b022d4c0408b49053a2d1c2468b5b0ad6158c2804335803602ec0fb80190172371c6f9805d02a604cc0728061030a00742de80bd0c0206c41bd8af300be05c410d815d0006390419a82aa8be715ec6ae40eb82d603aa2f8c42114ed17be01f87d283d70a2c0f54535883e17c228bc07f01021882280c4e509f2188a27ec1a3040513de0c381c2895b10b41ff44ab845e0722251c025002206ba245c187038d11662ba827e80ab300c02a43df87320d860b6849e863f0b643a041f18b4209fa0b9ca6105b22902075c0eb08b105961df826681ff132401540e38b3a13ba048c22f038900d637f8061081a1c341ff848508b5002e0b9800b006a0c9402e8321189500d60b98325006a0c6c05e80ab076e0c7c04880ef0197120c0a84091801605cc02e81530636024418e8c44806b05cc192805d0016054c55d89d880172ba401a831f02e6002c08580fe801700d4065800b063e0c6c07181f10886116c0b2848515b507c607781ce837712040f7416595c21c146c484fd0e05038e065800b01c6109c38640e3819600d4280407d88ce0eec1ea4035801605cc18f807d006a043418d80e307c6059457685c681c7007400682fd157a038a0b2c05d02b1038e02f805d01c6138c63040e38f6603c439f40358016038c21080350016038c2d4807d05a2032c20480610df2109c37f845b08d6121420383b907aa19c434684ac81c7032c18d801d001a1c3407182fd02ca260456a416581961c3400e800d0636038c17e8517001610246ca86c11b5a15940f8829e81c7032c03e800b08120c7c071806107be06ec37f89cd0d821b1c32683ef095612b424281650a6a119420386050b4238243758711026e1444377407d8196002c18f80ef0636042c03e84a106c2110c386848b0d0e13da245c07d09422b0a1b0c07d09420c7c085831b05a2032c0058409006a018400e800d0b52116c24284a308422b6c20382fd0df20a7c1dc83d50cf210140f8c199134501f618f810b0196002c37f8427063e042c06586ff0636055c168800b0812038c0b9801d001a1c340dd82fd0df2394c30683610a2e07c46ca838109161b0423383bb00f9145e2c4858d13021c120f8c0cb00160c7c085870d081205cc030805f1b2a1afc6a4871108c214bc27984df0e0906ee18f80ef0c4d032e01a800b0376145c0f8831b15da032c1b985c68a2f0c6c00581bb06da032a259c55f0ab2101a182c1a9043906ee0b98ae903760c1223dc48306ed0c1602f805d063a32240ea8ca083e302ec05c8e6b000506ee574800b02e60c6c05e80ab037612cc37341bb80ba06ec56b85c683770c7456c40ff80ba0c7463340cb817a02ac00e800d076e10d417c409195da11ea03ec67107a9002e0b983250015014e03083ff017a02e4349849e8017002c190817280170c7c071817301de0c6c02e807d18d604a40ab800b060a0dec3828e5319922b7c30285170df238e465d82d300761bdc048836f1839002e03e805d063e03bc6358ae300be323c0da8173063602f40558053063a32ec28b847b1992307415f800b06c617f41db407d80ba0c7c0858c6a806b0c7c07786e302e6017401a8ae9159900d618f805d15d2310402f8c8515a601940b9831b00a611ec60c81f106c6))))) (q (q (q (ReplayFast.packedGroup 6 0x83c7318d69006502963e18501013d02862c2808f0902171c2f780a1014a050c2f785850902171c0ac84a10ec205e404082ad0b4a05ec0b88e731c8201640c08627028a03e41468e3f04ca0a9c73181770c32185472e844b037a0de4139414380921f0c15b81a9030e37c455640a18b0a023c24085c70b7a17bc03280a5055a05ec0ac8e41028604cc05081b51cc6054c43c83df01ca056c0e64143809215b4240814517fa07bc0d482ef012a2f8a050c5bd0ac615b4240814b07ce398c3b68bf107be0282052c5850902171c6f88002811f023c0528483043e012c5eb4137849a083c070c3430565029657285ef010a16142e3856b066a01940b7821d06e2000c156817b02b23904070814b026605540a980e5028612840bb86170c3a38242f081370a1e051c0fc8095041e090c2ec87b50149051e6f281fa8287158c2b68ab51baa100a070c371000637e45fe8d87013a07d40fd408f8bde1614047847d159603841e5408f809217bc04780e109060be40148143035103862998556811f1d842f785850eda03840a381450b8e15b42b1806502f2023c2218707004e1474201408f8b7a158c2b6813302120a14091848b02a605c40478b9b080205b409840e18bde03842418bf9028702541268be281c31d8402485850b8e16f40c1806502f2050c01d8bff035207e404e824d167605ec00181b10432169415e8171029639046fc824301c21b1c3194bff82962ff601480250b7a37146fc80c117f71e340014bf980921aa24e6c58113992fde0ce8d2497eb0ea43544bf393be1c225f8c23f0a7d08961ca8224957303cc07643cb8ad63622133c31d1985050623b83cb0282099c55c822884cf11dc5e28267051e05046bd4bef827e099a5f6c95b12be10344b34be397c6150a299c371009602142c2809d012a082c10685c705f2361c2a183350362000c0bc8df902f60b0404185d9173204cc7208219030a054c0e6810906f614ca5f5c59d08052fa61df8bc497cb0674184461b8af6266430d4bdd84b22f722abc04b0aad2f8e1c683b697bb096c0154bdb87160eda5ecc23d03892f5e17c84c3053d289e235846d144d0d9e2928366832f065c0fb43c98b420f2412d857697a312041e1802b01ea09a24fccbd717a227e2140c3df05012f5e50c8a6708162a4a5e8c411081a28225e5c48102a12f266e28148978b11dc11347d78a061f5a151cb630d6211dc1514bc3812a05325e0c09504212efe43a8413140117062c785c0977b21cc234886689a712ec26943ab85b20eaa5ddc47d0d612ee65dc846708d228925dcca4d08de28ba1d5c2d713d90e6e1d5839b01892cde2408268960b0d4459b46dd84a61b745824b1f83462c7c32b4bb7891210f25bacb751bd52ed66c782b68dbb102436e8268968315f45a04a3588d228d236ec0ef16b103fe26380fe8d9320ac6ce8922887b1afc6a48db1053210f2331c58b0db917060d1852b0afa17041dc81a30b1e094c12e863f080a0e4c36484d10cc6365254eca9d0cad2ece20f86848c130f143044bb18a56148c4744baf891221ca5d6c87107b5170612985c095e7094c5794bab825e052a5d4c4210d09225e0d08896974f12e40db4ba58b3210842d54ba388d603c44e94ba188d6231a1f8c4bb09a9080e10183f10d4128f62358465149127be235846513dd246e23584651235230651e88c0973f16dc2bf8d79063d2e6e2008403072a127a34ac6950d012e660a58b95829a2e4e02380fc971f08f40c84b8b84a622221eec0f107b92e066c4805103512dee06083b696ef104c48147418af61d025bac391162d2dce169840b1b3e01f25b7c67f0ce601f2444c0f1111205825b6c4770d612dae3ad8d8896d301446e882f896cb061c27a4b6389061ac2487c46d08d6243a5adc5b50b6e2a9256dc3c50aed2ae61c8828e93cf13044f34a7f81e2058238dc59d0e3528a611e81c293cf0c4c07146758a5e121455c43d59452279a1b3c3bb068e102c16983d506ce0e961d286749447362c6ca48cd944614b429288cc9447288c29388b8911f223c5ad8892948b0eec6a74a1d802600a417c49e793ce11b42328a1a93cf28742348a4691bb279c23689f08a9316dc53f45458a8a101412e854f0a92186a3ecc3bb0fb122ee46e85250a4e22ea46eca350a5a237204dc483002a026c1798a4493f3296420b89f894db11ac2338a6c92872b6c14f458d8b1a250a59ac4670a4e2cd2381c703121624dc20589248e072d8c381841711fd2d8e48184111239049e2f7812696c3002c37a4ad788ce2b5a5afc465149926662c5858f0b1a26625adc52d12292d662c08d768a8b1b242a24aff88da11944b64a4595fe0dda475c2c3051d231647585250a4e2312475c8eb0a5a29125abcd9d10bd11866d4846096ab106c20b8d9d10b52d4e5a985250a4e230a5a9c8e90a5a290a21cc48101f210e410b4b51833a097253fc5b50b7229fa45bc08d116d2d3e0ce8b24960b163c5824b358b722cd2525c46b08ca292a136c2c304d90ff61de83fc945b11b42328a2c8d3b14ac34e4b4183462d025a6c42103c90ff621083fc96972d2c2348465146d2d2e536846d145d1a760d1869c9693167c2648576968f29cc2328a86968b261c232897e968715ec30d4b4186962cfe6c8844f04c22cfc268495392a6195a59fc2d101de07ba59ec051009a) (q (ReplayFast.packedGroup 6 0x25022bcc76909fe142428587a70b060e9c3d58941148206842948583128215e45ad87a113c11eae2ac855f01911e9e0778583121603c442e85c50f4d1e6629e85428ee710243b480ef0b0a160c2c3877306361044205832b150e17f42f783a905ee2b623b9c4090ed203bc2c285590b06157c3b9893d141e03c4440840308120ccc094477388121da407785c50b0a10543cc877310ae1e9e0a885ef02511dce28183130ee51e6620485590abe100a3b9c5850b06161c1d785f28ed316142ac85830b0e157c3b98a5d0a0614343b484028ee715642c185870abe13fc284850b14c203244fb47698b0a161c4f9831314b51d8e2cf82828bcb101c200841f106d0a5e12a81e7052d12ae2f284ab0a85175612a85d48b4f004c2d347258e4a1a123aec47f05de07fa3aac20f0a011d160c386068e7f168420147398b0e16f423985c6878712041e1403f807e25b2393cbfb0586000a392c04f03fd1c2614d825705251ba62bf8581104107de11c81f6886710cc2d544df8dd234c426f8d348dd3138c2708d408d8b06740cf893c8c6b18d4477819d113918d60d0819f11190d761ae86348d6b33142268cc08c5f0e1c475429584ae0a5202ac055100a30a2273c0dd09cd08d60218d89035d063e0c782350385010602080fc8be72a0c52d840d152d179611e81c882ab055446185030a12143445f88bd114e1626189859d09821db42c48ae482ab2e9406381548b130bb473784f482ab229c282850b117e055445e44c7898e0c5427a445d88ba366a272c5bd16d90f0e1e181fe856b0aa415a41658b26179403540cf96322a6c2948a4280ab045c0888cd4805f11cc0b24005819e00140178054887b275c21e8ce30222336a21ec10d022e33fa05dc4810c5d014e12a8294803b166405d801d0e8a16642d0876904a61e4c40485b5017a02e43ce841f0bbe1c2402987ab093e03bc23686b505d21f9c2948b58803b02ec2cc859d0b42159c3c980bd017210f4005801d0fea1d743cc85b5083e177c38487a7093e11b435a847305d21f8429486dc803b159c2d0859d0b3202ec21e800b0b1213943a98253003a17cc578847f01de07fc20489648be702ec2728ab2803b13942cc85f3003a003401982fa8be7002c17784fb0f29139605e80b9083e1c2424f84730ab21b4221ec793017a02e43a5873f087a108c384849f0d6a268c17484fb0e7110f639286e90be6268c20f8709090a10f205dc0bd017202ec38487d7093d02ee2ce85a10b321b143f787450f6e0064006879d085a1c3407e80f10ed2202405d80b900c2017c3c282ab1d260a6c31c8ce919de352427287628d8b16742d08599017602e402f87550e4a1d2c39f89a3085a0aac393829b051a1b123aac7930812168400587730ea61d54216846b16661baa3b9c58908121e4c6ca86c10016166457e859d0b42094c3d987d70ee616e43ed842d0f1e00cc1dd8ba70f291f6e3608671176e1eec53f87108ee716242048d950d8236b400587af0f2210b437d80f11d261dca3ebc559066a26723d9c4091b2a1b046d6800b0f661e642168af30e091f5620f8a70885710ac38447938faa1f6c00580c70f251f563ea87d694ef09342a14a39849a3a623eac5090fa928de2cf86c70ae60a0a513c2e90ed927a60858ae688f7027423d44d38a46134a1f8c52307e1185623886148bef16d42fb46b588e61ad22cac5b70b291a7e2be869e8d3715fc34d49e5808201ca4dbc48900d526ce04a8a769363011445543f9810a022c1bb426787f2099c65d427984f215da4c1c3170a76038a076c5670ad203b24b6c0d5013d0b8e26182e31b1123765eb821e900b045c0858c3e84fb15cc2b2827c8f6b0eec1ed476191ba11ac23789e88d8f167c27a41a5898a069414f46778a7a07da319c151029a03a4383461d8ad6171a30cc0c1162e000a30bcab502a1091e1098215048e07da228cb6f08a108060f382008c2b124431d460b9b222f921c1c1e717ca07f61c184d4827305ec0fe81388bef16ec2db89e48bc317844e18469136517ae2968527136d1786232846d136114ce2998a5708da2892299c46b08de28da28eca2714b211bc51c415b8116056a280c17b0006051c0b7422d845a07ca182c5c70bee0532119c0a704650a3e182828e8797079c14941558eda2da457240f7900a150a019c0330b0a03dc23e8acb029a05440aa8e75150903de01980f70a0212040aa41fd9bca39e40fe817882ab16142e3856b03020f2c10e40f7806616140aa80f70b8e0f2c280c24d0bba0aca26dc179089706240fa43cb829a05445fe84da831715cc0c58b8081ef055401980f7049a0694070821086e302bc2f542bd82d2371207bc48302aa086415e870701ee06a401484c505f2362215ec47709060554019814904323714139c0ad16f50866012860a83f7162c32986bf1a923a6422f4155806616140aa85c70ad608740c0c335029a05440438bfd01d239d4027800302b70b0c01541558066056c5728805090611dc14f821f17c6130c6c3824905f2055429f415b8066120c23b829f043e150c2618d8701be0edc17c81558182013c5e440a5814a3384619811119b1050e1268214814b0284625811719f90286085810d18d5023e4b68525130500ce2f78585011e12042e3856b0b7a0284572821d0cee012c59d8003014a05bc156817b028e) (ReplayFast.packedGroup 6 0x7c22bbc47708fa0f7a1c8c57304b609645b542c387220b0a17ec0250052287432d82fc8a3f0a141584047829a011c0a5451989aa1fdc14944df8a122842064c42d01911256517852d11ad08a624a822883eb00a40fa412182420f62258c0431155123e69181d718fd11361788aae85870b0c300436f870e0dbc58b43d387a61da2220c24d055d108e1de875c87fb108c34243fb8aca197a1fcc63d169d0fd60f3870887030b440cc865686f71424544435f94da2d7c52b4353803a2fca1a6c0d70092356404f430786de1aa400a8b0c854b0a946e28477060d06f60de8def020d0cfe5968074861b0db4317430b8cda014a183c09502a10afe40b82bb8a5a218a144c529102904761de85e482370fec1fa8576822b045408d811d19a509ae24e822884672f74334422988ee2fba111c02903260a7c17f41e197ce0f4458941018ab2157c199810083972b8c1e88ab6835b17140a8415d82ba075c0e88c7482bb34840ee8c84826b26fc4e34125831606aa053c0a700f504160828d1103ae317a082c1dd03a2318205bc49f01660312053c12509cd02264ca813503aa309a03dc07b020a029a03dc1db03ba0744641401f8d8601f200bc0db00f1003e2fc825102ba005c142801f001e022401081a915ca02dc3f687430efe067403d401f8a06007a0b1c32d1b11057600f85090bf2003c0448021035e1f94128871f0e6e1dec00b81e7050a349209dc2e90d661a1a05bc01f0a12140c38f8ae50e41022e1d78032803f007c2fc402d85d214d200fcd9d003e1f14016808b010e04ec05b84850dd902de00f87ff005a1f1409d80b308ea0572059c5bd016e02cc0458087046505763ef880d0b6a1ee4235857f0f5a14940ae8313160a1fca0aec0a90b9d04ee3ff87df101a1ee42bf87cf09120eec09d8d570f5904ee3dc83bb0912120c1fc813b065a102c3cf413b88d60fe4168898a803f00b4011801f001e008409d80c7113d04ee0078597027602140438149003e146c21080fc827710bc2d5413583ae077c673402d805a2aa438b410583ae077c0ee8d1e805b1e24128802d0ffe07740ef87230a4e08043168d9106121d22016c717155200b43f987ff004202d40e287170152003c04482510f121c8c0f381051c1e0a14391800f011200840d48bf70e9100b60168ae503321c5c26086c7026a09040d9813b0e9207843128dad06121e2209dc59f03da0a242fc4135810a022457282111001041664d84e3190100b638b802d020a166c054800f00ea383c2208da4820b00b43f580a9001e02240108e0f0ffe09441428789035a1c8c0cf807b83ce3492016c07b005a041455487f2820b01ec27f8aa90fd5029e4e48c6e80f700b435a80b50042072c05982ab00f61d9c3f688070f06138c14d8c8680f702d401081cb016e022429f807b014e0414271875f0ff20a6c3bf41059902146464940a7992e146465a407b816a00840e5808b1962312464684df04d61d7a016c0b5016600b403d859f055501ee053807b15aa13d401687f503da029c03d87eb101a1f3c285879f075e1f7c2448cae814f022c04386ed005a04d408288390b7a02dc059808b010e029c23a80b5016602241558aa904a21fac3dc87ad0ffe1e2439182d903ce326209ac08b010e11c411485670ae213d43fa83af03da1fac285879e820b20e40458023001e021c30482fe80f702dc059849f00f6167409a84b10752041209ac3bd083a100a082c7b90fd61ad4011800f05fe1eb419f82d90f3e0c8465d402d8d6a022c0428023001e022404387ef10122014301802d186e305461e8c4d189211341c082bf020a0d4c1a68c4f06c60d943f38c45066e0bea082c44d0522199c309810480f702dc05986d7093d00b6554880909ba0224043802d18ba327c148807b0116332c15f837b061900b626e808b0046003c0448087070200b462d8c9d052204d4186830b05760c6c65c83fd05f904d6043808b18b601ee32e8e09026900b626e8085010e147c32e8e09005a01ec60b829101ca04ea016c51f0cc20d7c6be838102c602240438c5301ca1134083802d0536123a03dc4dd0a3e38ac1c0816300b601ec043822302ba38b40668c55060e1504279480989ba022c0438cb118ae2014621815d196520162cb8805096216aa402c08b016e008c5fd80b30152021c053849f08ea031c1db415d82ba0394226851f156219723f7c7490fd6003c0448021010e1e240d781a118ee31441488c70805b02240438c53193e147c016813a8d6b1fbc35a87fe8feb02d40598dec8d6b022c66087eb0d6a0ea41d787ad0fea1e7c16a8cb68fdf2aa405a80210386322c00787ee8feb008c00787ad05fe0d1c41c87ce8d6b1fac0c280b70166022c011800f010e1ad4053849f08ea20e43d682ff0f720b6465b46b5810e316404586b50dda1f3a3f7c1d1035e31ea3f3c0b7016a079429f42138426085455e8b1a8fc30d5424982268fb728b451a8a6a8f6716143d947c78f8e24923ebc089010a084400b47c785b2245a188c3110805174602885d105f91ede0d0819d11b11ece10681aa8f57154c12e477394ba2604543441188221dca3d3ca03130227ca3b9c41714a101160228536892f125c3e3476994a6106c4354579905a068c44043d3881a105443b43d188120f441e9876887a310243b483d10af21dca3d0c88501e2))) (q (q (ReplayFast.packedGroup 6 0x217c20e86b900ee21e42fa46258cc617c624285d9883a1af2214c5c109be172c284857b13e610a420486bd090a12441d489fb13d61b7c50644298bb2129424284290d7917662c78857006a24122e5c509134d170628489608b63367442b441588362d5a14ac09d0906053201ac415006901ae6ce8832805f0a6c6a48e4900d6121401782948a431224290402f825e00ba1e1c7c507861af22ccc25d0c7e0fa400ec01d14ed145625d852b0c9e194422780e707d2134427e836509ad141e23689ec89a7140c50544ad92be11944ae445b8976170221ec19d033e2412134c48104d2085c1e082fb0096054221ac2bd056510ae4d68515081f242c0d188b481d7120433380f9086a12d4075814a8017002c3ae404d801601320d3c00b034d09e6005827887af002c38f40ff801603fa1e1c00b0cd10e46005839085fb002c17e439980160e62119c00b04650eae0058642816f002c05b439b80160f0a0adc00b02b50cd60058bd0849f002c1cd40c580162f7205ec00b176902e6005875a8157002c12740a780161762049c00b0125019e0058066812f002c6c740618016031202fc00b1a9900ae005802a80bb002c6a3401d8a5e134a00dc9f70756283a00cc5bb0b6e26aa006c2df0c49002e053801b08b61214215801b00c2017c02e8019001a007404b81ed0516002c4d18b610be21e543c780fd034203c461281d719c9025e00d845b090a250c030c01b00c2029c2f8876680c30cd405e80b90156066400d8061012e17c42cc879308b6121420383b9078a002c37a878f0ea61ca44f780f107ae0d4e4388af4866b1a8c00d40bd8b62006a05cc1eb003502ae00d8409152a029e00d83351775006e00d879d0016006c28480330f2900d6078895880370ebc25680ab075e007400d84630f261c343ea80a70df21bec01a871109121a2a055c3af003a006400681090faa03f405380ab0e621e4c05e80b906a61d2a055c3af003a0424053800d00321f5407e801b08c61e4c05e80b901561ebc3dd8353893e122421e40ab881e03c43bc87850e2e1f2a053c4770037006c1d785ca80370ebc3c98019001a006c36580fd051a1b8c38686f90dd600d43888d450d821fec030814b025e141c37d83c50dde140c2528705090a1b5200dc3af095a0ebc00c800d01fa0d4c0a8800d066a02ac02f801b074e2afc2e3809f035e093405387688ef704440858ab68ed3017c2b0855904fd1d9e1458287001601843c9845b003a1214215840711661d4c4d18b61078a2e2c3c846ff958e13d2365c3af0959165629385948b97107c37f44ad80c210b436584ac8b5716ac54b850b142516ae28284ff141d153e2b985690ade15d427a8b8f165d097e2e5825f0a9e15545704437886e16aa2dfc5bf12a91d7e2628187053d06b608f81ac846b010c57d833d1b9e061c1998ac704691d7606483c715d51d2614e82108e8701240d747218e4235ba39ec19f112d09e65ee82788e6f05240a884770579069e0d381a50eb510665d888e30a4e2a6a087c489021d102e205841916ee2472205c81d104a102c41044198832103c47f44238842108a391c4991651044e0898c1e834f069c6c44721844a2b1a0d3c643034e087a38fc0b517ba16846e682328e2f263c454430b85320c2a37fc01d14e11bb619b86d19ad22b1a365c01d13bd03262ce80c88403149c1004141804a050219fc0db067d04e62ee81388d6f11c43f046b5849a083a263c59d098d0ad614282b48d23107c3484121867a048232ec52b168115162c085448c5f14a45cf45cb8afe2c1a1f5c52907d50506008814089fb14ac27e410f88d62dca01ac4090069028608780a08a7312845d0436788ce0d9a283c4670fb1096612c8b48809b01346d1434d841a0d32254c11f07b111662b3845882cf059c2e5853881ff03ec07a80fe882f0ee42b886b680fb01f42448d9e82cb05943178935082e25144a38489125616f423b8abf0d95105e0b2862f126a251c244865c82cb105c4a281eb10562aa447889470b26059220bc4170a0d11862d18032882f105c23086ff09521ad448a85af0d97142449d46b58c5e24d42bd88930a5a36aa20bc62f126a105c48480c70d6a2512230c9470d962514254862f126a1184554859311e11b2e4a384a90c5e24d42c584608d9306240fb46c3849a25440a146b3890214d220bc62f126a105c20c86b312891aee2cb8ae9129e2b9427bc23d09ed0816073820488c329dc297846082cb12a44a3862f126a05944a2841b0d17362c32944a98c5e24d4235846512461ce449541658c5e24d42cc8aa90b5623c42048421124612a447d829b04ae366c0b286e1021619c42728161125512a6317893508d612a43458d491b360a6c47d46b5881a106c36446b383d620aa334c6cb0561199e21a80ba8cc303bc5d5465d89ca24aa283c5071211196e09786148c7b161c35d45078b46141a317c3af12121b5c4a285078066141c49d462d85de1db2312c47f03fd184e2de899c8c13095413046038842369a0dbc5bb04ae06da300c1eb018e20ea2fcc41b0ca50c361868be88bcb16045d145778e7a194a1cccd8f056507c619d82f6810f0e6411f857702da05340a881f10bca021c5da8d8f0b0e03a41558277050a0104383807a8bcb15dc0a681511cea171a0f8c23f02da15dc0a882ab0da2017c2b08aef050a) (ReplayFast.packedGroup 6 0x3c6c485710ad6159402643b5877a107439143a38ca6000a16dc0f503750a861f08741111e23342bb80f10bd6204201ac03505420e8c2d0800f0cce0b6c2d0800f072229dc0d28bd905050b6e01a82a107460f4c6e982da84f30ed42818278876b0ed4237850314650f8e2818a8e87c3162c3a08ad1111d0f4e1d1803507a60a8216dc00f0cce0b6a1e9c21f078b1bb414f4311885a0c421dac50314a50eb62818a62874700d4150876d05da0e84572800f07220ecc2a482a9150a06a43af8762865b22ec20688cc85b7003c16d8d8900a20314196828285b715cc16d41fb85320ab40fd438f801e087c14f82f50755062e2b9818a866f12c44d8821e865b1d7c5ec8a7703510b6e262828317b21e6c2a142b585c236220c5c18b053d0a862d18033006909ee2928347164109e6235846d144109d616d833484e711c42e342678a0617ca05ec5090856073a01ac0bd006a0ebc04b42078a12081a05ec00f017a00d413340bd8c8a02f2135c3bd080d02f605e8035001e099e3338096846711bc52842078a062a620dac503147502f601a800f017a0a1404b83a1036a0cb20e7c503150506d604b83a714ee06d20e0c477027e1dc20dac1b50e7217d459d8002836b06d423b81cf07c106d62fb83d501a223043a0837b0c76196c32485d501e2163209cc3c504d5034628183d2817b00d42a18249001e09ec0e28013005208ca04bc5090a1a134a01ac035050a003c04b838d0a820ad405e40978b3e00d4142800f012e0a9c15480d109de15c405e838b0c61034600780d10a85025e28f8035812e07040da83a9075e04e4256858b039e00d20dac59f012e0704007858708f20ea409c82a901fe0acc2a085c709de0e3c0014139876a0e8c2a440978382168c04b83a7073a0eb41ec85490272137c22181b504ce06ac24185c715c607745cb4139812e0e741d685490552167c0e0800f01fe0acc39c85f50a82000c6c084ee812f167c0e080ef012e0aa4139830d02720acc2a081cf07aa0c4c27784f3158e13a420484850b9618ec1bd864b094d073e57b8477028204fc5ca4139812e190c13940978bee07040078337095a081c09c8af709be0f8c58683c508ee089c24d8485012e0a8209cc337040e07041ec859f001e161c1de80ff01f6121c354809705660adc13a81390db209e20e0c1c1073a0eb42a483a7095a162c1d481cf0b46110c2d3849d0069169e6ad8b288a93003c04b879900c10cb604b85428383073c0e083af076a0e8c256832d0b160ebc2fe830709d600d6284850d10ae241401a89f2865b003c53b853d00c2099e1548a848383073c0e0832d0bee12b410383e309be099a1f1c58b09be1752196c1c10b3e003c1898667158e0cb2133c8c105ee234c2f780d90b9e1d04133876087c304fc0a543378742003c2e080970f310c360078667150907060e785a30af6003c20484430662199c0e085c1061a0f542a48337090a2a1446085cb0bb50cde51b859f09d20cb632284ee861b0f1424e86308383070429e87d2840f0cb412680130d8603645f141cf839e081c1ba80ca840f081c256830d0c4e0e2c242800f04e6127c04b869308120a861508662861b189c103859f04e60c3419b868507c22e6a19bc2070b4e0f8c196855702a10cb61268a770cee16c2103c32d077a081a196c337065a0ef45f5466785520a9c2e0465b8a12220a103c41f040d194e556813880571c940154643877a107c3d245c1874217022eac3d50ba918ee2848a5e8bb736ac1bd45d591822d0a2e5c8c10e8117061d980608b63083c3a182108a0f119c23589c289d315c4274840689bf168c28685c0895b143426f44938b1611942e5404d809a07ba01ac0350bb627121abc493044e1adc1ab8b0c894b06fc363442b88da11ac50f4415927e17e4413440f85520182134c2410541026604c82fa80ef01ac507857d12ce26b450c829b0b26006403b8a0704d22854291852113fe16f401787570a0e1b3a134ca0f121600644fb846b04d222d4207852b0eb109a61268a19053609a43b586ad03c606642ea4269941e00644f6852903421d6203bc06b141e01dc20a8269085303ac1464415943226b448589670536105432d842a882b16f45428acb0abe08a4155823f14ed09a603589f7135a242c4ff841504d20ea400d441580d6286450789ad121611f44b3829b01de052c097842b150a0af430784a30d6909a623383bb175a3a4a118c3a913d906de16880bb883a1ae203bc47d056e0ac43e1823102d20ea40a680470d5101ae03b8429036e102420a806b094a106c25685b10c7603e405d82690ada1d5a31dcb550a460a6c20d858b0af61484312c73910a512b66ce883a894b1424501406b92be106c0354415882a28220dbc1b7094a1ce44af858b12ba12b42e5c489144506de240857b003226bc50889691412285c2c785230976365436081b70772243436e84650e722802214c0770852170628487a6885301dc21485c1094b172c28484a5090a0a6c32986bf1a921b043268a03136e27ec23b863b025e014c48245c1942227e448681a1155510a603b801912d225844a5895b17da257c329846b0d8210a414c869f150a2262214c96917da194c360864d12be198c242848912ba11dc31d812f00a623b203bc42901d6170403b86430c4a102414683c28c870a6c2e5407781d6)) (q (ReplayFast.packedGroup 6 0x29dc35a81430a5e078c04683f10cca0daa09ac46904f504662c28d50822b16044e941139036079c42540a5892211c425a40a1814a045408980a1023230e2089c1150226308a044c18f00f5015602a8089026a077c0ea810b1875088e2bc881a81730bb416e825b01710526111814884b7096c1eb81c4891f12246cf88a884b7168412d448793ee11bc4f64061892e0182239c2e90d0d1186298893888bb12f413342e197fa2e620a3c14702dd031617082f30189116e532846b152111660d185e4869f15f416b834e85d7067c0d0880e84b7096c13f4275883e09d407d82eb03750cd6549846b14cd0bc615482b0842f003419a82f101f6085a215c93708d624921a7c34f0a96153432a84d08017032400581bf08b10e6e0f3842b052d09d613a839a80a736b432680528893249c48d891c88730dd40c08aca828f051c0bd44378ac62b0a1edc0291599014e749866100a50f0616c83da801b0f0400643fb87f610da049c5bd1b02000c1ca83610b860fdc156800f012509ee2db827a82cf08ac0b3442b834614521a6c7b3069910a621482b6857f054407482bc857706840e74009801205ea144c2bf05760a2220dc285056d0bd629884bd05e9105e2c2861d053d1056142812c8823036c10a41dd82d601820e8c48f03ba0744648440d8042008c2654211864601c410843e390e60d1c433406b947e29cc1a38a9a8093012403540df81be0eda00dc2d500350f662be85b2879f0f3c54d405580aa3374631810d19f10f3e4ed81e711c50d3e1a7869b0f820e4c1e743b98f4e10443b943ad877214a429588b885ab0b541d68a5c8773232c2968a1e875b0b4c16b8a3e85ab0b5416b8a24857714ac15d42738b7a09ca1d5c2e506c2101a1d2c5690aea178a165c2cb08050e160ab815286f736042014373823613d21a8c48109060bda0fbc1f714ed0cb618c86db05650b1e1b982c680bb15c42b3805c85fb037403c42f583ce099a172c0c31c850b6e2de8477157d0b0e2a883da856b06e453740f381e628f42338a68854b068459242a3874e00ca150c8a307b20542147c56509d1025e04b85aa840f008410341fb830e07ea0a0c027028106062e1818084f3130c15a42678b6e18aa11dc5b508b9088e0b482a4840f004c17e41fb8026088a0e7c5bb0eb106d63c682a282bb11bc3174155809e0bfa094c0031b020b0c20340f991b211ac46540d187c2034459c81e70a0d034606881e7137611944de40f3947a2942068ca4b14a902f62568a2913cd01ae10686d2805f034405e802f00d60e9c1d0873914ee17d459d80e281db0ba410f40e397e2000a068c06b0c8602f626f802f00d600d42d1800f074202f40d381a514ee1f0c14680f3150a2fc411f82ab02d213040e180ed05e902f603583a1005e00d453b87c3150a2fc411f82ab017a1ad40cc8b03098a07ec1d2863b09a6163c6ca86c10d3236b41848165127e0c7c48c40bd805e00d43e18a85053229dc297806b03c6063c26281fb074a134c2c78d950d82193435285d702ca0fc449f408f8ac2153a017c06b075e01ac017802d011e137c462851d0bee038c01a83ad0c350136240865f05d201342b882db0755023e03583af011e038c068802f00d60ecc04784df006a038c2d18279051a12ac1508199043e0bb4707815c811f137c01780e300d600d413c8385011e02f40cc821f0da20a7a05ec2790bee00d4281832c811f26640478741119a223c2438777033203bc10f8dcf0251023e1d0828f1b2a1b043388741119a22ec20b8a23092612145e2808e805f038c103806b075e01ac05e81b508120b94460848101c600d400780af01f208ec1f180ef039e103401a826708c20d444988e9302aa00bc31c4351883611b44314267918216d42bd83b9069624c433589ce839f13ec0e788190836236a0e7c5b5039e099c545845b1265099e20d846d10c9073e2da857b06a21a7436089330bf220a20dac0e300d60e9c46081cf0a1206d42368740846710ac1198a30817b01ac1d780e304ce0e9c05e837a877315ec46085b506a21b0420d841510c621fc40b827b077211cc437440d9506106c43e43e3806a1e8c20d898909f6261a196c3e3065a2cac49043e3931210344bb43ad87c610341d642678a12168c13341cf8a12073a071c06b0c86038a0aac5e10fb63a4c31f863907d239240aa83f503ce0a5c57f8b450c2211244be423b8d1e1e2c5e540f9890210e407c878b02a10706487891d08de244a071c06b075e137c0078035015e038c1ea81c100d60c4c1d0800f00c214f4279823b0731038e07183af00d50e9601a83a486f717dc46084a681c701ac2c480e2815f02bc05680b105560e62071c57b09be23042fb86cf1a9201ac253840901c612741bd40e386261e942b883ff0cea038a26fc3a700d50e16216806a82cf0e140b344d38a12277202ecb6500b91316204859d06261bfa196cb25080a15ec555832d06b512b62ce8750894f2d0c2c780350a1218d42a288ee893b103431d43a58a12264a1b4c3a506d10ee6129857b0b2a0ee436e449b97822f8a230c9cf08da26d2035c46100d5121e555888e88f314ec18b84f280d700d42d1850d00d50f8629c88c708ce2342016c48100590f4e11e8282871f02e43b6415582aa11b423488d085eb058c4a740938562024c25a404d80220bd41c782e30b0a) (ReplayFast.packedGroup 6 0x2e94019407d904205944128583105e031c11c881d00fa207c1b38613104508e6121816504720b6c4114239904a031c2058067091208f4413876d105236a42c8407d80ce20844178239104a0b44122807d1045091611e88270b7a11d455f4239881208e428d882c8487209c11ec2330a162072119c2330473168c0c34233818e20b20c7c18f1b92083a113c85310b60d1c427421387c6221a104c1650a622522102c3af0dae00ca0fac35d048507ce39e88e5033a24fa061c0bf170500ae17580c2801b0034015403f807e01020dcc8a30081061e017882c81f306e40c38a5301f2031c28289f0838f1db457286bb00a217320c3c0f9018e061c46480f913e2142c52881c18eda2b9435d8051058204c417c41b9955203e20c3c0f9123a061c528852b14b216d40338aa901e625d20c3c0f9018e03e455481f913e2141452981e50eda2b941eb812500a2374c10c85bd0c522fec3c68afb1bf2143c5234125955216140f284c115ca1aec092811a81f300bc52b40f38b020fe2061c817033a209a05cc52703ce095c1b540b5816a003c2d0839104fd02d60078585016a13040688187017a030c03283c9071d02d6068848b0efa02d40c380b91b12034424588ad04f9034610f8ae50789030e061821f053e0cbc19d8ac681870ce4061842d1b120ccc56340c380863952059c02f0039028e3af8a2881370fd4305864e80cf00bc033842b00ce028c0e0406788c6026c2de8abf00ce082411980a3813616f45b1406780ce068c231809b0b7a1ac4309806703f2081422d81e70146150c11680b28147019c0fc820508b6079c05180b383562df204dc23900ce07e405981ab07aa118c35885af0896034404d8afb02f102ce2248067033a07e4231802f06be1ac40688b7f03ea37940f980c317f5019e0dc806706be089c07c81310a1203ca033c1c7044e03e423180b30c26157c11e828500ce04fe0e18a7680cf02741258245052a18cc09f806706aa084a11ec09d05e208f43f180aa847b17741574239805e0d7a0e3c1b9038e00bc19a41c781f206e4017827b0b26081414d81c7025e144422386e51472117a0e3c227052a03e61f085bd0372071c2318509157e03e20dcc2390b0606e211cc22708c61ac404e8239000611041d3839d050e008c3c64239849a1772113c46307aa16f4358802f0a65082652e846b150d08164e0846b13a9074e1738032838f233c23588de83871ab4364876a8373184c1f040c58b36160c2de876d0982031456d419b86da065e00186530b4a01920b9c38502b1019e2418067044d056e24186b1054504ee04e81428263022c126876a8117065c11c8a76808f15fc12f401d93c22504551801d0fe6011c530805f809a00ca023c01d0b0a011c3098a78808f017c4cb829b0b26160412b83bb008e2a3405289b709121b8411d864d0e12144c5504047811600764a08a97154204c400e83410342011c02f899704ae2a74168847b02e5007654b8aa1008e04ec353801c827736444a0805f054a265a098caa1152e017c023824d08522a3439c8a790a4615f402f8997154602962c9829b0a41027e1308b1d0c8213441f682c2808f250404f804711cd007e00f89b6813f027c4738aa113c225042c0805f132e095c3c0829b1545027e546846508d6056c53c405f93c2017c4a08285056e090412688e702062a8202fc94102622784749864107da095409d8a61110a16ec02f8a8d08d629fc53c8b590c2616140e1405f80be29e423e85a10922029421286ae80bf04c44f08e930c7219ec09d8a61110a1fcc23387170776102420986bd0932284c242805f08a60a9c097809e827704c40cd813b151a27844a082550b762d64232873914f104ee09d83af012d04ee09d803283372a84292852314820a8c54b4131954603bc3d08a6109021a1420483bd03de04c4546819b14f211944f089410b0216ec2448dab0372290417781c3952e148c55041b98a4a2a820cdc7a102b71ce4530413181de1e843138a60808f2a844f08255008e193c6c88b50808f09540f38297052604bc14c8046823311f40a184bf0d85027e15882b3128211f40a585c90262011e15982b108fa052c2e480ef029a035c046804704820934473809f033a04641318a970c7e14ac1024119823227840998209052205e2098c131056611f40a6824d157e056c1a68b89159505d625184bf0b8e0b840d7408781e216fc1804085814e02140434167897e06a20adc1a1007102fe01c86c50342225202dcbaf111500e636288e2804700540138023005216f40008afb0072016c0b88059017e000c0d88aad1bae0d0c15e808302f608843aa8dd303f2150c05381cd1c0a39041be8636817f005401380290682056c0f4831d0305016e2de829d038e1b6c18c81c302f21374098800302f60e1c05f823d01020d0459d8e4703a607a41d4805b093e059c0e64039802a2bec032801515f600a4196817100720fc40dc4039802a2bec014832d02e216f42b5856309260ab40cd8aad007204c40bc8d8103d20a4427a84e3049a05d40f388b08927005457d81d502f50fc60d984c68373252c0dc89a887af0fdc35d43838a4e0e0a1b5c29b0a3107f629381e703fa3a4a081c19d01d308040818be4808305440a680e900810bb6465819d123d0b7629d84f884f725ec235898c84b714a416c831f0332)))) (q (q (ReplayFast.packedGroup 6 0x1ce39c824d0869018603986cd00c101ce2408ba9007a00ca030c481077a00f404c8150807b00f42fa405791f20852025c991150e29cc54f80a513b500f620f80010bbe16f42e1853504da000c17283bd0f4a2fc453b4001877a000420f86b30f4a16846e04001805a015c24080010b0e168401e83bd031a00b459e81ae8003367401e802d0b420ef42b585c30002012c16e80730e8a07ba025c03d1b3a0ef42e1802d09620194025874504ee1c9c0f7404b807a3674000827f005a012c01485bd0ad6168427c86070c4e0a04135404b877a0184039804b083a1cfa039c5bd0ad61684058874f00ca0b7413b812880c3170c2b585a1077a02ec0f7804b0e8a0b72025c5bd0b422fec1b0826a800300042e185bd1b3a00f413283bd06060c5418b8d8117f6012c05d81ef06c239d424684b11c0a054c0f48065039a04cc13b837d01ca0e8c0b88aad041608840bd8e411c0d012e1de803d0b862cf401682fb17f616f46c08d9d0962019413b8375074500f66ce858700c2168401e827f077a012c016868d081a03340ca86b480c300f420f85df0b420ef42de85c3100607fc136800313660aa415380611735012e321803d877a00f40dd8073009606fc09b404b80e600b401e83bd098e012c22683750d85012e17d804b0285026604c81ba80e700b402bc603012d00f607d805704fe00f4346802d077a161c03980af09960b3453b40af84fe00f434680570b0e13241f2872080e7168401e83bd0b0e0f94201405784fe00f42d0858707ca02ba01ec07301fe02ec13283bd0b8605bc0c1815303fe00f402b811d00520ae41238145091a04cc08380e50c0a0d140be817f02e20a740bc411d8b7a0ef40de811d1aea000c1c58360823b01942de85a1077a101c08e8d810006398c13b8aad02f506f60a980650b7a168413284dd046e101c6c0800304ee39d40b88aad026605f40bd821b037908de2de856b0b420fdc6ba800304ee0f7c27c40ff900600b413f85a1077a0f9c2018b2905820e5411282fb01fe16f40498bfb041e08dc1b0816d049d03fe07f868c805b00b4301803284ff161c2b78d9680e7228c208807284fb0d6c5ac840504aa098c0ce88a484f719f415b427596262c542e34267906a220c40b85b501e50106191804084c306840ce88bc813f11bc0d0852905b2027a003c171000e2bea113c4a30e0d07de23181ff00cd053e05382b2818b008c5fd408785ae021a05ec35b07b210143d5404781e2011a04dc19f013607dc42283fb003202f42828846817b07dc422809b033e165c3168433107a02f4426814f1091026e04d8831033e1b5c05e81f7108a212441f86f30a3618042048505108e1db442682d1029e20f409880c510222cd4420409b833e07dc4228601018e099428288470136071a0fbc19f0a1618020cfc02f1095053e0a782db1081053e017884b0a4a12241a388e1108e07943b6840905a211445d2883e8033006442d413588f6173a00cc019147204d200cc2611026053c00c807a829f204c130819f10be2aa403e883304a6053c32783f5107500661338018826b20ec130858303ee09d442a8273026a01ec03e81a104aa16641d4822684eb04d403d807d0342148c250883b039e019c232862483ef04d403d84bb102601f41c1883a826b0984133813510260066293826100322aa403e80f3106504d61308205026a07943b6840905a2217c42a826105b604c44298227174a1144428413590be098442c82db0262214c5d2884f0dd204d20d2c1a5040a07da133c20510aa019c2368423109d0986019885d0a1201ea002c10d0009085e240821684bf11bc1e0424b88e20d5a115c4c9094906ce23387b482d3156c2e18bfd02ce083418281690b7a179c0d781310c3102be1e382ca815302a4057419b851610fc1e14017802e0aca04dc483066e2d8c6c684171b120dd40cd407b934e2414115807b1552258203dca110536026c31c8309033201ec323864d0bae078c35a824a80f7026c31c83090332284414d859304aa09bc0d9819d115e09340a185ef00f5026e508829b1c92175c0f1826501361e5c057822b035609343b586d717c5026e50889610e12078c35a809b115d092e21e88ae8487027408c409b941a026c508422b941e00d403b41f7826207da0fdcbf1150907de0fb823c838307ec092c0c7120604942828932824b031c48181250e260a1c5a6850b038224c2092c165045624cc44880bd03ce00bc49b81e5018e10bc481850b12621db457281250ba6136a115c02f126e059444880bd03ce2e940b284bd1122149c03380f90afe118413341fb805e24da0afc0ef050a04aa066c3bd04e900ee0d184bb0a4e09540f3830913b22a7431f86390076039c1f48e4909fa080426a84d70bae03341b2822b06fe057c71a40bd8486092c13089d50a12273c05e8a2701f102f6125826113aa14244e7876d0982090c173825f079a02f40fd871a84c3031c121424b84862744063824a84bf090c01a80c713a904ae216812a8487098413d825f04fa27441218ae484fb14144d2427b974a0986019825f934a142c4e7424b8a062752121c06701f20664063851b03d62694204884311ee03c44aa82d10eda090a122c0f106a62a9a121c50513a108f6126849a846702fc0e7418789760f6203ec233030e090c102807c846708cc11e88270473) (q (ReplayFast.packedGroup 6 0x1ec0d1852b135a073c18486391c92095405188b50f3e02ac1df8229049628541cc8299079502ae1d484868147242c05189ed0b7a00cc055807b01c714a406fc2bb135902ae4f6848708da18f450340a3806601dc4858a1500f6148c3cf89ad0fc6000409c809d015608541d4819901cd023e25c84bd1535022e15f814c802b2aa4063808b00ba00540c585850a361c542d483d7174a0b6c06f80c102da2fec05185ad0b8e0bcc04740df811608146b140a3840a0edc06f80f68117031c04580a3055a1c52051c71501460e74051805d002a2fec5b140a380ba0054554851b014617ec21081c68147146c2d48421058a101a045c51b018e01740f5818b09ce150c38a85a90146022c071838d17e20f4c29f40e380ba062c2c2876d15ca13042ab836d05e606a40cb811b0455022e02e808b0eda2b942108b688147108405181c70115028e0f587150a86028c2d4805d0316139c2c280e30eda130427a855706da0e8c08d40e38a86017400a838d16c606d4071408f8b860b1a045c543071a08141b8853e802b00546e982e304f2237202ec05d04a229dc1c681a507660184542405d834a09440d387c314ee0e3404586b5150a08fc1558bf1027a13040b186bb011e017455c828c81af086c03f40498092035c3c5821e823b243414d88f480ff01fc31b41158002110a04fc2d9034214a404f85530aaa1344576825e81ff104c1ee40e1805e2a0407080c714010386070850d1501038618d892f01c20454554898504a6146c08e876d05a210842138a4f00ce03fa070c0e114e9047621781e5022b141453d40ff90ea2efc1ee40e181c2142454040e1818e142c50040af83be2f5204cc2c9059e13e2046c02f017d01f61c581dc80e70814067405b8132219c046887b110e01f42c080af110212ec445807310e6084c02d846d0a4a16dc36786891aae19ec2a386590a420a440cf40738e7201ca057c0730e1e017a04cc0730e1e026402f8880813301f4039809b04aa023443d847f110e16dc2c0852309761ce46ad887308ca0d2c32e8b3f1036066409d4073813221b4443807d01c2206c04d825500e6219c10985bd08ee2afc440822305b20e6c0578b1f025e22da039c48300fa0234070809b04aa221c40d852701320d0403385b70b020d6c3c084050532000c55f822300e5038604c80e102620b6c10940e1910201f412680e10d42101407f81e3041e044e0cc80e481ff220407086971c9202641a0807d01fe084c23b87d10c42026a07fc24d09060274356837700ae2b4a070c24d01320d04046806710da221c12d886709060274356838106ed026608981e301fe21b4443807d01c2220430881a10d4e113c32b897901322172070c24d011a21ec443870f05b604c4439886706ce21740d3802501c1044e07f811303321ad2089c0ff011a019c08a88870262219c2928112822b221c4408523011a019c089c07d039e067a07fc81b00fa067403e809b110e206c293808d01cf019c0e7408d840a044c0db811301fe03bc44080e710ce221c03e870f011a0efc1258229022a04bc04d839b103602ac18582b2822b1854046c113110e220425d847d01ce219c5de8213022a053404683eb004e088a08ac11301fe220408a8887025e051408e867f089e195c0a18222823b039c1098bbd10e617c422a411381fe03bc440847d01ce219c443886d05b2044c046814d025e047443981b30cde291208ec0e701fe2bdc58684ea822703fc0738af702aa2204433886d05b203bc08a807d022605045c981a1199d044e433846f110e1494439821306d206ca07fc887110211f407388670bfa052c046812f01fe009c436846f023a21cc1098112823b039c08a84eb161a00a409b41138a4a0b6434a8a4481ff11f40a5812f110e2204073886700fa206c1cd819e81cf01fc08a888700fa1c2c09d881b0226220407f80e6822704542c2815b0ad610e410e40e780fa045409d881b110e088c131809b022618fc31c825501ce3924100826905250456083811d01de045404e85fc822b066403e81150d421014072411d833e066403e86090c7e0e4c1d48115840a220444381990cae0b44433831f017621b2083c205035500ee03f803a81ff00ec04d40fb8a52073a072c309013502de0778114815f206c294811304060c7a04cc2d9074e219a03fc02f00fd020e07880f8810305b405b407f80fe1b5c3fe874701021fa430f80af0d550206102807f81320394040880b0132039404087470f9a01fc04186590d0602be22385170f0d02060f580fb010202bc041807f01fe196428d84210f7903fe28d8683088e145c210876e8103146c204807f0106020422b8ad70d020b441f480ff02ca187c3a6873b09b21db431140ff810601fc22b8683088e19fc3398a7f0a2e1bc207dc1eb0a361ccc37e84210f6203c43ba866d0a2d039604c87dd0f7e146c204842103d6049407c870101e2183204cc4e5013103360f5807c815f146c210872c813316f423b87470ffa1e1c28b865107d2187c55f87e88127017c033407384c6073c42580f113810186153840e804f01840138481029501862fa80271b3a120401e8001077a018420e83e70b7a158c5e180730756000c14a8b7480e716f46c0813480c31cd42de856308060dec0018dd713ca100404980a71cc605ea013c02701ea01ca013c061004e) (ReplayFast.packedGroup 6 0xe400980628073238c02789db15360f3c49e80390356040c5bf82411bca0aca031c24300d6090c23e803b0f8604641428b3b064606c2013c02714b90016002837280a30014139404f800a2b2a021c0051ab101060028258807700142e3402583420bb2009c0050c25001e00380430032004c01d851b0842019c0208051002a013c524802512520b4c12980fe808300ec00a804100860064285886e808307ac01d40138dae00ea003c063007607ac0098005008600ec00a805109062d8c1508065000e18a406282ad008205d40a34007807600540288043003212ac2858007056a25fa009ca1b0076005451580431222146c204801903d6004c4304063974a00ea028caa90075013e01d804d818e011628580188087031c01dc02f125a010c53981a114fa010c5398045007628bc0ae80271499011646b89cb125a010c53981a3008a00ec07d8a2e808b00ec5dc8b4b008629cc0228019086213fc3d4801c808b010c2858a728087017401d8205169612544e58043003a2b940cc81cf1259010e46b89cb007608145a584950f9e017c526857f01c20bd453e403b8f9e03844e5803b14e608140198131009a074c53e88d7149a019c00e852703ce14c42bf845c8083093409f403b800a133424185c7086e00ec46b809d049a17741d3839d03861d240018bfb0132025a01dca7d13961f2449684bb034600ec0748e9b03f900d61a7801880530b5c00c4025802a25fa009c1a1010d00160128013005216140d580430bfe062410880350abe156438c8013005216140d580430bfe0624108800500ae03543f88235006a15642b080a705060112014c03500260cf4002802917aa076c5cb402987a2004c2e28587008200a40098005023e2c240ed8b10806b004c2f78013005206b401a4045802601bc00287d7029d00d600985c50b0e06e2014c0130202006400985c50b0a161c0148be106420c745f38bdf024207c413a8b6716620d8c02789e9061e17a2014c0290032004c2e28397006a2f7c1938be70242037413a8b6716620edc4f483630c0a38e42f485ef15f100d600985850b0e0112014c5850b06161c1d783a900320bdc5ef802f05a9009600285428027004c1d783b300520e2c00285c50a860acc11f80808027009400c832b00320094204801300e62b62009c025081216142ac85870abe0f442018013156d009601a8ae300a2006401285850b0e00d42e88005159e076c5624035800a00d4057805187ee00a201ac019006a018c0028bcf03b201445c84063864a0062014c06303be00a2031c06300fa0064014800506562f52031c07d00c617142c285830b0e01ec17b83750752185a03dc07d005201ec048c329003101ee002807a80fb01f419884b280fb15642af840080f7077c5e64063805200140ef8bc6805315642af840109660cc40028543005213b40318ac880eb0ebc00c4073864e0ca45714063800a075c0ea8ace80a3014400285850b0e06ac1ed85ff05fe0dd402b404f97be0dd457c403580c6009601284af15b9009618e832515b10086017805a800b001401082850b0a160c01a805b049a06ac05f8b5d164e04440858ac50b922c22010c005006a09342c285830356030a002c585049a06ac2c18005011a2e0a002c0050b06157c14680c9005e00642c2824d035615742ac85830b0e02fc2a084f106320cfc1038ac506522e32002c0050b0a09340d585830a8200bc00e80bf16f213845ce4013809e14da002c24d004200143cd822f0b0a161c0e481c500260094014842d01fa01cc562802b15761dec5604073885a00d412685850b0602fc02d8b09022e043459140298b0a160c04b4021845e15642af809101b6004c01080751b0607246db831100c100163cd822f049a16142ac85870abe07240e282650026009401484010806089418d807301fa02840e5802b16ba2c9c0028b0880e70a142c381e1025a03f200cc0730dae006200fc52b08b100660398019050e00643518072803301cc0f5807300f601cc05180170032121400f807d0d62120c05483b708f20a3c4c1407d814618a4062401f80e6005c28d8421003e0684266858300fa170c073407d9bae0b9403980798dce1ac200bc0791bae005a00cc0730a36007c2108583014613340d080f70d62120c08d872b06a200642cb811501522f8c12682ad049208b408e83f300fa064408280ab0222075c68040ab98f231446388c77052202aa08ecc7f1a2a04446824115822a046e039871301450456039851b084213340d584a30e0e006454282ad1b92015207bc5c30542039e0ba816e803f01cc28d842111da0704486811d11ea095c47f859300e6146c20485830c26240400f84cf01bf15fc24480e68147037c4b180a301be27d4483825300e628142c1861313fa07ac444801881cf0eec11d40e38bea1204150816e81bf01cc27f807b802a01ea055c99f05b22682051cba500e700bc0394077891236ba039c0ab116a01cc02e807680e700cc48580a313fe01ec0398a0708ca037c07189ec81bf02ac45a80a300e6281c4d6890b04aa27fc3cf809d049a106c02b8019022a222410b89f680e701ec48580a313fe0ea403989ed08d2037a055c9ad0066242c05189ff00f614ac0d181cf08ca11a41188a068147242c05188b5006601ec0d1852b135a073c055873900cd02ae05188b50066))) (q (q (ReplayFast.packedGroup 6 0xc0c145807f0b86146c4d883f703d20d04287800317fa0ab400481670a01003e04b8091011e31ea005c007002a0bda003c001003a001400580670026001c0078046800f004c00880f10042004c0058007050a00bc0368067139a001400e834b1b2200a412e4013801601b40338007139a007401c81c106b20fbc0098061050a025403b80188027002c03181c100be001401b8013007100460058007000a004401c803700be0704031801b050a0184009c72f0025006e4e6801d0016019c036801106b20fb40e0805f0042058400cc07f00190046002806d0016019c4e6801d00e9002e1d48205000a06ac046801100162c2c027400b840a11f400280070016048c0108af7007e05541d78205000a06ac046801b003231e2005c205000a001c0d5808d075e12a400d82f71a52022c63c4007804e002c0038199000a00740d58219054601b415882b7009202dc39b4027800e001408380668017017c0288007000a041c003800b033200b4013400b80c6001401b8007139a004c0d58039016a1c7403040078066019c0058099000a001a005c00b000a00a2005cb8700862e1401980670132001400e81cf00b2011c0058052806708140348b87009d002e005807b012500b602f801d0e0600d2014c19901320232013c0330015007600e806b003a0174037401d8546002c2918012801f00740e7400d810200ea003c05f00ae002c046800700520e9c0384007802601b40c34001974a001c00580010089001e11c8001974a00041de85df007a107c006847305d21a4432f80ed144e07dc07784b7033202cc035806d00b6001a006c643174a02cc01e808d174a00f400584b9083e00041de86b3166e0b44077801312a6001e0098061006e00e403180730171000601684810c06001c359809d0002003c254800c801f001c3598d9d0542009a006c08d035605bc01d4007813a0f9c1de8b29001e02741f380f5001a001c03f803a801b168400083bd015a0304154816b0ee21c9c20185df05be00340208224800f027407a8007010a053404380011b3a02c43c585df00c9001e00080bb076a17640038557010a053204ecba917660ff40008065811a06ac071405980ca016403481ce8133034401940979a2631e40888d02812b070437b805e81270b64049405b8b0200bc2f6401d80be067402d401188fa03bc0a5801d0bfa2fd41838011007637e400140938afa02f2034c005011900660348018811f0c7400c408b86560062043c445093d02162228dc4800f1244003408188ee001a03fc5bd000d01461e6805080fb119c247400d88fe003202bc0130a4e1494291803700ca04c4005405180ce119c02880068097031c0f582fc805f0954129804a800b0074002824d00ba002402182b3047a2f8c06c89b300ae128c3038148800b29dc00283a103f50016126830d14ee0ecc00482b3010a0c4c2ce83a507fe101c2b8818f0009002e017800a80f700bc3624075805e09f2039c02f041101c601787c680df00bc067406d805e2d6a035c02f16a50196017891680c700bc47e4061805e23ca02fc02f1249016e01788ce80b300bc4dc4053805e2292025c02f12ad011e01789c0807300bc4a44037805e2252009c02f13c6004c0038037154a0174126800b0afa007400485f500862a445328a4b1486033c16c8165008e029402d841b133500de017816511d200dc00581a30832278c01c8a910026001c23281ce807300bc01b800b0a1601d201bc205005e2a444f1816504aa2d6c3ff8037007200cc02f8a65002616bc0038b5311122d640af805a807300bc3ff8092806f00bc548899b005e05942c089e3154a00cc00985af000e2d4c052403185a60062004c01d0b7a170c0038031049a1ab4107800908360acc15b82e50c1e0d8458b814b023e143a004c031049a08541918031049a083c14e80088063170c01c80310212170c2de801d08360acc1728dc901160d8404e820b162e012c0ac817302f605c40e681b11c8239cc02c8765006d012e01885c30b7a0acc00e841b05ca0d8425f85630ada1c6457d4031806201c42e185bd05660c8c045403180ca16f402e803100060dbc02585c300ae181c0a8404b8b8600e61068169029900c62e185bd03f2022c15685a502e6025404e820b02f600c47398e631c8202140e68b3b00fe0df40d8401d80ba00e4126804b003a0acc15b87c507620e7c030828c809710ec28d40398dae11f400e82a1023200e404a87c503f20a3412682b304f601841bc803b02b20e140bd81710062034c06b403988fa009e032803a803b066c07583af00ba090c00e801b805e006a00ec05d075e03ac12182f7009e04642f781828017002c0298038801700744ed893d04aa002c013805a803b24f44ed8013168e1064119400b8096004c003828500160064543893d13b62a7c6ce8a5d0772043c38b8a3f01de049c065400b8fd610b40258285003a002c0368414803b2a7c580801d00960a144ed893d04aa16042da8013000e367452e812b077603bc7498639011e0d22025c9db153e264414d8593150e24f412a858100263674003804b14ba037c4db86e10c9a175c2898a9a804f004c0038a871112009a029c9db00c6264449e8253048607e423e84a100762a141268013153e0a6459d806b0b26014c5e98b710c8e034c138826f02ae086c0fa817680c7) (ReplayFast.packedGroup 4 0xa2c0008a770096093400c8227003a0152002c007002a003c000806700220a2c005800510d2068429481cf013500160038015001e007c31f864107260fb400280070002019c00882870516002c28d840900560a24133809f05b22c3a00fc007002a0044145800b003e00ac072401f800e0044145800b0226006200ec00700220a1c27b4019800e0934008804b050e022435a400f801e001c008828b002a0134431400f800a0064003800f00160054130851b081216e400e80f106a622a200ec007002a0004033800b075a03cc45c400f800e00540088287001e25ca00dc00b0002009200bc00700220a1c0058987013e25ba009c0c70061004638a8006801f16d4005800112de25c444d801f12d5002e0058007155202a2005c0071552000c063851b084e003c005832d0956064c56f838d00f1002e00580070006031c28d842716c62f8a007c007018e146c213800e8017001c00180c70a36109c005800f96c6173a005c0070a36109c0638011000607040668001002a09345b1803b0356002c5ed8081001e07cc24481d08023012c003400981060702001c007018e001c2b181ed05162aa400b80090006061404781830aae0602001c0070ad62aa42e1856303da000c6c4830300460a2c00482a1035607a41c4834117f60ab42804003800e)) (q (ReplayFast.packedGroup 2 0x1b5c003800316c6001c00080670016146c204800f002a001400c800d01f200243db801700260912006c01b00160014078800f013e001c00580f1002a146c0088003050e10240068a7f00fa19e446a89928037001c0008005003200541d6801b00ce0044143800b0bee073c45080f31299006600380150022) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25426 : (runProg 6 (evenMask 217) (s25426,get4 s25426 0) p25426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h96 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have good : Claims4 f s25426 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4717 u117 117) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1098 u30 30),(R Z5686 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6620,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4892,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1392 u75 75),(R Z5837 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6806,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3738⟩,⟨⟨(R Z515 u43 43),(R Z5355 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1764,Z6100,Z1764,Z1764⟩,⟨(R u52 Z2674 52),(R Z7202 u75 75),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z4023⟩,⟨⟨(R u1 Z823 1),Z5483,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z6360,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4789 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z5712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2271 107),Z6732,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3503⟩,⟨⟨(R u7 Z305 7),(R Z5225 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1574 u32 32),(R Z5864 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2454,Z6831,Z2454,Z2454⟩,Z3783⟩,⟨⟨Z587,(R Z5377 u90 90),Z587,Z587⟩,⟨(R u52 Z1826 52),(R Z6172 u75 75),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2745,(R Z7491 u28 28),Z2745,Z2745⟩,Z4236⟩,⟨⟨(R u20 Z879 20),(R Z5522 u93 93),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6404,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u121 (R u107 Z3060 107) 121),Z4516⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4818 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z5745,Z1182,Z1182⟩,⟨Z2288,(R (R Z6754 u28 28) u75 75),Z2288,Z2288⟩,Z3569⟩,⟨⟨(R u71 Z331 71),(R Z5264 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1689 65),(R Z5970 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6863,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3859⟩,⟨⟨(R u78 Z632 78),(R Z5410 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1871,(R Z6232 u75 75),Z1871,Z1871⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7822,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4295 u90 90)⟩,⟨⟨Z961,(R Z5549 u93 93),Z961,Z961⟩,⟨(R u121 Z2117 121),Z6480,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4630⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4851,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1312 u28 28),Z5781,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2346,(R Z6780 u80 80),Z2346,Z2346⟩,Z3647⟩,⟨⟨Z387,(R Z5299 u117 117),Z387,Z387⟩,⟨Z1744,Z6008,Z1744,Z1744⟩,⟨(R u52 Z2620 52),(R Z7078 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3882⟩,⟨⟨(R u7 Z720 7),Z5448,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1923 u117 117),(R Z6300 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2953 121),(R Z4353 u117 117)⟩,⟨⟨(R (R u20 Z991 20) u28 28),(R Z5579 u93 93),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z2167,(R Z6542 u28 28),Z2167,Z2167⟩,Z3326,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4730 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z5692 u127 127),Z1105,Z1105⟩,⟨Z2242,Z6652,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4900 u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1430,(R Z5842 u127 127),Z1430,Z1430⟩,⟨Z2404,Z6810,Z2404,Z2404⟩,Z3757⟩,⟨⟨Z546,(R (R Z5359 u90 90) u117 117),Z546,Z546⟩,⟨Z1788,Z6114,Z1788,Z1788⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7224 u75 75),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,(R Z4035 u117 117)⟩,⟨⟨(R u65 Z843 65),Z5489,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6366,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3018,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4794 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5725,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2275 107),Z6737,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3522⟩,⟨⟨(R u71 Z318 71),Z5248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1585 96),(R Z5894 u80 80),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2477 u64 64),(R Z6841 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3806⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5391 u90 90),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u52 Z1834 52),(R Z6180 u75 75),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2789 62),Z7542,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5527 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6420,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3107,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4822 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5762,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2304,(R Z6758 u75 75),Z2304,Z2304⟩,Z3575⟩,⟨⟨(R u7 Z335 7),Z5270,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6870,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z5417 u90 90) u127 127),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,(R u57 Z2941 57),(R Z4308 u90 90)⟩,⟨⟨(R Z968 u84 84),(R (R Z5562 u93 93) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3229,Z4641⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4862,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1353,Z5817,Z1353,Z1353⟩,⟨(R u62 Z2356 62),(R Z6786 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3671⟩,⟨⟨(R u65 Z418 65),(R Z5308 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1752,Z6028,Z1752,Z1752⟩,⟨Z2655,Z7098,Z2655,Z2655⟩,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5453 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1949,(R (R Z6312 u28 28) u80 80),Z1949,Z1949⟩,(R u121 Z2957 121),Z4362⟩,⟨⟨Z1038,Z5656,Z1038,Z1038⟩,⟨Z2183,(R Z6560 u28 28),Z2183,Z2183⟩,Z3341,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4770 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5697 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2256,Z6700,Z2256,Z2256⟩,Z3445⟩,⟨⟨(R Z269 u14 14),(R Z5201 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1461,(R Z5848 u117 117),Z1461,Z1461⟩,⟨(R u107 Z2428 107),Z6815,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3762⟩,⟨⟨Z551,(R Z5365 u90 90),Z551,Z551⟩,⟨(R u107 Z1796 107),Z6126,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2723,(R Z7398 u80 80),Z2723,Z2723⟩,(R Z4046 u127 127)⟩,⟨⟨(R u65 Z851 65),Z5497,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),Z6374,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57),Z4482⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4799 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z5732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2279,Z6742,Z2279,Z2279⟩,Z3534⟩,⟨⟨(R u71 Z322 71),Z5253,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5930,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u104 Z2485 104),Z6850,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3824⟩,⟨⟨Z615,(R Z5397 u90 90),Z615,Z615⟩,⟨(R u104 Z1849 104),(R (R Z6194 u28 28) u75 75),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2836,Z7612,Z2836,Z2836⟩,(R Z4282 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5534 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z2074 104),Z6440,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R (R Z3123 u116 116) u128 128),Z4559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5768,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2316,Z6765,Z2316,Z2316⟩,Z3594⟩,⟨⟨(R u7 Z340 7),Z5285,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R u52 Z2576 52),Z6964,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3874⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5425 u93 93),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1895,Z6264,Z1895,Z1895⟩,(R u57 Z2945 57),(R Z4316 u93 93)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z5567 u93 93),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2149,Z6508,Z2149,Z2149⟩,(R Z3234 u64 64),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4879 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1364 u28 28),(R Z5824 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6794,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3708⟩,⟨⟨Z456,(R (R Z5323 u90 90) u117 117),Z456,Z456⟩,⟨Z1756,Z6048,Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z7154,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3995 u93 93)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5458,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1957,(R Z6328 u80 80),Z1957,Z1957⟩,(R u121 Z2961 121),(R Z4384 u93 93)⟩,⟨⟨(R Z1072 u117 117),Z5665,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2188,Z6580,Z2188,Z2188⟩,Z3373,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4779,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z5707 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2260,(R Z6721 u28 28),Z2260,Z2260⟩,Z3471⟩,⟨⟨(R u78 Z290 78),Z5210,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1553,(R Z5856 u127 127),Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6821,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3776⟩,⟨⟨Z559,(R (R Z5372 u90 90) u127 127),Z559,Z559⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,⟨Z2735,(R Z7416 u80 80),Z2735,Z2735⟩,Z4216⟩,⟨⟨Z864,(R Z5502 u127 127),Z864,Z864⟩,⟨(R u71 Z2023 71),Z6388,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u107 Z3047 107) 121),Z4494⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4809 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z5737 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2283,(R (R Z6749 u75 75) u80 80),Z2283,Z2283⟩,Z3563⟩,⟨⟨(R u71 Z327 71),Z5258,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1659,Z5960,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩,⟨⟨(R Z623 u14 14),(R (R Z5402 u90 90) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u104 Z1857 104),(R Z6208 u75 75),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2850 u56 56),(R Z7745 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4290 u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z5540 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62),Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5773 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z6772,Z2334,Z2334⟩,Z3613⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5292,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1729,Z5998,Z1729,Z1729⟩,⟨(R Z2611 u118 118),(R Z7049 u75 75),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3878⟩,⟨⟨(R u7 Z713 7),(R (R Z5430 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1919,Z6284,Z1919,Z1919⟩,(R u121 Z2949 121),Z4340⟩,⟨⟨(R u20 Z982 20),(R (R Z5573 u93 93) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2160,Z6524,Z2160,Z2160⟩,Z3321,Z4655⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4885 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1374,Z5830,Z1374,Z1374⟩,⟨(R u126 Z2386 126),Z6798,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3715⟩,⟨⟨(R u78 Z479 78),(R (R Z5334 u90 90) u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1760,(R Z6062 u28 28),Z1760,Z1760⟩,⟨Z2665,(R (R Z7191 u75 75) u80 80),Z2665,Z2665⟩,Z4010⟩,⟨⟨(R Z783 u32 32),(R Z5469 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,Z2965,(R Z4396 u93 93)⟩,⟨⟨Z1076,(R Z5671 u127 127),Z1076,Z1076⟩,⟨(R u107 Z2221 107),Z6602,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3382,(R Z4708 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4718 u117 117) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1101 u30 30),Z5687,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6628,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,Z3422⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4893 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1393 u75 75),Z5838,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6807,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3741⟩,⟨⟨(R Z517 u43 43),(R Z5356 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1765,(R Z6104 u75 75),Z1765,Z1765⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z7207 u75 75),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z4026⟩,⟨⟨(R u1 Z828 1),(R Z5484 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1996 7),(R Z6362 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4791 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R Z5713 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2272 107),(R Z6733 u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3505⟩,⟨⟨(R u7 Z306 7),(R (R Z5231 u93 93) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1578 u32 32),(R Z5868 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2458,Z6832,Z2458,Z2458⟩,Z3801⟩,⟨⟨Z588,(R (R Z5378 u90 90) u117 117),Z588,Z588⟩,⟨Z1827,(R (R Z6174 u75 75) u80 80),Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z7498,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4248⟩,⟨⟨Z882,(R Z5524 u93 93),Z882,Z882⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6408,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3071,Z4524⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4819 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5748 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2294,(R Z6755 u75 75),Z2294,Z2294⟩,Z3570⟩,⟨⟨(R u71 Z332 71),Z5266,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1692 65),(R Z5972 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6865,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3860⟩,⟨⟨(R Z651 u93 93),(R (R Z5411 u90 90) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1873,(R Z6236 u80 80),Z1873,Z1873⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7827,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z4296 u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5559 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126),Z4631⟩⟩,⟨⟨⟨Z141,Z4853,Z141,Z141⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5782 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2348,(R Z6782 u80 80),Z2348,Z2348⟩,Z3663⟩,⟨⟨(R u1 Z389 1),Z5301,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1746,Z6014,Z1746,Z1746⟩,⟨(R u52 Z2623 52),(R Z7079 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3883⟩,⟨⟨(R u7 Z722 7),Z5449,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z6304 u80 80),Z1924,Z1924⟩,(R u121 Z2954 121),(R Z4354 u117 117)⟩,⟨⟨Z1023,(R (R Z5582 u93 93) u117 117),Z1023,Z1023⟩,⟨Z2173,(R Z6544 u28 28),Z2173,Z2173⟩,Z3331,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4731 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5693,Z1108,Z1108⟩,⟨Z2253,Z6660,Z2253,Z2253⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4903 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1439 96),(R Z5843 u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2423 u43 43),Z6811,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3758⟩,⟨⟨Z547,(R Z5361 u90 90),Z547,Z547⟩,⟨(R Z1790 u43 43),Z6116,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7262 u75 75),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z4041⟩,⟨⟨(R u65 Z845 65),(R Z5490 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6368,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z3019 57),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4795 u90 90) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z5726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2276 107),(R Z6738 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3524⟩,⟨⟨(R u71 Z319 71),Z5250,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5906,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6842 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3809⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R (R Z5393 u90 90) u117 117),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u52 Z1838 52),(R Z6184 u75 75),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u62 Z2790 62),(R Z7588 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4272 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5528 u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2071 104),Z6424,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R Z3118 u116 116) u128 128),Z4546⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4824 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1222 96),(R Z5764 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2308,(R Z6760 u75 75),Z2308,Z2308⟩,Z3589⟩,⟨⟨(R u7 Z336 7),Z5271,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1700 65),Z5980,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z6871,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5419 u93 93),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1888,Z6252,Z1888,Z1888⟩,(R u57 Z2942 57),(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z969,(R Z5564 u93 93),Z969,Z969⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231,Z4642⟩⟩,⟨⟨⟨Z163,Z4863,Z163,Z163⟩,⟨Z1358,(R Z5819 u117 117),Z1358,Z1358⟩,⟨(R u62 Z2360 62),(R Z6789 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3675⟩,⟨⟨(R u65 Z431 65),(R (R Z5309 u117 117) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1753,(R Z6036 u75 75),Z1753,Z1753⟩,⟨Z2656,Z7100,Z2656,Z2656⟩,Z3990⟩,⟨⟨(R u71 Z746 71),Z5454,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1950 u40 40),(R Z6316 u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u121 Z2958 121),Z4364⟩,⟨⟨Z1046,Z5657,Z1046,Z1046⟩,⟨Z2185,(R Z6568 u28 28),Z2185,Z2185⟩,Z3351,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4772,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5700,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2257,Z6708,Z2257,Z2257⟩,Z3446⟩,⟨⟨Z270,(R (R Z5204 u90 90) u117 117),Z270,Z270⟩,⟨(R Z1469 u30 30),(R Z5852 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,Z6817,Z2429,Z2429⟩,Z3763⟩,⟨⟨Z553,(R Z5366 u90 90),Z553,Z553⟩,⟨(R u107 Z1799 107),(R Z6130 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2726,(R Z7403 u80 80),Z2726,Z2726⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5498 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),Z6376,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3031 57),Z4486⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z5733,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2280,Z6744,Z2280,Z2280⟩,Z3546⟩,⟨⟨(R u71 Z324 71),(R Z5254 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5942,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u104 Z2491 104),Z6853,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3830⟩,⟨⟨Z618,(R Z5398 u90 90),Z618,Z618⟩,⟨(R u104 Z1851 104),(R (R Z6196 u28 28) u75 75),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2837,Z7614,Z2837,Z2837⟩,(R Z4283 u90 90)⟩,⟨⟨Z917,(R Z5535 u93 93),Z917,Z917⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6448,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3124,Z4570⟩⟩,⟨⟨⟨Z88,Z4841,Z88,Z88⟩,⟨(R u57 Z1239 57),Z5769,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,Z6767,Z2318,Z2318⟩,Z3596⟩,⟨⟨(R u7 Z342 7),Z5287,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1723,(R Z5990 u28 28),Z1723,Z1723⟩,⟨Z2585,(R (R Z7038 u75 75) u80 80),Z2585,Z2585⟩,Z3875⟩,⟨⟨Z705,(R Z5426 u93 93),Z705,Z705⟩,⟨Z1897,Z6268,Z1897,Z1897⟩,(R u57 Z2946 57),Z4322⟩,⟨⟨(R u20 Z976 20),(R (R Z5568 u93 93) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,Z3318,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z189,Z4881,Z189,Z189⟩,⟨(R Z1365 u28 28),Z5826,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z6795,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3710⟩,⟨⟨(R u78 Z467 78),(R Z5325 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1757,Z6052,Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z7155,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3996 u93 93)⟩,⟨⟨(R Z780 u14 14),(R Z5463 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u104 Z1961 104),(R Z6336 u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2962 121),(R Z4390 u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5666,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2216 107),Z6588,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3375,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5709,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,Z6724,Z2261,Z2261⟩,Z3472⟩,⟨⟨(R u78 Z291 78),Z5211,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1566,(R Z5858 u117 117),Z1566,Z1566⟩,⟨(R u107 Z2438 107),Z6822,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3778⟩,⟨⟨Z561,(R Z5374 u90 90),Z561,Z561⟩,⟨Z1818,Z6156,Z1818,Z1818⟩,⟨Z2740,(R Z7461 u80 80),Z2740,Z2740⟩,Z4224⟩,⟨⟨(R u20 Z866 20),(R Z5504 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u104 Z2058 104),Z6392,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 Z3048 121),Z4495⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4814 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z5738,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2285,(R Z6751 u75 75),Z2285,Z2285⟩,Z3564⟩,⟨⟨(R u71 Z328 71),Z5261,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1663 1),(R Z5962 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6859,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3841⟩,⟨⟨Z625,(R (R Z5404 u90 90) u117 117),Z625,Z625⟩,⟨Z1859,(R Z6212 u75 75),Z1859,Z1859⟩,⟨(R u120 Z2857 120),(R Z7751 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4291 u90 90)⟩,⟨⟨Z928,(R Z5543 u93 93),Z928,Z928⟩,⟨(R u57 Z2089 57),Z6464,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4845 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1277 121),Z5774,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,Z6773,Z2342,Z2342⟩,Z3620⟩,⟨⟨(R u71 Z366 71),Z5293,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1740,Z6000,Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7050 u75 75),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3879⟩,⟨⟨(R u7 Z714 7),Z5444,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u117 117),Z6292,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2950 121),Z4344⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5575 u93 93),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2161,Z6532,Z2161,Z2161⟩,Z3322,Z4666⟩⟩,⟨⟨⟨Z194,Z4887,Z194,Z194⟩,⟨(R Z1388 u75 75),(R Z5831 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2388 126),Z6799,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3733⟩,⟨⟨(R u78 Z484 78),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1761,Z6068,Z1761,Z1761⟩,⟨(R u52 Z2668 52),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4018⟩,⟨⟨Z811,Z5471,Z811,Z811⟩,⟨(R u7 Z1990 7),Z6352,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4400 u93 93)⟩,⟨⟨Z1077,Z5681,Z1077,Z1077⟩,⟨(R u107 Z2223 107),Z6604,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3384,(R Z4714 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4719 u117 117) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),Z5688,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6632,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4896,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1426 96),(R Z5839 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,Z3754⟩,⟨⟨(R Z518 u43 43),(R Z5357 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1771,Z6108,Z1771,Z1771⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7212 u75 75),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z4030⟩,⟨⟨(R u1 Z830 1),(R Z5487 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1997 7),(R Z6363 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4792 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2273 107),Z6734,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3509⟩,⟨⟨(R u7 Z310 7),(R Z5233 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1579,(R (R Z5871 u117 117) u127 127),Z1579,Z1579⟩,⟨Z2461,Z6835,Z2461,Z2461⟩,Z3803⟩,⟨⟨Z592,(R Z5380 u90 90),Z592,Z592⟩,⟨(R u52 Z1828 52),(R (R Z6176 u75 75) u80 80),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2780 62),(R Z7502 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4254 u90 90)⟩,⟨⟨Z897,(R Z5525 u93 93),Z897,Z897⟩,⟨(R u104 Z2067 104),(R Z6412 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u52 Z3079 52),Z4528⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4820 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1210 96),(R (R Z5749 u117 117) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2295,(R Z6756 u75 75),Z2295,Z2295⟩,Z3572⟩,⟨⟨(R u71 Z333 71),(R Z5267 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨(R u78 Z683 78),(R (R Z5413 u90 90) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1876,Z6240,Z1876,Z1876⟩,(R u57 Z2938 57),(R Z4306 u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5560 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6492,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3205 126),Z4632⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4854,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1341,(R Z5784 u117 117),Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3665⟩,⟨⟨(R u1 Z398 1),(R Z5302 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1749,Z6016,Z1749,Z1749⟩,⟨Z2632,Z7082,Z2632,Z2632⟩,Z3886⟩,⟨⟨(R u7 Z723 7),(R Z5450 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R Z6308 u80 80),Z1931,Z1931⟩,(R u121 Z2955 121),(R Z4355 u117 117)⟩,⟨⟨Z1027,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1027,Z1027⟩,⟨Z2175,(R Z6548 u28 28),Z2175,Z2175⟩,Z3333,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4732 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5694 u117 117),Z1114,Z1114⟩,⟨Z2254,Z6664,Z2254,Z2254⟩,Z3430⟩,⟨⟨Z247,(R Z5193 u90 90),Z247,Z247⟩,⟨(R (R Z1444 u84 84) u90 90),Z5845,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2425,Z6812,Z2425,Z2425⟩,Z3759⟩,⟨⟨Z548,(R (R Z5362 u90 90) u127 127),Z548,Z548⟩,⟨(R Z1791 u43 43),Z6120,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7265 u75 75),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z4042⟩,⟨⟨(R u65 Z847 65),Z5492,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6370,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3020 57),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4797 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R Z5728 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2277 107),Z6740,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3530⟩,⟨⟨(R u71 Z320 71),Z5251,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1637 96),Z5910,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6844 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3820⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R Z5395 u90 90),(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R u104 Z1845 104),(R Z6188 u75 75),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2792 62),(R Z7590 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5530 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6428,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R (R Z3119 u116 116) u128 128),Z4548⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4825 u93 93) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5766,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2310,(R Z6761 u75 75),Z2310,Z2310⟩,Z3591⟩,⟨⟨(R u7 Z337 7),(R Z5273 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1701 65),Z5984,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6878,Z2560,Z2560⟩,Z3868⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5421 u93 93),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1893,(R Z6256 u28 28),Z1893,Z1893⟩,(R u57 Z2943 57),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u20 Z971 20),(R (R Z5565 u93 93) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2136,Z6502,Z2136,Z2136⟩,(R Z3232 u64 64),Z4643⟩⟩,⟨⟨⟨Z182,Z4866,Z182,Z182⟩,⟨Z1360,Z5821,Z1360,Z1360⟩,⟨(R u62 Z2362 62),(R Z6790 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3677⟩,⟨⟨(R Z436 u75 75),(R Z5315 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨Z2658,Z7104,Z2658,Z2658⟩,Z3992⟩,⟨⟨(R u71 Z751 71),Z5456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1951 104),(R Z6320 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2959 121),(R Z4376 u93 93)⟩,⟨⟨Z1047,Z5661,Z1047,Z1047⟩,⟨Z2186,Z6572,Z2186,Z2186⟩,Z3353,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5703 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2258,(R Z6714 u75 75),Z2258,Z2258⟩,Z3469⟩,⟨⟨(R u78 Z287 78),(R Z5206 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1470 u30 30),(R Z5853 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,Z6818,Z2431,Z2431⟩,Z3769⟩,⟨⟨Z555,(R (R Z5369 u90 90) u117 117),Z555,Z555⟩,⟨(R u107 Z1805 107),(R Z6132 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2731,(R Z7408 u80 80),Z2731,Z2731⟩,Z4196⟩,⟨⟨(R u65 Z854 65),(R Z5499 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),Z6380,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57),Z4490⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4807,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z5734 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2281,Z6745,Z2281,Z2281⟩,Z3548⟩,⟨⟨(R u71 Z325 71),Z5256,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5956,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6855,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3833⟩,⟨⟨(R Z620 u14 14),(R (R Z5399 u90 90) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1853,(R Z6200 u75 75),Z1853,Z1853⟩,⟨Z2839,Z7622,Z2839,Z2839⟩,(R Z4284 u90 90)⟩,⟨⟨(R u20 Z919 20),(R Z5536 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6452,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u62 (R u57 Z3125 57) 62),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4842,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5770 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,Z6768,Z2319,Z2319⟩,Z3610⟩,⟨⟨(R u71 Z361 71),(R Z5288 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1724,(R Z5992 u28 28),Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7042 u75 75),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3876⟩,⟨⟨(R u7 Z707 7),(R (R Z5427 u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,(R u57 Z2947 57),Z4330⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z5570 u93 93),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2157,Z6518,Z2157,Z2157⟩,Z3319,Z4650⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4882 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1368,(R Z5827 u127 127),Z1368,Z1368⟩,⟨(R u126 Z2382 126),(R Z6796 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3712⟩,⟨⟨(R u78 Z473 78),(R (R Z5328 u90 90) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1758,Z6056,Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z7179 u75 75),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4002⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z5466,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u104 Z1963 104),(R Z6340 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2963 121),(R Z4391 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5667,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2217 107),Z6592,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3376,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4787 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5710,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2269 107),Z6727,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3473⟩,⟨⟨(R u78 Z293 78),Z5216,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1568,(R (R Z5859 u117 117) u127 127),Z1568,Z1568⟩,⟨(R u107 Z2440 107),Z6823,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3780⟩,⟨⟨Z564,(R Z5375 u90 90),Z564,Z564⟩,⟨(R u52 Z1821 52),Z6160,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2741,(R Z7470 u80 80),Z2741,Z2741⟩,Z4228⟩,⟨⟨(R u20 Z875 20),(R (R Z5505 u117 117) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6398,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u121 (R u107 Z3058 107) 121),Z4506⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4815 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),(R Z5739 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2286,(R Z6752 u75 75),Z2286,Z2286⟩,Z3566⟩,⟨⟨(R u71 Z329 71),Z5262,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1666 1),(R Z5964 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨(R u78 Z626 78),(R Z5406 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u104 Z1862 104),(R Z6220 u75 75),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2858 120),Z7799,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4292 u90 90)⟩,⟨⟨Z943,(R Z5544 u93 93),Z943,Z943⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6468,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5777,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2344,Z6776,Z2344,Z2344⟩,Z3644⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5294 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1741,Z6002,Z1741,Z1741⟩,⟨Z2613,(R Z7071 u80 80),Z2613,Z2613⟩,Z3880⟩,⟨⟨(R u7 Z716 7),Z5446,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u117 117),(R Z6294 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2951 121),Z4350⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R (R Z5576 u93 93) u127 127),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2162,(R Z6536 u28 28),Z2162,Z2162⟩,Z3324,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4889,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1390 u75 75),(R Z5833 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6802,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3735⟩,⟨⟨(R Z490 u90 90),(R (R Z5338 u90 90) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1762,Z6076,Z1762,Z1762⟩,⟨(R u52 Z2669 52),(R (R Z7198 u75 75) u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4019⟩,⟨⟨(R u1 Z814 1),Z5481,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z6354,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4403 u93 93)⟩,⟨⟨Z1079,Z5682,Z1079,Z1079⟩,⟨(R u107 Z2236 107),Z6608,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3385,(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4720 u117 117) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z5691,Z1103,Z1103⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6644,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4899 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1427 96),Z5841,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2403,Z6809,Z2403,Z2403⟩,Z3756⟩,⟨⟨(R Z519 u43 43),(R Z5358 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1787 u43 43),(R Z6112 u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2680 52),(R Z7220 u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4031⟩,⟨⟨(R u65 Z840 65),Z5488,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6364 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4793 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5716 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2274 107),Z6735,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3519⟩,⟨⟨(R u7 Z317 7),Z5247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1584 96),(R Z5886 u75 75),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6840 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3805⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5390 u90 90),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u52 Z1832 52),(R Z6178 u75 75),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2781 62),Z7506,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z909,(R Z5526 u93 93),Z909,Z909⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6416,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R (R Z3094 u28 28) u64 64),Z4534⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4821 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1212 120),Z5761,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2299,(R Z6757 u75 75),Z2299,Z2299⟩,Z3574⟩,⟨⟨Z334,Z5269,Z334,Z334⟩,⟨(R u65 Z1695 65),Z5976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1879,Z6244,Z1879,Z1879⟩,(R u57 Z2940 57),(R Z4307 u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5561 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6494 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4857,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1352,(R Z5788 u127 127),Z1352,Z1352⟩,⟨(R u62 Z2354 62),(R Z6785 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3666⟩,⟨⟨(R u1 Z402 1),Z5305,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1750,Z6020,Z1750,Z1750⟩,⟨Z2651,Z7096,Z2651,Z2651⟩,Z3984⟩,⟨⟨(R u7 Z725 7),Z5452,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1945 u40 40),(R (R Z6310 u28 28) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z2956 121),(R Z4356 u117 117)⟩,⟨⟨Z1032,Z5653,Z1032,Z1032⟩,⟨Z2177,(R Z6554 u28 28),Z2177,Z2177⟩,Z3337,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4768 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5696,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2255,Z6672,Z2255,Z2255⟩,Z3443⟩,⟨⟨(R Z268 u14 14),(R Z5197 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1459,(R Z5846 u127 127),Z1459,Z1459⟩,⟨(R Z2427 u43 43),Z6814,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3760⟩,⟨⟨Z550,(R Z5363 u90 90),Z550,Z550⟩,⟨Z1794,Z6124,Z1794,Z1794⟩,⟨Z2722,Z7367,Z2722,Z2722⟩,Z4044⟩,⟨⟨(R u65 Z849 65),(R Z5495 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z6372,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57),Z4474⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4798 u90 90) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5730,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2278 107),Z6741,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3531⟩,⟨⟨(R u71 Z321 71),Z5252,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5918,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u104 Z2482 104),(R Z6845 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3823⟩,⟨⟨Z599,(R (R Z5396 u90 90) u127 127),Z599,Z599⟩,⟨Z1848,(R Z6192 u75 75),Z1848,Z1848⟩,⟨Z2825,Z7605,Z2825,Z2825⟩,(R Z4276 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5531 u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6436,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R Z3120 u128 128),Z4558⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4838,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1224 120),(R Z5767 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2313,(R Z6763 u75 75),Z2313,Z2313⟩,Z3593⟩,⟨⟨(R u7 Z339 7),Z5275,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2563 52),Z6951,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3873⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5423 u93 93),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,(R u57 Z2944 57),(R Z4313 u93 93)⟩,⟨⟨(R u20 Z973 20),(R Z5566 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2145,Z6506,Z2145,Z2145⟩,(R Z3233 u64 64),Z4644⟩⟩,⟨⟨⟨Z185,Z4877,Z185,Z185⟩,⟨(R Z1363 u28 28),Z5823,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),Z6793,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3707⟩,⟨⟨Z440,(R Z5321 u90 90),Z440,Z440⟩,⟨Z1755,(R Z6044 u80 80),Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z7138,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3994 u93 93)⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5457,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u104 Z1954 104),(R Z6324 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2960 121),(R Z4383 u93 93)⟩,⟨⟨Z1049,Z5664,Z1049,Z1049⟩,⟨Z2187,Z6576,Z2187,Z2187⟩,Z3372,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R (R Z5704 u117 117) u127 127),Z1129,Z1129⟩,⟨Z2259,Z6715,Z2259,Z2259⟩,Z3470⟩,⟨⟨(R u78 Z288 78),(R (R Z5207 u90 90) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1472 u30 30),Z5855,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2432 107),Z6820,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3775⟩,⟨⟨Z557,(R Z5371 u90 90),Z557,Z557⟩,⟨(R u107 Z1808 107),Z6136,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2732,(R Z7412 u80 80),Z2732,Z2732⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5501,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),Z6386,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121),Z4492⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,(R Z6748 u75 75),Z2282,Z2282⟩,Z3550⟩,⟨⟨(R u71 Z326 71),(R Z5257 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5958,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2507,Z6856,Z2507,Z2507⟩,Z3835⟩,⟨⟨(R Z621 u14 14),(R Z5401 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u104 Z1855 104),(R Z6204 u75 75),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2848 u56 56),(R Z7646 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u20 Z922 20),(R (R Z5538 u93 93) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2078 104),(R Z6456 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u62 (R u57 Z3129 57) 62),Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4843,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z5772,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2320,Z6770,Z2320,Z2320⟩,Z3611⟩,⟨⟨(R u71 Z363 71),Z5290,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1726,Z5996,Z1726,Z1726⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7043 u28 28) u75 75),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3877⟩,⟨⟨(R u7 Z710 7),(R Z5429 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1908,Z6280,Z1908,Z1908⟩,(R u57 Z2948 57),Z4332⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R Z5572 u93 93),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2159,Z6520,Z2159,Z2159⟩,Z3320,Z4654⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4884,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1372,(R Z5828 u117 117),Z1372,Z1372⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6797,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3713⟩,⟨⟨(R u78 Z477 78),(R (R Z5333 u90 90) u93 93),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1759,Z6060,Z1759,Z1759⟩,⟨(R Z2664 u116 116),(R Z7185 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4006⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5468,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1975 u118 118),(R Z6348 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2964 121),(R Z4392 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5670,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2220 107),Z6600,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3378,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4788 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z5711,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2270 107),(R Z6731 u75 75),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3501⟩,⟨⟨Z296,(R Z5218 u117 117),Z296,Z296⟩,⟨Z1569,(R Z5862 u127 127),Z1569,Z1569⟩,⟨(R Z2451 u127 127),Z6826,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3782⟩,⟨⟨Z586,(R Z5376 u90 90),Z586,Z586⟩,⟨Z1822,Z6168,Z1822,Z1822⟩,⟨Z2744,Z7490,Z2744,Z2744⟩,Z4232⟩,⟨⟨(R u20 Z877 20),(R Z5521 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z2061 104),Z6400,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z3059 121),Z4508⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4816 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2287,(R Z6753 u75 75),Z2287,Z2287⟩,Z3568⟩,⟨⟨(R u71 Z330 71),Z5263,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2530,Z6862,Z2530,Z2530⟩,Z3858⟩,⟨⟨(R u78 Z629 78),(R (R Z5407 u90 90) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1868 u116 116),(R Z6224 u75 75),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7800,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4294 u90 90)⟩,⟨⟨Z958,(R (R Z5547 u93 93) u117 117),Z958,Z958⟩,⟨(R u121 Z2115 121),Z6472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3191 62),Z4623⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4848 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5778 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2345,(R Z6779 u80 80),Z2345,Z2345⟩,Z3645⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5296,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1743,Z6004,Z1743,Z1743⟩,⟨(R u52 Z2619 52),(R (R Z7072 u28 28) u80 80),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3881⟩,⟨⟨(R u7 Z719 7),Z5447,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1922 u117 117),(R Z6296 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2952 121),Z4352⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R (R Z5577 u93 93) u117 117),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2164,(R Z6538 u28 28),Z2164,Z2164⟩,Z3325,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4890 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1391 u75 75),(R (R Z5834 u117 117) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2391 126),Z6803,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3737⟩,⟨⟨Z514,(R Z5353 u90 90),Z514,Z514⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,⟨(R u52 (R u20 Z2670 20) 52),(R (R Z7199 u75 75) u80 80),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z4022⟩,⟨⟨(R u1 Z817 1),Z5482,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z6356,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4404 u93 93)⟩,⟨⟨Z1082,Z5685,Z1082,Z1082⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6616,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,Z3386,(R Z4716 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25426 ok25426)
