import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864776899422322716) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 8855392017465150701620) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973352457) (lf 7305766411889671651336) (lf 5973352457) (lf 5973352457)) (lf 62129856929895)) (node (node (lf 614411) (lf 954863185889493046) (lf 614411) (lf 614411)) (node (lf 127555161342088) (lf 981890278997311552) (lf 127555161342088) (lf 127555161342088)) (node (lf 16040714439) (lf 7305793440084505690132) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 1543675923) (lf 7084360458003596869660) (lf 1543675923) (lf 1543675923)) (node (lf 1482931) (lf 1103496267042521096) (lf 1482931) (lf 1482931)) (lf 1777753) (lf 3211559)) (node (node (lf 10404368998033136959498) (lf 8264961094718503436332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228309023) (lf 1103478676869480486) (lf 4228309023) (lf 4228309023)) (lf 1585320401457250336) (lf 3539291))) (node (node (node (lf 1335429) (lf 810742499986800684) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 7527136373262611120182) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 1071984263790706696) (lf 981897982156300426) (lf 981897982156300426)) (lf 1974385)) (node (node (lf 112710479093893) (lf 105560230330379) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 8486484170782192386124) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 7305766425083811184672) (lf 123709085556881) (lf 123709085556881)) (lf 7449862207)) (node (node (lf 46732801187861) (lf 8855256896282189807644) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464594523139899412) (lf 1103500665357533196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 52232909840411) (lf 3260721)) (node (node (lf 33537051025429) (lf 8486421102795223040044) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691323553) (lf 1103496269726875696) (lf 106115691323553) (lf 106115691323553)) (lf 876643) (lf 3408231))) (node (node (node (lf 2483101701) (lf 1116987274916986924) (lf 2483101701) (lf 2483101701)) (node (lf 3557072901) (lf 8265096208204882935862) (lf 3557072901) (lf 3557072901)) (node (lf 130305886871693) (lf 8781316788803793485836) (lf 130305886871693) (lf 130305886871693)) (lf 1085498367650955440)) (node (node (lf 1187975) (lf 119855827992666) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 9150593983432754987092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 7305766433879904206896) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 8043735265026314502172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 1103473178237517846) (lf 105015642742935) (lf 105015642742935)) (lf 15101305051) (lf 3162439)) (node (node (lf 990879889489084556) (lf 1035922479409578028) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1103492972668338246) (lf 15235375299) (lf 15235375299)) (lf 13208400242012121219110) (lf 3539313))) (node (node (node (lf 73735) (lf 1008905281906409524) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 9150666024534118629430) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1044953870201716748) (lf 6376005711) (lf 6376005711)) (lf 1859795)) (node (node (lf 5435957257) (lf 136348770959466) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 1117019159479009382) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002017000365523092) (lf 1044957172494745668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927)) (node (node (lf 10134659209) (lf 1116978477548781596) (lf 10134659209) (lf 10134659209)) (node (lf 12819194011) (lf 1103490771094913056) (lf 12819194011) (lf 12819194011)) (lf 12913153249393756454942) (lf 3440973)) (node (node (lf 12819112095) (lf 8265006135112823734324) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 134705745477726) (lf 1630279) (lf 1630279)) (lf 136905372803303) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 954848891969896476) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 981883681927544884) (lf 10805813393) (lf 10805813393)) (node (lf 1477229061658411016) (lf 7674728314962298044424) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 7584210991)) (node (node (lf 1663115) (lf 1035927978913873974) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 1008911876761583680) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223439) (lf 8191291198819703324692) (lf 6510223439) (lf 6510223439)) (lf 2039929)) (node (node (lf 10134659219) (lf 8264952078723155656732) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1103512759717183496) (lf 12282388643) (lf 12282388643)) (lf 8120967257) (lf 3326247)) (node (node (lf 120407060603027) (lf 9150404810258172526636) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 1103496269055787046) (lf 106115691372703) (lf 106115691372703)) (lf 123710025179345) (lf 3408225))) (node (node (node (lf 1335431) (lf 864785695783780396) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 8486367065097252634678) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 6051198665889813790732) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792661942320)) (node (node (lf 7526974222789667537028) (lf 1116998268757737483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316686594672508940) (lf 1008918473831350348) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1008921229322190992) (lf 7674737335355692335136) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 210014103650366)) (node (node (lf 14295408787) (lf 8043645193033766928412) (lf 14295408787) (lf 14295408787)) (node (lf 1098977826827436180) (lf 1103473178103300116) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1558295504352788506) (lf 3473717)) (node (node (lf 33537319477261) (lf 8486457131592242069548) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115624206496) (lf 1103512762401538096) (lf 106115624206496) (lf 106115624206496)) (lf 15504007363) (lf 3391851))) (node (node (node (lf 2483200005) (lf 864790088797028359) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 9150539923744552026166) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301325) (lf 6272613637970259607564) (lf 121510062301325) (lf 121510062301325)) (lf 974899)) (node (node (lf 1695883) (lf 1035951068658057312) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1080980466318524500) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1071984266475061296) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 1252030385236402194) (lf 9150539909450900865052) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1107989974220161174) (lf 1103490770423824406) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101305045) (lf 3293511)) (node (node (lf 2214846491) (lf 7084369478396991160372) (lf 2214846491) (lf 2214846491)) (node (lf 630853) (lf 134705745281094) (lf 630853) (lf 630853)) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 1122439) (lf 98963160465419) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 8486421113790339317824) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 8191048004439824875540) (lf 7449731147) (lf 7449731147)) (lf 2040053)) (node (node (lf 9731940489) (lf 6641602571436743295004) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1103463281693196296) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716441) (lf 1071984267951456326) (lf 16577716441) (lf 16577716441)) (lf 3195163)) (node (node (lf 14563860617) (lf 7527082324569524437036) (lf 14563860617) (lf 14563860617)) (node (lf 12752076954) (lf 134705744969760) (lf 12752076954) (lf 12752076954)) (lf 15101321423) (lf 3342673)) (node (node (lf 14966579355) (lf 9150449850652492824628) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 6124985639985762959368) (lf 15503777987) (lf 15503777987)) (lf 136355549880550) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 1008892084880637963) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 1008905279691817012) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291179273090748661770) (lf 7674737322161552801800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449927759)) (node (node (lf 80999653353768227677749252) (lf 1116992772206690358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 1080969471202246720) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 8191246163922941165590) (lf 62128917192781) (lf 62128917192781)) (lf 1121531563521933528)) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1103469879031496716) (lf 1482805) (lf 1482805)) (lf 16711950553) (lf 3391789)) (node (node (lf 14698143899) (lf 8265006130714777223212) (lf 14698143899) (lf 14698143899)) (node (lf 4362592317) (lf 1103512761730449446) (lf 4362592317) (lf 4362592317)) (lf 123709622460577) (lf 3514795))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 7822338321638029361206) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104460) (lf 7010429357724455305228) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507192074417)) (node (node (lf 139271) (lf 1117004867103031372) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 1117004865827848268) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898653840) (lf 7969759141945038684196) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260675)) (node (node (lf 12147990677) (lf 8855301932278463594524) (lf 12147990677) (lf 12147990677)) (node (lf 4228309031) (lf 1103490770289606676) (lf 4228309031) (lf 4228309031)) (lf 122610245066907) (lf 3277113)) (node (node (lf 10478020865789331144716) (lf 8486484153190006341676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 1103500668712976446) (lf 13356277955) (lf 13356277955)) (lf 23891558468) (lf 3539307))) (node (node (node (lf 13221568645) (lf 918833285130780679) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 9150566945342316298294) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 7969714092754625363980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1666396739890462770)) (node (node (lf 927828394321723526) (lf 1117015861950873696) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4228243495) (lf 8855446081551400173658) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 7674737355146901635140) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 12282159251) (lf 8855419025868775440412) (lf 12282159251) (lf 12282159251)) (node (lf 4362526773) (lf 134705744887830) (lf 4362526773) (lf 4362526773)) (lf 14832803997) (lf 3457353)) (node (node (lf 2080595991) (lf 8264961099116549947444) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 134705745313866) (lf 117111747289283) (lf 117111747289283)) (lf 131407143297191) (lf 3424633))) (node (node (node (lf 1122313) (lf 1116991671687872519) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 8043735284817523802176) (lf 15637733513) (lf 15637733513)) (node (lf 14027448523) (lf 7674566191972782178324) (lf 14027448523) (lf 14027448523)) (lf 991351)) (node (node (lf 10805715081) (lf 7822194192156302082076) (lf 10805715081) (lf 10805715081)) (node (lf 16174817457) (lf 1103472077786349576) (lf 16174817457) (lf 16174817457)) (node (lf 14966907031) (lf 1071984269159415896) (lf 14966907031) (lf 14966907031)) (lf 3490077)) (node (node (lf 14563942537) (lf 8486313016404165951532) (lf 14563942537) (lf 14563942537)) (node (lf 4362575917) (lf 1103489671851704356) (lf 4362575917) (lf 4362575917)) (lf 1008928926708908190) (lf 3473749)) (node (node (lf 8191210140627843104918) (lf 8486421107193269551156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973270597) (lf 7231799291609604079624) (lf 5973270597) (lf 5973270597)) (lf 1630363545429098538) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949681536499740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 9150620987438333214772) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 8191291192222633558024) (lf 120410282221763) (lf 120410282221763)) (lf 131957436235982)) (node (node (lf 95118293082253) (lf 1008911878707740736) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8486457149184428113996) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 7453250302382673575962) (lf 123709085573325) (lf 123709085573325)) (lf 2007261)) (node (node (lf 7748434236364146507923) (lf 8043600157037493141532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074917) (lf 1103486371706159116) (lf 4094074917) (lf 4094074917)) (lf 16711885013) (lf 3522861)) (node (node (lf 18143888236565) (lf 9150449846254446313516) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575921) (lf 134705745051690) (lf 4362575921) (lf 4362575921)) (lf 1013431976446263456) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 94567328989228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 918834386655871030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 7674512144379207122956) (lf 121510062301387) (lf 121510062301387)) (lf 132506789224625)) (node (node (lf 385031) (lf 116555346771979) (lf 385031) (lf 385031)) (node (lf 792728653582860428) (lf 9150566961834990714964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 8191246172719034187814) (lf 5704933395) (lf 5704933395)) (lf 3416479)) (node (node (lf 14295670933) (lf 8265060165114212745244) (lf 14295670933) (lf 14295670933)) (node (lf 34638307680295) (lf 134705744871444) (lf 34638307680295) (lf 34638307680295)) (lf 999920078253867162) (lf 3350935)) (node (node (lf 86322065875085) (lf 8486511174787770613804) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1103500669115629636) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3408241))) (node (node (node (lf 11074183301) (lf 954862086109429812) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 9150593966940080570422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898083468) (lf 7969732107153134878732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219)) (node (node (lf 3288473613) (lf 1117019160754192486) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 9150666044325327929434) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 8191291225207982391364) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 1499287) (lf 8855446047466539712540) (lf 1499287) (lf 1499287)) (node (lf 171528109342772) (lf 1103472079396962336) (lf 171528109342772) (lf 171528109342772)) (lf 6510338139) (lf 3244363)) (node (node (lf 6375596055) (lf 9150404814656219037748) (lf 6375596055) (lf 6375596055)) (node (lf 112163408068740) (lf 1103512764549021776) (lf 112163408068740) (lf 112163408068740)) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 1138699) (lf 864791193073483830) (lf 1138699) (lf 1138699)) (node (lf 15637815433) (lf 8855392024062220468288) (lf 15637815433) (lf 15637815433)) (node (lf 13893198023) (lf 1044925283435839508) (lf 13893198023) (lf 13893198023)) (lf 974903)) (node (node (lf 14027071633) (lf 774704904928591900) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1103486371437723656) (lf 1466419) (lf 1466419)) (lf 1108007568621060246) (lf 3244321)) (node (node (lf 118757994446984) (lf 7084369473998944649260) (lf 118757994446984) (lf 118757994446984)) (node (lf 4094009373) (lf 1103500666968145956) (lf 4094009373) (lf 4094009373)) (lf 53332689952801) (lf 3391835)) (node (node (lf 87046201075363972919820304) (lf 8043735278220454035508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973270537) (lf 7305658325498614562824) (lf 5973270537) (lf 5973270537)) (lf 16175177901) (lf 810733703893778460))))) (node (node (node (node (node (lf 90117) (lf 918820090991050759) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 9150539922645040398388) (lf 12953329823) (lf 12953329823)) (node (lf 1477229061658427460) (lf 7674701293364533772296) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 7584211051)) (node (node (lf 1155211) (lf 981884783385329718) (lf 1155211) (lf 1155211)) (node (lf 127555161325704) (lf 8855419045659984740416) (lf 127555161325704) (lf 127555161325704)) (node (lf 16040845519) (lf 7674728321559367811092) (lf 16040845519) (lf 16040845519)) (lf 2023655)) (node (node (lf 1812111379) (lf 7527082315773431414812) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1103500665089097736) (lf 12148170915) (lf 12148170915)) (lf 6510288981) (lf 3227943)) (node (node (lf 10671595675) (lf 8486322023603420708908) (lf 10671595675) (lf 10671595675)) (node (lf 11732417495893667069982) (lf 1103486373450989606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 12986944728738332016672) (lf 3318163))) (node (node (node (lf 1597573) (lf 810742494416699403) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 7822284278442500816950) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 5534689831825006821388) (lf 981896882577490058) (lf 981896882577490058)) (lf 62129856716849)) (node (node (lf 112711552835717) (lf 105562445267008) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 981896876067078220) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 7674728328156437577760) (lf 132505178579089) (lf 132505178579089)) (lf 210014640652382)) (node (node (lf 46732801122309) (lf 9150404801462079504412) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 1103503963892465676) (lf 99517816152213) (lf 99517816152213)) (lf 1558297154224275530) (lf 3309873)) (node (node (lf 33537051025421) (lf 918828889097732140) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115624206496) (lf 1103500667773452336) (lf 106115624206496) (lf 106115624206496)) (lf 811075) (lf 3424615))) (node (node (node (lf 4630585349) (lf 819754091852234759) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 8486457137089800208438) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301381) (lf 6272586616372495335436) (lf 121510062301381) (lf 121510062301381)) (lf 1085497268139327664)) (node (node (lf 1302673) (lf 119853881704459) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1035944469642133588) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 7305793455477668479024) (lf 1794259) (lf 1794259)) (lf 3227913)) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1103478675795738646) (lf 135802505322663) (lf 135802505322663)) (lf 14832853205) (lf 3211591)) (node (node (lf 990878240020267148) (lf 9150620983040286703660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1103496271203270726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726957799) (lf 3359091))) (node (node (node (lf 188423) (lf 1035926879402246196) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 7822338327135587500096) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 7305586274501646270484) (lf 7449747535) (lf 7449747535)) (lf 1859763)) (node (node (lf 3288604689) (lf 1117024658043895920) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 9150666050922397696102) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834291348) (lf 7969930297422576746566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277079)) (node (node (lf 14563860629) (lf 9150666010240467468316) (lf 14563860629) (lf 14563860629)) (node (lf 12013887643) (lf 1103496268653133856) (lf 12013887643) (lf 12013887643)) (lf 15101321435) (lf 3457357)) (node (node (lf 14966595743) (lf 8486367063997741006900) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 1103512765488545886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145191) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 954848888546885643) (lf 548871) (lf 548871)) (node (lf 12953329821) (lf 8855419039062914973748) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 7969876220142187741192) (lf 1663051) (lf 1663051)) (lf 7449960551)) (node (node (lf 1155085) (lf 100064618692662) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9150593972437638709312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 8781370837496880168982) (lf 62128917192783) (lf 62128917192783)) (lf 206716307161176)) (node (node (lf 10403094675) (lf 8486313007608072929308) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1103463281961631756) (lf 12282388627) (lf 12282388627)) (lf 15101272277) (lf 3162411)) (node (node (lf 14698127515) (lf 7527136367765052981292) (lf 14698127515) (lf 14698127515)) (node (lf 12819292319) (lf 1103500667102363686) (lf 12819292319) (lf 12819292319)) (lf 123710025179297) (lf 3440993))) (node (node (node (lf 1597575) (lf 954857688062918700) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 864791191127326774) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 6124985642184786214924) (lf 44535388921869) (lf 44535388921869)) (lf 202317723467824)) (node (node (lf 7527046280383705464964) (lf 1008918476045942860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316684945203691532) (lf 8855446073854818779212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080978823360118928) (lf 7969885240535582031904) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139)) (node (node (lf 99516339626131) (lf 8265006121918684200988) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 1103478675661520916) (lf 134152566636692) (lf 134152566636692)) (lf 121510733439179) (lf 3506485)) (node (node (lf 33537050976269) (lf 954857686116761644) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953452704) (lf 1103489673596534846) (lf 12953452704) (lf 12953452704)) (lf 15504007331) (lf 3441003))) (node (node (node (lf 9463472261) (lf 864790093561856052) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8265123229802647207990) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323533) (lf 7231844329804901122060) (lf 130306155323533) (lf 130306155323533)) (lf 811091)) (node (node (lf 1302663) (lf 123154362876000) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1117009263874359380) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7674737351848366751806) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 1252030384766599174) (lf 8265123215508996046876) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1107986125593821334) (lf 1103492969447112726) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101305037) (lf 3342663)) (node (node (lf 2214846487) (lf 7527091336166825705524) (lf 2214846487) (lf 2214846487)) (node (lf 696389) (lf 1103512763877933126) (lf 696389) (lf 696389)) (lf 131407143526567) (lf 3252619))) (node (node (node (lf 1237127) (lf 98965375500340) (lf 1237127) (lf 1237127)) (node (lf 15637733541) (lf 918839884214009920) (lf 15637733541) (lf 15637733541)) (node (lf 6375989319) (lf 6272613642368306118676) (lf 6375989319) (lf 6375989319)) (lf 2007253)) (node (node (lf 10805715085) (lf 6715389547731715719196) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 1103464381204840456) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967054487) (lf 8191327260602071187536) (lf 14967054487) (lf 14967054487)) (lf 3244315)) (node (node (lf 10805747849) (lf 7822230229749414133804) (lf 10805747849) (lf 10805747849)) (node (lf 11946770586) (lf 1103473179177041956) (lf 11946770586) (lf 11946770586)) (lf 15101321375) (lf 3375445)) (node (node (lf 12819095703) (lf 7822338320538517733428) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 7231790284410349322248) (lf 15503843527) (lf 15503843527)) (lf 61030076801099) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 1008892087766876188) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 8855446060660679245876) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385788735498) (lf 7969885227341442498568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110620845065368920025317422)) (node (node (lf 81000833945388945089052676) (lf 1116992771199516683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1116998268758081600) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 8781587010278994346006) (lf 7584096337) (lf 7584096337)) (lf 136905574121688)) (node (node (lf 14161207443) (lf 7084369465202851627036) (lf 14161207443) (lf 14161207443)) (node (lf 4094074931) (lf 1103472078054785036) (lf 4094074931) (lf 4094074931)) (lf 1843417) (lf 3440941)) (node (node (lf 14698111123) (lf 8486367059599694495788) (lf 14698111123) (lf 14698111123)) (node (lf 4362592305) (lf 1103489672254357546) (lf 4362592305) (lf 4362592305)) (lf 1013431976714764496) (lf 3375461))) (node (node (node (lf 1335443) (lf 1035922479140667399) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8043699250522946633782) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 7231790286609372577804) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507191877809)) (node (node (lf 253969) (lf 1008922873824018516) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 9150666036628746534988) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 7969786163542802956324) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 14295474325) (lf 9150449837458353291292) (lf 14295474325) (lf 14295474325)) (node (lf 4228309015) (lf 1103496267847827476) (lf 4228309015) (lf 4228309015)) (lf 122610245001371) (lf 3309885)) (node (node (lf 10478020867438799912972) (lf 981879283881033772) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624713411) (lf 134705745215550) (lf 13624713411) (lf 13624713411)) (lf 23891558436) (lf 3285391))) (node (node (node (lf 10000375941) (lf 918833289090400308) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 8486511180285328752694) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 8191075021639542636556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669)) (node (node (lf 1187857) (lf 1117015860944044043) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 9150593986731289870426) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 7969885260326791331908) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 1237139) (lf 9150566931048665137180) (lf 1237139) (lf 1237139)) (node (lf 8120623157) (lf 1103469879971020826) (lf 8120623157) (lf 8120623157)) (lf 14832738461) (lf 3490121)) (node (node (lf 4228112411) (lf 8486322028001467220020) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1103500669920936016) (lf 117111747289221) (lf 117111747289221)) (lf 135805189808295) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 1116991672695062580) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 8265096213702441074752) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 8191075026037589147668) (lf 14027448519) (lf 14027448519)) (lf 8121147495)) (node (node (lf 11879456905) (lf 8043555121041219354652) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 1103473177297993736) (lf 16174686353) (lf 16174686353)) (lf 16577716375) (lf 3522845)) (node (node (lf 87970997764232) (lf 810742498040643628) (lf 87970997764232) (lf 87970997764232)) (node (lf 4362575901) (lf 1103490771363348516) (lf 4362575901) (lf 4362575901)) (lf 1843297) (lf 3490133)) (node (node (lf 1318945) (lf 918833287144243252) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 7305631303900850290696) (lf 4765294601) (lf 4765294601)) (lf 1630363545428901930) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 1080962874132480052) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416439491) (lf 1044949471886704648) (lf 120410416439491) (lf 120410416439491)) (lf 16108085454)) (node (node (lf 112710479126669) (lf 1008911876090232843) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538124898341) (lf 954875278302806092) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178595533) (lf 7674611231267590848538) (lf 132505178595533) (lf 132505178595533)) (lf 1941725)) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 1103489670241091596) (lf 4094074901) (lf 4094074901)) (lf 16711950553) (lf 3178801)) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575905) (lf 1103486374122078256) (lf 4362575905) (lf 4362575905)) (lf 1013430876934635680) (lf 3506533))) (node (node (node (lf 1089541) (lf 1080958477629521964) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 8855355989767643299894) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 7969660049559096819724) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919587536)) (node (node (lf 385055) (lf 1117009264881107028) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 8486511196778003169364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745107) (lf 8781587019075087368230) (lf 1745107) (lf 1745107)) (lf 3482023)) (node (node (lf 99516339626117) (lf 918820093004709916) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680279) (lf 1103512760522489876) (lf 34638307680279) (lf 34638307680279)) (lf 999920078253801626) (lf 3408193)) (node (node (lf 88521223348365) (lf 1008900881645305900) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1103503967650562116) (lf 14161600707) (lf 14161600707)) (lf 56631493189671) (lf 3441009))) (node (node (node (lf 13221666949) (lf 954862086377865268) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1035927976967716918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8191093036038052151308) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 5435957261) (lf 131948912394251) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 9150621011627589025888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 1044949475913236548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326223)) (node (node (lf 12282159251) (lf 9150593952646429409308) (lf 12282159251) (lf 12282159251)) (node (lf 171531867439156) (lf 1103478676466827296) (lf 171531867439156) (lf 171531867439156)) (lf 6510338127) (lf 3342667)) (node (node (lf 6375858207) (lf 7527136372163099492404) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 1103503968992739416) (lf 116561454579844) (lf 116561454579844)) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 9150539929242110165056) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 7305658332095684329492) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 14027202705) (lf 8855211860285916020764) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1103489669972656136) (lf 3691421747) (lf 3691421747)) (lf 1108004269683425430) (lf 3277089)) (node (node (lf 118757994430600) (lf 7527091331768779194412) (lf 118757994430600) (lf 118757994430600)) (node (lf 11658630518499183001628) (lf 1103503965503078436) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 53332287299617) (lf 3440987)) (node (node (lf 10625756967207516225552) (lf 8265096207105371308084) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973352517) (lf 7231916385199915925512) (lf 5973352517) (lf 5973352517)) (lf 15906480301) (lf 810733704162213916))))) (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 8265123228703135580212) (lf 15100813471) (lf 15100813471)) (node (lf 1477224662940811272) (lf 7969849198544423469064) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 7584211047)) (node (node (lf 1269899) (lf 1008906381149601846) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 9150566950839874437184) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 8191237155624174780436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781943)) (node (node (lf 1812127763) (lf 7822230220953321111580) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1103503963624030216) (lf 12148170899) (lf 12148170899)) (lf 66526963769429) (lf 3260711)) (node (node (lf 120407194837147) (lf 819749697295401004) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575607) (lf 1103489671985922086) (lf 12953575607) (lf 12953575607)) (lf 1585320401054597152) (lf 3342687))) (node (node (node (lf 1138823) (lf 810742500255236140) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 8043645207327418089526) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 5682263784414951669772) (lf 981897982089117834) (lf 981897982089117834)) (lf 202317723713616)) (node (node (lf 112711552966797) (lf 1116998268757737479) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124849165) (lf 9150566957436944203852) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 7969876233336327274528) (lf 132506252353681) (lf 132506252353681)) (lf 210014640652350)) (node (node (lf 10537312403) (lf 7527136358968959959068) (lf 10537312403) (lf 10537312403)) (node (lf 134152566751396) (lf 134705744805900) (lf 134152566751396) (lf 134152566751396)) (lf 1558297154224275482) (lf 3375413)) (node (node (lf 18143888187405) (lf 9150503889449974857772) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567408) (lf 1103503966308384816) (lf 12953567408) (lf 12953567408)) (lf 811043) (lf 3457383))) (node (node (node (lf 1409392645) (lf 819754097288069172) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 954863183674900534) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323589) (lf 7674539165976971395084) (lf 130306155323589) (lf 130306155323589)) (lf 974947)) (node (node (lf 1695889) (lf 1117012563415990362) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855473099850629562452) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 7674728336952530599984) (lf 1728707) (lf 1728707)) (lf 3260681)) (node (node (lf 10256632915856606773254) (lf 954848890023739420) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855784546461073558) (lf 1103486372377247766) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832853197) (lf 3227975)) (node (node (lf 990879889489035404) (lf 1116987273641803820) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 1103500669249847366) (lf 1613893) (lf 1613893)) (lf 131407277777095) (lf 3391859))) (node (node (node (lf 319495) (lf 98963160465415) (lf 319495) (lf 319495)) (node (lf 1035927981061849222) (lf 8043699256020504772672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 6272586620770541846548) (lf 5302214727) (lf 5302214727)) (lf 1728691)) (node (node (lf 5436088337) (lf 1117024657037197323) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 1117024657037197418) (lf 11879686289) (lf 11879686289)) (node (lf 14564352199) (lf 1044949476047454278) (lf 14564352199) (lf 14564352199)) (lf 3293463)) (node (node (lf 10805764233) (lf 6715425585324827770924) (lf 10805764233) (lf 10805764233)) (node (lf 12752142506) (lf 1103500666699710496) (lf 12752142506) (lf 12752142506)) (lf 123710025195727) (lf 3490125)) (node (node (lf 10671579287) (lf 864790091615698996) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 134706148212846) (lf 13893165251) (lf 13893165251)) (lf 16712016103) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 1008892084880637959) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 9150566944242804670516) (lf 15100813469) (lf 15100813469)) (node (lf 58829979623499) (lf 8191237149027105013768) (lf 58829979623499) (lf 58829979623499)) (lf 7449960527)) (node (node (lf 42333143932933) (lf 100064887128118) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994736874783047434250) (lf 1035933474525855808) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223437) (lf 7305793441184017317910) (lf 6510223437) (lf 6510223437)) (lf 136905708437736)) (node (node (lf 14161191059) (lf 810733701947621404) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1103464381473275916) (lf 1466531) (lf 1466531)) (lf 16711885013) (lf 3195179)) (node (node (lf 10671579283) (lf 7822284272944942678060) (lf 10671579283) (lf 10671579283)) (node (lf 105565935550622) (lf 1103503965637296166) (lf 105565935550622) (lf 105565935550622)) (lf 123710025113761) (lf 3473761))) (node (node (node (lf 1204363) (lf 954857688331354156) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 8855301946572114755638) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 6272559594774731063308) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107241)) (node (node (lf 7527046286980976582794) (lf 112157300195339) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068316686594672459788) (lf 9150593979034708475980) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8855446076609906966672) (lf 7969930276531855818784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227907)) (node (node (lf 117110136283283) (lf 8486367050803601473564) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1103486372243030036) (lf 1499191) (lf 1499191)) (lf 121510733373595) (lf 3522869)) (node (node (lf 10478020867438799962132) (lf 9150539918246993887276) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 1103490773108179006) (lf 1597507) (lf 1597507)) (lf 126459072495778) (lf 3457387))) (node (node (node (lf 10000343173) (lf 864790088797028363) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 981884781439172662) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 7305631306099873546252) (lf 121509793800333) (lf 121509793800333)) (lf 811059)) (node (node (lf 1695879) (lf 123152416636939) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 9150666041026793046100) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 7969885257028256448574) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 1252030385236402182) (lf 8486484144393913319452) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1107989974220062870) (lf 1103496267982045206) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101304989) (lf 3408201)) (node (node (lf 4228128799) (lf 7822239241346715402292) (lf 4228128799) (lf 4228128799)) (node (lf 5704884293) (lf 1103496271471706186) (lf 5704884293) (lf 5704884293)) (lf 127008828350631) (lf 3375481))) (node (node (node (lf 1368199) (lf 1080962875676033076) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 8855355995265201438784) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 7231844334202947633172) (lf 7449731143) (lf 7449731143)) (lf 2007221)) (node (node (lf 11879456909) (lf 7084324429206577840156) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 1103466580228128776) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577667271) (lf 1044953874765119568) (lf 16577667271) (lf 16577667271)) (lf 3277083)) (node (node (lf 14563942549) (lf 8043591158634331406380) (lf 14563942549) (lf 14563942549)) (node (lf 104465551409306) (lf 1103478676735262756) (lf 104465551409306) (lf 104465551409306)) (lf 14967070927) (lf 3391829)) (node (node (lf 14966579351) (lf 8043699249423435006004) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 7305577260705321746440) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 61030076604459) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 85770967531548) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 9150593965840568942644) (lf 12953329809) (lf 12953329809)) (node (lf 113813212455107) (lf 1044943974328483848) (lf 113813212455107) (lf 113813212455107)) (lf 132507192058063)) (node (node (lf 81000834017446539126980612) (lf 954868683179196480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 9150666030031676768320) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192721) (lf 6272613645666841002010) (lf 62128917192721) (lf 62128917192721)) (lf 3113020)) (node (node (lf 12013756563) (lf 7527091322972686172188) (lf 12013756563) (lf 12013756563)) (node (lf 3557187605) (lf 1103473177566429196) (lf 3557187605) (lf 3557187605)) (lf 2040025) (lf 3457325)) (node (node (lf 8043492070650799079562) (lf 864785693569187884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592289) (lf 1103490771766001706) (lf 4362592289) (lf 4362592289)) (lf 1013431976714764448) (lf 3391845))) (node (node (node (lf 1597587) (lf 1035922481624170540) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 8265060179407863906358) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920055308) (lf 7305577262904345001996) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507057856721)) (node (node (lf 385041) (lf 1035944471588290644) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 981901274113589332) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 8191237164420267802660) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 12147925125) (lf 7822338307344378200092) (lf 12147925125) (lf 12147925125)) (node (lf 3691307031) (lf 1103500665894404116) (lf 3691307031) (lf 3691307031)) (lf 120410684874907) (lf 3162431)) (node (node (lf 88521223397525) (lf 8855419034664868462636) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 1103490773510832196) (lf 14161584323) (lf 14161584323)) (lf 195719646969892) (lf 3342703))) (node (node (node (lf 11074117765) (lf 918833285130780683) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1008906379203444790) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 7231862344203410636812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267)) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 1044943978355015748) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244303)) (node (node (lf 12282224791) (lf 8486511165991677591580) (lf 12282224791) (lf 12282224791)) (node (lf 8120705079) (lf 1103489671180615706) (lf 8120705079) (lf 8120705079)) (lf 8265136760400524181660) (lf 3162443)) (node (node (lf 6375596059) (lf 819754095341912116) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366530) (lf 1103503968455868496) (lf 116561924366530) (lf 116561924366530)) (lf 9076870068535266394310) (lf 3473785))) (node (node (node (lf 1122437) (lf 1116991671687872523) (lf 1122437) (lf 1122437)) (node (lf 15637815461) (lf 8486457142587358347328) (lf 15637815461) (lf 15637815461)) (node (lf 14966989007) (lf 7231862348601457147924) (lf 14966989007) (lf 14966989007)) (lf 8121147447)) (node (node (lf 14026940553) (lf 8264916049926136627228) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 1103475376321282056) (lf 132504104607889) (lf 132504104607889)) (lf 1108007568621060294) (lf 3178785)) (node (node (lf 118757994446996) (lf 8855247897879028072492) (lf 118757994446996) (lf 118757994446996)) (node (lf 4094074925) (lf 1103492970386636836) (lf 4094074925) (lf 4094074925)) (lf 53332690018385) (lf 3539285)) (node (node (lf 53330676293661) (lf 8855355988668131672116) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973352519) (lf 7674566185375712411656) (lf 5973352519) (lf 5973352519)) (lf 1630361895557480490) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 1116978477548142603) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1116991671688314932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8043708269824413548682) (lf 8781587002582412951560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131957436235982)) (node (node (lf 112711552868493) (lf 1035933476472012864) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 9150539935839179931724) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 1044925284241145888) (lf 132506252353743) (lf 132506252353743)) (lf 16376496348)) (node (node (lf 29139004465157) (lf 8486322014807327686684) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557072917) (lf 1103490769752735756) (lf 3557072917) (lf 3557072917)) (lf 1794139) (lf 3211569)) (node (node (lf 33537319477275) (lf 8043699245025388494892) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362477601) (lf 1103489672657010736) (lf 4362477601) (lf 4362477601)) (lf 1859683) (lf 3539301))) (node (node (node (lf 872488965) (lf 1116987274648551468) (lf 872488965) (lf 872488965)) (node (lf 3557072931) (lf 9150503894947532996662) (lf 3557072931) (lf 3557072931)) (node (lf 112713566560397) (lf 8191020978444014092300) (lf 112713566560397) (lf 112713566560397)) (lf 1085498367919587504)) (node (node (lf 81605370723245044590002182) (lf 1117009263874179083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1008922871877861460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1071984265803972646) (lf 14698586323) (lf 14698586323)) (lf 3383707)) (node (node (lf 117110136348821) (lf 8855355975473992138780) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 1103469879702585366) (lf 34638307581975) (lf 34638307581975)) (lf 990912328639266970) (lf 3522881)) (node (node (lf 720662262378037388) (lf 8855446056262632734764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 134705745264708) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 3457393))) (node (node (node (lf 13221798021) (lf 981883683873701940) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 9150620988537844842550) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 7969759128750899150860) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 2214731785) (lf 136348502524010) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678124) (lf 1117015860944126048) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003002018649834406036) (lf 8191327254005001420868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162391)) (node (node (lf 12282224791) (lf 1035913683316555804) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 1103486373048336416) (lf 12819259563) (lf 12819259563)) (lf 6510338079) (lf 3375437)) (node (node (lf 10805829787) (lf 7822284277342989189172) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 134705745428568) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076870068535266164902) (lf 3375485))) (node (node (node (lf 221195) (lf 954863182198259719) (lf 221195) (lf 221195)) (node (lf 127555161342116) (lf 8265123235300205346880) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040714443) (lf 7674593213570546450452) (lf 16040714443) (lf 16040714443)) (lf 16712130791)) (node (node (lf 7674638256168252833928) (lf 9150359765465805717532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405347) (lf 1103490769484300296) (lf 3691405347) (lf 3691405347)) (lf 1108007568620961942) (lf 3293473)) (node (node (lf 1269787) (lf 7822239236948668891180) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 134705745002532) (lf 1564735) (lf 1564735)) (lf 1585320401457315920) (lf 3473755)) (node (node (lf 10625756967207516209168) (lf 8486457135990288580660) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5436383241) (lf 7305703361494888349704) (lf 5436383241) (lf 5436383241)) (lf 131957301805228) (lf 819740903148535836))))) (node (node (node (node (node (lf 286725) (lf 954848888546885639) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 8486484157588052852788) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477229061658427400) (lf 7305793433487435923464) (lf 1477229061658427400) (lf 1477229061658427400)) (lf 7584211023)) (node (node (lf 1400971) (lf 1008906381418037302) (lf 1400971) (lf 1400971)) (node (lf 58827026571307) (lf 8486511185782886891584) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 7674737328758622568468) (lf 1712209) (lf 1712209)) (lf 2023607)) (node (node (lf 5570224147) (lf 8043591149838238384156) (lf 5570224147) (lf 5570224147)) (node (lf 1499315) (lf 134705744773128) (lf 1499315) (lf 1499315)) (lf 8120901717) (lf 3309863)) (node (node (lf 10537361555) (lf 8855256905078282829868) (lf 10537361555) (lf 10537361555)) (node (lf 12953575583) (lf 1103490771497566246) (lf 12953575583) (lf 12953575583)) (lf 123710025212113) (lf 3375457))) (node (node (node (lf 1204359) (lf 864785695515344940) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 8265006136212335362102) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 5903624713299868942348) (lf 1679437) (lf 1679437)) (lf 202317723713584)) (node (node (lf 6346382602072256233604) (lf 1116998269764829248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316686594672508964) (lf 8486511192379956658252) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1080987069898670284) (lf 8191237162221244547104) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 210014640521278)) (node (node (lf 12147925139) (lf 7822284264148849655836) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751380) (lf 1103472078591655956) (lf 134152566751380) (lf 134152566751380)) (lf 1558297154224209946) (lf 3424565)) (node (node (lf 33537319477269) (lf 8265096202707324796972) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953567392) (lf 134705745100848) (lf 12953567392) (lf 12953567392)) (lf 7181492323) (lf 3359083))) (node (node (node (lf 2483134469) (lf 819754091852234763) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 8855392018564662329398) (lf 12148121765) (lf 12148121765)) (node (lf 114912724033677) (lf 8781343810401557757964) (lf 114912724033677) (lf 114912724033677)) (lf 974931)) (node (node (lf 1302667) (lf 1117012562409111563) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 9150621005030519259220) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 7674737344151785357360) (lf 1728659) (lf 1728659)) (lf 3293449)) (node (node (lf 1252017190627065862) (lf 8855392004271011168284) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107989974220161190) (lf 1103489670912180246) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832853149) (lf 3260743)) (node (node (lf 1302559) (lf 9150666019036560490540) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 1103503967784779846) (lf 5704884293) (lf 5704884293)) (lf 131407277777063) (lf 3424627))) (node (node (node (lf 581639) (lf 98965107064884) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 8265060184905422045248) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 7674539170375017906196) (lf 6375989323) (lf 6375989323)) (lf 1108019663920054450)) (node (node (lf 5436219409) (lf 1117024658312331376) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 1103458883646619656) (lf 16174686381) (lf 16174686381)) (node (lf 14967054535) (lf 1044953874094030918) (lf 14967054535) (lf 14967054535)) (lf 3326231)) (node (node (lf 14563942551) (lf 7084360466799689891884) (lf 14563942551) (lf 14563942551)) (node (lf 12752142490) (lf 1103503965234642976) (lf 12752142490) (lf 12752142490)) (lf 123710025195679) (lf 3539277)) (node (node (lf 12819095707) (lf 8855301945472603127860) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 5460866824533992112136) (lf 127007486173379) (lf 127007486173379)) (lf 16712081641) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 1008892087498440732) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 8486511179185817124916) (lf 106113677893777) (lf 106113677893777)) (node (lf 99739700883462732043010058) (lf 1044942874816839688) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960495)) (node (node (lf 42334217805837) (lf 1080963975187660854) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234467) (lf 9150620994035402981440) (lf 11611234467) (lf 11611234467)) (node (lf 7583965261) (lf 7674728322658879438870) (lf 7583965261) (lf 7583965261)) (lf 136905708437720)) (node (node (lf 10403111059) (lf 8855247889082935050268) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1103466580496564236) (lf 1466515) (lf 1466515)) (lf 1777877) (lf 3309867)) (node (node (lf 120407194820755) (lf 8043645201829859950636) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 134705745018918) (lf 1581121) (lf 1581121)) (lf 123709890896033) (lf 3490145))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 9150449851752004452406) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 6493920523659648335884) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507192074449)) (node (node (lf 7527046286980775231620) (lf 1117004865827602443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 9150621000632472748108) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 1071984265401319456) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3252619)) (node (node (lf 10537312389) (lf 864776897476165660) (lf 10537312389) (lf 10537312389)) (node (lf 4228309043) (lf 1103489670777962516) (lf 4228309043) (lf 4228309043)) (lf 122610245066955) (lf 3178809)) (node (node (lf 10478020867438799962124) (lf 8265123224305089069100) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5033746499) (lf 1103496270666399806) (lf 5033746499) (lf 5033746499)) (lf 6644342821) (lf 3506539))) (node (node (node (lf 11074084997) (lf 864790093830291508) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 8855419040162426601526) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 7674566187574735667212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987)) (node (node (lf 1695903) (lf 1080987064931844192) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1008926170412744794) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 7969930293024530235454) (lf 46734814781461) (lf 46734814781461)) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 981870487788011548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1103500666028621846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3424585)) (node (node (lf 6375612447) (lf 8043600170231632674868) (lf 6375612447) (lf 6375612447)) (node (lf 5704818693) (lf 1103500669518282826) (lf 5704818693) (lf 5704818693)) (lf 135805726941351) (lf 3408249))) (node (node (node (lf 1630343) (lf 1080962874132037643) (lf 1630343) (lf 1630343)) (node (lf 15637815463) (lf 9150503900445091135552) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 7305631310497920057364) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 14026940557) (lf 7527046286976412385308) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 1103469878763061256) (lf 12953460881) (lf 12953460881)) (node (lf 14564253847) (lf 1071984268622544976) (lf 14564253847) (lf 14564253847)) (lf 3391773)) (node (node (lf 14563844233) (lf 8264952087519248678956) (lf 14563844233) (lf 14563844233)) (node (lf 4362575925) (lf 1103486373316771876) (lf 4362575925) (lf 4362575925)) (lf 14967070879) (lf 3424597)) (node (node (lf 14966841503) (lf 8265060178308352278580) (lf 14966841503) (lf 14966841503)) (node (lf 5436399685) (lf 7674512142180183867400) (lf 5436399685) (lf 5436399685)) (lf 1630363545429098570) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 85769020735499) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 1035926877456089140) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 7969930263337716285448) (lf 120410416455883) (lf 120410416455883)) (lf 16108085478)) (node (node (lf 112709673787525) (lf 954868683447631936) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538393350187) (lf 8265096220299510841420) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298487312) (lf 7674566195271317061658) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007277)) (node (node (lf 14161240211) (lf 7822239228152575868956) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 1103478675124649996) (lf 33538661834773) (lf 33538661834773)) (lf 15101272277) (lf 3506477)) (node (node (lf 1286173) (lf 8855301941074556616748) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 1103496269324222506) (lf 35738356162593) (lf 35738356162593)) (lf 1013431976714698912) (lf 3424613))) (node (node (node (lf 1597603) (lf 94565113888779) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 8486421108292781178934) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (lf 132507057660081)) (node (node (lf 385035) (lf 116557293109332) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 8855419056655101018196) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 8191291207615796346916) (lf 5704933443) (lf 5704933443)) (lf 3350935)) (node (node (lf 14295408773) (lf 8043699236229295472668) (lf 14295408773) (lf 14295408773)) (node (lf 7986405399) (lf 1103503964429336596) (lf 7986405399) (lf 7986405399)) (lf 999920078253867210) (lf 3309887)) (node (node (lf 88521223397517) (lf 9150566939844758159404) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 1103496271069052996) (lf 15235326147) (lf 15235326147)) (lf 23891312676) (lf 3375473))) (node (node (node (lf 13221601413) (lf 918833289358835764) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 8855446061760190873654) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 7305649320498383061004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251)) (node (node (lf 2214731789) (lf 1117019160485757030) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1117012562409242714) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 7969930296323065118788) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 1302679) (lf 1008892085552283676) (lf 1302679) (lf 1302679)) (node (lf 8120705077) (lf 1103492969715548186) (lf 8120705077) (lf 8120705077)) (lf 1826911) (lf 3195211)) (node (node (lf 4228112407) (lf 8855256909476329340980) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 134705745363024) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076870068535266394278) (lf 3506553))) (node (node (node (lf 1187977) (lf 1116991672963498036) (lf 1187977) (lf 1187977)) (node (lf 15637717129) (lf 954868681233039424) (lf 15637717129) (lf 15637717129)) (node (lf 16040730831) (lf 7305649324896429572116) (lf 16040730831) (lf 16040730831)) (lf 974951)) (node (node (lf 11879587985) (lf 8486276978811053899804) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 1103478674856214536) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 999917878626533526) (lf 3211553)) (node (node (lf 118757323341960) (lf 9150395803058917769260) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094074909) (lf 1103496268921569316) (lf 4094074909) (lf 4094074909)) (lf 53332690018337) (lf 3359067)) (node (node (lf 10625612834976808796176) (lf 9150503893848021368884) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436399625) (lf 7969714090555602108424) (lf 5436399625) (lf 5436399625)) (lf 16175177933) (lf 774704907143184412)))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9150666023434607001652) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1044953869933281288) (lf 927853687049044106) (lf 927853687049044106)) (lf 16040902862)) (node (node (lf 95118293049477) (lf 105562176831552) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124898317) (lf 8265123241897275113548) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353741) (lf 7305703374689027883040) (lf 132506252353741) (lf 132506252353741)) (lf 7986864223)) (node (node (lf 46731190509573) (lf 819740901202378780) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538661720085) (lf 1103496267310956556) (lf 33538661720085) (lf 33538661720085)) (lf 52232909905995) (lf 3244337)) (node (node (lf 15944730714125) (lf 8265060173910305767468) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238779502624) (lf 1103490772168654896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 843875) (lf 3359079))) (node (node (node (lf 1409359877) (lf 1116987273641295883) (lf 1409359877) (lf 1409359877)) (node (lf 3557138469) (lf 8043735279319965663286) (lf 3557138469) (lf 3557138469)) (node (lf 121509793849485) (lf 1044916486805815308) (lf 121509793849485) (lf 121509793849485)) (lf 1085498367919390896)) (node (node (lf 1187979) (lf 1117009265149542484) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 8855446078252865290324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 7969786166841337839658) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 117110136283269) (lf 9150503880653881835548) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 1103472078725873686) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 3547567)) (node (node (lf 990879889489084564) (lf 9150593961442522431532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 1103512763743715396) (lf 14161633475) (lf 14161633475)) (lf 13208400242012121219142) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1008905281637974068) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 1116992771199942710) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 7969786150348663422988) (lf 5436465223) (lf 5436465223)) (lf 2023603)) (node (node (lf 3288473609) (lf 136347495776267) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 9150666047623862812768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 1044953873959813188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211543)) (node (node (lf 10805764245) (lf 9150620974244193681436) (lf 10805764245) (lf 10805764245)) (node (lf 12819259547) (lf 1103489671583268896) (lf 12819259547) (lf 12819259547)) (lf 6376087631) (lf 3391821)) (node (node (lf 10805829783) (lf 8043645206227906461748) (lf 10805829783) (lf 10805829783)) (node (lf 116561924366468) (lf 1103512765085892696) (lf 116561924366468) (lf 116561924366468)) (lf 9076870067985174806694) (lf 3391869))) (node (node (node (lf 352267) (lf 954863185621057590) (lf 352267) (lf 352267)) (node (lf 127554490237064) (lf 8486484164185122619456) (lf 127554490237064) (lf 127554490237064)) (node (lf 14966972615) (lf 8191102047635353419796) (lf 14966972615) (lf 14966972615)) (lf 2040055)) (node (node (lf 1204243) (lf 6715425576528734748700) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1103492968507588616) (lf 12282405043) (lf 12282405043)) (lf 1108007568218308758) (lf 3162407)) (node (node (lf 10404098780955983101962) (lf 8043600165833586163756) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592311) (lf 1103512761596231716) (lf 4362592311) (lf 4362592311)) (lf 1585320401457315872) (lf 3490139)) (node (node (lf 10805829789) (lf 954862084163272756) (lf 10805829789) (lf 10805829789)) (node (lf 5973254153) (lf 7674638242969750470664) (lf 5973254153) (lf 5973254153)) (lf 1957999) (lf 819740903416971292))))))
set_option maxRecDepth 524288 in
private def p35918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a739c07b01b20a8c02380909ce302140f48e5c9cdf00d400f83da9cdb05bc27c4de38202378a735c10b007139a64b689b71ccf0d5c4c74e6583be0342731c151023139860b284f88e0f19e468946d788fe177a0a2c1050289052638387830dca05220f8c15703e102f636b80bc9cbf03ec7054e5d81f6396e23a80d08d931b2404a4e5982d213d272bc081029d39562c584fa828b0cf40a24e5381a203b407b81c49ca303e406846f98df207ea391c72301791f6e07d8e4e8e871d0c3abc7db0ead393e04380d08843022421042ed85da0342726c335029d392e289859a884b02242124e4984320ea2722c1d300fa3912723c33d1b913916082833d029d17ae2f58d129c8700f404a4e418946034271fc0eb01a11b6e36d80bc8da31b4405e4e3d83d613fa6dbcdb704a91f163f087c50ca138ee06f8dc89c73018402080729c6f1b0c38f4df781ba0b146e44dd3872e0b826e4c0611ba61e0c38382530026001c6e44dd380c21b1c3728df68e471c8c12c46ab803202f46e986aa8e1f1e0c387474b8e721d2a364c6c901791b4e36980bc9bab02f46ea817e9c37386c0fb46cd8d861b32144c07f051138d603080dd039607dc0a286f99bd61be2367c70f0f061b3a719c6710ab2357a718c20b037d1da610c859a8d6f1adc3b446b38e1e00643c186b29c0f381c27f4e2f896215fa716c7ef0ef31f843bc47d18fa61f4236cc6d9017938ae23a859a8edb1f843b64e29890213fa713c5e30c85389613083469c47127c31f4de581d63792710c62f0c351fae3f687eb1b31387e23b80d09c3b120c2b84e0381d2380a6d7c0c3018e36ba385c7d90e151c0e3e587029c371be4361c7cb0d8537760328ddc828f018c0a34e198e1a37c416f46cb8fb61b2a6d9cdb305bd344e32886951a261f0a70bce130d4d38566cc8e138d2a344c3f546bd8f261af43f586a69c2333fc3c94e0f9a8a16ca3f1c7e30d2938363ed870c9c1711cc06847238e461c0a6fdc0651bf538261e48d469c0f059c27a46c98da21f643644e0581b20a8c16f4e038106012c0534e01809601340e146b7817a1adc36d46d58daa02f23a2c7cb0e8937fe38387830e9137f6159824e9bf7089412a4df9875e0f8a370c03d01aa36c20a7c063029d1abe05e86d50d5e1b840a6c063029937de0398005028937d604882db1be71b2c6f8c7db0e3937be0448ded88e203426f5c7cb0dc137a6071839d1b691c8e3e586d48d6b1ad43914de78c1625c26f2c083037636ba6f1c063063a0d640a2872f0dbb1f6436e4dcd80c637326f0c063008203746d8c073017a36c435f414f817a1b5435786e1029d1bb63d986ec9b8b082c1d546ff9b8a1bfa6efc1d10289377601f80729bb70e7416d4dd98fb21bfa374c7db0dd1375e07583aa8e831f643a04dd58dd2374e3ed86d29ba3038c6e7c1f7017a36c437a4dcd820a372e05e86d50d5e1b840a346e38dc61ecc3824dc9828a01cc6e3c6dd1b8b1f6435f4dc38cee358a6a0c0891a81370603181449b7f35940684dbd8d6a1c1a6ddc5ef1b731fbc3d4c7e10f5136de38380bd0d6a1b626dac2db1b6702f438d8db18fb21b426d7c053014d1ef631386bb8d761ef26d6c6710d4a3406680868a9b5719c4280868a9b5308641d54d5f8a12124c6af4d658aa635926d3c5191af53696335869c9b4708540684da185e2364a6cfc07702f136760ac834a9b3719cc3454d998ce21a9a6cbc68b0d721f3a6cac1311b0b19b46c24d9383e60eaa3eec7dd0d29361617f83268fbf1a542c08d850fbd364628a868e9b1f15fc6c6c7890d731ae43ef86949b0f361c2bf468f8cd21a1c3474d8b8ce21a2a6c4c6790d4d361e3b68d858fc21e226a1c66b0976143c2a8813309b91c963f587ed0e491c9e34a8d430e4d360e243863a9b0319ac1808139064d35fe2a2869c9afb19fc28a8d7b8cd21a3a3e3c7c70ca135e6251863e8edf1f4c3b74d7781f20eaa6bac6690bc219f43464d738ed61dde3f687769ae31ddc3f687cc9adf19443bd87d30f8d35b61b38369061a0a426b5c7d30e4d35a617a80d09acf154c04d821103813596107809b0381358e35186251ac31fac3f687b69abf1a2c6aec57d09631f443e9878a894f129c06284b09ab7007c01a83d6845308ac114836a9ab30dac6abc08704520a426aac08908f20ee421243258cda0c9239ac7d90e69354e1fa8c148e8f1d1c6a8c7b30dc5353e18083249a9b021c1b54d4b83c615c26a4c0c9019a00e26a3c5b71a8b1a543cb8d438fa61f8a116c22b045a199a27bc68309ee01bc23c83ec9a8311ec2124d3f8c7634f624180d09a77152c22a4d398cb6198427c46918cfa1a4269bc5590b0134d62a584589a670304065821c9a6317ec34e46938cd21a4a697c58d1a5b11d42574d2b81ee0bda27ec4fd0cba13da2c7c58f0d3934a62c3869c9a4f13e427b86831a49347604483b31a3934962398d2380de0ec41f64d2188e612ba68fc4750ae1347621b84710839346e32b8d198aa61a7268bc5231a2b1a543bb8d138fda1f72688c7cf0f2b1f843ca4d0f8d2a1c543df87e49a1b195c685c5fb1a13152c34e4d0784c20d2a682c40d0a51340e2e88cf69a031f3467fc7ed0fd5045e08b819499fb0dcc1bc899691f724c41b888fa99f712fc260803899f30b643154cf7845e099267ac2d9054d33ce24784931559) (ReplayFast.packedGroup 6 0x3e40758c389f2717441324f9181c238e2082c101020a30927c7c44b015617e42564dcb80c6372a7c6c223053a0a227c5c5a90d0a199a7c4c09d05791c3616182db0e1a0a227c3c62305c13d6e23c8f5a8d5f072c3574f858be23e0e1be828506c93e063bf87f50efa1e9c30185ef1eff19143514f7d86be3a52306c385060e0d922afc55f0c1a1a8a7bdc553014a07127bacf7507553de62498d629eef146c3494f59843215247ac4f759d1e166a7b9c59f0b653dc62cf86050b6617043c287929edf1fbc2cf8f6d8f2a16ca7b5c78f0fe93da628d854d0b293d9e09883269dd315447744f658a921a727b1c54909b53d8626185389ebf180c35246ef8dde1e22772c7af0eca3b927aec4bd09b53d6e1dc83ec9eb3166c2ca83ab1eaf3a3c1d34f558b623d4e3af87aa9ea3140c7a7cf4509b13d3611d832487bf016c1ec43d587aa008c1ef4f4b89263d2639986bb0c553d1e07780aa887b10f41d983d69e8b1dcc3e14f438cfe35ea7a0c5590afd3cfe2a184bd09b93cf63e78d8a9e770c041b54f398eda1e542d8864b09a53cde3b684d29e6b12f42704eef814a3bba799c301064d3cc63aa87889e5f0564796c68709fd3cae17f8f1c9e530bc431e4f278976137a792cd0f05553c8e3998f218f4e17d278fc4bb09b93c76343815906913c6e1e684d69e3319b434e4f178a02164a78ac4d50ee61f5c34545f38c0617ca789c3671e23196434e4f0f84260e9a786c5471e093c2e3cf875c9e131e242be4f078d0e056428784f89e0b062c29c4f038ab2149a780c4b51dff1dec77ec76f09a93bee17883aa9df31bcc34a4ef78f9e1a2a77ac2471d453bce3cf87dc9de3141426a84d302360f14777c1c508b207cc24385849ddb12f429b4eeb8cae1a72108c21104020342774c13309b93b9e09081b09dcb020403d8ee3891e10c2770c2eb07553b7e17583a89dbb12342184edb86020d9276cc2eb0c7d3b5e040807b1d9d3b56040807f1d913b4e3e887aa9da30b8c1d24ecf892210c2766c3731d9707d40d74ec98b4217d2294c4b50a511d1603287490e8a36f436a800f04a93b1e04084690da138fe0418e3e9d8b151429e4ec380ae02a269ac421084a0ecc69a4e9981f23a623e9c1e301f2396a3a3c0630fa61d1c6e047378db21cdc1c14ec18a9a071275fc04b01513af62b684c30a6d14c62fd8456822f14c408b4ebb8666370275cc397039a386a75bc4c30a82158c29b4eb589d605ea145c29504460a2a759c54f1b493ac62a8869c87770ef41dd86669d5f152c2274ead876a0f5a755c47307d93aa625d84da9d4f1e5c3bd85229d4b12041f64ea385fe0c92750c72706413a7e03581eb01a13a7619a8dc09d371c146a8814c9ccb01ac73246378c6e1a7274cc58d04393a5e2a7869c9d2b0e34183836a9d2717e415f4e91870e0342747c1ef1cb93a360f78d3c9d1717dc34e4e89807e01ca37bc6cb0ded3a1e19a8dde9d0b153c26e4e839aa20062740c473095139ee31a869c9cbf0ec41eb4e45806e0f62721c6690d3902463678090845b08b41274e198e7a1a52145c2c31c320a2a6fccd450b6904460198111064e093a6fbc0ef088e02aa6fac3b107b50ede1db80389bc30cb41c643b5876e0ed433342b7856e1a726e9c6c300e536de70986a29aa71e3c2be4d4d81b2011c15187e899fb36f4363807299eb03e425448fb885e0d363b287c2868b0d1432f834c8fdb008c73d47e980f637d2364c07b0d911f9e0328db68e47019439147e58396378227bc4f709f11f861638dd28fb30b4472247d388ce37e23e5c0851a991f260378e5e8f8f072c6fb47bf80f6390a3dac4011aa501ce030807282ff01f40bf425380ca094a04ac07b01290a2e03f828a830301f40c0409180f60242208c08108210f8e03383e284af019412b425b80ca096a12ac06504a9096603282588297018c0a5440f8102103a049c07b01251ece248842e851b01fc14644138102104a3d6ccfd11f51e8e1b88cf48f2f1f4c3e347918fa61e8a3a7c7d30e9d1d7e3e987968eab1f843af47118fc21c42377c7e10ddd1ab63e586ac8da31f64368473f8fb21d5239ec73f0e791cb639f872c8e331cfc38c46f38e7e1bca3c7c7910f1d1dfe3c8877e8ee71e443b947658f221d923a9c7910ea51bc63c886f08f4f1efc3d647a58f7e1e923b1c7bf0ec51d463df87508f331efc3cc46b18fda1ac23cfc7ed0f4d1e163f6879e8e731ce43da47838e721e121bdc78306f51cc63d987308df71ecc37d46958fd21a523e1c7e70d291cce3f286948ca31f2432846b18f8619421bdc73306f5006635880188d5b1ab400c4e1b81ba018470d4ddf820a018c6ef4e7f8cfe369a348c6690d21348607a8d209a5f03e4697441d81121072057c083015d02ae04180aa865319b41944d0380da340a20fc089083d108e044842284cb01b41324291810e0a4226ec66b09b90fb603783ec8153020c05440a78106029a056c0830159138e33584e289bf19ac26f44db8cd6136a270c66b09c10c9e3368326865719b4195468d8cd21a3208bc085022d065604281949a9f19b46a74cf780da33da70dce1b00e51c563df87149bbb037c6ee4e7d8bf60aea6f8c2c701c60e5c16d470d9be21c320a2c1d300ca051273dc037049d39e62c884ae9cef15c473ac4c30a791cde3c187369b930cd46e4475b8e72)) (q (ReplayFast.packedGroup 6 0x44a676a85a10f561e9c3af8733063216ca891c07b00fe21be11f83751e49208e4379129104621a476a85a10f561e7c8915129810201ec2fd9128a2471d7c2d982a10fb921be040807b224621bc2fb912990d22154893ced50f5e44963b283c90865448e4348ed510d21ea43dc86030c4d44862cf9042a23f1794802511d879216da88dc5a12085446625e8f6299fb1ee431340b5866a4442059c335020200fc05a8dc1017602cc67e8258816b00fc3728d511b7a1b1412c80b500e5445e332834aa22b0c041b3511388fa1862888c22104a5443e241910d83de15c2885c3cd1f3942ce1bb837912ed429e43b881f116204841e68b2e99ab0fdc66a42af86d60abc6ac47b5a14e306c3da8c1ea14f42cc85351098d0e13c41a551078b6e441680c8626a207088416882529d7f03a475f510191de0f3447850ff897a14e287ec5ab007134063388d010d4543ee2828d96a1f3171475250f7845e0a4287ac0dd00e543ce23d85330ae143c62a690aca1df00fc06f8072a1db1a0c2ea50eb83d60e32874c22704c9439e02b80a6a0d716f483550e58aa60712871c54f09c1438625a84d2a1bf1e242c250dd896613fa6c6cd8d0b09436e2998194a1b301bc03590d78cae435632984fea1a7072c0718dcaa1a301ac03784fd019a032c79f8570a19f07640a350cd868a221266accd507fa3392865c1d7213943262a284548127069406b8092a18f153c25d84e0a18b01ec16280d90db5430e037806d0d06176a860c33d0f8d1ade1518094892f1adc24b50bf8c0a16fa84fd09f080542f633290bb8cbe13fa85cc0df058a1b446e586bf000a01ca673ccd507fe339a85bc3f307f2337a85acbc307fa2ed2859c3f907ee33b2858c2250fcd37ee1658dfa9f731a1c7dc4db3854636ca857cc1507e2303a00ac01507c542b62fc869ca15700ac00d90a98cd60f6a853cce50802339a852c6b10f99428e330865b09f542863368d18a13f1d4c3eb509d85a2391a2eec683210517662ee865b0bb1426e2a78f1ea133309c0e58c22a12f19c435150958bf6029422c50938056006c2fb83d8a11f0334015908e9b9b07446e65091847e16da847c5f7083d42268448884a11b167c2d84c818a8a3c625f5c06f17d62fb61fb83fd19012fae037806917da0fbc5f5508b83e6363a844c493111d421e015801b07b5421633f868c9a6705e40bb81311a652fe6037806d00d20fd42008bf8a1030334065806f00d642042b8508380de01ac25d84faa103130c27d41498292096a83fc0cd018212a46bf907d819a030425785f7095132e6037806d00d6324419a8cb8a0f71a9c6a9cd530fe941e6340868ca0ef151c0c581bea0eb01b403582ff06953c2681c8f08a0e70e4c1705071858a1f9a837c30706cd41b6110906b85a60952834cd4907d9419e062861e9b9f07341ca8dcea0cb029c68c80aaa0c714840c0506180c6076436c505f81d606dc053505d83ae040475d505b898a0f0433347398a8a105c75e46138e72184a82cc21b0942165a82bc5130b2508462508211208d415639987a70bdd414e3d3877ca0a312ec3438666a09f12fc1ec504d8796412e2d085b0a09305643439044a08f15342cb5045898614dc7ad84fea0870f242d8504183c2393a81dc5592076192c323903f8bde40f66dc86a2a07715647c09020a073140c81bc3cb1e71133e32584cf0b6940d63dc862aa0670de481550318b3e40be2d8842f205b1d943cd502b811e40a639987630869409e34384f4a04b180c2d090239eaa17ba810c5590a45407e2fd80a50579407602b80aea037182c2e050198ebe1eea80bc3791b2d40561bc86b8a0270cac808c16b0755403e43b8121103d403631c83aaa0170f346a35009891e1892803c089010a151c29d50058cfa1a32801c4931fb14006246857c9fff146c6bd4f438a223d0a624c54b18913ff61788da89ff708641d34ff999fe1a927fbc3cd0b613fd611d8d469fe70f347f8c6511fdf1dcc2694fed8aa61152762c3cb09a520be0448085096612d4762882e989317dc6244feb8106021c1758c949fcb020c0428fe49fd3046c0e14fe78a92142c78f4c4398861fea635c6950de606c2624c0890106127c22a4c43810e310c624819b033e31aa624cc430106021c616819918913f962a6821303813f8e20685229fc312d426a4fdd811202142a18fdc9fbf10342fa4fdd897a14f27edc03d00e53f6639986bb0c4932562fc82bc8f7b1ef43994c658e661e642d84c438106021c0428c43192a06946324fd78f4e17c27eace130d493f4e39986bb0c513f462d085b29f9f09cc1d54fcd895e11527e5c02d003a19b433581409f9315642924fc78112021473a4fc584160e9a7e1c083010a3f062a68fbf841a0702622c1a5033231127dec7970fe13eee16b86289dfb3bf43f14f459e8a134a7dcc1590976136c27c84fb08fe348a7dbc60b0d721fbc7d44fb5846a08dc3334fb38cce08dc1b54fb180fe0b0c36c474388ca0ebc1f1874308253ebe07d84ac9f5b11a41d785bd07c53eae04084670da1337602982b0994b32942ba857b194d329666e857919490ac607682b101553ea633b86a49f4f03dc0f080d09f4b03dc7d1c1e301a11fae3f587cc9f430f2c6a34f9780d63e5a7cfc4c31e093e762d085b49f37393c068808506d53e6631386bb0fa93e5e03784fc9f2b) (q (ReplayFast.packedGroup 6 0x1d7c8264583831e109401a819503ba07948d691b10582170c2c182850816458c8db8425006a008c0a083b3077e3554142840b21aa10e427f86531cf645dc3c3915b22651e1e8ab89290ab20f2c67046ef8bce390c21c86428b07170c1608425006a06540ee81e502fa46b48db8425006a008c0a083b30816435424384391c8632143778ab5128a2af456581f50ab23c0c28485830eee1e1a377cc8522e6458428186ef224d32164978a8914ee2a0409085590796321286ad1bb0c85170e8db8425006a06540f2836302fa0ecc1df91ad1aaa0a1420585c3237a10e48da90d51cf645bc48389090ab233841e58904a37b0b043218035032a07740f28023028246ee13b8172a373456c8ac51b5a36a27722e1d1b7084a0ecc1e083bf081627fc504890d13ca284429487790f12170a8dbc49f1a69170e0fa91b70d3210e431f85c30c8546de22c84871a6d46c60c78425006a06540f283bf1aaa10fc8d851b593be14a4790c5a11e421df28d8d0d50d3946b604482eb235610940158035077e0f041d991ad236246cc34c84390c7e190c8a7835d0b87199c2e1861ea3671a7422c865909463a441b351b185d646ac044809d087e034434e8387235f19641b351ad86c206540ee83a8a357126c8d4c47d0c7d08461088e4ea34f141426c51a586ae468e1a888909c330dbc70c839ea1a34344425515da2ba1f3a8d0cf530be9466e3018d00831f063c8cd519f8ee61f5c6c5519d8a0235ea8cdc54523333bac29c51978c0636b28cac93306a6244a86cc35721b1464e549919186a2297a8c7c355123d46361a5838ca317243c1b989e6a31317cc30191878f4e1fcc352518586e645428c1d16914ed46064b18121159945fe10c8596a2fb18147d4517b83ba03428bcc05d058145de899917586ee0dbc495517395ba45c61ab8a88a2df16841b98f22a2db2b748b5c35314a91abe03186ae9b1b07d46c6516986ae2b2a8b3ced31b3545967a985b2a2c70dbc899516186ee0dbc497515f87963e728aec76d0f52134c32585f4911723741a9888aa2b7456c1bb836f124d456e482837313b9456689989fea2af0ddc8995155921a0dcc4f2515383ea06b2377c1210ddd4546488835511fd453e17583a48ddf07d42c286ef035945361a98a44a297042c0a0514986a6247a8a2c9e5143a0d544ea514193ce275c1aa8a1ea17f077410e418f831e14d42a28417083202240c9828f0d3a450485f8039228a03ec12482c0a28f11bc364514588b2017417282c0a2872da45f0857917ad4506329806b00de13fa89fc121226b22ec1a9887e831f151420b8419014602740c750bf83220342652c94906ae249a5b3d0bf0aea15ec5b3418f994a009c0c78e4ea2671684791512786ae2582652cca50d3943fe1bb812118d543ce54990d986a628aa652c089051e436401c41118a0204442ba857b194a13446394111822233642bb8ca2a1b7212c43990d186aa2112862c6b91e7942fe5b2857917b542de0f284fea12b3bcc2f9507393d22794644cd8b0b423b4c2fa411189a232242bb8c708213042408847e981b21fa2831c677217d41461639072a0630f248184f8781ce3e1a7dcc50f1f71376e0718dda8e8f07643a34e3b858a38ea66ac48719a91ade02386b6a07701948624ce7a16e339a7cfc603207507560ea90629f1f19ac8284f69841a3da275dc1d71d751f8607187e0915b151c4564f058a8643fa772c1e921e53b8e0f490da81273f9c8684045808a024a74cc5532129326e1bf8d88993307bc1c648a18a8e3e7a3dfc1e31d31045e06a87be815f07a408b40ad8bf217dc38b80af018a02b405588230046108a057c5f90bee1c5c210841f1046008c05747178e2e228246dc5e307d92336210841f077e3c12461c5a70be922b60c5853a90471a6c40bc18b0ebb14e4332836a8e2f03142c0c291006e107a1a6c34d104622b4040807b00fe1d7440b87170b012286055883780420a4240bc823069a1d747798ed48ebb0dd42c088ad010201ec893458191b617e441b434d904622b434d807d010201fc772875d0aae228477185271186205c3b1878d069a0dd489a88370316158c46684910b0207cc0e082b50132027c64c8c9b08f63e3a1a6c34d102d4466248857c902f3b9403e8081114222b434d807b1dae10c446684870a26166c0f98213226a205c34a86f3035d3b8e77288ad0d3601f4040807b0efa1e043b186f31dae10c446684870a26166c0f98213226a06bc40b48b986fa3622450cee51142155c456807d010201ec39987dd0ec61ddc76b84330a4e23341e283cd1186144c88c88b891430dbc450475d90461d7489988ad010201ec7718ee5226a0d32899c69b1f3e3b9489988cd115a1a6c03e808100f6230c450836f0e661f0c3b1877f086214a424388b9227b145c2c951339dca22b476b876311420dbc399475d90463b944569133119a3b5c3ae87630eee44f489f869b00fa020445c85291f3e230a89fcee5115a3b5c3b1913d0eba1ddc34d807d010243fc78188c2a27b3b9489a8732a277197c1b2513985ae0ea289bc2e3075144d61bb8816a2671a6c898c513225f08642ca512d86ea44a611f82aa8e2f08fc15591250e2d3b968948ee5115944ae1099046a1ff062c87f42a99a1e0aa2894c08100fe17ca891c307068d22b689188ad0bf644a441b48ad915a) (ReplayFast.packedGroup 6 0xa14205920711962b2c45b91b324820dbc53b524186ae4352465d225014a154c6aa840b096a232c8db849f082a3a642c983c50a02134c1ed876b00b61ddc0e1923f82fa14a2465c5531c860294205923d243a232c8d99172a47b12d42a98e4308162b7446e8559204246cc3bd877f0ef22a4c3b787f50f12326c52f91fd247715fc26a81f302363dea903c5531c8647944609206a46f11c42509218a4370d544f151e5850a102c90d91e524763b243d4922d0f7248dc500523b941648e62f992370f3e1eda916c4b5014a154c044840b0f561ebc3b7877f0a5205f40e1811b09ae0f1474c8471084a00ac91652378c06409431283c5090e3a6291ac67906fe1a928f2c0a50aa635542058a0910ce27fc7218a1d1dde19c46f689e51f7e05f4294877b0fa21a2c1aa850123c937b62a98089042641640e09047030637b2919ca03246327741aa89cca3db47b44f0522f86aa273a916c1c101f248a60ff80d0a437154c142840b1c86486c9128ce113f2216450185a1236617d44ee87ab0f5e1e9c3af877f0fe648a44fd849f1d3248ae1e2904aa45315647818d99193605f41be906f139933862058ce0a3fb14048fe4f219e422852913c2610bb148960528553011211f4212802b07663a6425180d10d3a060c32c81c103c20d9a90dca09243627fa911c20903814886322868aa43f03342124eef94123bbc4ff4ef18aa61f3c3eb876d0f1e3bc290ec4b50aa646bc3bd87790ede1e24778521b8aa6102c7218eef093e08342cb4eef943a154c508916f0a0a46bc64483c50ef2046c3c48eeea36702942a9808905d63b648d58437094646cc90cc18301a1485e1e5916ea42b152c72152138d0613d2908c511241f19fc27a520d8796135a905c3531499415e24f9056a4131dcc3cd520795ae0d5c54082eb074a0eac10a91ab208147164fc91c513fd481625a8505235e47743bd520392160dcc4f151c1a382241a900c357150147fe280835706a628ac8fec15909f91c9639286a4a3f718146d651f983ca043c0ca51f786fe27528fac35714e947ce32784d4a3e30d4453051ef81f212ba8f0c4b50f561ebc3b7877f23c147b61aa89d0a3d70d544eb4313898a1092088cd7d0222063c6aa840b062547a61bb836f1265479e488837313d1479627e815913a90c4e14283130a96343434e86530a2613d28efc38520dd476e8cf84d4a37711f430d515798de362a4a7c37d0d492506862832f8a0213d2189c32f129e25048ab913306ee256c4ac894b0be619c42d084b50f560c4c3cb5157a376455c8f191daa3bb1dbc18d84d4a3b73e7c4a9494f929e2af45658ab5128a0ddc3ee90c50eee140481083530966409c522494f929e2b744ab8377218a14041a984fd02b229524a7d1db129e31b44b051db86ee3bfc8e3c50521893bfe81e8ad6991346bc25a85051dfd0cbe8ed91c723ba28545098a050b4217cc3018671191212d43d587a70f2e14043f986a509fa0cbc0ac89d0a3bb47748ef91e38a0a32228f0c529034213528efcf9f141947765058f219e4246ba8edca1d1412284463689fea24f449c49751d986fa475e0be8366a3ab1dcc26b51d38b3e31926b9cd7309ad3c062818f01235d40f668a91ae958b463c5628ab70cee230c2ac903ca3a30be41b351cf87e216fa8e6c7b90c49472e2498624a39319dc30286a2a38f27e48e2ca011f3e27ea4a0d13306ee25044a151bb8b4244cc2fa83770f5e46ec4a84ac395862b228e1c1f50fbd47061b989dea37f0e2c1a451bd8cfa1752498c37706de24c2561c605158525064a08f9f128d463e301860b158904468c78110a3771dfc8d7c4b5204131b625a90210a0a31b28d0c039061e46562638666a31f11f424d9184a2bb19c48ae868aa30b0b9c31f4f13896a3c4c2944c85990a0e328b7ca091422287425a850520423c4e6b984d29ae316848d085b0990b131c0ad8f2c98e70d5c56b4c6f87963ce43e74c6d8ce235c22c1c05d07b50446173811083e331b456e419d850a3382088c18f0b060444159819d22de10941d9802b08b2128c637419d856646dc21280230dde00d40a083b3005646b41428089081607c4068916f033a31cc8b182851e260e2c6424f13850a41bc642d157232931ce64291731e260e2c639917786a22912639d12703ea04841ab8c7318db156456b419da36e1bbc8d6819d18d945be21c916ea2a3197c1b3419d88160a148d68425236e00d40118141033a0224212802b01a2102c8bb838b22a145de142906f230931b64ff8a09121a27945088a1d096a07d42828c6d22df18fc879c6431e6f178c30f4c6d890e16143c483cb1e6d07c625180fd04ee190a088c18f084a160c1df802b1aaa0224160809d01a2044482081df21760d9a088c40b031e35548d6842500560ecc01a80230282160c37782c1087610fc044809d01a246bc14281f107160444636916322ee0bec8ab891298db43cc8b9916918da463c4b04111850a04440ce9151a2a20a148b7411193fe2824486915513ca28440888559236b07d46c75177a2ee46d48ad90d4a36b455c4948933096a19c42d08d6f204146168c29132833b277c48089e1236a1564899819d034231ca8d7c59718df1a7482091ae98db04840fa8c6f18da0fbc638458385ce160a8d8c35714ed35c66b8868aa1ab44cc53b4ce18b4217d43c3c7ab0b87)))) (q (q (ReplayFast.packedGroup 6 0x4a0611d927f81160afa93ed10b24f740b421952798d0a056427f52779e723cf293ac9f124e7182c82a5183a30627fa938ca6f24df0d4451e526d86a62882930c9db06aa272a8dcc17d1ec146a61ab892494d30d5c53450d58a821a72839c4712351338626581930a7124d683982eb23723e24930907319c20bac49a8acb21aa453249ac2852472102c89985a11d920ddc3d5893524c71d7c8215261a0e60bac93091b99aea179c8dc5031891a40c2930d07319c20bac1428f892472102c931926112c243548a452619f1248e483982eb19c2102c142926324da0f341bb812121aa1c9c9378a5f05f61f0c190876524c149be1e6837702421f0c3b9850709b149b655890d506a628e2931d1331d920ddc3d587af0ebe1d94931893f21aa49ae1a98914a1ab0e141d24ce1a0e60a147c4840b21aa338492a5269a4ae1a9292ac40b050a27fc76487ab0ebe168482189ea99c33e24926923919c224344f9925524cf35f450e526588e2107a92ac3cd081619c49328a1724aa14042619212a4ab102c77b87550eda4952932c2eb0b3e16c43c9879b074a33fc3b2837d085e3ea424385ff1db1498e1e6910b24c310cc11d808b058133861428ce0a4bf182c7d4925786fa0e928dcc6430c7a11c430f50d585d6456489989f3079a3fd63e187650866022c7fa82c0a0e70a147c4924d2472102c83984c324ae456c86a913315361f0c3b283571596484455e83c92371495e83982851f1248e420592571c660dbc1bb89251d920f343d587af0ebe1d9488584330476022c92cc2e70581495e2619073050a3e2492692390816496492b525d956214145545257a4ae44cc92e83cd1e9e0484893525d9562496e1ab8a6aa4b3140427a84fd204e197c32990eb06ce14b434e51bd8bc246f2839cf89249a41cc721852b24af19fc928c51509e946e6246842ea0e7102c7c49239050a46e4926923b24a2150434e86570ca613d42809073218a38cc1b99253920635c61e68d70a4a3102c7c49239050a48ec8dc924d0986495c9299250a4af276c4f0890113ca0f34764850522661eac3d7876f0eca495626c81ab0865494e91d837306aa3cbc47f5251a266471c508524f860e3e2a926c3b908f2107a922c66506cd48ee8f39133143948e62a3923783164662916c351244b0d5c524521f86a2292290ec351124532161a88a50887f0444642843f23493a560ca8e94a177431453d50b7a17642da293c17d0a4d481e4fc89dd139a27ec501855924030dfc70a51e58bfe41528f1c30707160d92642cf89190a033c21283bf022235548f190bb83ce07ac85d836aa3c7033c21283bf1aaa42de1b283690cbe42da6b7cd6f235d32160888c851e233c441b54c8582223e2415b8d55032a0c3c6428364a2c7156470b42b785d60aec15e91ab087e0adc2128659006a0dac1b281e703293e260448111082e15143ae819122c63e228d2c2e7057945c62d08e0e9f131a7432c865306ca3e24035806d2319028e05182bca2c7105c17582bd087643ce8798ed8a0ab168482a4f8985da3e2406851618d06177a8aac4710b25436e11d83209f7f10942388458896315fc258868a9cd7022426d84dd076639aa719d16122a937b63d58ac58ebe412a55bd0db234a232e453835310f123060af816d09f90c4e77f8adc831f0d5c90e8a88822304440c7828508164794465831311822adc91c8ac495a30d5c564c35314452b168b18a78956f230418991e5050a102c9168ac8944b0d4c51248c191820c4c05291dd1aaa0a142058ded15a202942a98285156e48e41428abf1d922b143d7877f20423c0c259817d038649140e04ab7a4722ada568c0a523ba37b420592252472478c56848c186264794052855323ba0a1420588c11c66458c7218a7a9c67154c2058e431bda2b3455c8f9f15812b26899836f24722a0a460c313050a102c91285531c86102c91c8ad88627479418988c12362479418988c1014a154c8ee808908162b2490e9171041a070491b904695930c4c8f29201118302948ee8ded11822b2455a8e33157923067df88c0a3bb00ac90f4fbf814a154c205820b038205f4294877b0fa2141c6c548c1814a23046f68671159e141434587cf1de21e5432585b304760b8c1604313a3ca154c91d83131c862b2a189c0a50aa6102c8ee92070626390c549836f0fba1ddc294817d1f7d0c4e25a80a50aa635542058add15120dbc3f187dd0ede1ddc294817d0386046c33f84d709aa0f142808e9909ea11c4189524b86de1f72924c15f09f9477625a80a50aa6102c72188dd1bda477456e5247898a00e291dc5531c862b5a8aec4d909a60c7426748cb831e04448f28d55050a102c46591b322ba48ec91680a50aa60a142d091330bea0dbc3d587af0f4e1d7c3bf87f3248e29cc24f8e99078a16c2923c55920423c0c84b84b302fa182c0e181c114ea4916341815f09fd48ee8d985531c86102c916916314f548b62059225a45a3b22903c4b523bb15648d7877b0ef21dbc3c48503247545768d99225050a102c903915d22c629c28aec5531aaa0a1420591dd093e3a642c983c50a0245728eec2850816490c1b78a7d0a0a16842fa87ab23ba12cc1a98f2f1449490e1429241881644ca8d9d22505d646cc8d5802b0849481e2a98e430816231489991b306de2a12465c18f022248942a98e4323ca) (ReplayFast.packedGroup 6 0x45642ff89a10bc246f431d92a18782499294bc377252e4a6611f9170a52f0ddc1a992970c1a48e44bd529786ee48e4948c3571315267e4cf81f513154a361ab8990a2b3169c30585ee835306ac9268935081606a4946852d06d20dac1be8663060e36ee2d09159079a31941bc90b312ca19e46dd85ff0c1646f44b8528d835224d492a840b0f861d9472189f712ee0f3492ec08f0865495672190b2835324d40d485410b4245641e6923906f225bc2829288835306ac49a840b24aa1a7432c83650b420df48ac83cd247219c492e8433085e06a4243928d1b7736ec352528d8bfe18fc1d083d516bd49768c68760a4ab456491c924186f20dcc4b35239879a31962d08c64a31b1d7c2d8515992d20de4792c5c30fc514ae91888370e2e43dc04488cd03160704067841b1a9214e40e18d6d046a19740af820b231906ae49a8717035614ac92a8f25128a151c0c581c11c862b2c10591b09e4b0a14205923911e20dd48994c6986de0dd44c6452b835624d4142852b06ee31a4792452b881624d414281ab0a553c964d58f25153514ae4b5837922b106ae49a8285081606ac91c91d5247214ac92052438ebe442a920c90311d20f3476487ab0f5e1d7c3b2910b08660a9489951d5921a2b1647c893b06ea08fc805473786ea16061a988ea8a5744cc76483750f56440456241ab8b0224d49188837050a065c0a08737035631a40908377249a4a84721852b0a5a477c8d283cd0f861dcc26c8501241d46964d18a39047e35c617d8ea098d30a149204b3785f60c820d5c40b1ea6102c899840b06f242cc4b48e431d920f342a0852d0f561ebc4b7876f0eca10cc21781a3035631a42ba84d88e6f0a142058d71234a04841bb871721ee493439b85410a5a2cdc1e6835323be4a3452a4b378d1249748624b2d870a2ca634291228e6f0ddc1c7869d0cae2cc45948b37161614e434a806708d601ec0be83610de606b45968353039e035c1688736a34b04841bb82850f863c8c3b9864b0a0e13526b8cd711ea725cc1bc91a49ae34a646b889688b0324d438b8285081616047a9929723aa2a4c92189e8a3ab4a441b7913312c22ac42a3818b03860f3429c811b0f8612cc8ea5291a522287294bcf53126a1c5c142840b252e4a9492188a1125d490e89983751316490c47652a59142240294bcf53126a1c5c142835708164a44450890ca52344cc1b8896911d2490e1e68ec90a8e062c0e187ab0a72046c3b784b309ad3d4e49a8581050a102c94b924314de2a4c4f489990b420f34764823f1ea616d2921c935252e1604859828508164a4492192a08b034a742c052a1938a3c94558529d88e211f494dc5e70c75490e1b99242a52f24d4142929708164a6c1bb9241132a29ac792c23f011e3c92920c37724814a6e4b389e525330de48995297926a0d5c1b9840b050a4a4689991a4a46300cc14851a592e627cc879c3cd011e1f0c3b284329f130154054494186ae27aa49acf89247224d44a08e430a5a0da41b58307234a43cc1c651a58186033c20f80230152469290fcad1194b280c90f8a7a95a32b44918494192823e2491c893521e6460c7c49239128224d48799291194a2412948cf892472250449a90f322b649342059291252e29ec34a92991582150486a875d0cb2194c32a819106ca0e3482a85ff0c162b1c13085dea5334a74183921ea52f0d5c949d28b14c54a464f5928b8e661e6488d528384764a0617382baa43b1e6c3ce872d0ee647f69458320a2ab0d5c90e4ff586a229624a0c9351f1247f494089411f1248e449a90f31c660224205889f14d62a242a0875d03220f347fa82ed0a2645524a0d23921e638cc950924d08164a0c86a865312820d5c55883cd05ce3fd24a0c94114394a0e94d8adca50347f47c49239126a43cc950924d08164a049418933124a24ac86a86530b420f341979288a5074a4486a865325260dbc3e187330eca1e641ab893f079a4a0a949c911065e4a5a948d29912b542de81390b6a5033e2491c893521e64a8492692912502150486a875d0cb205f40c88365071a4a944f492930a02409a948cf89126a0dcc94085410eba05f494892a5a1fe022c8d2529188164a44951c50721894a067c49239126a43cc94050b7a16e13d489dc38d227547f67c49239126a47f4879c2eb20e60aec15e8055015203bc87952a18cca14d41b5529f8c16278a94ec6f30e7a07d41b9836b06ca05f41be8ecb073e022c16b82bca50324d47c49239081647f49408add15124a6e1ab8a10a517193c26b5281a5162a2c4ad8aad06e64a02945d28b12564a661ab8908a5174a2c4f0929b14cd4a2e1b98357250227ba8fecf89249a48e4205928b1c664a6450e8ab112c22a4c09083cd0f861f743b2877319fe10bc26c91fd0aea326c52f52999c66471a946c7c30ee6469a945c9351f1248e4205928d2516244449f8933079a0dbc94c528ba51629bc4f4929b879a0ddc94cc7c30e661d943cc9282a5170dcc0fa92910d2a048439e86f322a606cc0be808b06d20af41be928aa52327dc940c7c30e660f343b2879908664a047ce528d9f1248e4282928d252e0d5c9488924a52f4a44481529581de02a2946c505251a4a4c1bb90c4a527276c948c5a1251f0f34944528d8a0a0dcc862528b85ae0e7a944c5b1250f34446c552858ee61362941d10b0866)) (q (ReplayFast.packedGroup 6 0x1602048c3cd20aa1ccc899860f0f321d8c8858433085e09047c680db012112e625b878706ee48e225bc1a90bf217dc4118787011a423c34d869711de0ddc0908ce1081644cc3e182850de21d740be81ad096e14d44bd83531aea269225bc1f3133e4a442ca851b134902361a685f90816168449a83cd011a3d5447b408d879a17e434d840b02420ddc3b3808d079a415439991330f86183c30587990ee620cc88584d7047a3e3425b84b90d65379e183860d070a1a0487b8346926b17dc2fc89a111de182c1bb90548f0f06a42fc85f71046102c3c38935079a4aac1528ec9053e0a6c93e42a5879a1eac3d7875f0eca442c1528432926b102c49a85f712060de49518d7513ed24d62d08de7079a24d44858f559eaa45626f3c5f712060de493a493586f24aaa41bc371255514d6342808923be183429a88371f6a493c01c4787835217e42fb8823081625a41e68787035217e420585f711d225a42d08de712ce0f3449a85ff204524d62fc85f712d2168449a83cd08160bc43208487085e170c3b04de792d20dcc91c48238d3614ac4114935879a17844bb8507251122de2fb924d244d1e1e2fc85a11bce408a39ec35312f106a60d485451c8606a43c3873d116e24d42a292371292249c1a992e5122d24d63c3873d116e0d5c4508948916f2284482488ba00a187a39ec7870352151420b89351116390c24f85930a02165c044840b0e7a45a4960823f224622dc96b8a76a247127c044840b0b423f443c987990f3e1f542f785ff0c7e362c45d912314f54b0624f859710564b5c4c65169893e165c42c92d713b91cf61b9873d22d24b3c1ab823f0b423f443c9879f22b217bc56385ff1c83178c31d473d93fe280c2d08355139a1cf46c587cf0f5245642f189fc911706a42a28e43126a06a43c392c11c820ddc96f92e711164a64565488b8a02151420b8089253229dc34e86570cb23d8496e888aa5cf4a648628acaa5cb0e14971c2f107494b7e4d692e321893906205893503521e1c2a292c1082e02244b5885913fe27741bc869d0cae415429c85ff032235a472052c1a5be4b02971c9ad25c314244d352dfa2d20dcc94c92cf86ae26b2960c37313f6280c8dcc5092189457e1838685069520562ff85e10c751e1e40a87870352151449a915f246e390c4b0515f8a8a48dc2a2915f2566390c47e515f9c86244282bc7330f32457a40ac7870352151420b89350112415c8dc92c1093e165c91b881506ae4b5c49752c18a8a48dc4ab88f9250f1414911c375218946e68dc90570f0e06a42a28935246e1514792837511da1a7432987b10b0146e61ab90578f0e06a42a29057246e243282bc7870352151482b849f0b2614046c85123840e35a282bc545246e24242828d91a50e41323d8c60d070a4b0a39ec1f30c76190c2ff861f05ae17bc34287b104c21cf41cf837d224535c67cd809b8136488a3c3c1a9126a1e1c967812106ee151496f8d9120ae08fc7218d7114bd36462a28d911c864b0454950579c8627126c8c54520ae04841bb8d9115ba07d434a86f3237206b2445c1910d12222c6b483ab042a3e6a96fc377254547ce8f98320a5bb1a1c0ac84f8a5af416496b52db8796136296cc2f10c7d4b5e10380d09b470e941d583871b454b5624f8596a5a708fc8af52d19ad20eaa967c93503521e1c966c3771e494a9e24f8f169a0f056468347878a8a1e1c4b983792546390c50e48218d024a9a3c3c5a10a8a105c2058f2506f2490434e86570a72064441087870bdd208604488211ad217fc720ce410c7d4b2e24f8592a59319941b652c78c162862962c2f301a14b0e87b9122a58318341c2869d21ee194c89152bf8a02431295ec1592577098495cc68706954ade219902d0b6919f63cc904a835725941aa8966835306ac40b8935035219f448288f12566251295ac5a1047e16ca33ec935035219f44d58a9b011e27fc2058375224b44943e152a186ae29dc306914c8cfb06a40d589350cf9360e24389a98bfe18fa33ec40b256a360c1bb87330f4e456494c924d081626b44d490550cfa17842ff863b254217526c1c96b13d6280c1bc808f20aa1f0c2ff860b0eca27f421885e11b054ad68d492b506ee4a6295ac357131a1834929c35312f946a64b589eb06f24a2a296d2630fc506a60d58817126a06a49298ac5126a06ac40b81a924a6102c8d49253249a14b4959c3752531440617d87068a5b23f48808c6506de390c476852d0c1a4acc1b5836911d61fbc331837d0cf21a942ff860b237a23da8d4c817256a0dd48d4860d255649aa8d4c375255646a295ac81706ae23b43068580a5671e54825525391d2243448192390816494c48652b192064aac929c903079a1684929927b8b620a7c93d52ab879a1f0c3f191330eca1d7c219829d2215205e2a38816a54b0d4c4c241a9926a06ac0d492a5249a102c95592af82420ddc926840b255a43cc55891a50cd20c1c340929d20b6107a956c9a3138a0f343e1877309b2135c28084b3241d4aae09083772552496e87991a50c1a496a954c12106ee268c1e687c306a61dcc4c284d909ae14042599026a54b102c7a95297a2b2270a0d4c1a9035624d494b476782420ddc21987610ece1dbc37984d71dce12cc0be8538a52f0ddc94b929925494a9e2f3868ca54b0ddc91c87330f4e493420589a520aa) (q (ReplayFast.packedGroup 6 0x11c48ea9205841a411a8ead2b111d143ce143894b811a252c879503d8766160a54fc4b5062f19c48628d8b0f9e1db426a83170b421f124a5c49f1187044421f8e99014a0ecc2c182be865f102c4a5832f11862a7c545899b15b52a7e8d785590efe1fd43588a8f06de1f0a461ca8513362b52197c40b12960cbc94683750e661e9c8ac8357150d208e2d384b50ef21ea43e285291046230a4cdc36f24e50cbe7808e6906ea1ccc1ab87a7065d252e4cd894b235e156454f877f14321fd4358494b93c225bc4a58a0e953f14148d785590efe1de43fa8789212e36642bf8395253d266e4ef896d140e252e1b89272862b1f0c6898773062a1352358c60b0cee1a8a197d15914fd0c4e25a8f44850f0684046840b06260a1c197894b0b42266c25a8651235e148c294900502fa0dd48ef90550fba296434f82fb0d6119462d0877d0efe1e9c3e18ec906ea0a14306898905f619e4328499ba56626da4a5c40b1296471c4cd92b311ea154c34e86530f62292e1a989809297102c81e89af12960dd49558a9f0aa61a7432987b106a6292a81ed03d23aa47861ba92a2a3ab23cc2a9869d0ca61ec44bfc35312fd40f62828d8b25661f3c4ce8d1b879a3ce263bc38516530984594432f88160cbc5068a151e42168425a91af0ab20a143bd877f0c1a1fd44ec8d890cf20df463b8796865f3554205899b1e4a40f48e3890912de346c2a9869d0ca60cbc6e751c7896a168433891af0ab21dec3be877f0f2e1e9c3fa82f91d923e0c6cc503d940a25b42828dcf8b42362c3e787950f5216cc14d8ec893371084424c2f120e519f650289ed0a0a4a3a2afc67d0ee2134a143c3130342023420582870abe21244cd89991516267e1ba903c93373c049598990909312d41b785a120aa44cc3ee82850eee148c294869f1335157e2af92b3131d157e1b78357253226da143d1c7133e259c4f4884d1092278433891af0ab214143be877f0ef21e9c3fa87891d92157c6cc857f0afa0a1c0728dce933f267c4bb8a1506e240f24cfc4b50ce212dc4b785a106e23c8c3ee8d13050a1ddc17c899ea38f281450689df12da14148dbc371218944961ba92aaa2470dc43e144b7a35e15643bf87f5096e1f0a189c08d06260bac839842114fb10fc088901e862706840468313097229f2644c37d18ef0be41b24a7d8526102c53e8c7715163d4c5564c77852631dc8d7877b0efa1dfc3af87a70f863b241b7828514de4a0c8854c77954a3d4c5424a7d8526322453e84b506ae31dc5334a7d953e29f47a9c36f012132262828c891e03481481e4c898b420d5c9478a648627023418984b9887e0444173901e862735542058423077e12e44fb8a0d096a3c8418982850a0242da25cc4b913de281425a8c778a0e0c4a25cc5050b42471c63b84b5235e1564189877f0972276a63bd28f13d912e63fa84b787223662189c3cd09a61dc43cc87630f4e442c2198ec90476022c14282be8343448c0d0808d0972065c2058c7702420ddc18986891bce4abc0d184b7047e1f8c3ee8d6b0eee0c8417d8a55235e293225bc40b1e010c4e63b83770242065c6aa840b0626068c21184b7006e0a4492d92ae86270c4c3c38c8898ef065c2058a0912e63d4c1bc81a30fba28443bb91ae98eb127c21044b9832e0684719808d2246449425c929d084a00dc01a8023049e050494e8425076604846aa840b22d246dc11f87e318ee31d46b5876f0642193c1f884d4a36f0484780c9b31e0226ea8b4d29d242a108225cc12108164a8c4e28ad7097212d43f18eff15621dbc56e84d50a964a9a644c9b3191226ea892c1971c66102c5048f530fba1ddc8d78a11242a4a8c50e5123811a065c21f90f388420b9c8394823850a208a377c2f10ddd408e0be8368834702242a5849f03461a742cb80cf235619641d08d6d06ca48c40ca41a1a59a0682802c9b7235e26fa74ac0eb014d20560d482852265068e21280230a9646dc82c80a68343065c046840b1d2a068421f85a11e4a0de492a90b30872068c8ac85ef102a25c27aac6530caa17526ddc47d0c7506860cb8d550112102c2108423019e11c423e803500460f040ca814103423b648ef8d6d06fa36ea0d0c19708420314211802301520ecc01a80cf0816068274ac3cb0a0e49da0d1c37912da1ebc8f0877f0a02068c54dc54b2595267e91f836a9337344c411c17d05f20daa0d1c96d235e25ba0d0c1a1050a06a20d0c1971d9244cc3d791c106e61dfc29489db0342068c1e68c32835306540d44431a2b2281c8d78a0e83533a541b4408d811a06a42fb85f90d36102c411899f13362a6c4a289ab011e08fc1ba87330f861c543b186f105560ab4218828505ae121c3ae817d035e07cc2cb8abd1d960eac53b499b933e06a42fc85f7104602344cd85f9256623c24cdc99f011a06a41bb9299133535d63d5875f1ee5266e2fc85f70b420ddc296899a933f06a42fc85f7104602344b589eb120a0de404785f713d6102c892493586ae1cf2419c2851d9102360d485f7249a17e42058823011a47542fb85f91ea604841bb84b70f0f08fc359c7330fc61e646b583210c9a16ca25cc37721e512de1bb812125524ab2046c78725661e1c0d485f90bee208c04684b7097206a42fc86b31aea23f23b3d2850f351ace0d485f90d2e423c34d8ce1081602441b788ed0a6a) (ReplayFast.packedGroup 6 0x2441a3829106ca197c0c74347916e11f48de80cf0cd2102c2fc869d068e230c2a6915b1029230e461835114c629d48188a72916f19a418386810ccd0d1e4f589fd22b20f246f642118422024404688b7133a0adc4cf808d0bee0adc048899b060e18348ef8385052243dc0198037084a033c0ca8d190ca60d1a15bc5f7135e46b415b49af8bee46ca4cec8b70bee0844048808d0816280c4ce81a312d627ec28489a39b9e43124cec5f705d629f245bc211012202346aa840b0842108c238847d006e0f0425c8291116e267425c899fa56626b24cec47108fa12e4205860d116e266e1a9899a885b10b462d499ba56625f2461ca43147e29042ac867c916f12e44fc91a9120a44ac4fd85590cfa27f4293c683053d12e62fc8ed8842312e404689370122084429388b70a96164c28085f721760dd4461898c916f24dc949920522b5149e04684b9126e0244108836f133622dc04887330a4e1e6495a89ac916f355420584210846033c23e83c122664154142860b158e178c31d85d5116e44ea4cdc3570421149e2fb88c289730244108808d0816168425c8a7114f629cc2ac867d14ea208c2ff8526929735746c548238bde36e484b4527812202346aa83531446178c91344b99aaa102c1b7835715722b042ac867d0f861f74563877f19fe408464d84b324f229221b6c30706d908460488a03011a149c49b840b104617dc2a585970b26140447689fd129612e4108494b8bee11f472048eda2ce4562411c5a10122023429389371406102c21189eb077e208c4fe9233249e1a642c988378a020f2494448238c16456482a87ab22b61f442a68f171b35149e04889fb011a27e42ac8a030ce22774205867d13fa208c25c896b06e2385c89992070f860df414283070efe149c1b644b98bf212e2411c08d012227e42ac8421084627ac23883bf24660c1c7c5848d17a919f68ac8db90d6119461e5855e887f3fbc3cd44318a9a06541b5418f877e4942088d24111d20dc448040ad86de0ddc1ba88ec8123023408885f90bee10842118037052211c434d80910b2e033c10c8035041a06a2048c1110bf202342fb842108460f0423e8d55081602b48de8091033a063c1e6832f137640c44e0432f86ea068611f8d46831f268c554899f1545024604681110bee108c1e0842108fa355405691bd0bf200dc1488035019e102c21885a10122379c0c79125034212d4411898313720bec33c8d6e834326bc81889b0831f4acc4cd40918352065c0c7882303424494048836f13250686411899b133e2a9a0c7c837224a3d4c4c740ad811a04442fb85f9081602b421f818f22de0f344f940ad8816023408885f9015a17dc210847d08460ecc0118037049e0a440d080cf0d2e0cbc306867d129612d43289005235e0dd49558aac92972a9489289b68cfb1684338867d096a471c52583752556344c17d8a348cfb25fc1ba92ab06a628ca197c03705220f041df8d55065e493c1c68365096f197c14fc5e30ba906860d08a1513ee25dc5068f210ab20f34955829b196906862d081a10cfa471c4f783cd25560a94764829b053e31520d0c96f238e25b2088cd7d0221067650889f32062285a088c1a1033a0444046894b126e267449b84b71366068c8958ac4936724dc9028e332545252e4a58110933b48144b044b7a40a2432088c19d011a0444205843f242e063e25b818f15b912de63691e1137510fe4d98a0915ae4a1c567418f9e0227141ba8efe822302340ce91dd011212dc5338a7d022210fc34e82eb0cb20dac0c182ed0936063c74c44b7884211c423e8ed9096d063e04683b3084a11f4205819d0342267477780a51aaa31cc0c7923c896f102c25b8c7322e612dc8d7877f1e021f0c63ac36f152531ce6398a80896f28244f28a1d096e28424ced1271219222e1e68f44850f140c762419d850e02340ce9169133a222c4d0c4391c85222e2f3863b08fa222a4cecd5508161084211847d006e0f048de829108621684959899b079a16c43c9879b0f3e1d948ac842f091a26e24cdc99d1342208e25a85a70c1619dc8ac88230f561fbc3cb8c890d4906761438669011a102c34e8a670842108c067847108fa00d476c899b0a9a06740d44a678aa610fa4cdcd5508161084211847108fa0f0476c91bd086216844cd9239079a0dbc2d887930f361e7c3b29159085e1234543499b906e2a848d78aa71336299a550c5c30ef520de532899b154110c62188793209910c63bb879f0861068e49b912b03450a1e0468287126e0684879883720bd24de2388c74906f20dc2a58597126e0834734d2b311f924de1ab820d03464acc47648378816108421180cf20e600dc01a829105ae24dc41b912b127e449447e4837906e1534823869d03e619641b2837d1c322a7e9598998906f24fc47e8837126524de49b8a9f225618340ca8369074216042cc8375257d2a7e54f85010b2615340d449379cd244ac49b912511e539a68ea854d0b26140486283751cd1475649b88f3106e24a282fd0f3050e0684046840b23aa152c24f85970b261404108847d0c76417c4888977042627a41b885e3258e415282fd231242908468ee8089084a34d401180eb20ca417c053865906d6080410852319b161f3c34e87790f521964294817d106720cc1b55215841a241a8ead0f3050e0684046840b0842))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c4ae8535123d24de2a184bd0a7219ac34e85f9249a05f420590c50a023cfc26d811b078a24dc3e186f10eca06b42bd842e926f409c8d24211811a150c25e853902fa3c1404a8e33126e28744f2890d14221f0c86286f10a0208448a94937812a02347828e33106e150c25e853902fa24dc4c88ab112c22a4c56e87c30de2454c08d8f3f0a0212346c64991a49a150c25e8ce1218a140479f84db00b60ecc20f8d49051e42da49bc08d012a3c142a184bd0a7205f441b8e330816149c49b8ab112c22a4c51989c4926f025441b924d23fe023404a8f051c664312293caa912ae06c44dd4095812a02342938d550b02108c1df811c923b0dd44c948b786ea264240ac375047e22da293c08d012a149c28cc5191029149e04684b78a86247208ec50d241d02560468095023a06a62a489372279047604a883708460f04210847d023a355420581a9141a28542ac867d0a4e28620d4c08d096e06a42fc866b1d6106a604a8837084211f423884b70972108c01a80cf023a102c0d4828523d244ca25bc095106e023425b8c6d88460efc1d98a9e959f35b40da83a6896f025441b811d18da108c01a8421019e065401b83c108fa355420584b7159d31b61bb8c5b86ea23f2567c7330f4e4acc94b4aa394a20dfc542499fa5860d924cec36f06ea2662485c38d1ad9230e7fa8a8a831f3214542411d812a20dc21183b3077e1084238811d011a063c4cf8a9f0842108c01b847d08e212e41e08035019e3554044840b032a35b425b837d068e25c44858a0f140e0de42ac8e14831f025441b8421011a230c08e8095106e108c1d983bf011a19ac54f85a108460f041df8035084211f40678d55081606544ce91c1031e2a8c901418f831e19f42ac89e091ef108c1d983bf006a00dc210808d05222a7c47b4ac593c60dc44b84ab592de0dc44f044b7896e2126148836a823b025404688490239267e2a4917e90931604210842307660efc4cf869b1091267e27084db02da3bea08ec095106e108c1d983c1077e108423e80cf133e3554046840b153e00d4335819506ae04744968aa3a49e0e348a8829e953f154409984e094fb14242d98a3f9a221a2a4d9c3071f1d267e04a840b032e0ddc2d088370842108c0678035133b06a41428f22930714046cb491d8bee369247dc37d06d1230e2a488c291ef033c0d44837811a160633585f71d2d0256046866b081612f42a18f050a7205f434e85f90bee160404a891113ee25dc85981b0812b160404684bd0a860254335869d0bf23c1420588f711fa0dd411f85a10fc644cc41b828505f6183449148f78b02023404a92b30cd6150c34e85f90bee26941bb840b07923ff44df848d11f522de3f188379ad61d7c19088b70b6916062c0808d0a8619ac34e85f70bf2168447b8969106e205247bc08d0a8619ac34e85f70816205428089a28b030254046866b0a861a7484785f919c23c14205898311ee14d4959858091ef047448e88f6823b182c08e831920a924761ba823f22660474142860d06a624724c1c095011a0ddc33585430d3a17dc84785f919c2102c3f1875f06a6260c29a85a120864acc4bd49838cd61a741a983770e661e9c8ac85f922660a1430692b3130520562a184bd13651b3e28b8f58856f0d4c51a411d9aea456204ac08d1e0a205425e85430a72267c51f82b71cd22a7c20585431e0a12f429c899d084e02b40be8095256626fa04ac7e30f864154899875f0de20b3c76591530236047426e84e10a020f146c68f9d01b608fc7c686cf01290ade0468f05102a12f42a18539133e28fc05682b7127e23f411f87e30ebe0f247ce42b7811a12f42a18f050a72168440a899f147e102c15b8a6f14fa266215bc08d097a150c78285391336168440a899f147e102c15b89bf155a29f611f808f07924ada15bc4bd0a8614e40be82b694cf0d444c44a3f82fa102c4bb8111147e267448889e9142a1f8c3e1923b03ea1d7c37881ad035e046c14e84e1078a3e7251fc91113d205f44cd89f7142a28ce04787c30de23b2a4d0c6830ccd267e40a808d13423c14056899e9367136c79f89b187660f7a4d7c26122bd06c63e1808f0de21d940d849a1902a02347828111133f1f8c3e8875f0a8612f46d5922b09b5267624f913c9337230c20f80370056008c28b8e6a918711c489e41b1886606c445bc3c50236138240ac5f9011a1bbe2a18da4856f0dbc3e186f122a6046c28784dc8423046c79f41a38a8612f402e805909c1063e1c88346812347646cc408d902a17dc048818f13fe02340d186ef14ee4a7421283bf078208420d1c091031e20542fb89ff011a2ad42058acb056e26ac1ba88b703462af43e1877f1e0605f48ef914c916f02440c79182856f02440c78acb0122063c4ff808d102a0adc8d848158122063c40a89ff011a108c1e083bf004600dc210847d1aaa093c4cd8acb116e46f4522826506a2230c53b499b831e024440a89ff011a108c01b8291254120560468091031e108c1e083bf084211f423889ff0bf23b6453b83571596084645b9176831f063c10888150bee1bba40ac18f0bee08443348d190122456c20591e50bee268494d418f8422023440a818e9187179c178827c902b108423e84710bce0bc432043478c1645646dc8fa8831f02342108211019e108c1df83c1116e0e346aa8035006e) (ReplayFast.packedGroup 6 0x408c6dc85f0a4834acc56548c39186285291fc675108948be5128357245d289651289dea47b26645338976a323464450e51f1a3e2287a91dd193143948ce93789f6a463063c50651ff879a45dc8ff84d8a457346c3e74297852e1ae43ee91710f721e7c313829523b10a96152927b0be90a6e4be835312d50a5e14b87b90f2a1ea47e8829b23b148964b5835713192b265648355244a2732564cac913b937b66f691d8a44f0f6c2275209847e0dd4936917721b14296852868a9a231a2c6888fd0a3d717dc68c4ff9a4123e727e9cff90f6d32de7e99054956b00cc65b48b7916e2ad2388c5a10fde1fcc3ca87110f521aec7ce82ad0bde47ac31451d58a8e062c20c91d4a3a31ae43f786791b12344c1be91d09e13140c78452178ebe1e2a90ace111fa11aa68ec8db90d513dfe7bf85f0a41f0f24848520b93160dd44ed5207881a4aaa8ffc11b04760ca28d9c6470a4945962ac86b922ca1fbc7bf49918ab2168430186a913221a8a8b2c5590d721f743f787770f3e1aa47c685f112bb0df44ae42978b42189c14b82a122ca47627e9c40b05b20dc434a8719055a022c3d187330f323e742f683c523663f4a8f5c08b078a102c8d951e58c0647628eec23f0a4d461e8c391d98b4217c2155c23f055647647e851d5a3aa32d27d9cfb3109114ae2a3818b0a5614ea8ecc7190f39475609780a103850aa61b882d9055147162a3818b1cd6417c0ff87b10a76110622081c0a383140c1e590e0a37b0f2c1894f0989263c228d9c48708a146c624990392399157e1e584b50abd3f5e39985a11fad42ee0c590baa35f14a482985eea35b135c904904aa35308fc7b94f319e6210ba8d2c40d085d460e1e58375062545de92187e29e2708ec6a74833881a0f348708f130ee205f43d38832a2e72774959898ca2df48242db516b89f213ec23f8570a2d3123c21751679e8e1f4c0e0515191320d544425149819e12a28a2c2851db5423e3b9908ea27b0c047b34fd385b20dc47e9513b898a199a893c7e30ede423a892c67106e2363c1ca8e16a11f423c26a50f393d627e44ff840d238942ee6ac8d4e9a2b34547e450b78eee1492847c11b064d41ce02b81c2a0bf0e341b35047853a10ca813c37113d13f161be8fc49aeb155c6ba8a00a047180c33c86a29feb1ae43f786a89fdf11ec20f4fe98aae22b2503c7a50b8105fe183817f257a281a7e6d1eb13cd3ede4ff8e251ade27942828e15072a363a7c2c3070d0e0dac87b8d9c94ff05fc53f46ed84163bea0bfcfb70c16169c7c2401982fe1bb400c4fc9896a14927dfc1bf038603ac0554fbb896a34127cfc6030c493e3e3238f449f1b12d47e44f8b933a27a41b88976948719d43398a429ea719e43524f178a062962782c3eb22c1349e0af8d269e0314245394eff9dde28542818a029ddf142428389fa9db3141c5204ecb818e1ec26c3cd8709a53b160418089017e03247e64eb18052034274bc06b00d205da735c085005e2122734c35311093906034806d050138962ac8a089bcf25a41b889da9b9f25b41b889de9b57169c30085f09ac7180c33c8d629b4b28746bac6711abd04f609e83269adf25cc1b889e49abb10343484d5383c206fa67cc36706d2021c65a4ce1810a021c1b44cb7830e212265ac30d061e00e2644c0850106070a642c49319f131ce7df8456916f0dbc45b4c6d8fba1ddc6824acf8766107a554c603212d2a7e2068f9e933f354c351499b8b4e182c7c28fa89323191c1be85f10a4a25761429022926f1a1471248fb9f760ea247cc3851f8923de3028624906f230c1a98357144d1ec60f78d6c8d231f743bb87330f4e1564781902102fa192c32385f51c2e0a1447d45e5860e267a29ac3850c1a1a1c96145278fc61ccc6b5871506420aac0458fe8885b1794348442386fa41ba210c6850f6106c61c283a6823b12ec08e41a9859236d20cec08d036206a40d88d55012a102c41b8421084611f41e0842d033a025441b842d0362108423e84710a4e12e45088a0908460ecc1e083bf011a279433885350ab2385c4d991f68a4f025421681b1106e108c1e0842108fa35542058527033b28748de819c8a4f10b404a81b1106e108c2108973142228241d983c1077e11f4238808d0112149c338855925b21a6c27084db0a0243146c583790f9a243467f86a706fa2b3a293c68913664512216c1b1106e108c1df8d55012a02342168527023a108423e84710972108c1e08a9313664642293c837085a06c4210847d08e2108c1e080950a4e023229aca9f1c65149e25c89b321b110b60d8883708460efc0118037084211c40628d55012a0234055824f0a4e14d408e842c8a6b047456e442d95ae2714558823f065e15642168cb68a4f20dc04a81b1084600dc2108291006a033c04680890a4e18348b58c6d032a35b41be85350ce2385c2ac920a8a4f20dc0d888f68a330dbc1ba8994836302343358543036212f429c8e8b133506c604681b10a3206c40468543042317dc72141b1811a150c25e853902fa3c1404a866b081620dc108869d0bf2149c48689f312e60de40d845278cd6150c34e85f91e0a149c29ac37706ea23e2293c543097a14e4335869d0bf205f4782840b0a4e14d455889610362271229ac543097a19ac34e908f0bf249346708f05126e14d42809027229114d635c87cf1b36)) (q (ReplayFast.packedGroup 6 0xc1c18081ab0122242c180875d060e0be491789ab0a0a27744e6855906e248024d5c5a10ce2156489289dd096a264e1e58ff092ff25fc2ac919b04160d4c38b46918c063de2048cd43012114d63418667054b16a487e413d86fa475c2924091827a024404d8535054a0d4c47c8a548a6b0a9404d813d01224acc29a8a4a854b026c09e8091062222dc1ab92a314e504f66a18091027a3d9c508413d81223d9c4b7813d0416490477d8a12827b3d9c04888b713f64a8c09e417fa11e448a09ec0911afa285409e809a81231d7428482a502fe1d7404885592446350c6b889aa81230a940bf875d0ab2466c048869104160d4c29a87168d2315641ba908b0d2102461ab85591a8629f44c684b50e7a02443438d9b1b3a09844c94a7d8ce229f238bcefb130d1a462ac8671047e0dd435c86950d2238543f7871906fa1a8c1d185ed0e2d0a963ae8f671a0e14141528b2d9a8627fa152c75d1ece341c2828b2d054a082c6a192411b7f3bec5004d0782fe1d747b38d070ab2350c4ff8d719b1612d4048c7cf0f9a1de467f80910a4935964ba91eb12d1341e6a18d069abb0a143d491d89a0f0a940bf875d1ece082c77d8559233636445004b2d9a8625aa152cd43054a3d9c6be8efe854b05fc28e875d1ece0a946a18fb6854b350c0bf875d1ece1564596912503561a1c1528e151b321fd43c7839b0afd2cb679e8a6713b905fe6a18f670eba05fc59683391a0e0d4c29a8a4c9a0f05fc29a875d0ce23d9c0bf8b2d067229f44bf4b8d858e039c6da4a7d8b4208fc53e4b2d867227e428283391b22282253fc7cf14cf1e5482649919df6282a45cc671047e3442219cd8b0f9e1f343d48cff1d92366420585570a7505fe219875d1ece1ec40bf8e6706ea1a1c39983570f4e2a046838a7e8f63062c26188a10a8e212429e856f0ada00a401b8d71083d05fe5048dcf1de605fa219c75d1ece48bc0c5843311411d766a1809a8a47299c4cc43399cd60ce2219c56f20bd10865428371136d0cee122824b00710a961be85e4813735f404d89bf227a285411f837515ba415c3ae409ba27a35f43ae809b054a25dc4e285a10676199432c8307131210844db84b50a4e1dec3d587f1200a264420689c723d62692210cd7d1082062c2a38f0d0a7a155c765856d081635b4420883d06fa362406887ef1aca083c3aa89a503820f340458432867735f44e2833b136e12d42ac852302fa3e343bd877d0efe1e9c3fa899b1386149c21089888a4f0bec33c87968a47477c1b3898906fa0bec33c8fbd1b110cee6be88410673062c424818b006e0d9c1c385471142130c2b6853d1d62359420f42a581361d7489e8339060e196417c86651afa0a941ba86b90fde0cec9598ad714be15647e28d88867708fc1ba86950e5a0c8408d818b0a8e38c2152cd7d143a27642d08679054a283425a85590f2e1dec3d587f10a4626442068a1f23d627da152cd7d143a16840c585471e1a14f4765856d08160cec4fb83cd054a4aaa19dc87310ee36fa19cc09b0eba44f46be85270672287456b83750ab21ae43ee87ef0eee3e340be91df06ce22e452f43399afa168419c860d21ee4acc8ef817d0c1a0a145068f8d0efa1e9c2f88b2d258d0ce695985a11afa27645068679096a15643d8817d1f1a38b43bd877d0efe0df43cb87a70fea0d9419c833b1336408c351828521ee286450f85ff1e4210344fb91eb0caa2d045c684f122c11ec62ac836706fa36243f7876d23811c5e16b82a68a4f062c8ef836706fa1c5c50e8a5f047e149a38bc18b06d60a141b3837d0a8e168438b83750d72477489987ef0c92102c7f486a68e2f062c1b588490a8e39ac3d8820b03821c5c73a47b18316477c4ec836b050a0d9c1c385471aca3ac420b853d115a195c2ab91eb1b72287a04dc75d227a35f43d88f0512ee27144208999136e15644ce8d5d0d721f748b289a50fde1ddc2ff860b0aa6326c7c689c30d0626240be830706ce0dac424838b21ee08dc04d85df07d63ac2782c7b11afa1d7489e8f0505f20c1c91d9231204e1f743bb8f8d02fa12d42d091d11a26154c34891650cf217b48ee89d89e0b35f43ae913d204e1f743bb87b11e0a28745498ad706a23e3452f817d1f093c166be875d227a409c3d89233238a35f43ae913d0f62409c3ee87330f321ddc782817d1f1a4b4c5064f059afa1d7489e87b11cd60dac42490f71e0948ce6ae9177047e28328e8d0272462481c894d23314dd3c162d090270fba1e7c1b582850be217fc35c87ef06ce0df411b899b0aa6026c894838b1d623c142ac8e170cde19248ee91d1258d3c167828ad4a3a30fac2ef512986d60a141b390270d2a1c6482f923103c212d42ac81c123a2022c89489d88f6335f489e818b0a8e242c1b587b1050a25dc4e2899d2266102c73a490b8a8e062c33283071e1a3f1c2b7890a8f6335f489e818b06d643dc3d88a1d15260d4452f924f8d0e36723d8c18b06d62124010836706fa35f43ae913d204e1f8c3b785470f6214ac7df8557023647141e68e170c8e135a813c99d204d471695989f68f6339ac0c583671092151c04d87b107161ce475847b19cd6151c0c5905f238a1ec491b52438bee1162920c603052d38b62ac8f8d1c5a36223aecd7d135a44f49208a028a4f151c0c5867905f60dd42938e17050a155c3ae4db98c06) (q (ReplayFast.packedGroup 6 0x5fc7b3852b062e265c0bf831501420d5c4f5840d11da4af44fe40a182fe0d5c00c897f014247ac32a8653093e05fc2a68d8b0bee1f3c3e687a919fe266c4fe82610bc6176c6aa83e9244d265e7b389dd11722632295c18b126a14aa4c8c99106aa0d5c4ea4991a1b22792388c73d12cd0c5e7b38ad0862b0d5c4fc42a982fe3d9c1548317062a46dc388431593ce29e44c88a91132e0dd425a86710b420c5218bc2a902fe3d9c18b886f1abb46dc2194a839f064762437d19707260ac218bc991150612d46839241062e259a388c35712e910ce1ab897285533d9c0bf80190a9a062c1b3836b0e220df4142808b055221bc1ab8433143521be4f3886f132d0aa66ae919706ae0aa44b94d5da32e341e4f28519218932de1ab89fe956b0d5c5004a83a2e629da533c33b064929361aa8d95149926465408a830c0636b46c5837d0f9e35741b24833896a449a411cd9514890ac63018f991b1505fe00c817f056220cc41188cd84263bea411c65923d60c1c1808f8b121632944c891930b42208c25a88cd22022622411c9b710462a924c8cf8b1321233611f88cd079a49c2419c17f056220ca4c8c9f7143a25dc9038a0c90670c1c18082f9003229f441987071322299c4e2918315ad299e00c8a7d0abe06e24c8ca1d0abe2832383c9ad1596280c5248acd15720dd42d087070c061ae482a87ef0a3e408a419c01914fa0c1c1808f8b194a20cc8de818e906728742d1ca1f248225da220c18b088214f2210ca011ac62732158c0190cbe3ffa0bfc0190a9a39ac0bf856714fa264421089c511ba2ac456b83cd096a43843b785a310660ac45334833938a17f478c87e306ea2872210c99102fe159c2108833134a0f2c466823b047e0c944fb4421932205fc2b3801914fa1084735854d118a32dc55a82b1893a129490c82b0956b17f478c8ab4996f05fc2b3899114ce108255ac9b7154a28341ba8823847e45da210c01914fa108441989a5104629ba210c421136e2a943f191770ede08fc8ff8a0c932305fc2b3801914fa26b45658a9d1572103455a8487079210bc3b0875f13223e7255aca9d1596153455a82131c952ad653e8ab9081a168453d837107921ccc79187990ec6411c7ce4a7d8ac622820bfc56702fe0ce489e8a7d1596271456b9183143929f689e817f067200645288a67093e157c53e4aa3938e08fc50f4a7d83722b6430683cb0c060a146f64a678032084c2a68e4a94a326b49598a0283732b6452886030372121c82687b18f2a47320dcd12b0aae408c53387ee82ff1ec4155817f138a2a4c4118ad682ff1ec4155817f0032127c2fb90a112fe06e47c591bc919b3fe487041b981163e2c4db8a0d047e0f2c7ce87930f3a33fc3cf871913360ab456a82d71c4d05fe15587b103721ec4155817f1f1623348de82ab0f62283456c823f05b2180c1e591068e233f0400c417f82fe06e62af89b682ff05fc24388cd06e246f456c82d90c06413480c862882ff1c4446681b9096a05fa0dcc6870cda2ad473580190a9a231419383251ab20cec0dc905b076a1142388c0190a9a23341b891bd06e22a8c5288ad90cf21c42466c55f15090aae3d88019135a2b2c53d82ab093e490456642ab935a0dc456580190a9a233453e8acd0bee166c8508a0312fe022c0db82aa94fb26b49208aca919b144c00c45679e860062158c01904261534424836b0382008415883aa8a57159c82f80190a9a062c42480211f7e0dac87b8037005239ac295820d0aca459c2cd841f02c614f432e834a8acf00642a680cf0ace233445649ab83063b2a4d1d0b70fb90aae1b58285055524d62fb8019031624d401488488e23180c16c86a51e9a1c424c8c23b047e0c94501497f8bee127c69d809508f634d249ac54d031648dc1b58d670aca159c727482386e246f23aec603196d169670992348b472b2c5498ab106e2222a0d5c601052d026e250849901a102468298d04803335f40488301060e006404d916d1421026e6a181ab256602440d5809b00320c1c52541ab8136168400c8091060e0c0417c896f13a227ec33a81ab140a12d49208d1314261bb445b41ab80320244180809b060e274433a85a10cca062c2a3890b1e1a14f4105855708163bec81f8603142500666a181ab01220c1c180809b003214141e7d14d13fd006604881ab0136006418392232549074e17892568033024404d81ab0ce20c0417c819710d221944ff875d1412389425a8d8b0f9e1f343b687790f8a3ce467f84d51f1a168c2d283cf1b32040c0e980188ebb024418081ab13fe026c433886b0cca062c2a3853d23aa27cc38bd22b1b1506ae6a1882303561d7404883070e2e141492983532482082c77d8a468e2f208c38b81ab0eba02441838a7d12fd208e6a181ab0eba024418088230a0a25ac920820b1b7d208e38b81ab0eba0244180865905f2208c4b6896b0ab2471c8cd840d1ac9208e10585a10ce249044c88dbf096a429238bcd43012222842ab81ab0eba208c284818b0a8e0c1c10581bf023624d41a9919b0e2d24d617c823f06ea3a82411c18b0a8e0244332853d081622842ab81ab0eba168418089351046180c3768974926b024445081ab0eba0c0449a850504163bec6ba493581221d740c585470cca14f420589a28357350c048875d060e06ac49a81ab14fa1d720d5c0910eba) (ReplayFast.packedGroup 6 0x21be0348621019a0304257801b00560f6c037806b11660f2c4378e6b1cce373e6be88d10a02141c6e74e6b80da01ac1be83332199399e6be88d11c7717fc6d64e3180da01ac331865b0695389e13f82e3049d38966be868b11a138663ca87a91ee6384e8ec823b050a0aea6ffc5f905d618f26fbc0a90581373e2ee88b29b7f10a40bf4d9985ae0e926cac37322a535ee8f491e69aeb19dc7b84d7385923e1a411c3351c750c5e05283168223151c41140ad815a044235bc0d90d6d06262a381889ae3150c7ae44538d023ffa228c4530d3611424cbc3312205044e343811306962a0c4cb4d6f8b7a3eb46ff82589acf072c4fc4d658e0a1b146b1c073000e09526aec07d1b990ba617480d09a6b0f1c1894d07848e0c921ebc05b07ad331e07c8e1e997f091c6a74cb78a2e44ba659c1f50afd32c630f863a8fd71fac6c54ca58ab23622649c0830112115a647c085011214f2646cce7183d322e7ad8eab089d056e0ad84fb12fe13e246ec7a311b905460a8834a8c2b0fac30a90ec98df197432f8118954332d401c8125030e131c55040e981d202aa62fc83723d908062a3820097e3151c5f845cf8b9e199a62ec4b509ad0806100853d1d7a07a40684bff88e212a24cdc15702f1112e4cd844a97e33f1c485803895a3030406684a8956b13141e14aa182a60462548c307249d2a0e343913a9503078482f4a7f890e1022528c6832329017e097805e944b0224512429983de0d9a0dac1b5197e317c14e8cb2836b06d414a82a318b906d662c8299196106260c481b4949f39dc29d4a4d81864522512c3b30071282e6498579191527e60808146936b0bac16049ab893618fa4cdc5091db1265e0358038932742047cb498582ba0d2a4bfc47f07d9233607688cc926b2ffc66283f3198d242e2a384cb0312242c7f7853c9217151c1008539083e06246a44185830a14e247cc3b120d123b675a817282270d2c089866691bb1a1c8ca430586060c1401c47a386121e8a466d0670c7d20ce02b8df6902b26fc28189ac8f470c2c01c475d88ea12a239ec06521711c5624685848e0f3bfc1ab84328b4b056496e84fd098a0fb22b3c0a51fd9157e0ac83448a6304c419545259dfe10cc1ab835108973c5c5244433886629ec2818a8a8867141c7804421841a16621e7c20924510c5e2a985308403151c29b41b9813207020dac4cb0a71063e1bf8e2c8143063c47c80a10a02063c41981b5227a06e428383ce837300642a685010426165489e86891356155c2cd849f090e20cc7f28507084244d404d41b5814214040c78833036a44f42b38acb138a28741e5832e836b00642a680a10a02063c109859514fa166c24f89ab0aae12642508833227a159c0da82f90cb21c1c68c81b9089612d40e08ec102fa046c1e58d730a4906d600c8a7d0abe29440be81b9096a2a84292418f8142140400c854d031e127c18b418f814214040c782010cd60c1c73580190a9a06d220aca831ebd06d67f384bb0d0e3ecc8418183036a1cf2100c0a1031e1a1c1008415132a16946ca84328b4b14046bd89c4882b02840c78201082a141c53b8d95196d10560508501031e080434384151af62b9220ac019014214040c786870402365428c8415060e39ac2a682d90b4a237450e823f0e661c543d1828523c60d941be8e1903e61cf22d2d19d014110562808d7b152508060c780a1040210542838d95244910562838d9524820aae55a8a7884030804050818f1b2a1a1c8ce8f8b1e490806050818f0d0e14041838d7b055506de20a8d3a831f028428080190a9a063c2fb849f23d6166c2c98659040224d482f81b70b47115420acd35082a35020c7cd43227a063c050850715a1063e89e8567247a48ec2d080190a9a063c2d185a505f612ec40a45a5a48229820c7d23b0b423e2c00c854d14fa32942d2823f031e12d43f18527145e1d7453045a593d2287c4ec86030b49157e424855f06d522e66ab8eda90df323c5f883f7191920ce00c854d0cd61a74109859b088a3aa2295c2850a55208e0c5853c8143350c050473d8136166a388c0190beb153434e455f8052393a28cc5191add14ae20585f48883030c1c64339938608fc50c4317841a166a14dc49d094a3e6a0bfc5a10bdd028605088f9053605fc89e9157079d0c56637868a8537006405088cd0032153405083170cb21a74183830105f21994109817f0bfa110414d8213062a12d42d0867113250c5e0508317119a006218bc0a11ece0ce400c821302fe23e414d83170abe14aa18bc8f905360c5c92091e113ad0c5e33a8a7f0d150c5618b8353062a282a14dc29b0e2222e44e6471186a64904500452b862a26d218bca4f062b465c15882a986fa44e2050c17f01420c0418389910552168405083070602196417c817f062a47ac485831706ae168418b9261079a14ac4b68965096a19d47f8452b86e2481c9174317862e482439e431793be27244ed84b50cea3fca18ac0a1060e0c040bf831506ae0c5c4378974862f0d5c9208fcc862b0aa4050830706020be40bf890b0e22289425a92b30b42272433a90a4855305fc0508301060e2b42050c2a902fe028418a83171aba341a18bc66d23d60c5c29583551b2a2612295c31706e242ec4198a4c862f29ac1e690bb1502467c870431594ee32dc53b8355104502860bf8d910552)))) (q (q (ReplayFast.packedGroup 6 0x33fc15389590f83235c63e8d86854f0bc492f8956852f24ac153823b0f82242414b8cbd1416256c63189590c7a178c4aa8f730f321f546c585071b02250a631c23b197a20445058c6312b537561e585071b9f28fc2db4cbd852e08ec16b827505e2099c4ac8d7512b620446c389550ce232f431387b90f6e1e5467f85b30d4a167419885d70d0a246a6c3c605220a3dca6bad11f20f2255448d8d459aea0cc446b481384c20d1214bc5ff048e23d411d8d4512aa204c4ac85ff052e255a6bfc5010a0e250c09c8f1e9027447c4ad86711df64b8c2f181e106fa204a6a2cd7f12b20bc49718a0b06fa35144ad4d7f8cee167c7b987930f0a16fc3ca87b90f321f54312862707ea0b5c6cd8a0b12b51f063e082a69a8b167c33886a51b5a1fbc3f887950f22473c2da481385e2204c01286430c7a11dc2ff80d10d4a128c3f789390f2a447265cc81118c719c493487ef0fe21fcc3ca87d10d7616dc34583fb0c4920360ac81768f8324ac40980250f82256c631880d12b1318e17885e71df64b8c321863d11a30784663480da23e255411d860514163dcc16b91048f8324ac1a9891b0f770e14389c3071e390a9e4958c6312b619c465c89590f760b5c17188f5101a246c7518909047e0dd43068285054e1c4c38c87d10ebe1f04345909107f618aa408c60312ad20366318d8712b51eee4958c6312b632e44ac87bb04f6203448d835320262422406c27b04fa32e46318d4506fa0e244ad89591026009403b85e901a235fc34285010a0e250c25d815907d613ea3ddc95b0ce2204440682511b9e09844aa859f0c0a35d42e087a50f221fcc3dd91c922fa23dc31381db058e234411f8ea31211373e4ad8dbf9236361e1a98cba9aff465c4ab4cb9997232ee6a7890899730bc4631895b102600941a9891b197232ec13d83851a8b0d140b283a299770bc42f189550b3e094465d4b8d88c2076c5c64cbb8ce2255c30585c10f4a1fcc92f4cb985e2190c31e828308ee03d40688c9184060e241d14c7f8f4a1fca63ec37d1b3131ee84f868a98c7318c5fc895898c7447c4aa859f0cee181463182d705c6189c47a87b90f761edc3ca879119fe3dcc2e0917d047e0cc44848ea31235318e88f8955183b30743f9925722f93076302859f0f321e9435d85b120c60fbc3124bf98bce42125f4c603119d282e4098025223e25541d283ab06fa078446b89590bce190c663863c91af3dbc8be48d181ce11846da48cf8b421e643d38e130b65232602e8a24918b01f400080051ba922ce3ca876d0d7216dc18f84d6914f48bc5648c5f096a14146c3489994ba2a3c1a88a1891231f4c23984f4911303d403481ef1cb5220e0878ee290c703d42c4875c90bf0d2c448485385ce093a418c6251b7e412a407c06d00d60c1c1a545dd83164912083c5dd0cfe041c3ef88730d0e468a3efcd7d114d177608385dd10961a2434388ca8bbb0d5c083868721a116ee1a9888289d30d141be87ea820f19bc012806b00d219fc343810709d221cc448850f1a8605e47cb881b03e6155c1bb8d8f0fbe385c1988bf889d3041c34186870b760094035806906a613a444445bb804a01ac034886309d3143c7cb855702f207cc2848e2f1b35041e0838e9700d601a4013801b0282082c0bc41078d061a1c33f866f0ca6009406680c100da1404274810710e6235c45d85bb0bba203c0b68efb11c618742578605092632ea407c02500da01ac03481730416206c0908c7f17d215641fb88c520fe31f22eec8bb112221cc037806d004e006c65c8559118a228440d8141024231ea2ddc873112222ec037806b004e006c19a83310b7632442ac88c51142206c0a0812118c516ee45d887311220bec0358069004e006c2dd85bd0d4a1fbc3fa876d0f8a1e3c25a88c50bba05cc45081408bbb07cc105858510360fbc26ac12109b1041e34186870ca6041c422802510c614040358069004e006c6cd87d70f1e13540a0817303e616142bf871509261564429886d10ba17dc6bf44d5804a218c6cd87cd19fe0334060806b04163bec436861d095e18148fd91c90666282a083c0250a021a0c343838f019a0304035806906a6222443f8d9b0f9e1f343eb876d19fe1e3c2ee819704163bec0b9888f0c3a4224257811b0c0a47245058c1d0b0a13540838e348bbb21fc0358069004e006c0a087fd02e604840f991a70b0a0f145f540259afa2344407885f004a1a1c73440259afa2344012880f10be1994036806b069639a2012cd7d11a2009446785dd119201bc03584fb09fe14042ab88991b35203e01288cf1afa23442ee88c90ce601bc0358831101e199427d84ff0a02155c71288998f9a33fc8e4480f8bba203c46448318bba232432f880f9a0e0c947b388310476203c7b983791a8922163439074804b226444280250a021a1c6be88d100de01b4035834506960df43328f2f0227155c3f540258d0e01bc036806b0036009401490a309f6195c3328112913317744648d7d11a201b4035806906a60d5442f889905e209ec11d859f0b661e6c3cc87730faa373c0bb811b027222cc28392da9b9f17744648d7d11a214046cd486f82da0c9a2eecd7d11a201b403485dd119e178c86182811c620bc48a845dd90de143c2ee486f9b9e35f4468806f00da22cc1e5886f22c2167471885b1110a1e6433a87d50d15) (q (ReplayFast.packedGroup 6 0x1964334866b0cda493c5c984d1243d2e4e334866b0cda2e145ce831d243e0e742838b5f13b2059419a8b46961f0ffc2008bb68e930b4c1628ba88b47168c718850102361a64334866b0cda05dc0bd806b0e923d347ab8507080222fc5878eb109e201745c9859316ee394618e8efe972705dc0bd81df00d611cc7284b0f8cd22ef45db85e90b9217142398d2f01f216e45c28bbf17762c3c6ec86bf21de2e747d38f20961f2c3c6fd8bab20822e4a7aec3f917693d5e08d85011c62168c0bd86530cae10041fc8bc31a5e13d2792c6bf00e51d2608d85010e91168e280811b0b462bec3a4c4d11e9a05da2d1c66b07aa1d245788b071c62140408d86690cda05dc0bd831d1dfe085c73385a300ae3c922d1c1df215619a42f485a31bfb0fac06845a38cd60f5434c86530d2e195c27a8d2f0ac6168a3a4ce310cd22c1c2f485b90a02046c34c86550ca619ac34b826b04ea05dc0bd8af315ee01ac0ef82c51e9a134457d83d500ba37d41ed8afd0bbe0eb41d98aff08ca0f8c3a48dbd1bf637f457a8c4308a93d36334866b0cda056490f4f47888e0f526fec0550cda09546fd821f1bfa2bd2792cdf5088e2bf41fa8b009e0319a433691f09c633c0471885011cba399c7838f1701a13c863508baa9e2f1a64102856b0b293c1e34c8569093a164a564c50715913c1634c820503de1652780ce310a02046c32986571cba399c78084f909f611fc0ba8e6901a13c0633586690a02194c34b866d0cae05647828f0109ea11cc240863f05e21492780c697090611d496c8f009e0b055c2808e671cba38c40684f018cd619a433685249dc7256c0908ac0912339a472e86530cae22440684e318a023b8c34c84a51c613b8e77180770a02046c334866b0cda20342924ef38cda19a43358eff047e2052771c2151df531ce34c866b0d2e00740188083017e03247e383db18e612a269fc6970c76397432986571a7e034476cc48109e93b2e0288df49d6319ac6fa4eaf89e205d2735c0cf0d2e11d469f4e698ca6195c0f181df09f122fe08d86990cd219ac3368c89201e22fa733c6590f953976329865700d601bc27d4e5b8cd219ac3368ac702422862729c8ad0c75391634c8e529c6b08342ca4e31842e166a712d2151ebd14be16b88ce877f0efc29784249b873ce477b4d87851e0daa474c0211c89237646e8038915b120c7d2429983d20a6208ec59f20861e6c3c787530f320f2445688e9023a25ba474c8ad12d612ec2cf90430f2633fc2138fe70a16152462b8f6307b20ec447485570d6225ca474d2490b2904764b587d5091a04742848e7f12ed04766cd84030afa25dc1f08557023922b62cf90430f321f543cd878f0ee61d941e48d8712de123428190310e2a15f421a90e109b2102c0d2855712da22b44744d879b0e141c7a189769b0f16e487084d31b3625b425989770ac63adc7ad92109a9b0e5c1638d4c9aeb361c71c4cc789763276343815909f503a62ac90968097012c0744c7980aa3d1a630c4bb1e0d31668268507147d315e7f385490a16315602d84da8be3180c2f84c518c62444a626c6051b85312e24f8eae961f0cc45874c43810e331a5a9c699037d2c3e16882589083073407286da905b098413e46f78ab233fc3bb91b30d4519462f3869283fb07f45a981a5161d07f60cf8199162101162ca84f1075601ac2cd85951eae35f42ca859b08ea07f42b98fe50f963ccc32c8083071e09cc13c82e31aea1bdc0228651105a20bc2838c60905f210411f8876905b216c11f882c8ca3315462c83f118ad011621380450ca231e237bc0830dee3274328c651053a08fc6214651905a210441c882f0a0e194237bcc4b18a20fc462641fd8b3616540f6806b00a20eac72e803107b5011606b81a5008a1bdc0fe41f983f21bec3904e138cd63d926dfc03107b1361e71b82da9aff1a742228d758c6e03ec2554acf88e22b3a68fc40b0a6d32ee00f8cba997b088c14a870c997700d41ec46f983961be46e04cb98b72088412a4c7d83da347a631c2ff00b20c9a00bc011002e1f9a60ec46f08c615f2505c5f905752566303855b0d45255e4ab8a2106ae272a4abc35506a6276a4aac15902f1253e2d487a3249d24e602e824e92570c1401c8127064d16a62d483e90bb5235e6cb86451c1d21be339860b0d45204633085390a7a0f047f7468d9f7a1a9a2fec6030f623f42153c48f07920a5e31290190b6108ae495829704562044153895b0d1a17f44ac468d85e2179c77d869302e20a0a2fec9550c0a307416b82e311ea255c3468cfc854f20444aa892b052e08ac15386890bf920c609c832a854f17e447a89570d1a1fbc1534811852e08ac495911f12b6204417885e304fa09846df481192560a5c115911f0bfb256c4ac867112ae180c2fe85fb11ea1a343dc87ef0c4e31f47af468d8f2a3f4411f8cba8bfb25644ab860312b619c449c85fd05c60e941be8f5f0fde1fcc3ca87a90d7620c2115c92b10de1a34484911f12b60d4c48d822b12b20984338823b11ae0b5c40886270f6e33fc4a7855e91af447c65c895a84571a1413085f905e23bec2f18281009e0594127822b069521be4aa892b0476282a346c23b18c6256c88f89550d1a25646ba88d704ea495a346cefb0bce1a34349865f10dd318e6318671047634444ab4c638d3635fa505cf730f26) (ReplayFast.packedGroup 6 0x14cc88745a3823a217c18e831b0b4525c618e8d55023a07fc32986590cd219ac3368a7b243e0d444b8485f863a0c6c8b8812103fe047445f866910be25824b8cd9d02b209ac138897090bf1a5c31f86690416217c1a88a9290bf082432986590cd22d041e78e6500da217a5a0c6690cae12042418f2f14bd2c367a68a02823b07fc02286970cda2d047148b0d023a190c5ee8bd70e5f279c289849313c10476714866d16822c3442781ff008a194c32c8fb7065a36740ac8f1d06b209ac13882610e5e25c464786dd01d63dc408e8b429f6f19b433589dd1f67272433a8314961b38a45a081ff03e60114334866b0cda0d5458686211aaa35cc90f8f650a2627447cec4932072437a7b2cbd31746188c1c98dac9ae719a42f48d7302ce2f4c5d180e71ec935560ff8d549c8b144c24989d09aab01146aa4b0d83fe01145868d5597ba05c46aa823b05052c361aa8e290ca619643368b0d13ae371e7d98d9c961b2d041aa8e290cd219ac33685e3161a487c4e9867318b22752586c1ff0d2e18fc2ff85e306aa38a432986591b3a056478e806d04d609c458689710092047457b8b431f0a371c039497195e23e14722411d8d2e0b0433689710202052c36f8d510d961b14877811d15cd25c65a68aeb01ce3a2436086cb12e12c360f0808301d63b6471f49718d2e19b41608b0d023b1adc151811d12e139165788e45167d38a60228deb86360c7446b4d738ca619647d9834a991f194c32c8d9d00da05640f081ff008a1a5c0688e291db218fc7d98fbc968307fc3298657168205c40b284f9191e13ea5a0c1ff0d2e0e947ce85ff0c7e19a4022838f1f7a17a45a0816717a62e8c58180e71f6d2d062dc8b4117422bdc5a180b307ee2e042e48b9e968316e41be804505922d045808b4d1f0a3a2405986bf0d8e2e2436e86b504d63dc416d8b770cea0a846cb4b41808a039c6b9871f0d8637ac7448aeb16821faa7decbdd174e2f5c0b880e7160e3ede7448e371ae53ece33482610bd1323e10a8219074a078403784e709e2323a703c6530cae381a7d3c37d02253e760ff83a506fa01146d64ed9808a194c32b80cd1f3a2f7c7468ed89f3b07fc334869702ce05c47148b090c7e2f945ec85e907d60fdc5e54e29819a194c32b8e8d1c513e662ef85e89f2338ec31f4f658b72194c32c832d04c22e2c1a582c504b205946ec8b030d7e3a22722ce891b8f04046e3814a9aab2f5c5be8b0719130fdc1fe8f6517912e0e1fb8bc883ff07fc0228bdd03fe2f5c0b3817116a22c1c08080e11d121afc36e814b20ba0cb47cc8bb29683040486748a787e62ee20ffc26f04ea09e4022811b0cb2493c0ff8bd3171605dc5818b7901c238e435f8dd9132e2ec41d090ea83ff09bc32c924f04ea09e433481671f323e1c0ff838f05e217a42dc8b83114e32245b58de3168132261688f90914f02ec0eb8f91168107fe13781670cb2493c7cc851304f203dc022811b0d3219a43368657156e229c2738f9d03fe087485f8fb3038e14e46aa8fa683ff046c34c8c8903fe39127c8c2590e0a37646a886bf20ba2bac5a68f91167d2e0e5c18b4501662be27c3cf8717060cd45a24fb38cd619a433683cb243d3e9e5a38afb170a2eac5db80e12139355633586990d2e0f546fa80571aaa11527cec66901ee033c1f5821d0bd20b9c00c4f4d879a27da453c5130cd2194c1378659249e059c3368ab71e9a19ac90f80f703e61a6432a865709fe177c2ab81e30bd208741738c891c8a15b41e5866b0cd219b490f88a71f16363c1898ad2914f19ac334866d114d3d3607b86990caa194c33486570c6217a42e284ff1e9a078c644821c9f3307841d0838c9f0f0ccc1988b40991f194c32b84f909f611fc34c80d1191e45aa7c2c0e101be2e827bcce3705c13dc6080814a9edf2ddc31c8b6c9e4310d481685b69ca319ac3368159139938c60c591de9bfb039c16d4d21842616522d1c6690cd63c82022c5a31c62140408d86590cd219ac3368e511bfa011477f8d210bd2172413b8279249e0eac2258165063a2dac19a8b3e9a43046c2808dfd008a01d47588d211779011634c866b043201140ba4d219a420fec5eb4dfd8a02046c334866b0cda05dc0bd81df0432085477f8e671bfa2c1c18e8b7d07fe3d965de805d1d6137f6334806f1bfa17a2790d171159539462d1850102361a64334866b0cda3d9479083ab02ea09cc13c80451ca22df27b2c5a31c62140408d86550ca619a4335866d0cae05ec72e8219042a3bfc18e84f51cce34bc3da85e91e9a0e94746916104d62bc47abcb7307ee2dda7a6c8ad04de4582790c5010ca6195c5c9c16509f5168e32985a31e9a09c403a8b931d6219a403b866b07b600c403485010cb219b432b8f21249e13d40ab85250ad20342790c5a300ea2e4c7588f209e9b168c03a8b931d6219ac1ea83c50cd21a5c3368bc907ea2f5c2238b251e9a09a41368b7d174e0b0418e82a312d6141c4bb4f4d964a046c34c86550ca619a433685db1e4205947a68b69038a141c0d28d7b23a6257a790c5010ca6195c27d4b938b4601dc0348e310a02046c34c869717262ef426883f107f63d345e48bd702ea348423984ab040a324c04d4b938b4619a4335866d04ee09c413c8f2117260c744ee850713d13c8632986590cd219ac3368b7109a23d341a5921e9727))) (q (ReplayFast.packedGroup 6 0xddc3fb48c58ff60de441248bf8922161244bc375011e04840d9487186ae225a429c40d22651fde1ba87f69087020c0438e928f8b007401788528f1b039c65e472f8192031c0448085149d1aae32f86630ba9183e04180871929168e0638087010a15941c683688acb0c1c3e5435b810e021479d42fd898614fa156c2470a6107fe51f904a83fb17ec68c4123882e159429b4103857e03b405440b386c6199a045c5930d3618ea024c0491c52012418e831b016607f404583ab0cd219ac7d08a7a811707f4024831d016619a4335808b14f619ac334867b15823bec566849317ae09d45bb408b8166022c08d827302e605ec13a84ef0d99022e024812103fa0c74059811b0d3219a45bb810301160714499867b1df60d6c4b1410380920c740228b790242048c0fe831b0166046c0ff8b590cf6040c156816909d62bc45bd81cf1c350ab60b98b3f04da0cd45b541038cd2040c52c41fd8166046c0fe81ff03fa012418e80b3055a046c32986591b3a05641348172855b2db41ce8b5883fb01241c7831d063619a4335866d1f42487a081c66905ae3d2c53082e71312023668782ac809302cc022811b0cd219b4024867b142a040c1c785a30119040e334866d009201140598103023607f44f486ab05fa1e3430746ab823607fa17ec6690cda19ec50a82d702360bf448881a71e96183e77d8a1e85fb19b433489d916a605f41d3837d0cd619a43368a0320ee38b450641038cda19a433d8a15023607f443888750cd6280c43988bf17a62d940bd817516ce03942bc80f302b213c44ec8bc508be1cbc4f483a706fa3a7c746847b0ada2f7c33c86a7179e28343f783af143a12d471685a10c1e1f1408181990392231417e86aa8e5f2d9433686690cf628542d1c39b0b4519ee34c8e4a8b4719ac334866d14060f2c0fa8911062641dc50641ff8ca619646ce815904da05ca046c1fd0cd619a43368a0316ca2d8c2898a1509260f2c50f82e70cd619a43368a030d32195c7c58d8f0626155c506808d0a6d07f633586690cda280c34b83ab13d207fc0fe85a30a26285424983cb143e190c33d872f16be2d7464c884302e6047427783f716c1210e329866b0cae01d40b48df509fd1cbe1ce8579173632645d245a397460e745b2404981660124022811b07561a5c33685a30c862e9c5b48bd717ba0e7439745a3875619a4335866d0cf6487c4218fb30b4607f2421c3ab0cda1a5c31f85e30bfe210c4e489e30b3e19d46c58dad0faa0cc450348438bfe07fc6d6467b8ca619646ce815904e205ca2d1c3550cda168c4eb83550cda39147b245a38ca619646e341fd96c60e745d040498166046c33682d703fa0e3c1aa804902f605cc728851309de05648f686cd0b4625c44eb85ff207233f22d1c66d06aa0b9c4b283712545012602286530cb201d4136827304f20124104834a80930d541c780450cd219ac336921f108e210c1e58bdd171e2da45be8bbd02d2088402483db16a20eb40808e831acd07f605980450b4619ec0fe86990b2e19b44f08279228507f60798069074e01d477d82e304f22e0c0fe808501a2082434c85970ca619ac34b866d0cae13fc75883eb07ca322c82290f317d30f2c5de41fd8d32165c08d866d037e380c0fe914312112e0e08d86990ca619ac34b866d0cae055c0f384ff037e3ac4701845903fa240c38b890496830f34825467b8166011408d817b02e613bc0ac81570cf60df41c686cd1c763bec4b8c6550ca619a42f4885f84de177a366cb0717062f5a33dc66b0cda0e9c4ee89c90cea31644f245a38166011408d88ed0cb219b47d383a71e3a272413682791f0e08260b48bdc83ff0e541c98b5a823f15e40e781fa823b2bbc1ce8af68167047c6aa811d03fe0114334866b0b4602cc566812112c6082c54a8d731e0102ce02281ff023a355408f85a3063a19a4104817102ce144c6b985e90b7202cc1ad820b092620da1adc6690cd6124c77140b396022ddc5a6826b01662e22104c04503fe04746aa811f0b460c7445f86590cd22f4c5d18e691cba2de43118bdf06b6082433d83a51e3a2ec4517833104d62e2a104c6690cd6082410a8a7b024224ca1adce5d1cd201140ff811d1aaa047c2d188bf023619a41c7835106b625c433d8121041203c440689228b4722fc0f986690cda287c2d18217142a1e342498bd2822f1b3408b45a38cda19a450f887303e6168c4f4878d17a62e8c734835b0c4619ec5ef478d8cd619a43368a030a263e7450a45a38cd219b443982190406082c50a891101a219b43348a1f03e61a5c2d18e070aae15fc3c68a1d1b1e2fa485945a38cd20fac2f4411f823a22fc0ff86690d2e19b431f85a310e6047c1d28215040619ee74680d10902381a08fc04503fe04746aa85a3023e19a433689e90cd6280c34b863f0796178c42f835b02ce19ea42fc1ff023a168c336866910e61a5c31f85ff117e078476c80d08cf719a43368a190b3e19ac50185ff0cb23c744ec867b10bd047e334866d13d219ac50186970c7e17fc32c82091222178c1e5811f1cb63c742cf89d90cf60d6c0b3885f9f0e09442e08f390f410d6e5d183931761047e33586690cda280c1048911023e085c07580f101a6031406186970c7e0f2c2f1885f00e61b143988de106b5217e34c866b0d2e2b9c57d819f07aa348c57684551c0e) (q (ReplayFast.packedGroup 6 0x38e413a8c28828f30fc08f8c2b038e033c06182d10dba308c0f281ed03be309461e8c2700fa03740a38c2f0c720e543f386f503f615cc25747e7823e30ac03281c71f561b4461b846f08d6310461a8397877243e20a3c6dd1846077c61380dd03ca309403e81ed187a30fc0e380cf01860e5c0a381fb0ae612bc08f8c2b05a201940e386210c5e1f846208d190e35051e36e8c2303be309c06e81e5184a01f40f68c3d023e30ac1688065038e1bd437d86d11aca11ac2dc814718691b7608f8c2b067a0b440e386dd1f6e309c06e8dc88dbb1b946de811f18560cf461f81c7213a440c06f8c29070709d4617414788ce3fca08fc1c720c21b741c18c2f04da2f9c0a38f2500c2415c6188c3d0d8a1b0c37d8ebb184e03741ca81fb1bbe047c2b98c2318720794612807d1e9a18cc62087e708de1b527a6c0cf018612ba75dc1df04a23eda1c1c383182f038c06f8721984e00545f34147a0c21b740a3438387060e741c98c2703c230c21c1d0610dba071c1c1871f0e421b0c37d905717ce00541348c27185207ec0a38c311d76305c61e4ebb83da07a461181051d75305e00a8c270aee30ec12d8f4c8e6b00dc1f643839cba418436e814718620b1c16d904105ae418439a8c17038e30a41418383052a0ccc6168c2319ee07b42e3814d1879051e0e381eb03ce308c0828146a0c31afc82b905d9cba2f9a6edc2c3052a376a82bcc3f04de09ac6178c29208f037c71c504184d630fa816c26f187d3e766198d2518690e0e1c982c70705305e0aa8c23182e31041308f39819e187a792c1ed03c6308c732cddf184d305e60b81e11cca309a60bce5d182d3a6e35f86dd1d75305e6188ddf184e078c60b4e659cba07bc61e846f03ce30945f380dd0fce35726efc1f31b9b050c0b947e7819e030c06582cf05aa30b4618904103d605ca003c7e70da2001c7924c6b81ee399208fc0e1023d31461fb8c348e63348c7ce4359987e09bc61741f7802a309c072806906b216e42de8c41187e3dac61b873101e630bc162839d222207dc382473188fa022406881e7184a01f46e682c518a230ba1acc221002a309c0e58e9b04ad07de00a8c2701ca072c6a886fb0e62377c0fb835906ee31aa4cbc33304420b4412987050e06354436a800d1b81096e1998015184e072c72e8c2b04420b4474d825284a30ccc611414d8d42310200acc3f029a30d400a82511861053672d8277185240b461889970e0a35441988165184630c40eb814c84a309c412d8c2a802b00546208e5d185609e4617825108ee3ce461c5045a22230a2816d02d04a13fce7ad8c3698870a4c16e425b84ee30a44cb87051aa21c047068279185e0cc41688221002a310412d8c2d18863ede0ee81df1f6e3092621c08701e201a46218c391e72034212dc2771fe630a2128c0f104ee30a4110825100d2410461682cb04f230bc12d829504a61c047068288a05b396c23c847308fe116c03480f103c238a4620902d206309e4617502d85a609dc61b8081187a30e40738c29044209440b2825b1846094c6de90609c5343e4240803101a1096e61583351c5105260eb8063067a003c36a814f0e06004c12d400f801a003c0a4502780fe0894838501988022f9a809cc23068230c2807c3f51875088e11182cb04a940161fb8c389ff30b0c7f9c29505113fc61fb8be69fdb309c7f4ce551f293f3636e8fc5065a0d040a68c229f8b33dc7e0c5c7187d3efe2738c3a9f7b01a407980d09f6f377c6114fb387ee0fe461c858918753e860e682c70da13e761fe8c328fb70b141658c2f0fb630b27b8c0f502f500ee0368b0b1c7201cc614803b044e010c01c83b518653dae033845d010203941fa8c3b04f230bc79d8f650da21bd438d8f0109260e741704f6583963d360b48c229e5f020461f8279185e3cec72a8c2701ca117c03381cf0da23cba79dc2c51cb53cbe72a8c270af2073c61f8279185e03947974f39858a117c03380e7090611f461e8c370102395461381cf0af21b44797c6f51e030e740fd4ed982d230ea749c5c9187d2226235888918793a0e72a8c389cbb09c461f401582ca308c13c8c2f002a396e1388c2a802b0b2423685bd066a096438287091aa21d2c00a814a9cab0fdc1fa8be702e230ea725c07f21611c8e39183311862392c728c07f00fa30b41b08c249c971b443f386bf000e43d2723c07f010230b461b84711c9d1c8e12c87231bb2000c7924acf886e2b3a710c4751c4230fa444c46508be30dc61c80891111391621b8c329c5305946114df19c8e308a441c1f3039607246118c2521ca220a66bc3f909d630ea60bc6a1187907e66f88397039a07e2605ce5509fd13b62768c0b07ee335a276c3ef07e6305a272c4ed09ca199a6f0caf7072e2be26e3d0e90505367653d8933024227a26c7c15702ed05760ae8d8d8d0e13e20c2c547030935ce0b18d6780922ba26aac101029d346623786d09a1f2f945e485bd171d33f60298140887b015c335843c992b19ac7a34c8f80b60502645c3fd168d2f3e0a08ae89707015c7584b6786e636325a9c36b03ce0d92527c2050b3128fe4e8823f1301281e2b8872f01a1278e1fb83ef181d26861ea83db076634ec8648570918b00dc1ed48718976268242dc87110b5210e7b58d369053048426b4825904a0d5c414460f90861f1430747f7918a) (ReplayFast.packedGroup 6 0x53605c8c35029a30ac2de800f187a04540a98c23016e009c01680170396309c3e98e82829b417405c8c3507ee003c61e811502a6308c013802d017a30e43e98475184e03440e580f517ce003c61e8119184a02e461a8153184602dc07f8dcb01020fcc61b8c330a66347208ac027005a02f406980e101a211d461c400f801e30ac0a68119184a04541b08c2d00fe054c61181d9016e03fc6e54115801e30ac08a814d982e0d6208acc3101fe054c611823103b202dc0a781930299003e08a80b9186a075462085bd02a6308c0ec80b701fe0794007814e83ab054c61181d9016e03fc0f68dcb0327046461280350102064c61b41d18b7a005a0c9c47d032610920a5c1d91b91005e3a2801707c504660a582511882046461581531846074405b802d017a07b40ea8fbd1b922f9a0eac251188202e461a847d090611dc0ea414b82a6308c08c8c2b066a30bc08c8c2b017230d40a98c23004e00b405e82571862052c22d845f111203447ca8be70f8e309a0a5cc2f182e052a12bcc17023230ac0a580b9186a054c6118027005a02f422d845f01a230e407a8f9517ce43046134251817230d408c8c2b0b7a054c6118251066a0792128c15318460464615833504a1079605c8c3502a6308c07f8027005a02f406980e101a230e423a8471187a1d1c61b411982fa04640a9803304ca0c2c0f2411982fa095c0a98c2303a201f405c8c3500c602dc7e08c4102323974236826b17ce1b4461486bf1c71095e05c8153182e07b4617826f0231094605c8c3508da052e0a98c2300fa074407f80b7029d046663786ab0baa198408c411582a60cd461140b98172054c61180e51d2602e41968153184600cc13280e5866a30aa05cc0b908fe30f40a98c2308b607642398c3901c203fc05b84791cae30da05cc0bd022a30e407280b917cd03961288c2f182e00d41f685b9016e052c6a88d6501c9094608a8c39005a02f43e44115822a30f42738c3b020a4062119cc3d03d7139c0a4411581c200d41f685b9098e054c61180b701fe2c2c0ec8461029e01f40078c25185604540f5414b82a6308c07f814a8463054c128422188fe11e461e8521186d07560ea8c3883ef109420f85450a7107b6013802d017a034c07080d108ee30e20f5c5cd0ba6199a05cc027005a03d470540b7816e02e462082c906b107962638118817302e423b8481090611f461c8c3503ab30f461b83f703d502e60168027016e00d400f8b0b196a131c30f85cb0b9d02de013802d006602f461582d3058a0b2c6208c2f185a02dc14882ed0c3502de61582d3188211f461b8481186a0ebc2418c3d004e079461c82cb185a0b1461782d1186202e405b80ff006a007c0168cb506c230940ea86eb055e30a411086ad008207ae7978be683cb0b4c62080bd08ee1f6a0efcb0b046208cc2728c3b080209c45f34149880230ea0a3cc2b044230d483587090e0636f43a5846d05a616f40328015184e0f8c0088147187a051461c80e107ea1b647b28c3a828f005461381cf0daa038c6178279187d051661f903104ee30a407a8475020a30d41388c2b028a38846204145802a309c1108069017a41ac381871f023f376c7278c2c820b00542738eae81cb3a4c61540bd838e047c6158145187203840a48be7002a309c05e8c3d03da07bc0f48c231862309408282d1067a01f40a7848903ed02f60a28c3902922f9c00a8c270af21184070811f185601940e380e5184607ac0f28c31184a0b4403e80bd0df6077a072c145187211840a48be7002a309c0708147186a047c615825703ce30c4168833d01ca16e47ad8c3701021aba12bc11f185605245f3825b058a30bc1398c29044230940a28c39002a309c2bc8461028e30d40e383351d0e1b943738dbd0f06095c2dc8f5b186e14842b0425b984a01f4082814518721184070811f1856071c7264149828a30e40708147186a047c61580cf08020ff461d8c33187e348c27385b90b8a13bc61e8c4118460e5c16981491aba30c40f38c2483ef0e5437c41df872a07ea072c11f1856051461c80e105a20522070c0e101ca1c820a3c1451872051c7f841dd8b7218720a3c147184605a40a2900f1871051e0a28c39028e309c072845f03ba30c40f38c251aba047c61582c5185e077461881451872117c1fb8be7023e30ac1398c29066a07da0eec14518720fdc5f38c3f04ee096c6144147828a30e422f811f185600540ee81e117ce309461880e10fb1051661f814717ce0054613811f185609e461782c501c6047c6158145187a0e5c1c1807d001a30940f281e7184630c40ef833d0d8905160a281ed184505160f48c2503de30c408f8c2b067a0514362c6e30d890e5e235839718691b1608f8c2b028e2f9c13b90448707051c5f382771852047c6158065038e02f436c8d511b7a1b141c18c228d8b047c61581eb18620cc48884383828e2f9c13b8c29023e30ac03281c703be04140f389971861077e08f8c2b038e3a720a3c11f1856051c61881eb03ce308c61281df1aa23a1a0efcc3f028e30c40f78c3d03ce078461380dd03be30d41cb8c2500fa047c6158065038e1b1471c8c29070602f21cbc46f08ce31041cb8c368707047c61582c50705077e0a38c3103ce309403e81e1184e03740f78c3d03d6308c0828c3f023e30ac0e3846b219e1cf46a88c2f0d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2461a8479186e11fc61e8fab0e36001c61c84811882188c82840e5800e30e405b8009186a03740708c2b058a00545f38c1700c208947258fb10b721c3c1fe8c3307623d6c7528c37188217b4146400781fe002461a801517ce037460b81150b7234946198043000e374c3ac4007801230d423981150b720fb41d680e5186e310405e806f000e393c61685ed187e02dc5858411084e12ac7408635023230f40e7858f184d0466278858d213104560728c371882002461a8473017a01bc7278c2d0bda0384615822501ba0b146fd87011c1a0a32003c0e5186e020400380dd01c230ac1628c1701ca30dc040801517ce018405b8009186a16e46928c33008636c2003c0b701ba038461582c5002a2f9c60b8061000d03960048c3508e602dc037801517ce03740708c2b182e02f47278c2d1eb616e4567902718660ffc61d84ef09ce308c0ec8c3c816f039405b8c3881cb046461e80dd01c230ac1628c17002a2f9c07281931862002461a806f08c611746208c3701123a3205bc0bd001230d403780b7188211a408a40b7823230f406e80e118560b1460b801517ce03940c98c31001230d403780b71d1904660048c3500de02f42308467187204566f78c3681cb002461a84f1187a118423781191871002608a801517ce0fe461d81450012308c275816703ca30f2004c00901c20392004c0e11856047c61c8147002a2f9c06e82c504b2376435f87090e96305c039800907c5051e2de8118828b051408ac46508d630dc08a8c3c828b047c61c80dd01c230ac1628c1703a2046607f8c40822b047c61c8475002a2f9c1f98fb31c8a12a2070c06d017a038461c8def186e046408a8c348233038461c806d017a11cc0688031187e1724755411581c230e403680dd017a045461e84751c9e30b407f8c410bda046423a801517ce3ecc2574119987e30b460b8621051609ac614411581c230e406e801517ce0fe461f80ff187631040e482c9182e00545f380611d8e1afc1358e391851038661f80e102890416161810481c3037460b801517ce01842e4826b03d630a461e804108c2038462081df059209940ee8f5b186e02046d840e18b9202f4240814681bb045461c8c2f01ba01bc0a58c3f017a09d41378c291856038435f8dd9044641b46168c410902393a070c01517ce038471c4115985e0374037814b187e00545f380bd161603fc31c84731882393c08a84af185a0b3c1378c2b044a09d412a8c291bb2010435f90f5184e164461d83ff0231037661f80dd04de30aa06ecc3504a230fc31c821f002a2f9c12b80dd184e00545f383f9095e164461d425784a203fc62082d3186a11b461f8639043e052c00a8be707f212bc61d8fb30b2230f461381cf002d09460a28c38843f30d40a58c3f002a2f9c13a826f185230ac10f8c4120da1c243a583f7187211c47d68c36843f005410f8be6829700545f3902d1856052c61a82318b7a310410fc0ff2009052e61f85b9029630e431c8473095e3d0c2f4414b802a2f9c8168c2b01c2087c23f8481187a31041698401187613bc0a58c22843f00545f385b90e6107260e781d9184e059c611414780de034401883ec828b30d408fc0151fe1041614a82de802b30fc00a8c27020a308c03181cb023e30e4070827904e209dc6178c2b18523cec1ce833522221c143818dbd1aa21bec38f8dc103da0b84006848b0db1047e81880ff188204146118015184e03d40a28c3d08de09dc61481cb00c601a405e8c171e7609c4615833522221c0c72386d4820b3b640828c3901ea051461e81c904ee30a400a8c2700d202f42bb814708e609e461781ed0dfa1ad408f4147820a051c61c41ed982e3c020e4c015184e073c0a28c3c820b00546138b0b020a073c0e681c9187a30c461284f109e630d47b58c3708f6220c299841d06be416a082c1052061051e13b80ff1852310472e8146820b07b400a80e1090e087c61a8169020a30f42cc8461002a309c1ce81fb0dea3cec16b82310da2019472d423180fe01f444d8c2d184a0d841d1421f87ea3b620f6c015184e15ec76c41e5839e309a0eec1d903b6404a0eac21f1ff230b20c9cc2303ae37c20a7c3f907fe3e720a6c0f90c5e11dc73c40ff81fe30bc2438c3f029a3e5461380f517ce11dc317814f185607546118193058a018460b8eb5187a14541cb81cf0e4616e42f441d5866a1f1a0c9c14d090e3e547b8414d985e18bc23b80bd029a3a5c0688087185a064c0a78c2a832730ec317847703ba07541ce8c27002a064a0eec1dd1bf507561628c170e061c7c16d8295185209dc0c9cbe707fe0fe46198c3502a70ec487c414d8c5e11dc2578c2f0b12164461e8c27072e073c0a78c2b03ba05320a7c5c70c31053660b80bd00ca0b148138723185a2f9c043806901a103fe61f862f08ee2c2c07d80ff04f217145f38c35022a0fcc08ccd7f18650456255854b095d03fe61f84770c5e187205cc0fb1c3d02de007802f003a00c40448c37187e119461a85c520d1003e05e802d004e00d405c8c3502323094007845b08d6119422f8c3d186e30e4299841d01363b92007c119184a054c61180b701fe009c01680bd001e30f40a68c410326120c068811518723e547388c2721a630ba08ac00f187a05346208193022a054c61180b701fe053c61381cb1b95053e05c8e551869) (ReplayFast.packedGroup 6 0x146c54d44f3821e0b7c54d8501041a1162270c51309f911e623c85490a9a152c2a089ff1c6627cc50485071a6911e623c85490a9627fc23589f288f311e40878501225d11e623c84599b161f443f1890d06f211644b94479821e084c2ca850109c2043c10982df13e61c5c23c44e18bee27cc23485f713e61a6c08785f912e613cc3e884e11c6a243227bcb29142d13ce33883c90d1614042c98595090e0834819890c89c317e44b984a986f21f8a245c549196d11662fc845908f3384c4ff4459821e06742fc810f1b161f3c3b6845913e6152c24f844f1a1a0f1429b90e1141111661e390e11d6e28221dfc5170b290b7e2a592d4821f043c24f89f305be27fc1df8f430e2e287216fc66b021e16242c384bb09b60f14774810f093e27cc2c3848705be24321dfc10f093e27cc2c48587090e3d0c50e850713fe12ec6a1866b09b624341e282dfa06642b44b9410f821e14047a18a1d0a0e0b7c4ff410f821e11e431d863f1e862874433886b1b161f3c3ca82e70bc6285c2cf904313e616c42a583c50796312c22c89ff08f60efc33584e1258a17d46d744799e8628742ab85ff08f217fc7a18a1d0aae0b7c4ff84898a0e340216fc86b10ce043c2a4859b05be15a425d8fe71f4a18fc30f86830b8a057c60544798a0234021a7c59f0b7d043e08785f912e617dc4f9869b07920d3c50e84690b36121c819890d1a8627fc235c5070e2d11a6280850b0e2e27fa1a7c69b1eee144431a859a821f17e434d855710ce21ac0f185630ad228240878d6924ae25cc109890d06f20d3a087c9e50a321ae43f78c9b13aa043c1a7ce15052f3d0c50e410f8d0e219c435837d060e0d941b390f702fa0d3c68a810f052e27fa00bc01719c510964b983790032243220ec05d118a093a1f6c12103590f8e1ea83db00ae34ea1dbd141076e28b41ab8a60876f0d441a98a94872f0e5c571860b15c90e5e301860515c10e0e03d80610dc10d6634184fa8687169c80d433f839e07343f541858ade0612046c379011e023219ec59f239231fc831433b8c061ec482543299fa6189200ac60500290b7e729864285a3153c26d42cf8b2233d2157c4bd1fce142c2b18eb707662b3c27b815f0b310a5e33586870976142c4d98c5709b63ed41db42958b26349c2ca428d84ca09ea145c1e70719024620680910bdd096e2a2904884af08ec29842558a060f2c8ae425387963d3a128c659249d0936241861e82771424244855b129504ae09d812b054908ce8118e11209508c606f90f5073a3de2111c05900aa070a110c3cd2359087e6768cdf07fa307a086c10d248d07b610a8d9e83d715a42cc847309f9079610c8ee083bf152409c84dd0cca12fc260833b065107762fc86ee83ab042c0ca405380a64a520e8c0eb0393014c054419387921684817418184c22a420a7cc5f1185052e2468f310e2905260c5907719ba07020a3c4910c4905162fb8d08817704ec05d411f8bf2092492c411982aa0c1c8df41158bf20bac32140ff87a6438a072cc631d4503863238efc81bb098406e404f80b2013c0bb40dd85fe493a05ec5fb058102ee126832a816f15242cd403b811211ec7d1401789da0ff460940158b3e0a5a009c50f1e3d00463008624801f0b8c1d5400d8bf6159a004c1071325001e0d28d4c8007002461180151b9a001c7ca801517ce03dc6178c5100060b1c61882c3185a0b2462082c5185602ec00380d3017e00545f3800f1a060cfc1a1803b1f9a1afa001c007000600440068f948023002461180151cc900360068c35002a2f9c2308232801b00246118007002a117c7ca8e648007004c00180111856394400380d3002a2f9c030800d1b6100460018e510022004e00380091846072c6138f9503b230f400a8be71caa10047df8c348023004461780091846005439e8be680230024611800701a600545f380f7184e072c6e44003800e034c00a8be70012308c61881d7000642746154003802a2f9c001800d8082004a001c009184630c40eb801517ce018400380d31b6230c40048c230006003474d800701a600540398be68013001c00480fb187200545f38401187613bc6284009802230d42778c3b185e002461582c5002a2f9c00380d3080230e400b814f0df616e46b24017802230d42788c3d09de30ec617800701f2309c0e7857703d9004600a8be7185e0024615801119ae30f2008c2c5000e11ac00881cf1fd9004600380d3002a2f9c11880168013001c00a8be7002230d42778c3b08020022008c00701a600545f380110d7e38e4009d041185100460ac8c2f002630f400882c9058631047e28c2c80230054617870b002216e46e3826b19ee09940ea8c28802311ac3a0800701a600545f3806107c60fdc0088f9503ca1b42009c007002a3fa475a40099f2a05ea003c013000e30e40048c35002a2f9c05b8c2303b208ca05bc0071872002461a801517ce13bc0a4401381ca30b404380b7001230d403780dd01c230ac162801517ce305c03080bd00261b540408c3708f20342009c0e5185a021c0048c3500de02f40688703002a2f9c03080dd182e02dc0708c2b058a002461a8479186e020436986e908fe30f47d5871b000e30e42408c410c460b841c780e5185a02f407f8c31071a0cb41b08253184a004c110818081ff03740708c2b058a305c00a8be700c2)) (q (ReplayFast.packedGroup 6 0x306c66d83f319c915462a884e28e8f0b0487b419f8a26293a0ccc199033e066c638419980060664627463b8d2e18ea3a2c08522f51d0654188dc8e63173426f47238cce1c8626584c900711c3e28289168e171a046d3444d889a3b0a384c70906de0ddc492470993b60dcc4814705879245a2380c7ef23911296252863e886310c42cb46fd810e34f237cc0df00c20b242368db08deb0f2c54c46eb9b363b4c6d5434186820992374c4c309f11b9e65a905e8dcb03ec25746e38a96127c321845501da1b62370cef91b291b761e687671fed1b6622a90e7089d1b5633b85590d4d1b4e248862a8da31adc6f98e048d8b12ec009850f0b0e17341d884da885700746df40db81b610aa0aec56b02b91abe3018fd88d5b00d401181408d5701746fa46938486092401c40d581aa3f6a215c42b0d251a7e25d8f628d271174364467f96ce2442330c6b90f120f1c24685031e9e16140d290288c6b29d43058a768c3b2b6c3588adc8c27127c32146098ac62a6a300c957225117be08390828bc3197c27d45d38a0e28022e7c4932065173609481370071172e6708d6c87db0ddc1f643438cee0d0a2d9c66b10e1146601985188b5317ec64041238a82048a2cec5131e2d163e1758a0a8b0f143c663457f8d0616a22bdc5f91369159e2a5905883a3150c77641bb837607422b0c4bb18ad156e33690a68403130c10042d385a635ba28cc01f121510c62a084308a1b0ddc7734109803e042227bc5f7235513b60758ec2892b48bc91844258a96166a1bdc0d91b650cfe0f38e4e85d3197488b4017802e13b41fc83f507e2302200bc01705d20ffc1fd8c1085d333442008c06802f005c66941a7879a14146e1414b8272004a09dc7e31b2e1d7c3229042821f142480087890f161e543e892212085028e6be8a1d021e284405189e50ce204ec0d3814b0ab2282428c8d96829735f450e814b021e284414ace2f1b15052e6be8a1d014627940a584f71afa28740a58d8b0f9e04ec0878a11014627942ac8a090a321ae20a5c0a313ca043c50881f5121a35f450e8505165903a60fe80188147069c6be8a1d0ce2043c50884251436362c3e68cff12b21f5c3c7813b014624341c7886510d20064450829314121564074857d0afe182424a833f218a0dec36c40a3821e28442128a1b10ce21ac2868605142e1a0c0a589f30ac2282426185450e72159c6be82951ec214dc50e869f08321a2c3e787d10f2a12a44b981910ab60ba411d85b30b3a028c333866b207227fa051c5fb06c6028c65a4561821e28442ac8295884a286c0878a111afa36920a5c425143614343028a17021e28442b08567029628242ac829524cd159e09d92668ac34314933450d884a35f450e86710d161f5435d810f1422472c50d4425834e35f450e8425218911663398d96884b069c0878a110a1a27fc22c89f3084a0774504848d229e043c508837d070a275433c855920f5143693381a722ad116608784250cd6153c0fe8458834f043c508850924cd052e34184c30ac213fc27a85b90a3a0f24280810f14221244213850d0e861ecc0a58761034e1dbc26c850f13fd1436310810f094e1404668856713fe143450e867118f5159e0cb84cd1ab6323c64381a702ce32a22b0c4270a32279408784250986219c43583eb249a0bf429b81910d360ba41d583a506c238fc15e455b8e7217ec17482c1013a034228cc38f114238ca09dc5570ce204ea14aca1b021e2844248894a8277043c508813b210a2874284829513ca13de1aa89d50fd611a61be8712852b04ec14a810f142235f450e8469084a365a244c643090e41ea234cdff022a17fc243899e82770a5409d9267142e043c50885091b3634043f587d70bfe0df43c7900113e6252c23489e50e2647da234c4870bee4b6209dc621021e284443288690b72178450e85091b161f5c3c787eb1a020b544a5813b0afe184c420429594360a5450b868308d227fc0878a111abe369c50e44699436043c7848a10852b043c50884931899043e14a810f1ffe287214ac10f0cfe2872087c51308d227fc0878a1b052a155c27b89e506aa27540c08a170c0a122227bc2950ad615a4338855710ce21ac10c84f3121a219c43583a707560df41748e1706f225ca279c54d1eea3c3a234c469043227941aa89d50a2e152414a8569097606042798cc688d3145c23484f713ca0d544aa89d489ef145c433886b1eb111a628b886710d611a44ea83551eb22792234c4691fce058428b85490d0e12ec27d818109e7348c26d44698a2e15247158294885b145c77442978a9a348214ac4f313ca043c50d8297052a144c2ca820d1c661f743998cff0d7611a48be8a17085a28741aa818113a913ce8988297852a15242a6854b13fe24344f9829713ca08641d582e312e611e61bc83c720550a5e0878a1b0a9a24341b987dd0e6633fc35d846922fa285c0c089d506aa0a5a234c10f14360df48fb88f709ed0a560878a1b052a121c9028469043238cc2c985010a36431450e4469890e043c50d82950b2d116648683790d3a17ec4b942958a96123c4f9410f89e627cc28c8a1d08d2146450e8479021e165410684590a0e27fc7f384bb052a3d8a28cc10f0a36146410c8599201a1a4a28cc51b021e3da427989f31c661a4c2f08a170a23167c29644f38a2213cc50e4511821e) (q (ReplayFast.packedGroup 6 0x3481e8e98824f3ccc1808325048a092c336810d024e14d2441c69b09b521fe77f887986a6112a439c4c50a69086e10d82ef075521c62fd80c10e6521b6301814683bf145c0ef46138bee184a435c50b0d3d1ba62b186e8884b127c21241458a9a083476090f1028a31e402588ed0b2d21a60528553038113ce1718da88183180c060429784263f94279829685eb0bd46bc486781d60ea2432c7930f3e476242ec69b0581216609c8d848dfb0b9406841e783ce354a004c0090df91d1600487448e470024391472180121c823a0c0090e811cc60048730909700246d146c580121b12349c0090d25173600485cc8dcf002437348458012234219fc009067d13ce00484f29083002496241df8012077a01dc00900750436004810c854b00241524535801214d2095c009025520f6004894e90770024714482b8012232205cc0090171209e0048a06903700248d04819801239aa40bc0091255203e00488ac901300245f8480180122a821e7c009079d080600482008ffb002451247f980123a42182c0090609026e004809a8537002414d47a380121e8a3f5c00925a11f9e0048cb48fbf002467c47d38012393a3e8c0091f351b3e00486ce85db002417647bf80121f4a3c5c0091d191d9e0048e8e8c8b00246b440d18012034201cc009007118ce0048cfa8bc334c405045dd847645c22ddcef10d1514be0988f7a89d3192c7fb44b18bf6390a21fc3cd034e1914323843f0b610ba668d8ef6841f140424f854b0ed1041e0db80eb0db2029c0118d4081c30df476840cd86fa3fea065c5fb014a0afa060c6bb0a5e189a049c50121c101be2ee811080db1994088406b8a1e3cfa034c00914cd00ae00488171e1a0a3c390402986e6268a013c3d105a1009629387f0801335f4004401b8a12235a004c2e90126009400480290182032c00d82e304ea20ac01388590a12038489a4027812601bc035820f110a0c94404887f0cca197c1bc8675130613ea00dc009004a141400d820f0ce21a2c3e780cb0182009c24982f105c6206480a883a804f002401485050ce21a2c3eb878f018215f42ab87df04ea0c9200dc093004a002406080cb00da01ac0348027003603340a0817303e60e841a281070c8e19d4015884b1089041e035806d068a041c012850500de12c42ab84ff098615642dd40cd820e00940048505019601bc036806b00d2082c0b9811b005612cc32384ff0aae1fac1be834509d20d4c3df402b801214148ed400981820b5c06582f105c6238c41e8009005621cc1ba85131e960092015c0c1005209d46a74009818200a413a806f00d600242f08324805300ac06080cb05c601b4034827f003600a412780cd0a021d9a066c0cb00d2030417880cd00de18cc37287b4805701bc034802b00361f443c58d810c66009428483db19191f4606580c1019a01bc034802b0036144c28782f107b61b943a544e98182032c17884e9111d1efe08380250182032c42282f10cea13a443645bb8b7621723c5c0c1019601b4034801b0052389a004c63300110a5609092da8183032c6d48295018241f47598ad0818300940658295090e0334060878b117612bc2818efb206e07cc86f478b9c8200940658487019a03042578efb0bc607cc28485850f161f443c4876d1b361a2c45a8647050d0a5614a87bf01260a560378069052a21022f0c6650bc10a560658827052913a6284806f00d6357c78a855721b90386036806b068a3e9c0704295819601a40358173041607cc40d81770a0200944079087100213a419387df0aae0a52274c06d004a203c03581070fce155c27487f9227e48fc25847f98ffa0d4c3fc47e7901e01bc03580e109fe12cc3f38353109744fc3fe47e790b2211433a868b0fce1f3a420d087002d206e065806b00d208640b9480f8196203c6e2881a901f22ec0378069210e005c065880f104f05b41d5480f900204847998872900301bc0348beb190e320c1f98bee8fcf1db414342e98a2618ca049c50f05d2024a3efc06f00d642f2107c0cb00d601a4105820e8f7f145c319c0cb00d601a410c81788bdf150c79a45d9814a02f2174c1390bdd083e098817281c301bc036806b05d23cb2065c20f0c66032c28085d90f7e0d543f387df10fe0c046a78f331ece08ec08d87fd06e603846e747e7841e1efc1aa85d9079621fc3efc50f01951efe6be80cb0a0218cc3b3cd4f1e66360411d811b11760f2c8b784d88cdf1e642db40cb8c662214035806902f219bc31980cb004e08347cb8563032a0e3488a466f8c6601ac0348d328c6701ac0368d7d156e0c1c95c420f9afa083c42588cb0bb301b4548420f9e6601a41078d4f047601bc035811b0272225484383cb0b6e1e6c3b984d90a023e5c0bc8d2f002d083e3ef86890bb2227410788cb1096353c7998d810476046c44a85070796167c3b385b4841f083c40745d980da01ac2ec915f10f117663ef806f00da01a433a85e304fe0a042ec823b0c66227c3da85011a21083e3ef820f004a14243ef81070cde197c6838f67104e405c400420f8cbe1f7c34480cd01960304037806b00d2006c34388cb1096341c2898f671d2e05e47cb80a702721efc00b9093134106e610781b88fb7016c83947d9879240ca3e3c2ef042a0eaa3d8cb9307551e0e1358f988eb30f246e7474b8e9633544f18c148e97) (ReplayFast.packedGroup 6 0x289c510843f14450afe89e81a78156069c2548a090e661e6415f44a99a861a240a78957087e487a15fd11b12ad069e0558a211392069c48983772515069e513843f1a86288a055c3550156182415f8995034e24bc18084a90ebe0c9411d81271ee62a320d3c609014202ac53582bf0cea069c31a8a770a0e0ba231ac0ab1146077a0d3c6751512069c6c08a768c1332fc15f45bb8f2a1db4274c5b10c96135a26dc547031620421c4c4e911650afe0558990855f12440a388bf223218ac60e82c9039e3742055c355015505160438083057d041e2fb8106815702ac0a2828a840b144c2128c491536081410b89cc828b32fc05541318a9e052a055c13101561a241a983b72482259a055c0ab0cea1a240a28353109e289428784bb0a9e137447182af1439088628784bb05a1051633a86891a862892098c131015617dc0a28221020f144c2a58425093e18240838a9a844302b41c486750d12143c25d854f09b60f141104145826202ac6a1814513ca0e222a8c9df06ee24a2098c0ab0bee19d430781310a26109424f8a9b040a155c2b482ed0c7e17fc35188cf0fe504c62a880ab02620e2433a8c5922b50e2633a86890711154605581310bee143c25d854f09b60f1470986750aa23192157c54f0976136c1e286750d120abc110c221029d15464f082218a1207fa098c6751a86051409882208713053c87d921e844302942fb8689029e487c538922f096a16ea098c60f030a1ce417685d9047604c20a2c513149d04c633a8a711a2102ae1aa8145026227fc2a889e700aa26d405587330f3229b40938221168249044c540ab924a0e2420680aa82630d544ff8eb70aa2279c02a8d4f0476102c0a289b522e202ae49389250f5a0f348124055841a04c4760832b00aa02ac22088b8828b0d540a289ff0aa226d433a8d970a26276c09385070443281c31a9054828b27fc2a889b513ce05142898927124a276c110838893b7150475b8563249a16549248f328aa30d544ff89e70aa202b44ed80ad150515464f383551a8619d455085512415279e1aa8cbf13cd276e1a987e313ba276c3af8b4095430d4c95189dc844312d4799811b044129b653c8b4114d9279e344860113ce19d42a8c689159215424f3c9e713fe2a0e43583c518c9279e4ff886b078a15246a189b50cd61c241a990ad13ce4094205840d1d6e48ba4ffc35513fe1a2421989ff0a121a246c0814e94e31a240a78505243d299e276817a93c345d44f04a6594c6438453249ff93fe19d47898d1093ff27fc33a8689029e487c0d3895693ff19d46cb8d430cea1a2c3e7879513fd14be106852e949f08342124a3782661f2c516ca1d0b9902fe05f82f69453180c8044a2598b2487a50ec30d051e286e1b58b5303a9285e01b82e70d2617e43714551879207fa216c20d0a9a071404f8f7b085a145c827855094230dcc1b78908941735040ce47fd9d321ff40064a0986e60dbc47f46258c060ac48cb8aa9171a1892503ca63081a29c24ffd11b0e1127ce1b9837111d5156e334855a81ff199407f49e5803202b20c6c02d03190bd62fb82f48057401c015443f8a0a10fa2f0c5530bc1067e2b5819e8a5703142954519806a146241ec6871079278e0308db08293151c0a4455b9f96156a4eac0411d7125ce0718fa083f3038c0fc489981be35d2448c0f9112120664b98898902b275440a452b81922062065c0cb0a560c5a4eac50725c125e6489837912f1249e4c68379124d24964ea892506f2262a4eac37106e623ba4a2c93b05d225124e9c5f91c2527362b480d08cc7198c32f8665078646ec2ef437b80f60dea09fcfc7098614d2093c35b024d03fe181813f01fe0c1248ec3051399130633284c1097e01a244fc89f123a2b124e8cc6912d60dc44ee423984be08e2154c2a90c51273640b803300d126d609c8fe684730a3c11c49b394ae141452349a393a214144e6473786ee1cda4d0c21902f524861bb8920925b480c1bb836f1259186e23b861a837b01640de411f813e047a4cfc191132e14ec3328298932f064429e48b58042090c6fb47df8bf222d42c7418d806a007c3ef818d01a1264e0ce853a931f07546ac488b8c8e19d43398a43111628da4c1c4b51fc525ce4b98353243525ce514835713a5256614190e905010a2e1808d4f0516253e1808d4f1aae0d924a5c291070e3b6a495c64b0b69243645a82ba921703ac15e48ed8bf63aca471c50f09c52376289829685170a2c6ac48d18bf22d4c15d82bd0cb243c47c445318a823c620a2c66d0262051429847eb870e1fe410a87ea85cb0b9403b828289c30564270415b898e056a465c5571a3d232610c87679b520e9c2ca87670b3512b67d78d7709590e264c78379125105561c4815482b71a1c0ad48bb9fde067245acf89057904566ff8115108a453a456c4a309360342450c0c5019e087244fc36f158922763388fd4830b130c0c240b78a2e086405b4667818603142b843458a6e1a64333415582aa0d12371c28f05751a7e1c580d08c671a5c321422d8bee1b8a09fc13f0459138e2a784e309ba136c1e885cc89c7153c25f86330b9a0f4c27145618ac21a7a44dcc5509b91a7e1ec869e912b0dcc8da41a3897a068a447c1ef01a108b6096803882a30c2c0a841a38cd6068c116488987120342409c38902aa204a442c49f0bb2)))) (q (q (ReplayFast.packedGroup 6 0x13b616084ed075510d624784348d0325b41bc89068cc70ddc1ba88ea8cbb27ac87089ec8bcb141c2d6c5ad06ee0dd447845ad92d60de44824515822e240a26bc50914ad10c62848a12877714244f7435b8a120bfc47a837512110bfe1bc82fe8697142450743298a12281217fc37712dd045e1bc837712d1035608b80d4851707a40684267838e40ea125c50f1e4d09164328fd083ab29bc549840d1509049e56083cd1559042e093810b05163ccc83c865d05fe042a089c93511160ca2085c3011ece0d6c1458ea30496091433683010e82361408686871dea0d2c085805903aa16b42a287390776187c34e85f7072e044c5488c9d04ce09ac0b68430869744f408580590cda0d6c1808d4f1e66341c11d82450496046c1a5872105161a1c3a085ad0776360464e8515060a0c0c26b434b9e660c046838d4f048a075217fc68105fe0d2c0b1868e825b04b455944d78f861ccc3b987990b6a192c2cf84d7158d06ae2478f2082272a540d58a8e821732fc14586870bca0df47998d4f05fe3564085835b0496091401c866d0776043464e84ff0a02044a32dc01d0cb519761358ea28cb700c41ed8c928b83167c2e044438d62182c70c87ee86070c0c221899883ab212432881d488870c0c221465185222d4a31bc78d0c4d06ae54981ab133118262ff903e8ac30d945a9838c8a3710041fc8cef1a4a33a217bc0fb05ed142e01e823089cb32841ce8cc089bb2b2c3058ac6899f463c56144c18cba196c1e144518e663d3c7a28799099d085e03b821702f1110e1b988fc886332bc1ce8cc88517016465f828a877b180c56643b58d860a0a081c10305750c8e28d8650860b0f241e58a9c83ef14e429f869b098236ec0fb430386f20dc44994247999e30141fb8ccc843f27141bc8960840f0e9c10380d08403197c33281ef1c7904b61e68acc81cb0614304820080b3016479940dd82ca05c427d405980b2077c6a74059a27a0162034c50b10d60ed42b040599a9e091c06e8da901ba016428989a080b3353c191835b01ba091407283a100d2016421883d480b3353c1ad80e5074209d406e821b048a0164289881702f23a7c1f2812c8213142c43583b10ac103967fd80dc80d319b428580690a16152431b40dd9afa03741c28f2a81bb3ccc0728303043e137412381091eb603741d283ab06b607842218de5115a1142181c35b043e04241f5884a843f0bc407241358506172413d410981ca03742fb8c811df60bc49718f330bee230488789ab1a9503961ad812701ba17a44ac8301064a0c9c1228d0705de253c3d687390ff103766be8135043e0bfc343866d077603947518ef5048a0374834897f005a131c08483bd1b19087e09a868705fe03943f584a70cda03742f48d811d5a1d2a09acd7d0fd6129c492835b05de04d43318d81060609141258275060a087c1dec66d09ca0ef440b430586460c141f2821f01a213bc1018172860717a418146638fd6129c6c0891d026a1fac2f444ff917213fa181c32504fe0c0c132413586b6198c1f48135048a092c40b413586b60cac19281350609198e49287eb094e3604331891d87aa1d2a331c35b04ea09bc195832507aa04d4331891c924b1fac09385e912b122e60b184f4916717a415f47eb85e20eac10a83a503c20d6c18087eb1e66353c09a816d02be22cc45c83e5123922e627e84830ada12e44c748b39d021d7427e46378b36165407d86370f6b11d4255421f8f6a397c10f412d825a323217ec36105f921ce52888730071228e5f68c8307e6321a445c3fd07ee330a218c387013610c210fc21f109f213c1ff83fb1835213e607840119b510c63d688490522158c0858430888717dc78c84430c86054c31f4845875621141d248118b020f623d6c3011092252c0ea46c38b8e09ea08ac1151dc1182620d80d0851b178c146452f80b60f6a08acfeb022910e621c8bfe89bb0c94181828c898310e493244a985c238dc039445981be0b1416d871f0d861c0c6b1442d896a46b2194cbfb07de2ff215fc2650501000e06a8e89000504b667390ae81ff180c19440698a9e130416884dd07a204b407f8068855b12345594257a3de0eaa0efc16b1f9d069e3998799079616c43258f4481971a1c28981590dd102ae099842c80ab032c05581a704ae28ac02a891f06e622340ef82ac84af095c05580cb1456015448f8a5506e6069c0988a450a0a049c22c8a5a84af032c0558a3900aa247c52a8a2b06e610fc52281a7027212ec28784df078a351c11d832a80ab015412b82bf034d0ab69518a4480ab095c0d382ad00a9095e05580cb14aa350c5228505034e0ab43d6825711ad069e4c880cb8196069c78991708197032c0d380ab09520afc65f86088953032c0558cbf00aa182215fc52f0141069e0d38689243e19c462c41a7819626d405580cb1a860afc54140cb815620443d687e30ebe413406581a7015620443d686b90f9e1a24254844b0d15204665f80ca834f032c09881a68f5b006430440cb8d12032c90f8a711b21032e344814f0a12069c0658c650c6b0f1411040cb834e02ac79e87a90f2a27942d0904b1fa20f1411d80cb057d12a60938a42857f28244e483771225069e0d380ab0c6a0afc25486890896365c093888a8c6b36040d344a99b0212a2304c9f312f112a625483731236245421f89168953) (ReplayFast.packedGroup 6 0x22c1c7805481170154045804d047604ec026823b014645c4087822b0ce208ec6888fd10f2a1ee43c98cff0f0a1e7c0c9834b14520d6c0d08430845719c4026823b1dde3442087c04d047645c43388d110fb2043a0d0c5e30229064e305834322b221bc7d4840b081a155c19881d1139d04ee1bb8e08822f283c21f89fc821f13cc2f2408b809a08ec0458353122604ec08b87d9021e08aa08bc08b06a6244c09d8193022e08aa0c9c7ff0d9e244a09dc353009a08ec48b83cd087e351c48d84f30cc5022e026823b1202022c0d087d91212043e33883c90a12373a045c7fb1202013411d808b0d9e045c484408ba0162412034c25d249d0136026813b011601a4751870880d304ec751804d0116043c7198069223628443cd848d0a121e3c1cd8584821f0134045806913c210fc8ad8e33091a043c0c98557081610340e8855080d30134045813b0d0e0c1c235915b0cd601a2146c605113a0e4c3de422f8a0e298a045c13b1d46022c09d804d019631842ab84691c29032e38390c48117022c751813a811704ec084813b060e4af418390c515223c741be889d1c2a155c28092dd098a131c27085ff01960c1c2678eab0116164c3d6826f14361a6c67e8746821304242c341a188d624120a8c915024228c209dc04d00a9045e284813a81f7046c125404d822e1424117804d02a2045c28080fb03422aac14682b683430684117804d071e08ac1bb815106a61ae43dc833d18ee28a452a433d98ee295a0d0c1a10d1205442f482e3050609f41d28ebf05720e1467b422f82a2045c284810b009a27bc50980a30b42180c15341a1822e042c026835b022e14240d08151022e140407d8353009a08bc5558a35051b22ac630858702b2155c1f0847f03da0cf40688813154d08be35c87e30f721d7c02681510342483c4de8a29137506860a8804d022e042c1ad8509021601343e18765071e27bc115896f1426023c4f783c90869054608b850102a215ec75f858f05e23b848a7811504f606ec2f1822f068205da0a8c117021601341ad81170a120a340a882f101f601341a98a3503420ca2146c1170a120a32194cc910e810a360a8804d051a292c0d0851113710a363998799241e0546085804d051a05444f7428d822e042c02680fb014631941e28501051a12ec441428d8ce2042c97186ef06fa458c194415182161ccc3cc88f4822f4314026838f1b161f543e686bb19fe045c1bb837504560a340a8893d100a200c312893a851b431408b8377051a4b94935428d809a0e3c862811706ee08ac0a8cd8b0fae1e3c3ea87510f9e1d543ca888a822f362c3e68cff0faa1aec862810b071e045c0a8851510a221544fa82930c4a028a0a8cd8b0f9e042c47c41179b161f5c3c790c501f6042c0268151022e14520a8c2f11b161f5c3c787d50ea21f3c3aa8795218a03ec026838f1df605442fc857b09da06ec12541518216222c17f411793de07744f68da11e8103ee07d804d071e045c2d5804d022e1ccc3e1877302a21e64026811701f60e3c14685090f32446c55e428d8a0a0f347fb822b0c9620a20a8c5070a122a5a08bc0fb009a045c085838f02a243141bb822b052619c46c587d50f9a1aec67f828d127a2014401862512890a363eb878f0faa1aec3e78389128e202c40382ae82a343141bb83750b5a1c5c47740fb8216045c344804d1dfe042c02688eb071e362c86287cf0faa1f3407d87950f521aec67f8293014623c476a88510c49045e0268151071e045c14685ab86ee1424115428d809a140414681a102b216ac2bd8ee11d7e06ec0bb45ab8d122054399823f0f32351c7b983c90de90a36026868910f1045e0a890c50f8e4b9417881170e6d0546972804d02161a241788eff218a1f1c338868b0f9e18b408bc5f90af6045445a8ebf0519013608b8ffd009903ee2d585ac809b086475186870a261a3c4aa8da9009a09b407d81510281068617885e31059045e7fe8117016e122c243855710d60f140d087d989e6042c3fb86ce834313cc3ec81a10ce223420d0c3530342261a3ecc4f3021619c43ec88d19c2e3d2440bc37d05ae39223ecc90f13ea40cc4ba4117821613cc3ec85ad0bca205c38b8675022e245240bc5e50c5a3bda3ecc4f30fb20d4c9518a3112fa1f7e11f8e088fb31f7c08584f3254627ac482896b091e1f623efcffd0216280440b89f48b571c5c28a44ab81ea12aa072cd8b0f9e18b486240318062039225fc02f142d08e62d5823882b700d40ad4027897e009a370c3730dc1030e06188d0861b0bac3ef4239861a08e217fc2ff045523ae47589f4920725bc4b4843f12d50e263ca838891f31e5447ad11b014523c65a088eb10da27ea475ca13087e2802445d121111523064f883cd13f9222e2849001091a0f2488d8559085e1d0c2014389879a0e22316d0370b5912164458645033a14dc24286570c5a1a72322c64511731fe41d2488b810a022429d48178a0e0f1c40b4865a3ea27f202fc09f00bd1cc625d850f0e611fae2a48fb88dd738cc49687eb0dd63e0c8cb48178d721f3c7c7868a901b141c8ad47eb9262462a383c6890e0d133e28384ce8f6b056428981768f5b2a44289827110191d2e30187bc81f7122c05b80fb0f691d067dc85430e7312ec287868702b245aa361c15902ee327402888f88d1f0864289815902e9)) (q (ReplayFast.packedGroup 6 0xc20a8c4c71cc504660438083057900c63dd8030818332440f64031830200c4289815902ba085c06085f90c1e0b9c31e864308ee16943c58d290cb23c72060c03102b2144c10b80c1041a3f0c08bc1eb0b4a15ac06840c180621fac08b81190ce605446cd87cf0f2a03020a8c80d23a5046649692a310c9045e1e5915b10ca0aac862860507f63f62060d08d125a365a018c1510182183c018808b85ce1764121811f0d0e046440088ad006a1ff2018c1511a86030408f870705ce0574338868b0f9e1db4119823b05ca045c13e808b04ba00c440440c182a2350c0ae829303fe109c052870703fa2f7459280c101aa2c1a0ffc1511a861c1c338868b0f9e1e5411786b9206e0c640ff41518aca0564343815d02a20ac416d82e7060e04641a488ad06fa38ec32042db85620c1c37590c485630ac438341518562013411d87070ce20542158c2b1056f153c7dc42b1809a090c3628543055f31842c3847f0a1e1ce488681e30abe09a44aa422f8b6e3dcc11788c105d247d2119c68b0f9e1e547b98759045f29a44f8422b9dc20854186415d845e0abc17385e30bf2144c0ac815b042e086c3f58141009a0aec686822b15360574004421b8a26083410d895504e2493a0a0c5f9021609241358277249e1ed410d8140845f08bc972822f0d1231dc2f441ed82b2143c2c38c610e7207b41f58543104d08be08582330e0e08bc2fd8687055e0b9c307830702323c74456837d1f210a361f580d0846708bc2fd854f0442161c6308fb907a20f4c2e491090bc63b143d1422f82160a343838233055e17e42f182e70ce21a2c3e7876d05620b0415d8099022e022c2a38185209215b43e9408b845e022c1ab865c822f042c38386710d161f3c3ca8d970eb20c6489081168563042c383868b0f9e1db43ca823b0eb208bc2da864b0b3e134c54c422f845e0f2c4a042af82b21a244d785e8851b350c119c04d04d62a42117c3cb0792298a10dc6590be9054634587cf0f2a0542103ca0113fa2774302828d07320e443138d6122f907fe50081ff13f905467b9892d11ad043e0c3836a818305bc0b88f7a81630164000c01b11ba006c6a1810f02a2006c1058ee105260e3c17183a306fa0304338820711d6006c0cb8d8b1b5a1f3c3ea87d70c0e1d5435d878f01620ba400089fa8163362c05887ce8183006c1058151021e3b841c7820706a603043388a4705d228ea060c3530436030438b8a408183006c0cb843f0ce221f4060868a84370d4c5188deb0435043e0a8801b0416043a10dc6711b16365c78a87cf0632192c7b6410f8aa602940e082e3021e44da107cd43003505460a888dd003507fe6c587d50d761e943e787950ce2167c84688f70c0a0fbc2df4125830e04940df41518032006a091c2e31b89043e1b0901e8017229c5e24001a23222fc3698ed710da051c2ac855d01c60b2416d8db50e3a000400587570fd2104c76740c18fae1e3c3ea86bb0f9e1d5476b82ae816340dc4f5401b80aa0164058801b0b020544280802701820d4c0518123021e153c1c784310a1208bc78f8861145a0bfa0a8c0c106a6028c058867103fe006a060c01b016203042808027021e153c09184bb1e3e142444d88870fce28dc0a840c18162006c2c080c082a3043c058801b06b608848dc83c5147e351a087c01b0162153c33580b70d3a111443540e58632365a058c10b0162081c08580b10036083c07283530146174c92084f30a0e25aa072c01b0162152c28086711192220462c888c816303940a8810f06a602c20a8cd8b0f9e1f5408586710036086c1a980a31a22431411d81510c59086e00d85f706823fac8a78ee106fa07846d685ff05ea4b6424d864481cb042c27980e4840f1a2443f412380aa006c15884bd1fba16042a2810b0246081c1a980a3043614046b88431078a4094465823284370ac4085801b040e0d4c051867103ff18d40ff420780360ac47ee84bd024616043358545018214046b88f3f004e226c26b83c50fce142452a85a120960cec094879307ea14d43c2906314a5048e10d81230ff2081a158c01b0d12042c19e83bb021e0d4c77f80b0845f180c8b8874b1fae1e347ec40b18216028c1c786711b1634443e787d50f9a1ea435d8cff1daa08bc92082b123ca18940588cbc845f042c051867118b22802087c10b018226cc4d1810f045e0ddc387891a821f19c433182b712fa43ec4c040c1821619c400d8d8b0682365c3ea85fb021e03040518377123d0eee00d85450697158c8984341821619c46c58d970f9e198c47f901512c90cf608585450bee3bec97182f10d3a078473388ad25b2190c2f1861f20ce120c2408484845f006c2fd8671218a1ccc4d980c1045d0ade3389241045f295487d8a448457127c8c2419389663a120a8c5fb1fd60bac2bd88cf013a17fc25c8dff0936112473d87f90cb23b7c3a2836682771a041bb868106ea23ca087c92113ad006e00d8054811708bc53183cb14c9006e02c813b021e022c1a9804d047628d448a8377003504ee04589571ffa043c045835314760d4c279897b0cc62454026823b0ce240543dc87ef02a204ec3268e0e82a302dc24584870aae18ac40b86a682770d4c026823b02a23a82087c08b12ae022c08789cb0cea013411d80a307763442087c08b139619d442b804d04761b3c6ea89ea8117) (q (ReplayFast.packedGroup 6 0xbec2c7890d047616040d1872506410d0676881b2867306cc7688ae3003a297433c837d071e2b841cb80ff9ebe1fcc35d91871c4a18dc07f4309824606ce18483390366160455741b386822b6c24683c9138606cc819895e86730d244e1430986720c221a4cae324822b8219cc1b30346007452e82fb0622257c4e1837906723a821a0c9c30366257c1bc801d14ba016450c82fb06720d0446c86ce8683068c75041b391ba0062046c08f0d2a023437982d71b2606ca184c0591431096e1e58c5c848f091c184825a867b0c042b0432d803a487a194c9230242292218dc475111d0c364f48d7b23862442185c30b061a2fd41fa8bf6861b0fdc1fc8cac861732a45f9840119550c2620083f919950bfe00e826485d30004530415d82ba42cc48842e58c0a19e467f878522fa0cc42e042db8bce045215bc01d056302c402a42af803a006a156c01d20bd0aae00e8818850f1684682918d0ef509f632c836a84c70ddc39942619b3218a212ec4cd089501a611f810b13b1009e25d909b05a2046c1e2810b142a01a44ad8377004e08ec131866f0e5101a625d8ee8804f009c46a854f0976226c12e80390216285484d811b06ee09843ce872d04fa26fc2fd828714b21e8c034428782160cb40a782e30dc509f611f8263803a0c8417d8a5884c312ec16883c520962b7212ec1292135096e60083f51805093e5408366849319440ca884884671f242ef422f89061b5a0ccc199192e06646228c6684370e84485890c82a30c2c0a84217915a11520ffc8ad248507b6301886d0c4e22c416b85fb023107ae30180a2836b048434a87e30e5a1dbc1e591fc83631acc0c0c18112c1068e563812112bd06060908aca82bb42cc62d415b935a048447e415586ea1e1a0a0c3cd02b9030604e80fc80630f2c228402f9d0a0f6426f401d8aca00c400e821903610076060803108a600bc085801d1f1635ec08481410bf20b9c1e5888507aa086c5de90f0828300c40608453021600746bd820d030205540178109018e056428981eb02ea07b42d2811b0b76155c38040c1806200bc08581810182068c2fc82e7036a144c0ad821b02821eb467e82c0836b17e4321863d093a187a0d1c181060e00c4229801d0bd21a1c0ac81ff0a263c7410b869f0ad213f46c68d3909020f94239865710360e5c03a8cf11842146c42740c1830200c4229802f021600740d18ac70182280a0d1c3cb23a628640aecd470fc60c743af876f09d103064d6808b8b3e06d2018c7bb006102161e5808480630074085803110420574060802f021235ec7c58181011605540d189e91dfe27dc1cd9121242e1c520d1c59f06360dbc21986dd14dd05760d1815d040f0f2c8e9415d83460f2c00e8031104206040858adb02ba28620d1c02f003a00c44108ac1045e0c142fb823305ce068c563820708862b2a119c82108d2042c5018159135a26bc11f8ac7040e3dcc33b86bc845f007401780311042319456542078aae156412d8ab883470b9c13085e3107a092413e4031805e007401881a3021635f40f6c3cb0211068e6be81a2836b08fc70741a3830200c4017801d03460f2c00e8ac1158e06a624986051fb1068e1e58acc806335f401840858fc61dbc39987990b62192c1434031805e042c00e8031018e042404280c1942a0dbc545408582163e2c149808506de21d4060408591520302018c02f021600740d18181006202148e98ada810b140c0424031803a2b040188ac682bb140c0ae41a3803a2b7c0178acd0a06042c50f815d9e9e0c742284155951e0dbc50c410994f60dbc50140c7952a0dbc50f40c189263c2481c91b10a061d343c487b9183a10242c2862b00c2037c1cd81cf0351021639987e30f321dbc8468ac722ba2862017c02f010a042401740858a2e07fc271402f805e021406082f106510216063801d02aa0212083c4930bf902163858085020d055604282b6822f17dc456811720ce4b6208bc5f7115a034427b86d881830bc406040c7805e01ac063826102aa1ce2017c181056e0604017811705ce17e43a08a4d1e7218fa08bc01d03021c2c083c617094e17a41cb8cef01cb33cc1568ade819712fc01c402f819600ba056c3c50b6d02160ff858707d21732017c70b005d013e6328d4723a6028c11f89c0805f350c00e810b015a06040278085005d031e0ff84bb0a1e092c0ad86c2810b1ccc3cc804f1ee602141e489a4809f013c8e989c2810b08fc2d7904313ed013e19791d3143100c62498014805f0f24557401d809e02148ef8031009e0074017810b049e031c072885b0a0e209400e802f049e020c0438fc3009a312405f8513036903967e1804d0197060415b40c7821603940278fdd018e1ce2027c7bb0216013c01881a303da02b408b8181020e1ccc10387990196141c0ae89dc840f43141ab8507040d039601880e483db07b408bc0310346039638380cba18a455c4e8404f806205640ff80cb015a013411d824f11ae140402740cb82b2045c065803103461c1c0188671218a22dc4e88a91087e09840728de6819707b406541ff861201a20f6c159022f144c10b8181041a045a065c3570062068c48183710062032c0d1c1a3056e238c1848263249d068e6a188590d0e042402681a3055d039634587cf0f2a03947b9889f10ca43ec543415d90ca46a44c640318216) (ReplayFast.packedGroup 6 0x231a0cac07f027e35f46c08875118e01f40408f030eee350c40e83770fb904fe6be88d280ff35f403f413780b20d3203fc8df00b204dc40e854711a601f40408019031638c40dc88930cf201fc47290ad132619645ab829908f6209a03fc18b00fa020403d807f0c42180c09f9189115e0df4052806f2376311a0bac01d112504fe040807b00fe3b3c78585f2826f04dc02c8874826f0ddc09f883f0d2a1c6409b413f86ee05d409f88bc82eb01f403d90fe827f020403f81dd11ca425446f413780f601fc89640f182160c22059c01d0162042c344867101e20cb40598505062903c600e820e815f2ccc5958623167502762fb8e2280a723b4016cd43003a00b409c83d9019202740a787c30eca12341e4842f081600b409c801d1a860f64064809d029e006c28882ab0d0612343f18d6b025204dc08d80530cd603c47ee8543133e3af473a81d1027e0a9437e8557015e0be418690db057103c60168139013a00746a1814f019212341ec81ff0f861d941e4842e813b00b409c80c9003a350c1ec886b078a26c475b89d306e61f0c3b281ff22d100be1d883de805b3f9c0298d43003a12ec287806b0496004c34d802d02f605d4028815723f200bc1d8809d18fa387402a91850331027627a92130cbe0c9c1ec80c90a220aaa016c24b0a1e3f9c6a184bb005a01440788165005e08741d881e309f900b67f38d431142092c474842b00d6143c0168053003a12ec6c78177032a15c46358413005e0ec427a865f049d014e6a18ebf0a1e105c00e8d431d7e06ec0e48053027203241df83df076211041e283d90a1e091c185839500aa02721dfc50f10d635c40a7866705ea156424683bf19d5105e533824a8827143c25d802311361cc434d917887b3006c6bd43d380721f9c6c343179d320c5c2ec84710c721b920ccc4a701ca06644b1893f12b6258454f8952817b0f541ed80570179029e0538e7d01510f4604d8592877f0efc1ff83fb18310efe66c8401181900b60168cba87770ddc63243b786ee05021d0c7650f650e6e062801d01620aaa036c3771a8d00ce0c5806c805b00cc01684e31cdd0e5e249903920690dc62ac8ff4845b08b445d435b81f20d6a1b6c033097d08e612182388613000450f42f5803a1252176c01d0a49053e00e814e855b0ab46be8a14855b1a24059c01d0162053a057c0af016509f60858372846f2c1c11acbc907e62ef2034c06913110136213804c845b007c505421192c2254c206893e83ff01540ea84950c0210348c841f78a920efa0c8c60b0145045e19489d881db007452f40c9803a180204bc0c90c3d022604084650691008634e865906c9007e04b801f0bee00840768089045a1514397811705e61b644cf88ac822f007c2fb802101da151404b8089045a1cbc31e8643022e22b40c892c9132d045e25185450f1607fc29d40898bee007c01080ed012e15142f180890b020bc44cf865b022d0226010809703ee015404441f78bc617dc00f80ed0a8a07dc24f849b09461cbc34f836d03ff064445641f78bee115446686d881db062c13e87108113178c04b801f0bee15140448455089e015c46686d920ca195c088409d98ca2a4a044c097003e127c00c85e70a8a17dc78c8f8b0bc612dc04485571dd614da044c7dd19fe031430e86b10111025e01085450bee3c640ce85331e2102264b08acb1526140c44a40218a8a17dc04480970d3a466420b80210cb20a643e98f3705ea0ab204bc5330d3a19b40ce4021803e02242a285f70832025c1488417013a190c6588237046a00842a282990fa603b42d983db2485027600f80890a8a17dc20c8097052208d404382991159025e77581f6811317dc2a2869d010e17dc2a28657132e0c2432b8545132e022424d84a30fa5022632b8111003e15142fb86d9089e025c33588c50521007e2fb85450736007c4cf85a90c1e0b9c04482c10576027400488ad0c7d022600f85f70a8a1a742d4860f0b02267c1cd821101120acc184408985ce196430785570bee0af41b2809d06fa1e2c31f863d090e127c24d869f0ff2178c2928055018a19dc83d88c2803f0e6c2fb85450a66105c00f869d0cb20b9c14c836b0fa602742518396803f0e6c20c84170a6602242a285f7061e0a641b587d305da027416081ff003e0dc21cdc39b0a8a14dc32b8e8a873716a40ce43978bee0af41609243051e20aa036c06d06d503fe30180fe86f305f41f6400180021a241b9c01d076d0dc6408858283670dcc632408b872e0e6c539911f0116269c16d837081170074045837506f227ec89e8942811729041d089fb0776022c0d94397958200745208353072d0eee1a98ac087430e6c02c8a72873700745208351072f042c4fd437195762afc1cb8371134d0e5e08589fb07230dd40454371957618141c786771da20df407f8abc86b716343ae43498fc225cc38d43418546035219ccb390d390c2645690c88367447c55d4001803a00020d1d181143d0316062801d02162062062c8d903660ce417585f90682031425c81a315b6129424e87f883470ce41a088d9070e06cc06284b9115a2abc02c8a190612257c1bb801d14ba19e41be91630cc22b540ee8ac6818b016450c830912be0ddc2ff8ae1018a0a147eb40c58672187c06285ff03660d0402c8a190612257c1bb801d14ba19e41be85f905d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc57d814d07c211cc11986990ca619a4335866d065a16dc3cd87530ee6100c28082ed008a2cbc62e82f50dd2158c0af8594829b00c45ce80df0cda195432986690cd608d45da826b0bd21e0c1fc8b850b7217fc5dc82c5029a35941d58b5f0df60dcc196839d2362053c0fd8589039e2eea079c66b0cda0174758825115fa095c3f6829307aa109c079425184ca01741288aff075e11940188af71d6208ec34c86550ca619a433586970cda0f542c184270cb6111c3f682bd15ce0a14583826b0f062bcc2ff818506e60cb48d88245029e104404d875b04cd099633583d50cda095c3f6829300ba3ac401886550ca619a4213844701aa2c5c1fc8b25164209ac2f48783029a2c542dc8b11073a116212bc05d2151094633583b3086e0f720a2c6690cd619b40dd803107560e940f080f9028a0074733825104d6089c1328f5508e60342128c031028a19543298669050208cc2398782846700c46d48256828b0f1434c869708ee05141178c93030908be334866b0cda06ea0c2c0311089051601880f71b5212b207bc6690cd619b419683cd019103ce22380d51639033e1ff8bbc81732c944198236812f0ccc517404f8cd219b40a74031817200c413c826f028a399c02786550ca6195c06783eb045e025c27f8d66806303dc0188e6705de1fe205cc0311cce03cc17881450d3219ac34b818507be2c1c05c8bdd0dca05bc0248338830b00c417886691cce03cc33582e305ae19b40c28acd140626b404583751e9506161e58145009e19ac5838bbd04da01d42bf83da828b03dc7338031009e1a6432a86530cb219ac34b865705e20b8c17780f3070e1f441f580b904de25c404b822f08fa012427f80190db20f5445140f79cce00c41d3820301ee013c14680310ca60e9c02786551c0e203c42f8f548173013c32a865307d6176c876861b04da1b32018c04f0caa007405c82e70bc60bcc30a825101a219a4335866d065a09cc2ce8f8b029e0bb41e58f4f00620c4c024831d05ea121c4f481850cfd02fe334866d247902e605c8d2b05ee0b5c33d86690cd619b41b9832d072e053a05cc04f05ae1a64334866b0cda0dcc19680b904ea09bc05f8145072e053c2ce8513012e164a0a2c6690cda19ac196804f0caa194c2ab822f1e121bf42ce814e817319a4336866b065a0dcc16b86990d2e02e42ab83cb1e122ef40a783d50b3a15a432d86fc817319b433483730cd219b4335832d0d321a5c1e58397177a053c1ea859d0a26196c1e840978caa194c05c8232809f013c33485e90cd219b415b80c5009e025c1b986050c2e2f9204bc2d70cd219b4171809706120e444e340f38d32144c4644097803a19a430287c10c4e01a417287b6809f19b4173843f009e021c04187c516fa2e64592829d012e20e441a860b17c9013e21f8145009e2104295833121ad013e0a2843f009e03cc3298657108209fc2958e58887f09e40274145809e09e40a282738b3a02ca0a2c145009e10fc13982e70cd2055c5be8b8f16a20cd4034443f8ca619644c243318f92120431d427f89de1f2469f404f85e2013a128c05504a1013e027814505ce19a4335866d065a09fc3f6858317d1094617386690cda1f144178b7c809f0b5c0a2863904ea18c4334866b04a203140278af116d63dbc5bf80490b7a0ff45938b7316e2066602d8df4809f19a40cc8251018a19dc17381450c7218c4336882f00d2013c21f8841071a3c1c7798bb106622e2a027c66d0cd23e2c062866b0a02013c1f0859f0fba1e142df81a709b9013e33686691f160314221844507fa013a222cb8917b216f45e1444395e62bf42de8b08888319ac1fe83f7176a01241d9852f1661094602a819984a20516178801d0cb2066205fc697028a02fa21fce69133510d61808edb06d60df40be8e2c827f04fc7c6442f8ab210ba219c7ab086312d4293442f896a1a3207fc67701fd105630187ab0fe2105220bc1d322c50f7e28383de8827152c32d43bf8032057205ec58301790c8e42186d4861713941c98395193d02060ec830a80f70074085832d00f6447c53a407b810229e4085832d13ba288c2cf86051a8a0a9c18c823f14c60efc03d898c810302040598bf914f50206040832314f50206085808087bf142404543bfa006022a1a4c6551f3101e603c834886af01e46aa435580f21be21a6c07912e50d2e03c89e2864f01e4869431580f21cf2186c079092d0c2e03c8dca848f01e436d421d80f21f92109c0791b69083e03c8de883ff15041a541e786de15420f1c4930b0906ee1e5832c833333dc2b0418788ea0a2a0a8c18702a105d64b1860312c104fe8298fde826f0164016407d93ee2444047897680f3007409b807d00f20d5c0858846826f01e41aa807c81031a24196407f86de3c8a03ec07d003a02c403c407d80fa042c426407d80f200741a9887a80f335f40ba8d7d027e01e46be8351115101e603f8f4300f101ee2a584b080f304dc46f807f1daa1ebc03c8e13117901e603c881d00fe01f4040807b0de21dfc286852910ea14c4463419583ce034203cc07f0a9a084c03c85130ecd01fe6be807f027f042c43a407f810201f403f813f1afa231c0ca88bd0a521dfc3fa81990f76224c652837d0f021bcc03d850d103a082c0dd8edf11be3e0447241bb907e01f41ba8d14833301fc09f8d7d0ab2) (ReplayFast.packedGroup 6 0x2bec5ce8bbb08c2076418a82ff1709001e32986570a02001c0a184f8809f00c40334007800e013a033cf8501ce2bda027c0031602013c02ec0451665013e01886970c7e18cc3298657161e054c27f40078d3214042c98401160a2bac003804515d20106018815f0755001e2ba804e80070104018827b0cd6019c0018afb1cde0f5400386990d2e19b42c1805d006e0ecc3f684550ffa33f46b34003800e019c5808003006219a4335866d07de2bf458385e90b8a2c24311801d06e637141e5801b1599019e0018041000e19a40678b89058a019c5db8b0f07e62f4c5e18bd70bd216e45db804300623e1403986bf1bb2096419a84ef1699019e0038041019e2e240188f850d3219a433586970cda0f547378bd70bd216e4033858300ba00dc1d987ed08aa1ff41598c8f172e2ccc6fd86ff1d11033e00180410cd60ff41fb80cf171e2e145c383d517061aac0a98427162a2dac5c882c90c461b42067c3f708020ff40018007006219a4335866d00ce32242f485b9019e42d45dc801d0b8a2efc31183731b8a0eac00d816d03462cba067c6990cd61a5c33683d51cde160c02e86ab006e0ecc3f684550ffa0acc3568b95166237ec37f8ddc80cf010406740038082001c01886690cd62e8457b8b811f0a000c35f8dd907fa0fdc5ce8b9f174e1aac0a985e916da1d2465c400380620ff45ce866b07ee2e7c1d88b830a5e000a020c03100ce01040fd828281a7034c16c837281e700c41d58dc51d29034e334866d0299019e00e822704d6010401882be8083001c01886690cd61a5c336804100ce034c5838b010b92171c1358afd16120b0457883ef0c462bec18483731cde015c18e8dc5179d034e03382930082001c01886690cd61a5c33680d30b92171c13582c11eae03cc5ec8bc3059211b41f983f911322edc823838f07320f5405e843d0d7e0cb421383ad179a1cfc189840e81e719a433683f717960b243118899071e0dca069c00700822f5c0698be50ba21b32069c6550ca617fc07985d480cf010400380d300ce17242e88bd717ca03ce0798c8916f903ce31182c90cd60ff45de83d51706109c3688b2480cf001c06980410d9a171c1358f5700ce2f2c1fb8bd880cf19ac0338bc308da0fcc5db904707aa1afc36084270e7e1b2c35b8b1f087a2f3487b83af082217b45cb40678cd219b403340d38082001c334866d160e2c042e3826b16122bc4033c623000300045514041800e00c45d38ba115ee17241fb8b9e800f001c07980310cd2010403385e901a62c0c0a28afb07e204d457e414595e22c0c01886990cd61a5c1ea84470cb60b0402d849909423c1406840d38cd203cc0208067006217a409a80310cd6034c0a281da80cf2c1c5be8bdd007a0512023c5d10e6a3e4a020c007008e019c07980310cd219ac336801d05060eac13d85e906e60cb42e385c902b23c240a7858916f62e945e38be300820e340e3835482b300742ab90eb21ad011e033800701e62c1c2898046819f00c413d40478cd217a4018804704f600c4334866b0cda172486b83ab0aae0dcc1968f09029d011e0188159075643aa003c047000e019e0b38236800f011c06780f315e200c4280800704f600c41d4866b15de378403d8af9039a2bdc1638b070b8e17245848afd08da019c10782a1034d033e0678047000e03cc0eb821d02e608de07c8d2f0b2212bc23990d6843b05b4018813500620ea4334866b0cda0ed40dd8031043a2e7c11b8bb4843b00c41288b9b16b62ea45a1846d05aa0872128c061208e1afc11b8bab16be2efc236834c846f19ac33683d51cde111c6478197208e1b0436580411ce62c6475c8b1083af033c0208047000e03cc0188659126e059c0b183a504f604d41da825f03ae015411b83f317562e745df8b5f039a0d5211bc031074a19a4336830b16620c744f441d78062194c07986550cb219ac34b865707aa39bc21b844721ca3ad416083450491033e023800701e600c43358b6d16de0b1c0678b7307e62dc41ea8437088e2dd4589846503ae2cfc0b38383039a2d620ebc03116da0b1c0eb8382819f00c409a4047819e03cc018866b01a6011c58181db97462f141f98bb907aa111c21383411641011e018866b028a2bdc57c8afd058e019c1f88afb07aa10dc223842715fe2b9c232804701b20a8c36481cd03b62bbc6978b04828b00c433583ff07f22ed45cf83d5088e109c1a08b1c81a72bc45b983f916f1033e018800701e604d205cc3bd1595016e33583df1de500f634c8697019e3ac402d80450671001e0a2803d03f62c1c5d98be1000e2f741fc80cf1a4a2f22003c031174e2c1c0798b7d058e16445b480071eb613bc5e88b5108ce0872003cb0701e62df45e48007046900f625380f3006219a434b803d058203bc22384af0bd211cc11b403d884e00f430c814501e600c433484af0bd2034c0778b07174e2df45d98be1164a2f940308041058e076c1519146807b109c0a280f3006219a422d84730bd202e45838ba716fa2ecc5f0803d01b20a8c03082c703b61b220a2c1fb160e05145de823507fe139c5ee41fb8cd217a20a6c23f13d105163348d250bd203cc5be8bb3179234bc003cb07008200c45d382c70d3219ac34b8b69039a05142328bd1087a0ecc21b8b2507ae001c19c4145960e00c45d380df069503ce11d8487028a)) (q (ReplayFast.packedGroup 6 0x102001c03d007e010c1fc83ff0802000c003849f1785010601e803f008614040028003008216340bc404180621a5c027403d807e010c1fc8501000a000c01886530d2e195c02084fb007a013e319863f02a62c3a01ec03f0086140400283f9008205dc01f80430ca6140433586690cae00141fc804109f600f423a80030cda0bb40bc820b0d5a236a020c0450cd619a433684f100822cc2021c03f000619a4335866d009e010c5758057093e0114574804180820bb202bc04315d600fc002866b07aa2bec1f884f115f9010e021804f807e000c01886970c6618fc58083f507f62bf40a98afa8087050c01f850102f2001434c866b0d2e0d6c32d8890807f0014018803f1606013c57e804315f60fbc580858918e608bc3df83aa808700fc5818005008613ac57540438cd60f5401880030d2e015c02184470c7e0934002404380c200fc0a1866b07aa109c581804f15fa00c457b80030c421a5c3368ae701b2010c31f8b09086e0b242368aff0da22bc46ae85830fda09ac57682bd15e60d847c382d280872b9c33583d5084e00c457b80030c421a6434b862f08aa0ecc2c180bd00862bc2030c03f160d015e02b866b07aa00c400184470bc618ca02bc0050006015c2f1852a80af19ac34b869907aa109c01f8005000600c432c80570b060ecc2f184550c26128c14c882680af2b9c0188af70006188434b8af10582010e36882c505862bcc87b8af4807f00c4335803f0086013c5d18bb907aa2e0c1d884271642160c1a08b78809f139c0024043807e0014018804309ce2e8a021c005007e0ff4027800309ce2f743178bdf0592010c3108056809f00142738bd2807f00140018621006219ac01f83d5046a001c1fe804307e62f0c5cf835b0c5e2d845e582c90461001e33583d5000e08d400280030c4200c40338b9d06b616243ae862f16be03bc5df8b1b0592142a01fc03f009e00c41f98b9f000608d41fe8bc30c5e2f2c164862100620fcc5cf804300af01cc1c7822e809f001c11a866b0d2e1a6432d8005000600c40338b9d176a128c06f862f177e13ac164846d168e35740c38b54807f109c018866b0cda00fc5e28b9f009e111c58e80d505260a8c20e8b72809f00c45cf80df0cd61a5c34c865b000a000c319863f178613ac5a4804f08aa2f0402b845d07b600dc0308b8721960c545d681cb0f1603ac5b040618b8e0bfa027c441178500fe33586970d32196c0308005000600c41fb803f009e127c2c5809d01020f8c5e6803708ca01e40678b7680f300dc5b180311742001400186210cda24e406080790f162eba067cb6300622e847c28061000a000c310904700f21b1c5d786b50f1604140608291172d02065b180311742001433583b3087a14bc2c18b1f01fa2ccc5bb878b034a27545d7404f8cd60fdc01f8427000a00c4275804f17422d340408bcd076610f42c18b1f06822dda040c3f700622e8400186970c7e18cc33586990cb60014205846508aa015c1ed8037019e171c0408b89038e0c52067c03117423e1432c82ff1712493c8658315175e072c64c878b042a2d8a040c0050906000c00f8570809f001423a80030cb2007c14c8570807f001400186530cae2f4c24f84fb003e31f2005c5bd0189001e00583ff1eb90016002804f000e000c31080310d2e399c04080cf071e01041d5818502ce18f42f180f7007e01145ef8ba3059201ca07bcb2f1a4a381a067c66b000e013c002808101ee0f54067816702be03e65dc8045165d033e0188b9d17761a64334866b0cda2d7c0e7839d019e2cbc0b1859505da2ee2067c66d0cd20074335803f1c36065c06740f7800e00140018e6702ae22b2040c22f1cce00c41d581671121001600380310ca6195c27c90d708e600142898c73109608ba039c0df095100160018007009e194c32b84f921ae01cc239803101ee2e7406f801d168e07644118b85008e2efc164846f010200141a540f7800e435c018866b1a4a0ec42c1813480e711cc018866b174a03dc213807317762e0c1d8858316460d045bd40738cda00c45d280df0c4219a4335804300e62f84363862f0d6a2f8c16482e1071e06ea07bc0310cd60f5416780f71775013e3298657009e03e427c40f7875603da07cc04f160a001c86b851308e62bac0ec86690cd619b4639811d15de05b467a8ae9084e27e436f86cb028a2bec0dd80f9040603420a2c03115ee19ac5c183b10b062b9c35b8af0823b00c457b866b03e60e741d5817300f60f2c0cc8afa809f2c1400386990cd219b40278b03008a2ba4020815f15de16542bb814e809f00c40b181670756013a067c01b1b39013e33686690cd60cb4018811d15d21a6428980b30796367457d8f470389001e003804f019e2bac6b98b02819f00c400186330d2e18fc02780cf000e05145e9816300922cca0a2c031000618cc34b863f009e033c00386530cae0fdc1fe814502a613fc0248b30828b2ee42778066819f2d3486b81531915019e5da8bb707ee2bea027c067019e013c0ec8bd507fa2c12067c03117420ff457b404f8d2e00c400186330bc6050c86b8f5b0c7e019c87c83ad006e018c31080cf16022c1457f804f0852051416282ff15e505162308247061a1d6c2ac840e819f0ff45ea8bcd08ce0bfc18a8b8880cf00c400186970c7e18cc0a190d721f200dc0a985e3176e) (q (ReplayFast.packedGroup 6 0x254418c87c08013007448c8353120d001e02c8005803a0cf2001c005000e000c018866b0d2e002c31f8035004201446fa800917920fd45eb403580160014001803107f608bc1d5816b00b9008600380310d2e002c31f86690cda2edc5df8b9d006a188c6d483728017001428080030cd219ac33680f5001611cc01082ed065a141c01e8f1701a100860058473000603d40188e671171002e0028501000600c43298657001600dc3d8822e8017000c00280070062195432986690cd61a5c005826904ee175c31e8d0f018a133c5f2400b992a19ac1ea8005000e00c434b82c10016008402d809d00122e9a005c005000e000c01886690cd62dfc5b98b7d001209c42f1809d16d60f7c0054037800e000c01886690cda2ed45de8009006a36a413885e3170a0aac2de8bbe806b001400180310cd219ac336804505da40445974021803a001400380310cd219ac34b866d07aa3254160805b1b52027402a80d3017d0016001802102d2001c0188697000a18f4001802102c209dc334866d17462de459a801d063a05945b283ab073a0ac44f440058042000c0188035001200140b28169075608bc5dc4035804208240014021806a2f7401b8035169e00c45d1800717be008400186590cd219b400485e904e24aec002847f17162ee419a822f04660ba43118bd2806f001c01a8bdf00622e8c1648b4f00061a5c310863d0c7e09dc5bc8271171602d403a87030e3e38145908c95177208bc1c78c4301e500d60108007000600c434b80350c7a00dc00380310d2e000c34c8be516a22e9c5eb82c908c605c40b78b6906720404193403781ea16246964035807e0084003800300621a6432c866b0d2e0024310863f04ee16240b7886302e209c403a8efb0bc6493c01a83db006e10ec0e28041045e2dc201bc66b07b6002400186970d32196c13b8037062e006201bc0070d2e1a6422b80310c7e11d400180f51c06029c01b818d019500de0f7833f0dcd00d6001800700621a5c31f848700e21954334865700aa031401a83c3078a10243a68795211900d601a803700621a6432c86970876106416081c5049100260038008807f139c010c03f0042000c021817117b9010e00380310d2e18f424380030caa194c334866b0cda0eac1b9822f00ea00545de839b1bea175201fc00304ee09c40038031008600fc5b68b7f16f22cfc5bd8b6b164e0b240b8833503b211bc0248b588087194c00186571cd900fe001802100ea09c40218c95007e05c45a78bdb17722cd45c5833503b208bc1c78de2807f008400180750086325401f8271000e00c4334866d0756011c155822f177e2e145a38bbb165e2d7c30882c9066a0764024c0e306ad010e001866904ee00fc2f4862104e200c434c866b008605c41d581c5008237d486b4041808e01041178b1a808f00c41178b9c8083001c018804105921d245c840418da2109c0268040808719a401f85e90c42001c0188bdf17462d3c5ed8b21059211bc03181d906f500fe0018021000e1954329865904e24aec2f185df07c211cc0028233000601c40108487080e1d443ea874d0f2a19a4335866d045e0cb48268b85168e362c19a8a5e8043001c00180310cd21a5c336863f004205c40b783ab009202bc1b940218ca6195c27c40098006194c33482710691001e2ff800300e200c434c86690cd619b400e80071b5208bc19680090a0e006c6c58d01041a1f542ab875114fe165a004c0030cda19a401880071b5201dc03a866b065a08bc34c86530cae00f4021820d001205bc0b085950f1600fc6fa84fa8013001c021820d0cd219b433580311b520cb401e800300ee08bc34c8ec1001205a4010859708ee32540ca803e8043000c0038043041a1a640df86690cda19ac0188da9065a00f403b8483051500260038043041a1a640df86690cda19ac0188da9065a00f400180770d2e16543c581e900120082021c66b000601d43298657008637d406e866d0cd200c40038da9008200741ec8513006219b433480071b5217fc34c859b084a121c7ec83728087001c334866d0cd600c46d4832d007a000c03b822f0d322e740218b5f073a3674597816f02c216543c5803e8087010c0014041800619ac11783d51d7e2c6c0208b5f008705c40b580f8808300c45ce80030cda19a403a866b073a36744998b2f0336452c5aa403d8cd61a5c2098fc30856156a003c6590f9619ac3348007000605a401e90d70aae19b40188171075617fc196814f23620dcc059807700ea08bc280801d0f1600fc1ed83b300862e6c5a18b5b072a010451740438cda19a41b9801d008628bc452804116922d145a580891679010e1c9839d16b9010600180310d2e3e1c199833704e2122201fc01d006219a45ce8b5f168e2eac1ce8096807b19a40188003000e05c41d580b3045e05a400e8481000a011c5c28b9d16be2d1c1ce8335145d001e00180310ca619a4335866d0cae01dc00382ed074a0eac733878b1cc1001e059866b0cd219b40038083007a053c196803f1f16021201ec003006206141d5816b007900fe00180750cd619b41178bb907aa0f6c05284470d5a00f60248b34800f00c40018697164200f400382c0807b00c45d1801d000619a4336803d16f20a8c4bb80bf063a0eac0b58b34807b000c003c27717b90016001866b1d95000e002800309e2) (ReplayFast.packedGroup 6 0xbac1c785f90c420a4c14282250596163c15e828904ee113470681130e3a0b720adc15b1da2003c0f087c70dda032c7f585f9007a10e4456822b05fa15520adc7c71da23fac3c5831b0971032e0f2914f001e06840f980c502b612e4243837d03ba002419180ca82b70684062914f06fa077400482eb0bf217fc01588cf01961fcc36a40f786ee1ccc3e187990ee603dc12a80f281ef0ddc35c87ef03ba007400480ef0ab2074c6c440cb818223b401580f701be0774004840d05d616842fc83c924c61d843d591a51b0605fa060c8ed071e00b203ac5e3018900ae00e80c10056032c1a8807482b30adc7714039856e00e205cc2b70171005615b801480cf0adc033407d856e01f208bc2b7022d055e15b817480d30adc0344153856e08420a8c2b70651053615b81a2818b0adc0624027856e009a0a4c2b703d9051615b815a818f0adc0634109856e04220a1c2b702b9050615b9180827b0adc586413b856e0752093c2b7024d04d615b830281cb0adc072412d856e04b2099c2b7060904ae15b8d9c824b0adc7c5411d856e35ea088c2b71161043615b8876820b0adc40f4101856e235207ec2b711cd03e615b88a481ef0adc54540f5856e2a52079c2b7153903be15b8a3c81db0adc4d240eb856e27da074c2b714dd038e15b8ab281bf0adc55640dd856e24fa06cc2b712b5035615b896281a70adc4f440cf856e2762066c2b71405032e15b8a9281830adc52f40bf856e28ba05ec2b7149102d615b89ac81670adc4e340b1856e26fa057c2b7133102b615b8ade81570adc52c40a7856e2622052c2b714c1028615b8932812f0adc4bb408f856e2442044c2b7124501de15b894880bf0adc566402b80ee048c15b802b01122b72015c2b70216028c4b0805f06ee00ac33c800922c60df4768807681130adc08580a312c20ddc044805f856e03b202bc77719fe04f46c4402b856e015c015896100be2b2c0478ab11a9e0edc051408f856e00ac02f8acb12c201dc00585a915ba028c1bb808480bf0adc015896100ee23840ee8d8115ca028c1bb805f1562002c56e81a9018a08e4471405f856e00ac4b08d8101460ddc03b81dd11c21a543f182630e5a1d7c3b186bb003a1b3c52f8add05f6017c15b8ae509221f8c3a7851d00ee0a4c1c783c903521c1431590090e860b2444c840480bf0c8408d80ad0bdd015e15b802b12c20164051837700ae150c11d8d47078a016a02bc23b005601d415b896106ee06c2015c2b700ee23842a3818b011e00ac70087db00bd00ae15b807711c200ac0198111051e1c82015c2b700ee062c01585470372238423d803b0ff221a402b83a2811f151c0c581b9044608a40158721022211ec01d87f903820acc1b4408d83fe002203bc059056e01dc56e801d14be2714051837501130adc47080890d9e01cc6d440898cf203347ea4077803a01d415b80770ae6006410f8181056e297c17d89c500f31f8c6b5808080ef0adc52f82fb0cf215cc00c821f12c2271434a872d00ee2b9403c80838236020611f832080f30adc287824b21360f142e78ab080ef0adc2c092e315620df411f808d1c2e046c03581f080eb042c0514073856e042c178806d05c601d411f807301720dd403b8297036a05d203bc2b702160bc403682e300ea08fc03980b90a020f2c2db879b0ee6135400a817480eb0adc4e38603138901ce15b810b05c60efc178806d0fc61d7c05c8073034e1344848881480e71f8c3b78d6b05c6094c038c815079608fc8fe406d83d60c22031c1890011014629b80088073298452f8a9f1479005646e806306220054055832c802b144c0318fc3041a005443485fb014a060c0c5809b036e108200ac311003a018c2a6803f099a0dcc7e18293041a15cc0cb80c9079a00542108557033e15a41ea86fd091e05041c4805106de1fbc6c48a2e802b018c18880c9079a153401f8373090e00541cd8239099a08340928fc300da01d425582a500720f541f38471156901b67e1820d02f6046c097810d14fa200400483e918ba484c3b587730aae1ddc3e1898318e9019e00e852280c7144c1888297133a012e031820d1d8205ec050804a80c7018c53e800880c70a5c099832d02361f8c3b7825a80c3345c2f58db680bb17dc01e405b8a1e3aa202bc18b02920da202ac54b0079014666281f91945000e001905a809f000c86a404d800621ca024c00321e1011e0018722808b000c0744043800634c2020c0030be900fe00190ac807b000c34e40378a8a0022018c00303f900266be8008803717e40528553060e159410b818307160d9a004c009003a02c400d40098012042c018812305e900c60858a0d136e0dd401887df154900d6152812b02a100c600185e1001335f4004801b82160bd2004c01d0011002e0018d0a8013002c00d8d7d001200c456b85a10c060a9c4388aa48063002c6be801b0062042c5068009136e08fc01a832f0d660f1408d90c6806b042c506823f12a62a941e4808f035500c600d8d7d021628344a98ab900120f2c036823f136e02142798ad2801735f4005801b15b100861e6892b1e35002e00d800b00420bac2fc8d7d00122b5c39981a1119e182c06240219afa26dc11f800922e22b5a005c10b1afa006c5064009821600241bb82af1afa2832004c13b120e079c00489530016447c4a6400b85b6)))) (q (q (ReplayFast.packedGroup 6 0x1dfc3d387c31fbe0a1476d83650036350c1838109086202fa08ac02b000a1684089877d0eee1e9c9258fdf228a006a089c40d1e063eec6a1808a80ff0da488a828500fe006a07bc01f01ee0022049c603012504361b5836903de3df204cc09901d103de0898115104d03c66a180f28147043c037813e80e73d0c0394075821617fc0c880751e5101ce08580a311ba36a47fd837d09e6007408b81430cf201cc7ea40a382363f9a04ec60301c5024e18480c706ee048c06a407d80a20df40148ffb01a5014601480d300a2152c89840518036014403e80eb0052034c24381432052122c09e40518052034c00d80510126152c8bf4093891601f40758097011e03341e38143043216642cb8501009e43843b887750ec61bcc92e81af0a42314c80e8ca680a3006c04b808f03e6014407580930b2e166402785490a02033409e90e10ee21d8c92e840d0145024e00d805100fa03ac0a18487079240a2028c01b0052034c0f98143021a159c2a582df0b2e121c24c87330fba1aec67f8051019e222489c862b0611014633c806d0d4900a604e801b02861f8c3b7802900a201f407581f303ee0f240669029090e165c2cc8093009d0276014801b012e0144075808f02861a5439987630de61ae43f7807d035e05f400e80cf19360f2492e840b0a42013c09f40518052006c0a1805106120b7c0f986b90e761fbc00e80cf06fe48d41cf85ff05ae0272028c01b0c42050c3ee8cff00da48d407b40298036025c0a1808f055a07d40a9815d202a1f7437087890eee046c0b080f100a215647a08f8d005214040c980cc80a300dc0ce801f00a10586047801b02c2025a0aec08f055a006c04b8143146603aa0a9c17d02a6057401b801f001105760ae82ac82c30ab480a87b91909057600d8097011e40543f7855902b7326c07b41538036025c04782ad03ea40540a187330ec61e240be80eb00fa054c2468d3682a70ab400f813308163b72004c539001104fe29d8008827714f400441338a7e002208fc41b001104562b68008822715bc00441118ac60022087c18b0011030e26480088183132c004406f8a8e002202ac5430011013e2a08008803f130c004401b803e006c184401f809e01bc00485fb0056007c02a82ac812b408c067406f80de03ac2a2804280df109c027c10f01d501067a980ce807700ac00fc559003a033c33c8690803700ac00780d30b42006c08e808f0d721ccc3c487a700820a1400f80091fbe03ac10288ed055a07d477f8f40803f003c00d811d00561ccc3cc80d3003e00ec0608b4101990106007811d0f861bc435c87ef0fc6023c2d080d30bf200141b4836502fa0be418380cf0cf20dfc64d87970aae0254020800903a2007c02780c3055a08ec93f8ecc8083458c25a82ad13a6033200dc00f01a617e40028041055a0304066811100de002400d836906ca05f4183818f019d006e002811100de002400780d30bf2010406080cd055a00ac2d082850036033c33c837f085e38b417c91d680370014088806f0012003c06985f90082030406682ad00561684837801b02fa04fc0754111800a17e4020802b0b42102c116819d07820ee42ab8ee50cfa0d9c83780c50cbe033c14f86790c11043e24783c9067600aa07bc01d019d03862f88f831ebd00ee06e803b0a82037c2a180f30216020c075812106a203a433c837701c203dc3c380ec81c300ac1bb80e30c061a547ea86f306fa3b441d381f306f2172a041c01d01dd01ae39380eb05f60ddc040403b8076042c075403b81ba0c441bb801d019203bc33c806b0076038c35c87ef010603b4015809f81c23d7a041c0f302420bec1bb80788077044418892e31df61f1c01583870c8a00ec75e406b81de0bec1bb87330d76027c07683770d2a1cb41bb808300d5027e08886cf001e038c0728f9f005502661a880ee810f31940154047a2aa0282019c0eb047e03b2002c00511da0014003c00f0059001602385f92502003c11d8005000e011c1be802b0186021c062802b0066002430583471f52103409d8cff249603aa019c03308160d1a043c047001e001c002823b0056030c087809906be047c0434099801e001c002823b0056030c023811306d6026404f81bc821f0c3c08740c3819204748bb832c81330014307800f060e1f9c1f482010719021e002860f054a0db40264005808e003c0024007808e001c01880c3010d011e173802b001e026408585a1008e032408e852c808f0454004810b01320d840898547008e070208ac01d001e030c142802b0132042c099838d149a0452099c0c9023a214a08ac5f91a86045204cc0c306c2044c434810b010f007c004800f11da04743f1876f029e4704196404786ba0a3c1b080870186136c2a385190132027c6a1899307a6011c1ea81ef104e11ec23f84c081870b9c06185f90082274c027800b0226003c0998153057a3afc0ad83070719056e1b58a1b23f205ca0a9c2e7018617e4142835d00560a6c4d48dec81870b9c2fc804f13a60104005800f01860a14099802b20961e4c3cf8ec902a606cc09d4115805618fc2ff81331bd900ee01d80948227078400780cb803a0e32007c2eb1b52032c17585f91da21bb400787c7022a06840f981e1018a056c31f85ff107600ac33b8e19007e1e243d0834f0b82044c6f683cb07de022c1f885848227) (q (ReplayFast.packedGroup 6 0x1dcc01040338622050c01980ed00d60372017c00d000e007400080130052017401b80350622050c01786b3047e02c201ac31102860564017c679082d00a61888143022e022405e802901de017401b84b504ba3bf2014c0a70f861bc46d088968027001c0068311028600740098117017a01a43e187e30ee635ac03891f28027003418880070026005e1a8812a80270034033800d05f6005a000c013001a007400381410622050c3f18d6b0001004e00e800d0026019c003800d0622004c0a18029022e1e1a014c31102861f8c6b5800705f60d4409580808027004c01780290055004e017800d0622050c00380b5014e0bec33c8035011a004a01ac0b5096a1f0c3f18d130ee635ac62e85af064100be017802a806703cc09080dc805f0034003807302b20c4408b81430c061ae433c87b91faa0df424982608053003418881430d721fbc3ee879f005200b632682f90c920382014c00d002f0c440a1807880272054129400d801a353c0158013026a1772009c059001b00340098007019a023c0a18097002e17fc01482f100ea178c32085f7090e11e40754029800e033410380c4802f050c3ee8cff0026005c1be83850081005e00992e3001b00340098007019a050c3e1878f002e0ab43dd80cf0cf200a428180490af900a639986bb0fba33fc0f983090af201b415486a4802f001c0a187330d760c243f1876f001a07cc00980cd00e602347f080170a02155c028859906fa1a8424388fa802f1f7467f80cd002e3452006c3090026023c0a187c30fba1bc467f800d00e601f40d68557002f05f48ef8095005500360a182ad0f861e3c18481e3000e0032009c0d30052155c0a186b90fde056a003ce7f0066350c003823b002600b4098811d004d004e28780350066350c0038e7f0976003c1718013025200bc168805b094e1a6c1d283ab0232077c3e381e104361a4c00b83e50fa500be009803305c6001c1218e7f001e143c00e84bb008a17ec1d581df005e057c1ac88b2808b001c0198243078a0b8c73f8035001e01642878d430476046427185b70f2a1ee46a3801b06ee037406c80d502ae051a009c03305c639fc01a80590036350c003823b003a004c1258055074a0f141be85b71a8e1e4c1bb8cff01b232940444035806639fc27980528067042c73f8007047600f4013d1710055001e4188033008a121c05b8e7f000e011407280351a8620c400d850f0442009c1e2849300560eec06a4035906200cc0038045090e39fc05b80e5009200d411083c5065d01261568493061100ce73f80331a860132019c007008a39fc1e2886b04420392003ce7f097620c4287800700660f141e482d1019100ce4188007009200cc73f8d43023a351a024c8311cfe350c003811d009200b2019ce7f1a860474031804b0065018e6a18221078a39fc026c11d010d001e41880071cfe003c026404984420f1404340079cfe001c02483c5079203ac07680fb02a90116022854f008601142a7814b009b39fc11083c5009300f404340459cfe350c022824b00b6046c09c869b009a050c024404d9a8639fc01682e305821f1c0e440498092012e1e48086809300cc35980ea808b39fc6a183c5008a04dc02c8135010d01161e28d43008a39fc01e800700360ddc015833b01a901161e28e7f010d000601e800106122cdc052403d82860066001801911ba44f400181250a26012a018c8dd006100d60588493016500c60018018801b140c0664003806a048c00181830195000e0918053006a043c0018049024600c41b2802b050a00f4022810b0b4200d4087818302fa000c09185a30092006c084836f012602448d780e908160032022c0030092048c01a810f007a00ac0c1817d0b4631b42d08f231fae102c04e800d8136003201ec02b0b42191c25a805f017247943d387f30d46147c791810b021100c601880028073149c077403580060834001854d0382000c01a8031860200c201ac00306d60acc1928031802a006a001c045006201bc0878003037203da001c03100de043c2d1803d00060da41b382b50cca070409d800908f60f3a001c03100de043c1be8035051e0ad41ae81c10386093c0f08003014604ec73b80c3018200e2001c02b08160d1c062868500063fbc20f8063007304bc6a4403580de043c1b58665021a0022018c045006200ac01a800f000a4454837801b1a8600e420680988073445400d8369050a41bc2d0807f1d9202fc219807a806b00ac2d08045007200c407e80ad01c61564206867d018a020c05291df060e0dac142828f1e46031c05d80350099020e071840d0ab2168433c80f50c9e0be481083670efe0df43fa8ca480730114018802b0c0600e406f840d02fe41543d58d430ebe1dbc093808b2216317411d811b063e0cac00d40398056180c2d08559153e350c07984b500720a146dc86a9084603ba01cc5590c420da41b5837d05f20c1c3468679007100c6041817d0062350c06f8127011612d4143802a8107020c0be801d01e2006c01585a1008a00ac2ac80390cf20bec07a8a9f20461fbc3bc8d431f9203ca07ac0e3081a3a9c25a8d4300bd03c600e808302fa00c42ac802b007203d43f787791f92044c07840f58ab2326c811805901e9020e0be800f0062045406f80e901060dfc71680f0822b003c002811500561684089877b0efa) (ReplayFast.packedGroup 5 0x2c085830906ee00c406a400b80be002c05687dd003a029433c80110ab212d402b82f900c200aa008c001003a029434a872d003203f4004823b02160c240a68b3680170044002805f0a96002a008c0e3005648e402f4005800a0002006c01d000603640158003000a003c0ab800d050a001c03b80890b4200442ac84b5086a408c012803a802300ac0018105001208ec083400d8006022433c810523ca1e9c3f986a30ab200bc004c00500120e1c1d3820300090026002800905c636a40024009800a003400882e3000a004c33280170d3600241af8ed0802f0aec1ae8ed0801304ec7f780088023007c011800d0cca353c00280030042004c00b80d10152047c00882b8802f0014015801b002e375c15c40178cca00140078003050a0d8c09d840b22663b2400383770f5e035406c80dd002e0e82010c69b006e217408180a906ba219a00fc2e30009004e01b804280230d8c09d400d800a003c6a7800d015a006c0018005001e03541bb87e30ede001c02f814d0796140c26c400d800a006c015800d0022000c003807718ee022433c85c3082900462d08603000a000c1bb82630fc61ae47eb87a70ede1fbc14280e10c1a0d9433c837d000e054401080bc801b00ac002838f052603142d386770052180c20a875f0f2203fc1a18fd10022189c8318065058a37f4073845f0e3e084c381838122050016085800d003e004c0068033000e053c001801b000a00d405083510e26022201ac003023a1f0c3c786950de6006c01a803f196607d42ab8039065900fe08e87e30ede0a5403d4039833a0fb40be8132806b140c1964033809e00fa006c01d021600340be802b0026000c00d811d000e00cc10288370ab2345419640338b421f8c01984b5065900ce6368038801b001c0098003000a4454837801b023a1f8c3b7800d04b60cb2017c23b048900a63dc87b70f5233fc0704013800e000c009810b0239004e00e827d0056168400182930e661f743f186950f4e1aec67f8d6b0ede1bcc30185f120aa0a14085801b008e004c01681210642090411e802106fa0da40be82cd07da43fc0e6839501ae03e438680db0c5100867ea86472419005e03b83cd01b9004e916807a801b005c08b400b80b200040158073001600fc00180070036144c89887690222121c216812d079a03741bb86ae800300640008013040a007400683110286001c0148099005e045c05e8069079a00843268df8805f0bec1a88311028602bc095807b047e0082014c0011ffa004e000801d001a0c440a18007002600a40178033006a1f7c05a40358622050c1e6900b047e05147a880b080430f34190921d0e56))) (q (ReplayFast.packedGroup 2 0x1a5439687330f4e1ae43f787b900260014000801d001600ac01680030292002411d832102a219e404f40138d721fbc39987a70fba1564015800b0c060dc437b895d1efd004600284f30001003e001800500e60562001c003062200f40138015047e02d4188803d010a02c2005c00b000a003c000400b800a) (q (ReplayFast.packedGroup 1 0xc02c801a8007000c1bb80010016004400640038002007400886950fc61cb43b78003001e022c08080ab05f60c8411d8009096a31742d785268007) (ReplayFast.packedGroup 0 0x35f40038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35918 : (runProg 6 (evenMask 217) (s35918,get4 s35918 0) p35918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h50 h52 h54 h63 h64 h76 h84 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,Z5379,Z788,Z788⟩,⟨(R u36 Z1836 36),Z6849,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2826⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5628 u117 117),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2022 71),Z7145,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z389 1),Z4939,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6010,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2242,Z3500⟩,⟨⟨(R Z625 u29 29),Z5215,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u63 Z1572 63),Z6406,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R (R Z2478 u46 46) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4190,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5432,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),(R Z6883 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2878⟩,⟨⟨Z291,(R Z4455 u117 117),Z291,Z291⟩,⟨Z1087,Z5727,Z1087,Z1087⟩,⟨Z2071,Z7454,Z2071,Z2071⟩,(R u63 Z3231 63)⟩,⟨⟨Z459,Z4963,Z459,Z459⟩,⟨(R Z1313 u58 58),Z6086,(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2310,Z3548⟩,⟨⟨Z658,Z5263,Z658,Z658⟩,⟨Z1640,Z6514,Z1640,Z1640⟩,(R u57 (R u50 Z2512 50) 57),Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u50 Z884 50),Z5466,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1960,Z6900,Z1960,Z1960⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z4634 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z5772,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),Z7698,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨Z491,Z5013,Z491,Z491⟩,⟨Z1384,Z6182,Z1384,Z1384⟩,(R u126 Z2377 126),Z3642⟩,⟨⟨(R Z702 u94 94),(R Z5303 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),Z6630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2635 u52 52),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4288,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z5506,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),(R Z7032 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z341 7),(R Z4716 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5864 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2187,(R Z7815 u52 52),Z2187,Z2187⟩,Z3425⟩,⟨⟨(R u76 Z574 76),(R Z5052 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1487 93),Z6322,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2423 u43 43),Z3674⟩,⟨⟨(R u71 Z739 71),Z5345,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z6702 u52 52),Z1765,Z1765⟩,Z2697,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4082,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z795 76),(R Z5393 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6858,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4350,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5634 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u36 Z2035 36),Z7164,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),Z4945,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6026,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u36 Z2259 36),Z3506⟩,⟨⟨Z632,Z5220,Z632,Z632⟩,⟨Z1585,Z6430,Z1585,Z1585⟩,Z2485,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5438,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6887,Z1925,Z1925⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z295,Z4463,Z295,Z295⟩,⟨(R Z1100 u54 54),(R Z5734 u117 117),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2078 u100 100),Z7469,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z470 76),Z4983,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1339 u94 94),Z6118,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3568⟩,⟨⟨Z666,Z5272,Z666,Z666⟩,⟨(R (R Z1656 u94 94) u128 128),Z6530,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2547 121),Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4261,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z5471,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1965,Z6934,Z1965,Z1965⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z326 71),Z4654,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5783 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z7732 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R (R Z516 u12 12) u43 43),Z5019,(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R Z1390 u92 92),Z6206,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2386 126),Z3649⟩,⟨⟨(R u7 Z707 7),Z5314,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u50 (R u36 Z1724 36) 50),(R Z6646 u52 52),(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,Z2649,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4299 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z5603,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z7065,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z361 71),Z4921,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5958,Z1222,Z1222⟩,⟨(R u107 Z2221 107),(R Z7832 u52 52),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3443⟩,⟨⟨(R u76 Z581 76),Z5197,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6342 u52 52),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u107 Z2432 107),Z3696⟩,⟨⟨(R u71 Z746 71),Z5350,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z6735,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2713 u100 100) u114 114),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4095,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,(R Z5399 u117 117),Z799,Z799⟩,⟨Z1894,Z6864,Z1894,Z1894⟩,(R u63 Z2842 63)⟩,⟨⟨Z268,Z4362,Z268,Z268⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5647 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2044,Z7275,Z2044,Z2044⟩,(R Z3121 u92 92)⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,(R u107 Z2274 107),Z3528⟩,⟨⟨(R u93 Z641 93),Z5240,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u28 Z1607 28),Z6446,(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2498,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z5454,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6892,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2911⟩,⟨⟨(R u7 Z303 7),Z4548,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1105,(R Z5748 u117 117),Z1105,Z1105⟩,⟨(R Z2082 u100 100),Z7508,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3323⟩,⟨⟨(R u76 Z478 76),Z4988,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1346 28),Z6142,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2334,Z3585⟩,⟨⟨(R Z677 u46 46),Z5287,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),Z6586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z3809⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4269,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5486,Z917,Z917⟩,⟨Z1972,Z6942,Z1972,Z1972⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4666,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1146 7),Z5820,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z7798,Z2151,Z2151⟩,Z3382⟩,⟨⟨(R u76 Z522 76),Z5033,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1395 28),(R Z6226 u52 52),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u126 Z2393 126),Z3656⟩,⟨⟨(R u7 Z716 7),Z5320,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z6666 u52 52),Z1743,Z1743⟩,Z2658,Z3860⟩⟩,⟨⟨⟨Z141,Z4305,Z141,Z141⟩,⟨(R u84 Z1006 84),Z5609,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2007 71),Z7077,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z365 71),Z4927,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1226 84),Z5974,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2233 107),(R Z7851 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3456⟩,⟨⟨(R u76 Z590 76),Z5203,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1515 62),Z6370,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2451 u127 127),Z3712⟩,⟨⟨Z754,Z5368,Z754,Z754⟩,⟨(R u36 Z1820 36),Z6756,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2741 u54 54) u61 61),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4110,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z803 76),Z5410,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1902,Z6875,Z1902,Z1902⟩,(R (R Z2874 u87 87) u117 117)⟩,⟨⟨Z287,Z4442,Z287,Z287⟩,⟨Z1079,Z5712,Z1079,Z1079⟩,⟨Z2058,Z7337,Z2058,Z2058⟩,(R u126 Z3205 126)⟩,⟨⟨Z436,Z4958,Z436,Z436⟩,⟨(R u28 Z1299 28),Z6066,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u76 Z2284 76),Z3534⟩,⟨⟨Z653,Z5245,Z653,Z653⟩,⟨(R u28 Z1617 28),(R Z6486 u52 52),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R Z2505 u128 128),Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5460 u117 117),Z859,Z859⟩,⟨Z1952,Z6896,Z1952,Z1952⟩,Z2923⟩,⟨⟨(R u7 Z312 7),(R Z4575 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1123 u94 94),Z5766,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),Z7615,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3331⟩,⟨⟨(R u76 Z482 76),Z5005,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1352,(R Z6162 u52 52),Z1352,Z1352⟩,(R Z2344 u125 125),Z3613⟩,⟨⟨Z683,Z5293,Z683,Z683⟩,⟨(R u65 Z1698 65),Z6614,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z5492,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1976,Z6955,Z1976,Z1976⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z337 7),Z4704,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,Z5835,Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),Z7809,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5039,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z6294,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,(R u63 Z2404 63),Z3665⟩,⟨⟨(R u7 Z723 7),Z5325,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6686,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2662,Z3866⟩⟩,⟨⟨⟨Z194,Z4318,Z194,Z194⟩,⟨(R u84 Z1015 84),Z5614,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2016 71),(R Z7093 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z369 71),(R Z4933 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5994,Z1235,Z1235⟩,(R u107 Z2238 107),Z3471⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5209,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u62 Z1520 62),Z6386,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2463,Z3735⟩,⟨⟨Z782,Z5374,Z782,Z782⟩,⟨(R u36 Z1827 36),Z6811,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 Z2813 126),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4077,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),Z5380,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6851,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4338,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5629,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2023 71),Z7147,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u1 Z392 1),Z4941,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z6014,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u36 Z2253 36),Z3501⟩,⟨⟨(R u93 Z628 93),Z5217,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1574 u29 29),Z6414,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2479 u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4191,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5433,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u117 117),Z6884,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2888⟩,⟨⟨Z292,(R Z4456 u117 117),Z292,Z292⟩,⟨Z1088,(R Z5728 u117 117),Z1088,Z1088⟩,⟨Z2072,Z7463,Z2072,Z2072⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z460,Z4964,Z460,Z460⟩,⟨Z1322,Z6090,Z1322,Z1322⟩,(R (R Z2316 u46 46) u61 61),Z3550⟩,⟨⟨Z660,(R Z5264 u117 117),Z660,Z660⟩,⟨(R (R Z1653 u92 92) u94 94),Z6518,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u57 (R u50 Z2515 50) 57),Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4253,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5468,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1961,Z6920,Z1961,Z1961⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z4635 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5779 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7705,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3353⟩,⟨⟨Z493,Z5014,Z493,Z493⟩,⟨Z1385,Z6190,Z1385,Z1385⟩,(R u126 Z2380 126),Z3644⟩,⟨⟨(R Z703 u94 94),Z5305,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z6634,Z1706,Z1706⟩,Z2644,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4294,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5598,Z958,Z958⟩,⟨(R u7 Z1987 7),Z7046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z342 7),Z4722,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5866,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2188,Z7823,Z2188,Z2188⟩,Z3427⟩,⟨⟨(R u76 Z576 76),Z5054,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1490 93),Z6330,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u107 Z2428 107),Z3675⟩,⟨⟨(R u71 Z740 71),Z5347,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),Z6706,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u84 Z2699 84),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z796 76),Z5394,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,Z6859,Z1871,Z1871⟩,(R u63 Z2836 63)⟩,⟨⟨Z247,(R Z4354 u117 117),Z247,Z247⟩,⟨Z1046,Z5636,Z1046,Z1046⟩,⟨Z2038,Z7201,Z2038,Z2038⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4947,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z6030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2269 107),Z3517⟩,⟨⟨(R u93 Z635 93),Z5236,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1591 93),Z6434,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2487,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5439 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6888,Z1928,Z1928⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z296,Z4528,Z296,Z296⟩,⟨(R Z1101 u54 54),Z5735,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2079 u100 100),Z7470,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3319⟩,⟨⟨Z472,Z4984,Z472,Z472⟩,⟨(R (R Z1340 u92 92) u94 94),Z6126,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2326,Z3569⟩,⟨⟨Z669,(R Z5273 u117 117),Z669,Z669⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6570,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u121 Z2548 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4262,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z5481,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1966,Z6938,Z1966,Z1966⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z327 71),(R Z4658 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5784 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5029,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1391 u92 92),Z6210,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2388 126),Z3651⟩,⟨⟨(R u7 Z710 7),Z5316,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6650,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,Z2652,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4300 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5604 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1995 7),Z7070,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z362 71),Z4922,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,Z5962,Z1223,Z1223⟩,⟨(R u107 Z2222 107),Z7843,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3445⟩,⟨⟨(R u76 Z583 76),Z5198,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6350,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u107 Z2434 107),Z3707⟩,⟨⟨(R u71 Z748 71),Z5363,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),Z6740,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2731,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,Z5400,Z800,Z800⟩,⟨Z1897,Z6865,Z1897,Z1897⟩,Z2848⟩,⟨⟨Z269,Z4363,Z269,Z269⟩,⟨Z1076,(R Z5648 u117 117),Z1076,Z1076⟩,⟨(R u36 Z2047 36),Z7286,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4953,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1289 28),Z6046,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u107 (R u76 Z2275 76) 107),Z3530⟩,⟨⟨(R u93 Z644 93),Z5242,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u28 Z1611 28),Z6462,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2501 u128 128),Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4233,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5456,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6893,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2914⟩,⟨⟨(R u7 Z304 7),Z4562,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5750,Z1108,Z1108⟩,⟨Z2083,Z7518,Z2083,Z2083⟩,Z3325⟩,⟨⟨(R u76 Z479 76),Z4989,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1347 28),Z6150,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2336,Z3603⟩,⟨⟨(R Z678 u46 46),(R Z5288 u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1692 65),(R Z6594 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4270,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z5489,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,Z6943,Z1973,Z1973⟩,(R u121 Z2949 121)⟩,⟨⟨Z334,Z4667,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5821,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7799,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5034,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u28 Z1398 28),Z6234,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2394 126),Z3658⟩,⟨⟨(R u7 Z719 7),Z5322,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z6674,Z1756,Z1756⟩,Z2659,Z3861⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4306,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),Z5610,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),Z7079,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z366 71),Z4929,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z5978,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2234 107),Z3458⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5204 u117 117),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u62 Z1516 62),Z6374,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2454,Z3713⟩,⟨⟨Z758,(R Z5369 u117 117),Z758,Z758⟩,⟨(R u36 Z1822 36),Z6786,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2743 u54 54) u61 61),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z804,(R Z5412 u117 117),Z804,Z804⟩,⟨Z1908,(R Z6876 u52 52),Z1908,Z1908⟩,(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨⟨Z288,Z4443,Z288,Z288⟩,⟨Z1081,(R Z5713 u117 117),Z1081,Z1081⟩,⟨Z2059,Z7338,Z2059,Z2059⟩,(R u126 Z3207 126)⟩,⟨⟨Z440,Z4959,Z440,Z440⟩,⟨(R u28 Z1300 28),Z6070,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u76 Z2287 76),Z3545⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨(R u28 Z1618 28),Z6498,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R Z2506 u128 128),Z3782⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨Z864,Z5461,Z864,Z864⟩,⟨Z1954,Z6897,Z1954,Z1954⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z314 7),Z4582,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z5769,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7626,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3335⟩,⟨⟨Z483,(R Z5008 u117 117),Z483,Z483⟩,⟨Z1353,Z6166,Z1353,Z1353⟩,(R Z2345 u125 125),Z3615⟩,⟨⟨Z689,(R Z5294 u117 117),Z689,Z689⟩,⟨(R u65 Z1700 65),Z6618,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2629,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4276,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5499 u117 117),Z943,Z943⟩,⟨Z1977,Z6956,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z338 7),(R Z4711 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),Z5845,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2183,(R Z7810 u52 52),Z2183,Z2183⟩,Z3390⟩,⟨⟨(R u107 Z535 107),Z5040,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z6306,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,(R u63 Z2409 63),Z3670⟩,⟨⟨(R u7 Z725 7),Z5341,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6690,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2663,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5615,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2018 71),Z7100,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z370 71),Z4934,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5998,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2239 107),Z3472⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5211,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1521 u29 29),Z6390,(R Z1521 u29 29),(R Z1521 u29 29)⟩,Z2472,Z3737⟩,⟨⟨(R Z783 u12 12),Z5375,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1829 36),Z6831,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u126 Z2818 126),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z791 76),Z5390,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R u36 Z1841 36) u52 52),Z6852,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4342,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5630,Z1023,Z1023⟩,⟨Z2024,Z7149,Z2024,Z2024⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z398 1),Z4942,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z6018,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2254,Z3503⟩,⟨⟨Z629,(R Z5218 u117 117),Z629,Z629⟩,⟨(R u93 Z1580 93),Z6418,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2480 u46 46) u64 64),Z3757⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4192,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z5435,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),Z6885,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z293,Z4461,Z293,Z293⟩,⟨Z1093,Z5730,Z1093,Z1093⟩,⟨Z2076,Z7464,Z2076,Z2076⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z467 76),Z4980,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6094 u52 52),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R Z2318 u46 46) u61 61),Z3563⟩,⟨⟨Z663,Z5266,Z663,Z663⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6522,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u57 (R u50 Z2516 50) 57),Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5469 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1962,Z6927,Z1962,Z1962⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z322 71),Z4642,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5780,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7707,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3355⟩,⟨⟨(R Z514 u12 12),(R Z5017 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1388 u92 92),Z6198,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2382 126),Z3645⟩,⟨⟨(R Z704 u94 94),(R Z5308 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,Z6638,Z1712,Z1712⟩,Z2645,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4297 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u87 87),Z5600,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1990 7),Z7056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z343 7),Z4723,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R Z5869 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2217 107),(R Z7825 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3428⟩,⟨⟨(R u76 Z577 76),Z5193,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6334,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2429,Z3677⟩,⟨⟨(R u71 Z742 71),(R Z5348 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1802 107),(R Z6710 u52 52),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u84 Z2701 84),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4093,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z797 76),Z5395,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1879,Z6860,Z1879,Z1879⟩,(R u63 Z2839 63)⟩,⟨⟨Z265,(R Z4356 u117 117),Z265,Z265⟩,⟨(R Z1049 u29 29),(R Z5643 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u36 Z2041 36),Z7265,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4948 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6034,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u107 Z2271 107),Z3519⟩,⟨⟨(R u93 Z637 93),Z5237,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6438,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,Z2489,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z5440,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z6889,Z1937,Z1937⟩,Z2905⟩,⟨⟨Z297,(R Z4539 u117 117),Z297,Z297⟩,⟨(R Z1102 u54 54),Z5736,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2080,Z7479,Z2080,Z2080⟩,Z3321⟩,⟨⟨Z476,Z4986,Z476,Z476⟩,⟨Z1341,Z6134,Z1341,Z1341⟩,Z2330,Z3570⟩,⟨⟨(R Z675 u46 46),Z5275,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1659,Z6574,Z1659,Z1659⟩,(R (R Z2556 u114 114) u117 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4263,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z5484 u117 117),Z907,Z907⟩,⟨Z1968,Z6939,Z1968,Z1968⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z329 71),(R Z4659 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5786,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z7778,Z2136,Z2136⟩,Z3375⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5031,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1392 u92 92),Z6214,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2390 126),Z3653⟩,⟨⟨(R u7 Z713 7),Z5317,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u50 Z1729 50),Z6654,(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2655,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5605,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z7074,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z363 71),Z4924,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5966,Z1224,Z1224⟩,⟨(R u107 Z2223 107),(R Z7844 u52 52),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3446⟩,⟨⟨(R u76 Z585 76),Z5200,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6358,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u107 Z2438 107),Z3708⟩,⟨⟨(R u71 Z749 71),Z5365,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),Z6741,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2735,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4106 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z5401,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1898,(R Z6867 u52 52),Z1898,Z1898⟩,Z2857⟩,⟨⟨Z270,Z4430,Z270,Z270⟩,⟨Z1077,Z5650,Z1077,Z1077⟩,⟨Z2050,Z7295,Z2050,Z2050⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4955,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1291 28),Z6050,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u107 (R u76 Z2278 76) 107),Z3531⟩,⟨⟨Z647,(R Z5243 u117 117),Z647,Z647⟩,⟨(R u28 Z1612 28),Z6466,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2503 u128 128),Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z5457,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6894,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2916⟩,⟨⟨(R u7 Z305 7),Z4570,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,(R Z5764 u117 117),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z7543,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨(R u76 Z480 76),Z5002,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1349 28),Z6154,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2339,Z3606⟩,⟨⟨Z679,Z5289,Z679,Z679⟩,⟨(R u65 Z1694 65),Z6602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u50 Z2585 50) u54 54) u58 58),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4271,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5490 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,Z6951,Z1974,Z1974⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z335 7),Z4668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7801 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u76 Z525 76),Z5037,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1401 28),Z6262,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2396,Z3661⟩,⟨⟨(R u7 Z720 7),(R Z5323 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6678,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2660,Z3862⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4307,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1009 84),Z5612,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2012 71),Z7087,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z367 71),Z4930,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,Z5982,Z1228,Z1228⟩,(R u107 Z2236 107),Z3469⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5205,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u62 Z1518 62),Z6378,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2459,Z3715⟩,⟨⟨Z774,Z5370,Z774,Z774⟩,⟨(R u36 Z1823 36),Z6788,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2744 u54 54) u61 61),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4115,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,(R Z5413 u117 117),Z808,Z808⟩,⟨Z1919,Z6877,Z1919,Z1919⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨Z289,Z4450,Z289,Z289⟩,⟨Z1082,Z5715,Z1082,Z1082⟩,⟨Z2064,(R Z7409 u52 52),Z2064,Z2064⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z457,Z4961,Z457,Z457⟩,⟨(R u28 Z1302 28),Z6074,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2295,Z3546⟩,⟨⟨Z655,Z5260,Z655,Z655⟩,⟨(R u28 Z1623 28),Z6502,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2507,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u50 Z873 50),Z5462,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1957,Z6898,Z1957,Z1957⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z317 7),Z4583,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5770 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z7632 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341⟩,⟨⟨Z485,Z5009,Z485,Z485⟩,⟨Z1358,Z6174,Z1358,Z1358⟩,(R Z2346 u125 125),Z3619⟩,⟨⟨(R Z699 u94 94),Z5295,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R Z6622 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4282,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5501,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z339 7),(R Z4714 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1204 u20 20),(R Z5848 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2185,Z7812,Z2185,Z2185⟩,Z3422⟩,⟨⟨(R u107 Z538 107),(R Z5047 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1484 93),Z6314,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 Z2411 63),Z3671⟩,⟨⟨(R u71 Z733 71),Z5342,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u114 114),(R Z6694 u52 52),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2664,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4329,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5625,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2019 71),Z7102,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z386,Z4935,Z386,Z386⟩,⟨(R u57 Z1250 57),Z6002,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u107 Z2240 107),Z3473⟩,⟨⟨Z599,Z5212,Z599,Z599⟩,⟨Z1553,(R Z6394 u52 52),Z1553,Z1553⟩,(R (R Z2475 u46 46) u64 64),Z3738⟩,⟨⟨(R Z784 u12 12),Z5377,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1831 36),Z6832,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2821 u114 114) u117 117),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4081,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,Z5392,Z794,Z794⟩,⟨(R (R u36 Z1843 36) u52 52),Z6856,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z5633,Z1027,Z1027⟩,⟨Z2030,Z7153,Z2030,Z2030⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u1 Z402 1),Z4944,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6022 u52 52),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u36 Z2256 36),Z3505⟩,⟨⟨(R u93 Z631 93),Z5219,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1582 93),Z6422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2482,Z3758⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5436,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6886,Z1924,Z1924⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z294,Z4462,Z294,Z294⟩,⟨(R Z1098 u54 54),Z5733,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2077 u100 100),Z7465,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z469 76),Z4981,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6114,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2319 u46 46) u61 61),Z3566⟩,⟨⟨Z664,Z5270,Z664,Z664⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6526 u52 52),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u57 Z2518 57),Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4255,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5470,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1963,Z6931,Z1963,Z1963⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z324 71),Z4643,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5781,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7713,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3357⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5018,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1389 u92 92),Z6202,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2384 126),Z3647⟩,⟨⟨Z705,Z5310,Z705,Z705⟩,⟨(R u36 Z1723 36),Z6642,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2646,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4298 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),Z5601,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z7063,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4724,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),Z5954,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2220 107),(R Z7828 u52 52),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3430⟩,⟨⟨(R u76 Z579 76),Z5195,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6338,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2431,Z3679⟩,⟨⟨(R u71 Z745 71),Z5349,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,Z6713,Z1803,Z1803⟩,(R u84 Z2710 84),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4094,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,Z5398,Z798,Z798⟩,⟨Z1893,(R Z6861 u52 52),Z1893,Z1893⟩,(R u63 Z2840 63)⟩,⟨⟨Z267,Z4358,Z267,Z267⟩,⟨(R u93 Z1054 93),Z5645,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u36 Z2042 36),Z7267,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4949,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6038,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u107 (R u76 Z2272 76) 107),Z3524⟩,⟨⟨Z638,Z5239,Z638,Z638⟩,⟨Z1606,(R Z6442 u52 52),Z1606,Z1606⟩,Z2495,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5441,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6890,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2910⟩,⟨⟨Z298,Z4547,Z298,Z298⟩,⟨Z1103,Z5745,Z1103,Z1103⟩,⟨(R Z2081 u100 100),(R Z7488 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3322⟩,⟨⟨(R u76 Z477 76),(R Z4987 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1342 28),Z6138,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2332,Z3581⟩,⟨⟨(R Z676 u46 46),Z5285,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1672 1),Z6582,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u50 Z2570 50),Z3808⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u114 114),Z5485,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1971,Z6941,Z1971,Z1971⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),Z4662,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5819 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z7787,Z2145,Z2145⟩,Z3378⟩,⟨⟨(R Z519 u43 43),(R Z5032 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,Z6218,Z1393,Z1393⟩,(R u126 Z2391 126),Z3654⟩,⟨⟨(R u7 Z714 7),Z5319,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u50 Z1732 50),Z6658,(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2657,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4303,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),Z5606,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),Z7075,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u71 Z364 71),Z4926,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z5970,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2224 107),(R Z7848 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3452⟩,⟨⟨(R u76 Z587 76),Z5201,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1513 62),Z6366,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u107 Z2440 107),Z3710⟩,⟨⟨(R u71 Z751 71),Z5366,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1819 36),Z6743,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2740 u54 54) u61 61),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4107 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z802 76),(R Z5408 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1899,Z6874,Z1899,Z1899⟩,(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨⟨Z286,Z4432,Z286,Z286⟩,⟨Z1078,Z5710,Z1078,Z1078⟩,⟨Z2054,Z7302,Z2054,Z2054⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z431 65),Z4956,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1294,Z6058,Z1294,Z1294⟩,(R u76 Z2281 76),Z3533⟩,⟨⟨Z652,Z5244,Z652,Z652⟩,⟨Z1614,Z6474,Z1614,Z1614⟩,(R Z2504 u128 128),Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4239 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z5459,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z6895,Z1951,Z1951⟩,Z2920⟩,⟨⟨(R u7 Z309 7),(R Z4574 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,Z5765,Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z7558,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3328⟩,⟨⟨(R u76 Z481 76),Z5004,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1351 28),Z6158,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R Z2342 u125 125),Z3611⟩,⟨⟨Z680,Z5290,Z680,Z680⟩,⟨(R u65 Z1695 65),Z6610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5491,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,Z6952,Z1975,Z1975⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z336 7),Z4702,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5833 u117 117),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z7808,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5038 u117 117),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u28 Z1407 28),Z6270,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2401,Z3663⟩,⟨⟨(R u7 Z722 7),Z5324,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),(R Z6682 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2661,Z3863⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4308,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1012 84),(R Z5613 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2013 71),Z7088,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z368 71),Z4932,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u87 87),Z5986,(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R u107 Z2237 107),Z3470⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5206,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 Z1519 62),Z6382,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2461,Z3733⟩,⟨⟨(R Z779 u12 12),Z5371,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1825 36),Z6789,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2812 126),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5415,Z811,Z811⟩,⟨(R Z1920 u117 117),(R Z6879 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨⟨Z290,(R Z4454 u117 117),Z290,Z290⟩,⟨Z1084,Z5725,Z1084,Z1084⟩,⟨Z2070,Z7437,Z2070,Z2070⟩,(R u63 Z3228 63)⟩,⟨⟨Z458,(R Z4962 u117 117),Z458,Z458⟩,⟨Z1305,Z6082,Z1305,Z1305⟩,Z2306,Z3547⟩,⟨⟨Z657,Z5261,Z657,Z657⟩,⟨(R Z1630 u64 64),Z6506,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 (R u50 Z2509 50) 57),Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4247,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u50 Z882 50),Z5465,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1959,(R Z6899 u52 52),Z1959,Z1959⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z318 71),Z4584,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),Z5771,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z7639,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨Z486,Z5010,Z486,Z486⟩,⟨Z1378,Z6178,Z1378,Z1378⟩,(R Z2347 u125 125),Z3620⟩,⟨⟨(R Z701 u94 94),Z5296,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),Z6626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2634 u52 52),Z3830⟩⟩,⟨⟨⟨Z87,Z4286,Z87,Z87⟩,⟨(R u84 Z947 84),(R Z5504 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z6988,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z340 7),(R Z4715 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),Z5850,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,(R Z7813 u52 52),Z2186,Z2186⟩,Z3424⟩,⟨⟨(R u76 Z573 76),Z5049,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1485 93),Z6318,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u63 Z2415 63),Z3672⟩,⟨⟨(R u71 Z736 71),Z5344,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6698,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2665,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4330,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5627,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2021 71),Z7104,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z387,Z4937,Z387,Z387⟩,⟨(R u121 Z1265 121),Z6006,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u107 Z2241 107),Z3498⟩,⟨⟨(R Z620 u29 29),Z5214,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u63 Z1560 63),Z6398,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2477 u46 46) u64 64),Z3739⟩,⟨⟨(R u76 Z785 76),(R Z5378 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1833 36),Z6834,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2825,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35918 ok35918)
